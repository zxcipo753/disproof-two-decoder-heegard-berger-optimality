module
public import HB.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section
noncomputable section
open Finset Filter
open scoped Topology Classical
namespace HB

variable {Ω X Y Z A B W U V : Type} [Fintype Ω]

/-- A joint law represented by three observables on a finite probability space. -/
structure Source (Ω X Y Z A B : Type) [Fintype Ω] where
  law : Law Ω
  x : Ω → X
  y : Ω → Y
  z : Ω → Z
  first : X → A → ℝ
  second : X → B → ℝ
  first_nonneg : ∀ x a, 0 ≤ first x a
  second_nonneg : ∀ x b, 0 ≤ second x b

def hamming (f : X → A) (x : X) (a : A) : ℝ := if f x = a then 0 else 1

theorem hamming_nonneg (f : X → A) (x : X) (a : A) : 0 ≤ hamming f x a := by
  unfold hamming; split <;> norm_num

theorem Law.iid_total (p : Law Ω) (n : ℕ) : ∑ w : Fin n → Ω, ∏ i, p.p (w i) = 1 := by
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Ω) (fun _ x => p.p x)]
  simp [p.total]

def Law.iid (p : Law Ω) (n : ℕ) : Law (Fin n → Ω) where
  p w := ∏ i, p.p (w i)
  nonneg _ := prod_nonneg fun _ _ => p.nonneg _
  total := Law.iid_total p n

theorem Law.extend_total (p : Law Ω) [Fintype V] (k : Ω → Law V) :
    ∑ w : Ω × V, p.p w.1 * (k w.1).p w.2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp [← Finset.mul_sum, Law.total]

def Law.extend (p : Law Ω) [Fintype V] (k : Ω → Law V) : Law (Ω × V) where
  p w := p.p w.1 * (k w.1).p w.2
  nonneg _ := mul_nonneg (p.nonneg _) ((k _).nonneg _)
  total := Law.extend_total p k

abbrev Triple := ℝ × ℝ × ℝ

def Below (r d : Triple) := r.1 ≤ d.1 ∧ r.2.1 ≤ d.2.1 ∧ r.2.2 ≤ d.2.2

def infRate (region : Set Triple) (d e : ℝ) : EReal :=
  ⨅ r : {r : ℝ // (r,d,e) ∈ region}, (r.val : EReal)

structure Code (X Y Z A B : Type) (n : ℕ) where
  bits : ℕ
  enc : (Fin n → X) → Fin (2^bits)
  dec₁ : Fin (2^bits) → (Fin n → Y) → Fin n → A
  dec₂ : Fin (2^bits) → (Fin n → Z) → Fin n → B

variable (s : Source Ω X Y Z A B)

def Source.fullSupport : Prop :=
  ∀ x y z, 0 < s.law.mass (fun i => (s.x i, s.y i, s.z i)) (x,y,z)

def Source.deterministic : Prop :=
  ∃ f : X → Y, ∃ g : X → Z, ∀ ω, 0 < s.law.p ω →
    s.y ω = f (s.x ω) ∧ s.z ω = g (s.x ω)

def performance {n : ℕ} (c : Code X Y Z A B n) : Triple :=
  (c.bits / (n : ℝ),
    (s.law.iid n).mean (fun w => ∑ i, s.first (s.x (w i))
      (c.dec₁ (c.enc (s.x ∘ w)) (s.y ∘ w) i)) / n,
    (s.law.iid n).mean (fun w => ∑ i, s.second (s.x (w i))
      (c.dec₂ (c.enc (s.x ∘ w)) (s.z ∘ w) i)) / n)

/-- The epsilon formulation of the three simultaneous upper limits. -/
def operational : Set Triple :=
  {r | ∃ n : ℕ → ℕ, (∀ j, 0 < n j) ∧ Tendsto n atTop atTop ∧
    ∃ c : ∀ j, Code X Y Z A B (n j), ∀ ε : ℝ, 0 < ε →
      ∀ᶠ j in atTop, Below (performance s (c j)) (r.1+ε,r.2.1+ε,r.2.2+ε)}

def opRate := infRate (operational s)

structure Aux (X Y Z A B W U V : Type) [Fintype W] [Fintype U] [Fintype V] where
  kernel : X → Law (W × U × V)
  dec₁ : W → U → Y → A
  dec₂ : W → V → Z → B

/-- One joint conditional kernel permits arbitrary coupling of the refinements. -/
def costs [Fintype W] [Fintype U] [Fintype V] (a : Aux X Y Z A B W U V) : Triple :=
  let p := s.law.extend (a.kernel ∘ s.x)
  let x := fun i : Ω × W × U × V => s.x i.1
  let y := fun i : Ω × W × U × V => s.y i.1
  let z := fun i : Ω × W × U × V => s.z i.1
  let w := fun i : Ω × W × U × V => i.2.1
  let u := fun i : Ω × W × U × V => i.2.2.1
  let v := fun i : Ω × W × U × V => i.2.2.2
  (max (cmi p x w y) (cmi p x w z) +
    cmi p x u (fun i => (w i,y i)) + cmi p x v (fun i => (w i,z i)),
    p.mean fun i => s.first (x i) (a.dec₁ (w i) (u i) (y i)),
    p.mean fun i => s.second (x i) (a.dec₂ (w i) (v i) (z i)))

def singleLetter : Set Triple :=
  closure {r | ∃ (W U V : Type) (_ : Fintype W) (_ : Fintype U) (_ : Fintype V)
    (a : Aux X Y Z A B W U V), Below (costs s a) r}

def hbRate := infRate (singleLetter s)

end HB
