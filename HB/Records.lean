module
public import HB.Posterior
public import HB.Private

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB

variable {Ω A B : Type} [Fintype Ω]

theorem uniform_nonneg (A : Type) [Fintype A] [Nonempty A] :
    (0 : ℝ) ≤ 1 / Fintype.card A := by positivity

theorem uniform_total (A : Type) [Fintype A] [Nonempty A] :
    ∑ _ : A, (1 : ℝ) / Fintype.card A = 1 := by simp [Fintype.card_ne_zero]

def uniform (A : Type) [Fintype A] [Nonempty A] : Law A where
  p _ := 1 / Fintype.card A
  nonneg _ := uniform_nonneg A
  total := uniform_total A

theorem maxH [Fintype A] (p : Law Ω) (f : Ω → A) : H p f ≤ lg (Fintype.card A) := by
  have h := gibbs (p.push f) (fun _ => 1) (by simp) (by simp)
    (r := Fintype.card A) (by simp)
  rw [Law.push_mean] at h
  simpa [H,lg,Law.push] using h

theorem H_map (p : Law Ω) (f : Ω → A) {g : A → B} (hi : Function.Injective g) :
    H p (fun i => g (f i)) = H p f :=
  H_congr p (fun _ _ => hi.eq_iff)

theorem Law.mean_add (p : Law Ω) (f g : Ω → ℝ) :
    p.mean (fun i => f i + g i) = p.mean f + p.mean g := by
  simp [Law.mean,mul_add,sum_add_distrib]

theorem Law.mean_sub (p : Law Ω) (f g : Ω → ℝ) :
    p.mean (fun i => f i - g i) = p.mean f - p.mean g := by
  simp [Law.mean,mul_sub,sum_sub_distrib]

theorem Law.mean_div (p : Law Ω) (f : Ω → ℝ) (r : ℝ) :
    p.mean (fun i => f i / r) = p.mean f / r := by
  simp [Law.mean,mul_div_assoc,sum_div]

namespace Record
variable {U J D : Type} [Fintype U] [Fintype J] {L : U → J → D}

def q₁ (t : Bool) (z : Record L) : U ⊕ J :=
  if t then .inr (idx z) else .inl (row z)
def q₂ (t : Bool) (z : Record L) : U ⊕ J :=
  if t then .inl (alt z) else .inr (col z)

abbrev Letter (L : U → J → D) := Bool × Record L

def obs {A : Type} (q : Bool → Record L → A) (x : Letter L) := q x.1 x.2
def demand {A : Type} (q : Bool → Record L → A) (x : Letter L) := q (!x.1) x.2

omit [Fintype U] [Fintype J] in
theorem tag₁ {x y : Letter L} (h : obs q₁ x = obs q₁ y) : x.1 = y.1 := by
  cases x with | mk t z =>
    cases y with | mk t' z' =>
      cases t <;> cases t' <;> simp_all [obs,q₁]
omit [Fintype U] [Fintype J] in
theorem tag₂ {x y : Letter L} (h : obs q₂ x = obs q₂ y) : x.1 = y.1 := by
  cases x with | mk t z =>
    cases y with | mk t' z' =>
      cases t <;> cases t' <;> simp_all [obs,q₂]

def size (U J : Type) [Fintype U] [Fintype J] := (Fintype.card U : ℝ) * Fintype.card J

theorem priorPoint (t : Bool) (p : Law (Record L)) :
    H p (q₁ t) + H p (q₂ t) ≤ lg (size U J) := by
  obtain ⟨z,_⟩ := p.some_pos
  let : Nonempty U := ⟨row z⟩
  let : Nonempty J := ⟨col z⟩
  rw [size,lg,logb_mul (by positivity) (by positivity)]
  unfold q₁ q₂
  cases t
  · simp only [Bool.false_eq_true,↓reduceIte]
    rw [H_map p row Sum.inl_injective, H_map p col Sum.inr_injective]
    exact add_le_add (maxH _ _) (maxH _ _)
  · simp only [↓reduceIte]
    rw [H_map p idx Sum.inr_injective, H_map p alt Sum.inl_injective, add_comm]
    exact add_le_add (maxH _ _) (maxH _ _)

theorem postPoint (t : Bool) (p : Law (Record L)) :
    H p id + (H p (q₁ t) + H p (q₂ t)) / 2 -
      H p (fun z => (q₁ (!t) z,q₁ t z)) - H p (fun z => (q₂ (!t) z,q₂ t z)) ≤ lg (rho L) := by
  obtain ⟨h,k⟩ := posterior L p
  unfold cond at h k
  unfold q₁ q₂
  cases t
  · simp only [Bool.not_false,Bool.false_eq_true,↓reduceIte]
    rw [H_map p row Sum.inl_injective, H_map p col Sum.inr_injective,
      H_congr p (f := fun z => (Sum.inr (α := U) (idx z),Sum.inl (β := J) (row z))) (g := fun z => (idx z,row z)) (by intros; simp),
      H_congr p (f := fun z => (Sum.inl (β := J) (alt z),Sum.inr (α := U) (col z))) (g := fun z => (alt z,col z)) (by intros; simp)]
    linarith
  · simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
    rw [H_map p idx Sum.inr_injective, H_map p alt Sum.inl_injective,
      H_congr p (f := fun z => (Sum.inl (β := J) (row z),Sum.inr (α := U) (idx z))) (g := fun z => (row z,idx z)) (by intros; simp),
      H_congr p (f := fun z => (Sum.inr (α := U) (col z),Sum.inl (β := J) (alt z))) (g := fun z => (col z,alt z)) (by intros; simp)]
    linarith

variable [Nonempty (Record L)]
def source (L : U → J → D) [Nonempty (Record L)] :
    Source (Letter L) (Letter L) (U ⊕ J) (U ⊕ J) (U ⊕ J) (U ⊕ J) where
  law := uniform _
  x := id
  y := obs q₁
  z := obs q₂
  first := hamming (demand q₁)
  second := hamming (demand q₂)
  first_nonneg _ _ := hamming_nonneg _ _ _
  second_nonneg _ _ := hamming_nonneg _ _ _

end Record
end HB
