module
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Instances.Real.Lemmas
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB
/-- Base-two logarithm for rates and entropies. -/ abbrev lg := Real.logb ((2 : ℕ) : ℝ)
/-- A finite probability law with nonnegative real masses summing to one. -/
structure Law (Ω : Type) [Fintype Ω] where
  p : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ p ω
  total : ∑ ω, p ω = 1
section
variable {Ω X Y Z A B C W U V : Type} [Fintype Ω]
/-- Expectation under p. -/ def Law.mean (p : Law Ω) (f : Ω → ℝ) : ℝ := ∑ ω, p.p ω * f ω
/-- Probability that the observable f equals a. -/ def Law.mass (p : Law Ω) (f : Ω → A) (a : A) : ℝ :=
  ∑ ω, if f ω = a then p.p ω else 0
/-- Entropy in bits. Null terms vanish. -/ def H (p : Law Ω) (f : Ω → A) := p.mean fun ω => -lg (p.mass f (f ω))
/-- Conditional entropy of f given g, as joint entropy minus marginal entropy. -/ def cond (p : Law Ω) (f : Ω → A) (g : Ω → B) :=
  H p (fun ω => (f ω, g ω)) - H p g
/-- Conditional mutual information of f and g given h, in bits. -/
def cmi (p : Law Ω) (f : Ω → A) (g : Ω → B) (h : Ω → C) :=
  cond p f h - cond p f (fun ω => (g ω, h ω))
/-- Source x and sides y, z with two nonnegative losses. Only the sample space must be finite here. -/
structure Source (Ω X Y Z A B : Type) [Fintype Ω] where
  law : Law Ω
  x : Ω → X
  y : Ω → Y
  z : Ω → Z
  first : X → A → ℝ
  second : X → B → ℝ
  first_nonneg : ∀ x a, 0 ≤ first x a
  second_nonneg : ∀ x b, 0 ≤ second x b
/-- Unit loss for an incorrect value of f. -/ def hamming (f : X → A) (x : X) (a : A) : ℝ := if f x = a then 0 else 1
/-- Nonnegativity of unit loss. -/ theorem hamming_nonneg (f : X → A) (x : X) (a : A) : 0 ≤ hamming f x a := by sorry
/-- Total mass of independent product law. -/ theorem Law.iid_total (p : Law Ω) (n : ℕ) : ∑ w : Fin n → Ω, ∏ i, p.p (w i) = 1 := by sorry
/-- Product law of n independent samples, including both sides at each position. -/
def Law.iid (p : Law Ω) (n : ℕ) : Law (Fin n → Ω) where
  p w := ∏ i, p.p (w i)
  nonneg _ := prod_nonneg fun _ _ => p.nonneg _
  total := Law.iid_total p n
/-- Total mass of extended law. -/ theorem Law.extend_total (p : Law Ω) [Fintype V] (k : Ω → Law V) : ∑ w : Ω × V, p.p w.1 * (k w.1).p w.2 = 1 := by sorry
/-- Joint law from a base sample and one draw from its conditional kernel k. -/
def Law.extend (p : Law Ω) [Fintype V] (k : Ω → Law V) : Law (Ω × V) where
  p w := p.p w.1 * (k w.1).p w.2
  nonneg _ := mul_nonneg (p.nonneg _) ((k _).nonneg _)
  total := Law.extend_total p k
/-- Rate and the two expected distortions, in decoder order. -/ abbrev Triple := ℝ × ℝ × ℝ
/-- Coordinatewise weak inequality. -/ def Below (r d : Triple) := r.1 ≤ d.1 ∧ r.2.1 ≤ d.2.1 ∧ r.2.2 ≤ d.2.2
/-- Infimum of real rates at budgets d and e in the given region. An empty slice gives positive infinity. -/ def infRate (region : Set Triple) (d e : ℝ) : EReal :=
  ⨅ r : {r : ℝ // (r,d,e) ∈ region}, (r.val : EReal)
/-- Deterministic fixed-length code. The encoder sees only the source word and broadcasts one b-bit index. Each decoder takes that index and its own side word and produces its entire reproduction word. -/
structure Code (X Y Z A B : Type) (n : ℕ) where
  bits : ℕ
  enc : (Fin n → X) → Fin (2^bits)
  dec₁ : Fin (2^bits) → (Fin n → Y) → Fin n → A
  dec₂ : Fin (2^bits) → (Fin n → Z) → Fin n → B
variable (s : Source Ω X Y Z A B)
/-- Every triple in the full product of the source and side alphabets has positive probability. -/ def Source.fullSupport : Prop :=
  ∀ x y z, 0 < s.law.mass (fun i => (s.x i, s.y i, s.z i)) (x,y,z)
/-- Both side symbols are functions of the source on every outcome of positive probability. -/ def Source.deterministic : Prop :=
  ∃ f : X → Y, ∃ g : X → Z, ∀ ω, 0 < s.law.p ω →
    s.y ω = f (s.x ω) ∧ s.z ω = g (s.x ω)
/-- Bits per sample and both expected total losses divided by n. Division at n = 0 gives zero in Lean. -/ def performance {n : ℕ} (c : Code X Y Z A B n) : Triple :=
  (c.bits / (n : ℝ),
    (s.law.iid n).mean (fun w => ∑ i, s.first (s.x (w i))
      (c.dec₁ (c.enc (s.x ∘ w)) (s.y ∘ w) i)) / n,
    (s.law.iid n).mean (fun w => ∑ i, s.second (s.x (w i))
      (c.dec₂ (c.enc (s.x ∘ w)) (s.z ∘ w) i)) / n)
section
open Filter
open scoped Topology
/-- Simultaneous upper limits along one code sequence of positive lengths tending to infinity. Any positive slack eventually suffices in all coordinates. Zero distortion means vanishing expected average loss. -/
def operational : Set Triple :=
  {r | ∃ n : ℕ → ℕ, (∀ j, 0 < n j) ∧ Tendsto n atTop atTop ∧
    ∃ c : ∀ j, Code X Y Z A B (n j), ∀ ε : ℝ, 0 < ε →
      ∀ᶠ j in atTop, Below (performance s (c j)) (r.1+ε,r.2.1+ε,r.2.2+ε)}
/-- Operational infimum at the two budgets. -/ def opRate := infRate (operational s)
/-- Joint kernel given X alone, allowing coupled refinements. Each decoder uses W, its refinement and its side. -/
structure Aux (X Y Z A B W U V : Type) [Fintype W] [Fintype U] [Fintype V] where
  kernel : X → Law (W × U × V)
  dec₁ : W → U → Y → A
  dec₂ : W → V → Z → B
/-- Take the larger averaged common mutual information, add both private costs and record both mean losses. -/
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
/-- Topological closure of the upward region over all finite auxiliary alphabets, joint kernels and decoders. -/
def singleLetter : Set Triple :=
  closure {r | ∃ (W U V : Type) (_ : Fintype W) (_ : Fintype U) (_ : Fintype V)
    (a : Aux X Y Z A B W U V), Below (costs s a) r}
/-- Closed Heegard–Berger infimum at the two budgets. -/ def hbRate := infRate (singleLetter s)
end
end
/-- Nonnegativity of uniform weights. -/ theorem uniform_nonneg (A : Type) [Fintype A] [Nonempty A] : (0 : ℝ) ≤ 1 / Fintype.card A := by sorry
/-- Total mass of uniform law. -/ theorem uniform_total (A : Type) [Fintype A] [Nonempty A] : ∑ _ : A, (1 : ℝ) / Fintype.card A = 1 := by sorry
/-- Uniform law on a nonempty finite alphabet. -/
def uniform (A : Type) [Fintype A] [Nonempty A] : Law A where
  p _ := 1 / Fintype.card A
  nonneg _ := uniform_nonneg A
  total := uniform_total A
/-- Log normalizer for Hamming loss at price K. -/ def penalty (d : ℕ) (K : ℝ) := lg (1 + ((d : ℝ) - 1) * ((2 : ℕ) : ℝ)^(-K))
section
variable {X S Y : Type} [Fintype X] [Fintype S]
/-- Independent product law. -/ def independent (p : Law X) (r : Law S) := p.extend (fun _ => r)
/-- The encoder sees the first coordinate X. An independent hidden seed transforms only the sides via f and g. -/ def noisy (s : Source X X Y Y Y Y) (r : Law S) (f g : Y → S → Y) : Source (X × S) X Y Y Y Y where
  law := independent s.law r; x i := i.1; y i := f (s.y i.1) i.2; z i := g (s.z i.1) i.2; first := s.first; second := s.second; first_nonneg := s.first_nonneg; second_nonneg := s.second_nonneg
/-- Replacement probability per decoder per sample. -/ def eta : ℝ := 1 / ((2 : ℕ) : ℝ)^100
/-- Nonnegativity of replacement law. -/ theorem repl_nonneg (Y : Type) [Fintype Y] [Nonempty Y] (y : Option Y) : 0 ≤ match y with | none => 1 - eta | some _ => eta / Fintype.card Y := by sorry
/-- Total mass of replacement law. -/ theorem repl_total (Y : Type) [Fintype Y] [Nonempty Y] : ∑ y : Option Y, (match y with | none => 1 - eta | some _ => eta / Fintype.card Y) = 1 := by sorry
/-- Keep the side symbol on none. With probability 2⁻¹⁰⁰ draw uniformly on all of Y, possibly repeating it. -/ def repl (Y : Type) [Fintype Y] [Nonempty Y] : Law (Option Y) where
  p y := match y with
    | none => 1 - eta
    | some _ => eta / Fintype.card Y
  nonneg y := repl_nonneg Y y
  total := repl_total Y
/-- One optional replacement for each side. -/ abbrev Seed (Y : Type) := Option Y × Option Y
/-- Apply the first replacement if present. -/ def use₁ (y : Y) (s : Seed Y) := s.1.getD y
/-- Apply the second replacement if present. -/ def use₂ (y : Y) (s : Seed Y) := s.2.getD y
/-- Independent replacement draws. -/ def seeds (Y : Type) [Fintype Y] [Nonempty Y] := independent (repl Y) (repl Y)
end
/-- Common distortion budget. -/ def budget : ℝ := 1 / ((2 : ℕ) : ℝ)^15
/-- Operational upper bound in bits per sample. -/ def limitBits : ℝ := ((96257 : ℕ) : ℝ)/((4096 : ℕ) : ℝ)
/-- Strict single-letter lower bound. -/ def floorRate : ℝ := ((579533 : ℕ) : ℝ)/((24576 : ℕ) : ℝ)
/-- Strict lower bound on the rate difference. -/ def gap : ℝ := ((1991 : ℕ) : ℝ)/((24576 : ℕ) : ℝ)
/-- Length of the finite witness code. -/ def lengthN : ℕ := 2^79
/-- At the common budget, both rate bounds, the strict gap and a single code meeting all three limits. -/ def Positive {Ω X Y A : Type} [Fintype Ω] (s : Source Ω X Y Y A A) : Prop :=
  opRate s budget budget ≤ (limitBits : EReal) ∧
  (floorRate : EReal) < hbRate s budget budget ∧
  (gap : EReal) < hbRate s budget budget - opRate s budget budget ∧
  ∃ c : Code X Y Y A A lengthN, Below (performance s c) (limitBits,budget,budget)
section
variable {U J D : Type} [Fintype U] [Fintype J]
/-- Lookup compatibility indicator for the predictions f(u) and g(j). -/ def matrix (L : U → J → D) (f : U → J) (g : J → U) (u : U) (j : J) : ℝ :=
  if L u j = L (g j) (f u) then 1 else 0
/-- Value of xᵀM(f,g)y on real vectors for prediction tables f and g. -/ def form (L : U → J → D) (f : U → J) (g : J → U) (x : U → ℝ) (y : J → ℝ) :=
  ∑ u, ∑ j, x u * y j * matrix L f g u j
/-- Real Euclidean unit vector. -/ def unitVec {I : Type} [Fintype I] (x : I → ℝ) := ∑ i, x i ^ 2 = 1
/-- Unit-sphere values. -/ def values (L : U → J → D) := {r : ℝ | ∃ f g x y, unitVec x ∧ unitVec y ∧ r = form L f g x y}
/-- Euclidean operator norm maximized over tables. Signs unrestricted. -/ def rho (L : U → J → D) : ℝ := sSup (values L)
/-- Admissible records (u,j,i,v) satisfy L(u,j) = L(v,i). -/ abbrev Record (L : U → J → D) :=
  {z : (U × J) × (J × U) // L z.1.1 z.1.2 = L z.2.2 z.2.1}
/-- For each column, every label occurs in exactly the same fraction of rows. -/ def Balanced [Fintype D] (L : U → J → D) : Prop :=
  ∀ j d, Fintype.card {u // L u j = d} * Fintype.card D = Fintype.card U
namespace Record
variable {L : U → J → D}
/-- First row u. -/ def row (z : Record L) := z.val.1.1
/-- First column j. -/ def col (z : Record L) := z.val.1.2
/-- Second column i. -/ def idx (z : Record L) := z.val.2.1
/-- Second row v. -/ def alt (z : Record L) := z.val.2.2
/-- First side in the disjoint union. Tag zero gives u on the left, tag one gives i on the right. -/
def q₁ (t : Bool) (z : Record L) : U ⊕ J :=
  if t then .inr (idx z) else .inl (row z)
/-- Second side in the disjoint union. Tag zero gives j on the right, tag one gives v on the left. -/
def q₂ (t : Bool) (z : Record L) : U ⊕ J :=
  if t then .inl (alt z) else .inr (col z)
/-- Source letter consisting of a tag and record. -/ abbrev Letter (L : U → J → D) := Bool × Record L
/-- Observe at the actual tag. -/ def obs {A : Type} (q : Bool → Record L → A) (x : Letter L) := q x.1 x.2
/-- Demand at the opposite tag. -/ def demand {A : Type} (q : Bool → Record L → A) (x : Letter L) := q (!x.1) x.2
/-- Row-column count S. -/ def size (U J : Type) [Fintype U] [Fintype J] := (Fintype.card U : ℝ) * Fintype.card J
/-- Uniform record and independent fair tag. Each side summand reveals the tag. Hamming losses use the full union. -/ def source (L : U → J → D) [Nonempty (Record L)] : Source (Letter L) (Letter L) (U ⊕ J) (U ⊕ J) (U ⊕ J) (U ⊕ J) where
  law := uniform _; x := id; y := obs q₁; z := obs q₂; first := hamming (demand q₁); second := hamming (demand q₂); first_nonneg _ _ := hamming_nonneg _ _ _; second_nonneg _ _ := hamming_nonneg _ _ _
/-- A diagonal record exists for any nonempty row and column alphabets. -/ instance inhabitedRecord [Nonempty U] [Nonempty J] : Nonempty (Record L) :=
  ⟨⟨((Classical.arbitrary U, Classical.arbitrary J), (Classical.arbitrary J, Classical.arbitrary U)), rfl⟩⟩
variable [Nonempty U] [Nonempty J]
/-- Replace each whole side, tag included, independently and uniformly with probability 2⁻¹⁰⁰ per sample. -/ def perturbed (L : U → J → D) :=
  noisy (source L) (seeds (U ⊕ J)) use₁ use₂
/-- Full support after replacement, both positive-budget separations and the deterministic zero-budget bounds. -/ def Witness (L : U → J → D) : Prop :=
  (perturbed L).fullSupport ∧ Positive (perturbed L) ∧
  (source L).deterministic ∧ Positive (source L) ∧
  opRate (source L) 0 0 ≤ ((((47 : ℕ) : ℝ)/((2 : ℕ) : ℝ) : ℝ) : EReal) ∧
  ((((23 : ℕ) : ℝ) + lg (((3 : ℕ) : ℝ)/((2 : ℕ) : ℝ)) : ℝ) : EReal) ≤ hbRate (source L) 0 0
/-- A balanced lookup with binary labels, 65536 rows and 256 columns witnessing all the finite bounds. -/ def BinaryWitness : Prop :=
  ∃ (U J D : Type) (_ : Fintype U) (_ : Fintype J) (_ : Fintype D)
    (_ : Nonempty U) (_ : Nonempty J) (L : U → J → D),
    Fintype.card U = 65536 ∧ Fintype.card J = 256 ∧ Fintype.card D = 2 ∧
    Balanced L ∧ Witness L
end Record
end
namespace Family
/-- A balanced finite lookup with q labels, deterministic sides and gap ≥ (log₂ q)/2 − 1 at vanishing expected loss. -/ def GapAt (q : ℕ) : Prop :=
    ∃ (U J D : Type) (_ : Fintype U) (_ : Fintype J) (_ : Fintype D) (_ : Nonempty U) (_ : Nonempty J)
      (L : U → J → D), Fintype.card D = q ∧ Balanced L ∧ (Record.source L).deterministic ∧
      ((lg q / ((2 : ℕ) : ℝ) - 1 : ℝ) : EReal) ≤
      hbRate (Record.source L) 0 0 - opRate (Record.source L) 0 0
end Family
/-- Theorem 1. The finite examples and the growing family. -/
theorem main : Record.BinaryWitness ∧ ∀ q : ℕ, 2 ≤ q → Family.GapAt q := by sorry
theorem binary_example : Record.BinaryWitness := by sorry
namespace Record
variable {U J D : Type} [Fintype U] [Fintype J] [Nonempty U] [Nonempty J] {L : U → J → D}
theorem witness (L : U → J → D) (hm : Fintype.card (Record L) = 2^47)
    (hs : size U J = 2^24) (hd : Fintype.card (U ⊕ J) = 65792)
    (hr : rho L ≤ 2 * √(size U J) / 3) : Witness L := by sorry
end Record
namespace Family
theorem unbounded (q : ℕ) (hq : 2 ≤ q) : GapAt q := by sorry
end Family
open Fintype
variable {E : Type} [Fintype E] {l : ℕ}
/-- List size for m symbols and length l. -/ def listSize (m l : ℕ) := ⌈(m : ℝ)^l * (((2 : ℕ) : ℝ) * l * lg m + 1)⌉₊
/-- Length-l word over E. -/ abbrev Word (E : Type) (l : ℕ) := Fin l → E
/-- Permutation of the l positions. -/ abbrev Shuffle (l : ℕ) := Equiv.Perm (Fin l)
/-- The two words have equal multiplicities for every symbol. -/
def SameType (x y : Word E l) : Prop :=
  ∀ a : E, card {i // x i = a} = card {i // y i = a}
/-- Lemma 2. One list covers all ordered equal-type pairs, even at length zero. -/
theorem covering [Nonempty E] (l : ℕ) :
    ∃ a : Fin (listSize (card E) l) → Shuffle l,
      ∀ x y : Word E l, SameType x y → ∃ i, ∀ s, x s = y (a i s) := by sorry
/-- Largest list up to half the block length. -/ def maxList (m n : ℕ) := (range (n/2+1)).sup (listSize m)
/-- Fixed bit count for the permutation index. -/ def bits (m n : ℕ) := ⌈lg (maxList m n)⌉₊
/-- Upper bound on either expected average loss. -/ def errorBound (m n : ℕ) := √(((m : ℝ)-1) / n) + 1 / √(n : ℝ)
namespace Record
variable {U J D : Type}
/-- Proposition 3. The finite code and its two distortion bounds. -/
theorem block_code (L : U → J → D) [Fintype U] [Fintype J] [Nonempty (Record L)] (n : ℕ) :
    ∃ c : Code (Letter L) (U ⊕ J) (U ⊕ J) (U ⊕ J) (U ⊕ J) n,
      c.bits = bits (Fintype.card (Record L)) n ∧
      (performance (source L) c).2.1 ≤ errorBound (Fintype.card (Record L)) n ∧
      (performance (source L) c).2.2 ≤ errorBound (Fintype.card (Record L)) n := by sorry
variable [Fintype U] [Fintype J]
theorem vanishing (L : U → J → D) [Nonempty (Record L)] :
    (lg (Fintype.card (Record L)) / ((2 : ℕ) : ℝ),0,0) ∈ operational (source L) := by sorry
theorem op_zero (L : U → J → D) [Nonempty (Record L)] :
    opRate (source L) 0 0 ≤ ((lg (Fintype.card (Record L)) / ((2 : ℕ) : ℝ) : ℝ) : EReal) := by sorry
section
variable {L : U → J → D} [Nonempty U] [Nonempty J]
theorem log_card [Fintype D] [Nonempty D] (h : Balanced L) :
    lg (Fintype.card (Record L)) = ((2 : ℕ) : ℝ) * lg (size U J) - lg (Fintype.card D) := by sorry
end
/-- Lemma 4. Both tag inequalities for any record law. -/
theorem posterior (L : U → J → D) (p : Law (Record L)) :
    (H p id - (H p row + H p col) / ((2 : ℕ) : ℝ) - cond p idx row - cond p alt col ≤ lg (rho L)) ∧
    (H p id - (H p idx + H p alt) / ((2 : ℕ) : ℝ) - cond p row idx - cond p col alt ≤ lg (rho L)) := by sorry
/-- Proposition 5. The supporting inequality on the closed region for every nonnegative price. -/
theorem lower (L : U → J → D) [Nonempty (Record L)] (K : ℝ) (hk : 0 ≤ K)
    (t : Triple) (ht : t ∈ singleLetter (source L)) :
    lg (Fintype.card (Record L)) - lg (size U J) / ((2 : ℕ) : ℝ) - lg (rho L) -
      ((2 : ℕ) : ℝ) * penalty (Fintype.card (U ⊕ J)) K ≤ t.1 + K * (t.2.1 + t.2.2) := by sorry
end Record
namespace Binary
variable {F : Type} [Field F] [CharP F 2]
/-- Sixteen binary coordinates. -/ abbrev Vec := Fin 16 → ZMod 2
/-- Dot product over the two-element field. -/ def dot (u v : Vec) := ∑ i, u i * v i
/-- Cubic mask in arbitrary additive coordinates. -/ def mask (φ : (F × F) ≃+ Vec) (j : F) := φ (j,j^3+1)
/-- Binary inner product with the column mask. -/ def lookup (φ : (F × F) ≃+ Vec) (u : Vec) (j : F) := dot u (mask φ j)
variable [Fintype F]
/-- Lemma 6. Both norm estimates for every additive coordinate isomorphism. -/
theorem norm (φ : (F × F) ≃+ Vec) (hc : Fintype.card F = 256) :
    let S := Record.size Vec F
    let r := (((3 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ^ (1/((4 : ℕ) : ℝ))
    rho (lookup φ) ≤ √S / ((2 : ℕ) : ℝ) * (1+r) ∧ √S / ((2 : ℕ) : ℝ) * (1+r) < ((2 : ℕ) : ℝ) * √S / ((3 : ℕ) : ℝ) := by sorry
end Binary
end HB
