module
public import HB.Norm
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB.Binary
variable {F : Type} [Field F] [CharP F 2]

private theorem twice (a : F) : a + a = 0 := by
  rw [← two_mul,show (2 : F) = 0 by simpa using CharP.cast_eq_zero F 2,zero_mul]

private theorem pair {a b : F} (h : a + b = 0) : a = b :=
  add_right_cancel (h.trans (twice b).symm)

private theorem sidon (a b c d : F) (h : ¬ Paired a b c d) (e : a + b + c + d = 0) :
    (a^3+1)+(b^3+1)+(c^3+1)+(d^3+1) ≠ 0 := by
  intro hh
  have one := twice (1 : F)
  have h₁ : a^3+b^3+c^3+d^3 = 0 := by
    calc
      _ = (a^3+1)+(b^3+1)+(c^3+1)+(d^3+1) - 2*(1+1) := by ring
      _ = _ := by rw [hh,one]; ring
  have ed : d = -(a+b+c) := eq_neg_of_add_eq_zero_right e
  rw [ed,show a^3+b^3+c^3+(-(a+b+c))^3 =
      -(1+(1+1))*(a+b)*(a+c)*(b+c) by ring,one,add_zero] at h₁
  simp only [mul_eq_zero,neg_eq_zero,one_ne_zero,false_or] at h₁
  apply h
  rcases h₁ with (hab|hac)|hbc
  · rw [hab,zero_add] at e
    exact .inl ⟨pair hab,pair e⟩
  · rw [add_right_comm a b c,hac,zero_add] at e
    exact .inr (.inl ⟨pair hac,pair e⟩)
  · rw [add_assoc a b c,hbc,add_zero] at e
    exact .inr (.inr ⟨pair e,pair hbc⟩)

def signBit (b : ZMod 2) : ℝ := if b = 0 then 1 else -1

theorem sign_add (a b : ZMod 2) : signBit (a+b) = signBit a * signBit b := by
  have e : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases e a with rfl|rfl <;> rcases e b with rfl|rfl <;>
    norm_num [signBit, show (1 : ZMod 2) + 1 = 0 by decide]
  decide

theorem sign_abs (a : ZMod 2) : |signBit a| = 1 := by
  unfold signBit; split <;> norm_num

abbrev Vec := Fin 16 → ZMod 2

def dot (u v : Vec) := ∑ i, u i * v i

theorem dot_add (u v w : Vec) : dot u (v+w) = dot u v + dot u w := by
  simp [dot,mul_add,sum_add_distrib]

def mask (φ : (F × F) ≃+ Vec) (j : F) := φ (j,j^3+1)
def lookup (φ : (F × F) ≃+ Vec) (u : Vec) (j : F) := dot u (mask φ j)

private theorem cancel (v : Vec) (h : v ≠ 0) : ∑ u : Vec, signBit (dot u v) = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hn
    exact h (funext hn)
  have e : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have vi := (e _).resolve_left hi
  let a : Vec := Pi.single i 1
  have av : dot a v = 1 := by simp [dot,a,Pi.single_apply,ite_mul,vi]
  let f := fun u => signBit (dot u v)
  have eq (u) : f (a+u) = -f u := by
    have he : dot (a+u) v = dot a v + dot u v := by simp [dot,add_mul,sum_add_distrib]
    unfold f
    rw [he,av,sign_add,show signBit 1 = -1 by simp [signBit],neg_one_mul]
  have t := Equiv.sum_comp (Equiv.addLeft a) f
  change ∑ u, f (a+u) = ∑ u, f u at t
  simp_rw [eq,sum_neg_distrib] at t
  change ∑ u, f u = 0
  linarith

variable [Fintype F]
omit [Fintype F] in
theorem moments (φ : (F × F) ≃+ Vec) (g : F → Vec) (i : F) :
    Moments (fun u j => signBit (lookup φ u j) * signBit (lookup φ (g j) i)) := by
  refine ⟨fun u j => by simp [abs_mul,sign_abs],?_⟩
  intro a b c d h
  let t := mask φ a + mask φ b + mask φ c + mask φ d
  have ne : t ≠ 0 := by
    unfold t mask
    rw [← map_add,← map_add,← map_add]
    intro hz
    have he := φ.injective (hz.trans (map_zero φ).symm)
    exact sidon a b c d h (congrArg Prod.fst he) (congrArg Prod.snd he)
  let w := fun j => signBit (lookup φ (g j) i)
  calc
    _ = (∑ u, signBit (dot u t)) * (w a * w b * w c * w d) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro u _
      simp only [t,dot_add,sign_add,w,lookup]
      ring
    _ = 0 := by rw [cancel t ne,zero_mul]

private theorem indicator (a b : ZMod 2) :
    (if a = b then (1 : ℝ) else 0) = 1/2 + 1/2 * (signBit a * signBit b) := by
  have e : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases e a with rfl|rfl <;> rcases e b with rfl|rfl <;>
    norm_num [signBit, show (1 : ZMod 2) + 1 = 0 by decide]

/-- Lemma 6 in all binary coordinate systems on the two field elements. -/
theorem norm (φ : (F × F) ≃+ Vec) (hc : Fintype.card F = 256) :
    let S := Record.size Vec F
    let r := (((3 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ^ (1/((4 : ℕ) : ℝ))
    rho (lookup φ) ≤ √S / ((2 : ℕ) : ℝ) * (1+r) ∧ √S / ((2 : ℕ) : ℝ) * (1+r) < ((2 : ℕ) : ℝ) * √S / ((3 : ℕ) : ℝ) := by
  intro S r
  simp only [Nat.cast_ofNat]
  have rp : 0 < r := by unfold r; positivity
  have re : r^4 = 3 / 256 := by
    unfold r
    simp only [Nat.cast_ofNat]
    rw [← rpow_mul_natCast (by positivity),hc]
    norm_num
  have rl : r < 1/3 := by
    by_contra! h
    have e := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/3) h 4
    rw [re] at e
    norm_num at e
  have ss : 0 < √S := by unfold S Record.size; positivity
  constructor
  · have h := norm_bound (lookup φ) (1/2) (1/2) r (by norm_num) (by norm_num) rp.le
      (by rw [re,hc]; norm_num) _ (moments φ) (fun f g u j => by
        unfold matrix
        rw [← indicator]; split <;> simp_all)
    exact h.trans_eq (by unfold S; ring)
  · nlinarith

omit [CharP F 2] [Fintype F] in
theorem balanced (φ : (F × F) ≃+ Vec) : Balanced (lookup φ) := by
  intro j d
  have h : mask φ j ≠ 0 := by
    intro hz
    have he := φ.injective (hz.trans (map_zero φ).symm)
    simp at he
    simp [he.1] at he
  have zero : ∑ u, signBit (lookup φ u j) = 0 := cancel _ h
  have e : (∑ u, if lookup φ u j = d then (1 : ℝ) else 0) =
      (Fintype.card Vec : ℝ) / 2 := by
    simp_rw [indicator]
    rw [sum_add_distrib,← mul_sum,← sum_mul,zero]
    simp
    ring
  rw [sum_boole] at e
  rw [ZMod.card,Fintype.card_subtype]
  exact_mod_cast (show ((univ.filter fun u => lookup φ u j = d).card : ℝ) * 2 =
    Fintype.card Vec by linarith)

end HB.Binary
