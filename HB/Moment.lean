module
public import HB.Records

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB
variable {U J : Type} [Fintype U] [Fintype J]

def Paired (a b c d : J) :=
  (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c)

def Moments (z : U → J → ℝ) : Prop :=
  (∀ u j, |z u j| ≤ 1) ∧
  ∀ a b c d, ¬Paired a b c d → ∑ u, z u a * z u b * z u c * z u d = 0

omit [Fintype J] in
private theorem fourth_term {z : U → J → ℝ} (hz : Moments z) (y : J → ℝ) (a b c d : J) :
    (∑ u, y a * z u a * (y b * z u b) * (y c * z u c) * (y d * z u d)) ≤
    (if a = b ∧ c = d then (Fintype.card U : ℝ) * y a ^ 2 * y c ^ 2 else 0) +
    (if a = c ∧ b = d then (Fintype.card U : ℝ) * y a ^ 2 * y b ^ 2 else 0) +
    (if a = d ∧ b = c then (Fintype.card U : ℝ) * y a ^ 2 * y b ^ 2 else 0) := by
  by_cases h : Paired a b c d
  · have bd (s t : J) : (∑ u, (y s * z u s)^2 * (y t * z u t)^2) ≤
        (Fintype.card U : ℝ) * y s ^ 2 * y t ^ 2 := by
      rw [mul_assoc,← nsmul_eq_mul,← card_univ,← sum_const]
      apply sum_le_sum
      intro u _
      have le (j : J) : (y j * z u j)^2 ≤ y j ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_right (sq_nonneg _) (by
          rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hz.1 _ _))
      exact mul_le_mul (le _) (le _) (sq_nonneg _) (sq_nonneg _)
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp only [and_self,eq_self,↓reduceIte]
      refine le_trans (le_of_eq ?_) (le_add_of_le_of_nonneg
        (le_add_of_le_of_nonneg (bd a c) (by split <;> positivity)) (by split <;> positivity))
      apply sum_congr rfl
      intros
      ring
    · simp only [and_self,eq_self,↓reduceIte]
      refine le_trans (le_of_eq ?_) (le_add_of_le_of_nonneg
        (le_add_of_nonneg_of_le (by split <;> positivity) (bd a b)) (by split <;> positivity))
      apply sum_congr rfl
      intros
      ring
    · simp only [and_self,eq_self,↓reduceIte]
      refine le_trans (le_of_eq ?_) (le_add_of_nonneg_of_le
        (add_nonneg (by split <;> positivity) (by split <;> positivity)) (bd a b))
      apply sum_congr rfl
      intros
      ring
  · have zero := hz.2 a b c d h
    calc
      _ = y a * y b * y c * y d * ∑ u, z u a * z u b * z u c * z u d := by
        rw [mul_sum]
        apply sum_congr rfl
        intros
        ring
      _ ≤ _ := by rw [zero,mul_zero]; split_ifs <;> positivity

theorem fourth_moment {z : U → J → ℝ} (hz : Moments z) {y : J → ℝ} (hy : unitVec y) :
    ∑ u, (∑ j, y j * z u j)^4 ≤ 3 * (Fintype.card U : ℝ) := by
  let t := fun u j => y j * z u j
  have e (u) : (∑ j, t u j)^4 =
      ∑ a, ∑ b, ∑ c, ∑ d, t u a * t u b * t u c * t u d := by
    rw [show 4 = 1+1+1+1 by rfl]
    simp only [pow_succ,pow_zero,one_mul,sum_mul,mul_sum]
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _
    apply sum_congr rfl; intro c _
    apply sum_congr rfl; intro d _
    ring
  change ∑ u, (∑ j, t u j)^4 ≤ _
  simp_rw [e]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset U)) (t := (univ : Finset J))]
  apply le_trans (sum_le_sum (s := univ) fun a _ =>
    sum_le_sum (s := univ) fun b _ => sum_le_sum (s := univ) fun c _ =>
    sum_le_sum (s := univ) fun d _ => fourth_term hz y a b c d)
  simp only [sum_add_distrib, ite_and, sum_ite_irrel, sum_const_zero,
    Fintype.sum_ite_eq, ← mul_sum, ← sum_mul, show ∑ i, y i ^ 2 = 1 from hy]
  exact le_of_eq (by ring)

end HB
