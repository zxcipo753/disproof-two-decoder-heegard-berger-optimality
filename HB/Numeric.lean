module
public import HB.Rates

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB

def budget : ℝ := 1 / ((2 : ℕ) : ℝ)^15
def limitBits : ℝ := ((96257 : ℕ) : ℝ)/((4096 : ℕ) : ℝ)
def floorRate : ℝ := ((579533 : ℕ) : ℝ)/((24576 : ℕ) : ℝ)
def gap : ℝ := ((1991 : ℕ) : ℝ)/((24576 : ℕ) : ℝ)
def lengthN : ℕ := 2^79

theorem penalty_small : 2 * penalty 65792 32 < 1 / 2^13 := by
  have lp : 0 < log 2 := log_pos (by norm_num)
  have lb : 1 / 2 ≤ log 2 := by
    have t := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [log_inv] at t
    linarith
  unfold penalty lg logb
  simp only [Nat.cast_ofNat]
  rw [rpow_neg (by norm_num : (0 : ℝ) ≤ 2), show (32 : ℝ) = ↑(32 : ℕ) by norm_num,
    rpow_natCast]
  rw [← mul_div_assoc,div_lt_iff₀ lp]
  have t := log_le_sub_one_of_pos (by norm_num :
    (0 : ℝ) < 1 + ((65792 : ℕ) - (1 : ℝ)) * ((2 : ℝ)^32)⁻¹)
  norm_num at t ⊢
  linarith

theorem lg_ratio : 7 / 12 < lg (3/2) := by
  have h := logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2^7)
    (show (2 : ℝ)^7 < (3/2)^12 by norm_num)
  rw [show logb 2 ((2 : ℝ)^7) = _ from lg_pow 7,logb_pow] at h
  push_cast at h
  unfold lg
  rw [Nat.cast_ofNat]
  linarith

theorem distortion_small : errorBound (2^47) lengthN + lengthN * eta < budget := by
  have a : √((((2^47 : ℕ) : ℝ) - 1) / (lengthN : ℝ)) ≤ 1 / 2^16 :=
    sqrt_le_iff.mpr ⟨by norm_num,by norm_num [lengthN]⟩
  have b : (2 : ℝ)^39 ≤ √(lengthN : ℝ) := le_sqrt_of_sq_le (by norm_num [lengthN])
  have c := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2^39) b
  unfold errorBound budget eta
  apply lt_of_le_of_lt (add_le_add (add_le_add a c) le_rfl)
  norm_num [lengthN]

private theorem list_formula (l : ℕ) : listSize (2^47) l = 2^(47*l) * (94*l+1) := by
  unfold listSize
  simp only [Nat.cast_ofNat]
  rw [Nat.cast_pow,Nat.cast_ofNat,lg_pow,← pow_mul]
  have h : (2 : ℝ)*l*(↑(47 : ℕ))+1 = ↑(94*l+1 : ℕ) := by push_cast; ring
  rw [h,show (2 : ℝ)^(47*l) = ↑(2^(47*l) : ℕ) by rw [Nat.cast_pow,Nat.cast_ofNat],← Nat.cast_mul,Nat.ceil_natCast]

private theorem cap_large (m n b : ℕ) (h : ∀ l, 2*l ≤ n → listSize m l ≤ 2^b) :
    bits m n ≤ b := by
  apply Nat.ceil_le.mpr
  by_cases hp : 0 < maxList m n
  · rw [lg, Nat.cast_ofNat, logb_le_iff_le_rpow (by norm_num) (by positivity),rpow_natCast]
    suffices maxList m n ≤ 2^b by exact_mod_cast this
    apply Finset.sup_le
    intro i hi
    have := mem_range.mp hi
    exact h i (by omega)
  · rw [Nat.eq_zero_of_not_pos hp]
    simp [lg]

private theorem rate_aux (n t : ℕ) (hn : n ≤ 2*t) (ht : 94*t+1 ≤ 2^85) :
    bits (2^47) n ≤ 47*t+85 := by
  apply cap_large
  intro l hl
  rw [list_formula,pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (by omega)

theorem rate_small : (bits (2^47) lengthN : ℝ) / lengthN ≤ limitBits := by
  have h : bits (2^47) lengthN ≤ 47 * 2^78 + 85 := by
    exact rate_aux _ _ (by norm_num [lengthN]) (by norm_num)
  have e : (bits (2^47) lengthN : ℝ) ≤ 47 * 2^78 + 85 := by exact_mod_cast h
  exact (div_le_div_of_nonneg_right e (by positivity)).trans (by norm_num [limitBits,lengthN])

end HB
