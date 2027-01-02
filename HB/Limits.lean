module
public import HB.Code

@[expose] public section
noncomputable section
open Finset Real Filter
open scoped Classical Topology
namespace HB

theorem rate_estimate (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (bits m n : ℝ) / n ≤ lg m / 2 + (2 / log 2) / √(n : ℝ) +
      (lg (lg m + 2) + 1) / n := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have np : (0 : ℝ) < n := by exact_mod_cast hn
  have ml : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have nl : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have lm : 0 ≤ lg m := by unfold lg; rw [Nat.cast_ofNat]; exact logb_nonneg (by norm_num) ml
  obtain ⟨l,hl,e⟩ := exists_mem_eq_sup (range (n/2+1)) ⟨0,by simp⟩ (listSize m)
  have hl' : 2 * (l : ℝ) ≤ n := by
    have h := mem_range.mp hl
    exact_mod_cast (show 2*l ≤ n by omega)
  have h0 : 1 ≤ (maxList m n : ℝ) := by
    have h : listSize m 0 ≤ maxList m n := le_sup (f := listSize m) (mem_range.mpr (by omega))
    apply le_trans _ (Nat.cast_le.mpr h)
    simp [listSize]
  have h1 : (maxList m n : ℝ) ≤ (m : ℝ)^l * n * (lg m + 2) := by
    unfold maxList
    rw [e]
    apply le_trans (Nat.ceil_lt_add_one (show 0 ≤ (m : ℝ)^l * (((2 : ℕ) : ℝ)*l*lg m + 1) by positivity)).le
    simp only [Nat.cast_ofNat] at *
    have t := mul_le_mul_of_nonneg_right hl' lm
    have p := one_le_pow₀ ml (n := l)
    nlinarith [mul_le_mul_of_nonneg_left t (pow_nonneg hp.le l),
      mul_le_mul_of_nonneg_left nl (pow_nonneg hp.le l)]
  have logn : lg n ≤ 2 / log 2 * √(n : ℝ) := by
    have h := log_le_sub_one_of_pos (sqrt_pos_of_pos np)
    rw [log_sqrt np.le] at h
    unfold lg logb
    rw [Nat.cast_ofNat, div_mul_eq_mul_div]
    apply (div_le_div_iff_of_pos_right (log_pos (by norm_num : (1 : ℝ) < 2))).mpr
    linarith
  have h2 := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith : (0 : ℝ) < maxList m n) h1
  rw [logb_mul (by positivity) (by positivity),logb_mul (by positivity) np.ne',logb_pow] at h2
  have h3 : (bits m n : ℝ) ≤ n * lg m / 2 + 2 / log 2 * √(n : ℝ) + lg (lg m + 2) + 1 := by
    apply (Nat.ceil_lt_add_one (logb_nonneg (by norm_num : (1 : ℝ) < 2) h0)).le.trans
    unfold lg at *
    simp only [Nat.cast_ofNat] at *
    linarith [mul_le_mul_of_nonneg_right hl' lm]
  apply (div_le_iff₀ np).mpr
  apply h3.trans_eq
  have sp : 0 < √(n : ℝ) := sqrt_pos_of_pos np
  rw [add_mul,add_mul,div_mul_cancel₀ _ np.ne',show 2 / log 2 / √(n : ℝ) * n =
    2 / log 2 * √(n : ℝ) by
      conv_lhs => rhs; rw [← sq_sqrt np.le]
      field_simp]
  ring

theorem op_upper {Ω X Y Z A B : Type} [Fintype Ω] (s : Source Ω X Y Z A B)
    (r d e : ℝ) (h : (r,d,e) ∈ operational s) : opRate s d e ≤ (r : EReal) :=
  iInf_le (fun v : {a : ℝ // (a,d,e) ∈ operational s} => (v.val : EReal)) ⟨r,h⟩

namespace Record
variable {U J D : Type} [Fintype U] [Fintype J]

/-- Proposition 3, operational assertion with vanishing expected loss. -/
theorem vanishing (L : U → J → D) [Nonempty (Record L)] :
    (lg (Fintype.card (Record L)) / ((2 : ℕ) : ℝ),0,0) ∈ operational (source L) := by
  let m := Fintype.card (Record L)
  choose c h using block_code L
  refine ⟨fun i => i+1,fun i => Nat.succ_pos i,tendsto_add_atTop_nat 1,fun i => c (i+1),?_⟩
  intro ε he
  have t : Tendsto (fun i : ℕ => (i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have u := Real.tendsto_sqrt_atTop.comp t
  have a := (tendsto_const_nhds (x := 2 / log 2)).div_atTop u
  have b := (tendsto_const_nhds (x := lg (lg m + 2) + 1)).div_atTop t
  have d := ((tendsto_const_nhds (x := (m : ℝ) - 1)).div_atTop t).sqrt
  have e := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop u
  have rate := (a.add b).eventually_lt_const (show (0 : ℝ)+0 < ε by simpa using he)
  have dist := (d.add e).eventually_lt_const (show √(0 : ℝ)+0 < ε by simpa using he)
  refine (tendsto_add_atTop_nat 1).eventually (p := fun i => Below (performance (source L) (c i)) (lg m / ((2 : ℕ) : ℝ) + ε,0+ε,0+ε)) ?_
  filter_upwards [rate,dist,eventually_gt_atTop 0] with i r k hi
  have hh := h i
  refine ⟨?_,hh.2.1.trans ?_,hh.2.2.trans ?_⟩
  · change ((c i).bits : ℝ) / i ≤ lg m / ((2 : ℕ) : ℝ) + ε
    rw [hh.1, Nat.cast_ofNat]
    refine (rate_estimate m i Fintype.card_pos hi).trans ?_
    rw [add_assoc]
    exact add_le_add le_rfl r.le
  · exact k.le.trans (le_add_of_nonneg_left le_rfl)
  · exact k.le.trans (le_add_of_nonneg_left le_rfl)

theorem op_zero (L : U → J → D) [Nonempty (Record L)] :
    opRate (source L) 0 0 ≤ ((lg (Fintype.card (Record L)) / ((2 : ℕ) : ℝ) : ℝ) : EReal) :=
  op_upper _ _ _ _ (vanishing L)

end Record
end HB
