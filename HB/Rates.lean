module
public import HB.Replacement
public import HB.Norm

@[expose] public section
noncomputable section
open Finset Real Filter
open scoped Classical Topology
namespace HB

theorem lg_two : lg 2 = 1 := by
  rw [lg, Nat.cast_ofNat]
  exact div_self (log_pos (by norm_num : (1 : ℝ) < 2)).ne'

theorem lg_pow (n : ℕ) : lg ((2 : ℝ)^n) = n := by
  rw [lg, Nat.cast_ofNat, logb_pow, logb_self_eq_one (by norm_num), mul_one]

theorem penalty_limit (d : ℕ) : Tendsto (fun n : ℕ => penalty d n) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num : (2 : ℝ)⁻¹ < 1)
  have a := (tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_const_nhds (x := (d : ℝ)-1)).mul h)
  rw [mul_zero,add_zero] at a
  have e := (continuousAt_logb (b := 2) (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp a
  simpa only [penalty,lg,Nat.cast_ofNat,rpow_neg (by norm_num : (0 : ℝ) ≤ 2),rpow_natCast,inv_pow,
    Function.comp_def,logb_one] using e

theorem hb_lower {Ω X Y Z A B : Type} [Fintype Ω] (s : Source Ω X Y Z A B)
    (r d e : ℝ) (h : ∀ a : ℝ, (a,d,e) ∈ singleLetter s → r ≤ a) :
    (r : EReal) ≤ hbRate s d e := by
  apply le_iInf
  intro a
  exact EReal.coe_le_coe_iff.mpr (h _ a.property)

namespace Record
variable {U J D : Type} [Fintype U] [Fintype J] {L : U → J → D}

instance inhabitedRecord [Nonempty U] [Nonempty J] : Nonempty (Record L) :=
  ⟨⟨((Classical.arbitrary U, Classical.arbitrary J), (Classical.arbitrary J, Classical.arbitrary U)), rfl⟩⟩

theorem count [Fintype D] (h : Balanced L) :
    Fintype.card (Record L) * Fintype.card D = (Fintype.card U * Fintype.card J)^2 := by
  have e (j d) : (∑ u, if d = L u j then (1 : ℕ) else 0) * Fintype.card D =
      Fintype.card U := by
    simpa [sum_boole,Fintype.card_subtype,eq_comm] using h j d
  have r : Fintype.card (Record L) =
      ∑ z : (U × J) × (J × U), if L z.1.1 z.1.2 = L z.2.2 z.2.1 then (1 : ℕ) else 0 := by
    simp [Record,Fintype.card_subtype,sum_boole]
  rw [r]
  simp only [Fintype.sum_prod_type]
  rw [sum_mul]
  simp_rw [sum_mul (s := (univ : Finset J)),e]
  simp
  ring

variable [Nonempty U] [Nonempty J]
theorem log_card [Fintype D] [Nonempty D] (h : Balanced L) :
    lg (Fintype.card (Record L)) = ((2 : ℕ) : ℝ) * lg (size U J) - lg (Fintype.card D) := by
  have t : (Fintype.card (Record L) : ℝ) * (Fintype.card D : ℝ) = size U J ^ 2 := by
    unfold size
    exact_mod_cast count h
  have he := congrArg lg t
  unfold lg at *
  rw [Nat.cast_ofNat,logb_mul (by positivity) (by positivity),logb_pow] at he
  push_cast at he
  rw [Nat.cast_ofNat]
  linarith

theorem zero_lower (L : U → J → D) :
    ((lg (Fintype.card (Record L)) - lg (size U J) / 2 - lg (rho L) : ℝ) : EReal)
      ≤ hbRate (source L) 0 0 := by
  apply hb_lower
  intro a ha
  let r := lg (Fintype.card (Record L)) - lg (size U J) / 2 - lg (rho L)
  have h := (tendsto_const_nhds (x := r) (f := (atTop : Filter ℕ))).sub
    ((tendsto_const_nhds (x := (2 : ℝ))).mul (penalty_limit (Fintype.card (U ⊕ J))))
  rw [mul_zero,sub_zero] at h
  apply le_of_tendsto h
  apply Eventually.of_forall
  intro i
  simpa [r, Nat.cast_ofNat] using lower L i (by positivity) _ ha

theorem deterministic (L : U → J → D) : (source L).deterministic :=
  ⟨obs q₁,obs q₂,fun _ _ => ⟨rfl,rfl⟩⟩

theorem family_gap [Fintype D] [Nonempty D] (h : Balanced L)
    (hr : rho L ≤ 2 * √(size U J) / Fintype.card D) :
    ((lg (Fintype.card D) / ((2 : ℕ) : ℝ) - 1 : ℝ) : EReal) ≤
      hbRate (source L) 0 0 - opRate (source L) 0 0 := by
  have hs : 0 < size U J := by unfold size; positivity
  have lr := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (lt_of_lt_of_le (by norm_num) (one_le_rho L)) hr
  have e : lg (√(size U J)) = lg (size U J)/2 := by
    unfold lg logb; rw [Nat.cast_ofNat, log_sqrt hs.le]; ring
  rw [logb_div (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
    logb_self_eq_one (by norm_num),
    show logb 2 √(size U J) = lg (size U J) / 2 from by simpa [lg, Nat.cast_ofNat] using e] at lr
  apply le_trans _ (EReal.sub_le_sub (zero_lower L) (op_zero L))
  rw [← EReal.coe_sub,EReal.coe_le_coe_iff]
  have lc := log_card h
  unfold lg at *
  simp only [Nat.cast_ofNat] at *
  linarith

end Record
end HB
