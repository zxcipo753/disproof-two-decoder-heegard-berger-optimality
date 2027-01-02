module
public import HB.Numeric
public import HB.Family
public import HB.Binary

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB

def Positive {Ω X Y A : Type} [Fintype Ω] (s : Source Ω X Y Y A A) : Prop :=
  opRate s budget budget ≤ (limitBits : EReal) ∧
  (floorRate : EReal) < hbRate s budget budget ∧
  (gap : EReal) < hbRate s budget budget - opRate s budget budget ∧
  ∃ c : Code X Y Y A A lengthN, Below (performance s c) (limitBits,budget,budget)

private theorem positive {Ω X Y A : Type} [Fintype Ω] (s : Source Ω X Y Y A A)
    (c : Code X Y Y A A lengthN) (h : Below (performance s c) (limitBits,budget,budget))
    (b : ℝ) (hb : 23 + lg (3/2) ≤ b)
    (lower : ∀ r : ℝ, (r,budget,budget) ∈ singleLetter s →
      b - 2 * penalty 65792 32 ≤ r + 32 * (budget+budget)) : Positive s := by
  have op := op_upper _ _ _ _ (repeat_code s c (by unfold lengthN; positivity) _ h)
  let a := b - 2 * penalty 65792 32 - 32 * (budget+budget)
  have lb : (a : EReal) ≤ hbRate s budget budget :=
    hb_lower _ _ _ _ (fun r hr => sub_le_iff_le_add.mpr (lower r hr))
  have strict : floorRate < a := by
    unfold a floorRate budget
    linarith only [hb,lg_ratio,penalty_small]
  refine ⟨op,lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr strict) lb,?_,c,h⟩
  apply lt_of_lt_of_le _ (EReal.sub_le_sub lb op)
  rw [← EReal.coe_sub,EReal.coe_lt_coe_iff]
  unfold gap limitBits
  unfold floorRate at strict
  linarith

namespace Record
variable {U J D : Type} [Fintype U] [Fintype J] [Nonempty U] [Nonempty J] {L : U → J → D}

def perturbed (L : U → J → D) :=
  noisy (source L) (seeds (U ⊕ J)) use₁ use₂

def Witness (L : U → J → D) : Prop :=
  (perturbed L).fullSupport ∧ Positive (perturbed L) ∧
  (source L).deterministic ∧ Positive (source L) ∧
  opRate (source L) 0 0 ≤ ((((47 : ℕ) : ℝ)/((2 : ℕ) : ℝ) : ℝ) : EReal) ∧
  ((((23 : ℕ) : ℝ) + lg (((3 : ℕ) : ℝ)/((2 : ℕ) : ℝ)) : ℝ) : EReal) ≤ hbRate (source L) 0 0

theorem witness (L : U → J → D) (hm : Fintype.card (Record L) = 2^47)
    (hs : size U J = 2^24) (hd : Fintype.card (U ⊕ J) = 65792)
    (hr : rho L ≤ 2 * √(size U J) / 3) : Witness L := by
  have m : lg (Fintype.card (Record L)) = 47 := by
    rw [hm,Nat.cast_pow,Nat.cast_ofNat,lg_pow]; norm_num
  have hS : lg (size U J) = 24 := by rw [hs,lg_pow]; norm_num
  let b := lg (Fintype.card (Record L)) - lg (size U J) / 2 - lg (rho L)
  have hb : 23 + lg (3/2) ≤ b := by
    have rt : rho L ≤ 2^12 / (3/2) := by
      apply hr.trans
      rw [hs, show (2 : ℝ)^24 = (2^12)^2 by norm_num,sqrt_sq (by positivity)]
      norm_num
    have e := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (lt_of_lt_of_le (by norm_num) (one_le_rho L)) rt
    rw [logb_div (by positivity) (by positivity),show logb 2 ((2 : ℝ)^12) = _ from lg_pow 12] at e
    unfold b
    rw [m,hS]
    push_cast at e
    unfold lg
    rw [Nat.cast_ofNat]
    linarith
  obtain ⟨c,bc,dc,ec⟩ := block_code L lengthN
  rw [hm] at bc dc ec
  have rate : (c.bits : ℝ) / lengthN ≤ limitBits := by rw [bc]; exact rate_small
  have ne : 0 < lengthN := by unfold lengthN; positivity
  have dist : errorBound (2^47) lengthN ≤ budget :=
    (le_add_of_nonneg_right (by unfold eta; positivity : 0 ≤ (lengthN : ℝ) * eta)).trans distortion_small.le
  have noisy₁ := perturb (source L).law (obs q₁) (demand q₁) Prod.fst seed_mean.1 c.enc c.dec₁ ne
  have noisy₂ := perturb (source L).law (obs q₂) (demand q₂) Prod.snd seed_mean.2 c.enc c.dec₂ ne
  have det : Below (performance (source L) c) (limitBits,budget,budget) :=
    ⟨rate,dc.trans dist,ec.trans dist⟩
  have pert : Below (performance (perturbed L) c) (limitBits,budget,budget) :=
    ⟨rate,noisy₁.trans ((add_le_add dc le_rfl).trans distortion_small.le),
      noisy₂.trans ((add_le_add ec le_rfl).trans distortion_small.le)⟩
  refine ⟨full _ (fun _ => by change 0 < 1 / (Fintype.card (Letter L) : ℝ); positivity),
    positive _ c pert b hb ?_,deterministic _,positive _ c det b hb ?_,?_,?_⟩
  · intro r h
    rw [← hd]
    exact noisy_lower L _ use₁ use₂ 32 (by norm_num) _ h
  · intro r h
    rw [← hd]
    simpa only [Nat.cast_ofNat] using lower L 32 (by norm_num) _ h
  · have t := op_zero L
    simp only [Nat.cast_ofNat] at t ⊢
    rw [m] at t
    exact t
  · simpa only [Nat.cast_ofNat] using (EReal.coe_le_coe_iff.mpr hb).trans (zero_lower L)

def BinaryWitness : Prop :=
  ∃ (U J D : Type) (_ : Fintype U) (_ : Fintype J) (_ : Fintype D)
    (_ : Nonempty U) (_ : Nonempty J) (L : U → J → D),
    Fintype.card U = 65536 ∧ Fintype.card J = 256 ∧ Fintype.card D = 2 ∧
    Balanced L ∧ Witness L

theorem binary_of_norm [Fintype D] (L : U → J → D)
    (hu : Fintype.card U = 65536) (hj : Fintype.card J = 256) (hd : Fintype.card D = 2)
    (hb : Balanced L) (hr : rho L < 2 * √(size U J) / 3) : BinaryWitness := by
  refine ⟨U,J,D,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,L,
    hu,hj,hd,hb,witness L ?_ ?_ ?_ hr.le⟩
  · have t := count hb
    rw [hu,hj,hd] at t
    omega
  · norm_num [size,hu,hj]
  · norm_num [Fintype.card_sum,hu,hj]

end Record
end HB
