module
public import HB.Average

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB

theorem uniform_first {X V : Type} [Fintype X] [Nonempty X] [Fintype V]
    (k : X → Law V) : H ((uniform X).extend k) Prod.fst = lg (Fintype.card X) := by
  have hm (x : X) : ((uniform X).extend k).mass Prod.fst x = 1 / Fintype.card X := by
    rw [Law.mass, Fintype.sum_prod_type]
    simp [Law.extend,← mul_sum, sum_ite_irrel, Law.total,uniform]
  unfold H
  simp only [hm,one_div,lg,logb,log_inv,neg_div,neg_neg,Law.mean_const]

namespace Record
variable {U J D W V R Ω : Type} [Fintype U] [Fintype J] {L : U → J → D}
  [Fintype Ω] [Nonempty (Record L)] [Fintype W] [Fintype V] [Fintype R]

private theorem raw (p : Law Ω) (x : Ω → Letter L)
    (hx : H p x = 1 + lg (Fintype.card (Record L))) (w : Ω → W) (u : Ω → V) (v : Ω → R)
    (d : W → V → U ⊕ J → U ⊕ J) (e : W → R → U ⊕ J → U ⊕ J) (K : ℝ) :
    let y := obs q₁ ∘ x
    let z := obs q₂ ∘ x
    let g := fun i => (w i,y i)
    let h := fun i => (w i,z i)
    let a := p.mean fun i => hamming (demand q₁) (x i) (d (w i) (u i) (y i))
    let b := p.mean fun i => hamming (demand q₂) (x i) (e (w i) (v i) (z i))
    lg (Fintype.card (Record L)) - lg (size U J) / 2 - lg (rho L) -
      2 * penalty (Fintype.card (U ⊕ J)) K ≤
      max (cmi p x w y) (cmi p x w z) + cmi p x u g + cmi p x v h + K * (a+b) := by
  intro y z g h a b
  have r := private_rate p x (demand q₁) g u (fun i => d i.2.1 i.1 i.2.2) K
  have s := private_rate p x (demand q₂) h v (fun i => e i.2.1 i.1 i.2.2) K
  change cond p _ g ≤ cmi p x u g + K * a + _ at r
  change cond p _ h ≤ cmi p x v h + K * b + _ at s
  have pr := average_prior p x hx
  have po := average_post p x w
  change (cond p x g + cond p x h) / 2 - cond p (demand q₁ ∘ x) g -
    cond p (demand q₂ ∘ x) h ≤ _ at po
  have m : (cmi p x w y + cmi p x w z) / 2 ≤ max (cmi p x w y) (cmi p x w z) := by
    linarith [le_max_left (cmi p x w y) (cmi p x w z),le_max_right (cmi p x w y) (cmi p x w z)]
  have eq : cmi p x w y + cmi p x w z =
      cond p x y + cond p x z - (cond p x g + cond p x h) := by
    change cond p x y - cond p x g + (cond p x z - cond p x h) = _
    ring
  change (cond p x y + cond p x z) / 2 ≥ _ at pr
  rw [eq] at m
  linarith only [pr,po,r,s,m]

theorem letter_bound (a : Aux (Letter L) (U ⊕ J) (U ⊕ J) (U ⊕ J) (U ⊕ J) W V R) (K : ℝ) :
    let t := costs (source L) a
    lg (Fintype.card (Record L)) - lg (size U J) / 2 - lg (rho L) -
      2 * penalty (Fintype.card (U ⊕ J)) K ≤ t.1 + K * (t.2.1 + t.2.2) := by
  have hx := uniform_first a.kernel
  rw [show Fintype.card (Letter L) = 2 * Fintype.card (Record L) by
    simp [Letter], Nat.cast_mul, lg, Nat.cast_ofNat, logb_mul (by norm_num) (by positivity)] at hx
  have two : logb 2 2 = 1 := div_self (log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [two] at hx
  exact raw _ Prod.fst hx (fun i => i.2.1) (fun i => i.2.2.1) (fun i => i.2.2.2) a.dec₁ a.dec₂ K

/-- Proposition 5. The half-space applies to the closure for every nonnegative price. -/
theorem lower (L : U → J → D) [Nonempty (Record L)] (K : ℝ) (hk : 0 ≤ K)
    (t : Triple) (ht : t ∈ singleLetter (source L)) :
    lg (Fintype.card (Record L)) - lg (size U J) / ((2 : ℕ) : ℝ) - lg (rho L) -
      ((2 : ℕ) : ℝ) * penalty (Fintype.card (U ⊕ J)) K ≤ t.1 + K * (t.2.1 + t.2.2) := by
  simp only [Nat.cast_ofNat]
  let b := lg (Fintype.card (Record L)) - lg (size U J) / 2 - lg (rho L) -
    2 * penalty (Fintype.card (U ⊕ J)) K
  have hc : IsClosed {s : Triple | b ≤ s.1 + K * (s.2.1 + s.2.2)} :=
    isClosed_le continuous_const (by fun_prop)
  refine closure_minimal ?_ hc ht
  rintro s ⟨W,V,R,i,j,k,a,hr,h₁,h₂⟩
  exact (letter_bound a K).trans (add_le_add hr (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hk))

end Record
end HB
