module
public import HB.Moment

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB
variable {U J D : Type} [Fintype U] [Fintype J]

theorem deltaUnit (u : U) : unitVec (fun v => if u = v then 1 else 0) := by
  simp [unitVec,ite_pow]

theorem one_le_rho [Nonempty U] [Nonempty J] (L : U → J → D) : 1 ≤ rho L := by
  obtain ⟨u⟩ := ‹Nonempty U›
  obtain ⟨j⟩ := ‹Nonempty J›
  have h := form_le L (fun _ => j) (fun _ => u) (deltaUnit u) (deltaUnit j)
  simp only [form,ite_mul,zero_mul,one_mul,sum_ite_irrel,sum_const_zero,Fintype.sum_ite_eq] at h
  simpa [matrix] using h

private theorem sum_sq {x : U → ℝ} (hx : unitVec x) :
    (∑ u, x u)^2 ≤ Fintype.card U := by
  simpa [show ∑ i, x i^2 = 1 from hx] using
    sum_mul_sq_le_sq_mul_sq univ x (fun _ => 1)

private theorem deviation {z : J → U → J → ℝ} (hz : ∀ i, Moments (z i))
    (f : U → J) {x : U → ℝ} {y : J → ℝ} (hx : unitVec x) (hy : unitVec y)
    {r : ℝ} (hr : 0 ≤ r) (hk : 3 ≤ (Fintype.card J : ℝ) * r^4) :
    (∑ u, x u * ∑ j, y j * z (f u) u j) ≤ √(Record.size U J) * r := by
  let Z := fun i u => ∑ j, y j * z i u j
  let t := fun u => Z (f u) u
  have a := sum_mul_sq_le_sq_mul_sq univ x t
  rw [show ∑ i, x i^2 = 1 from hx, one_mul] at a
  have b := sum_mul_sq_le_sq_mul_sq univ (fun _ : U => (1 : ℝ)) (fun u => t u ^ 2)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,← pow_mul] at b
  have c : ∑ u, t u ^ 4 ≤ (Fintype.card J : ℝ) * (3 * Fintype.card U) := by
    calc
      _ ≤ ∑ u, ∑ i, Z i u ^ 4 := sum_le_sum fun u _ =>
        single_le_sum (f := fun i => Z i u ^ 4) (fun _ _ => by positivity) (mem_univ (f u))
      _ ≤ _ := by
        rw [sum_comm,← nsmul_eq_mul,← card_univ,← sum_const]
        exact sum_le_sum fun i _ => fourth_moment (hz i) hy
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (mul_nonneg (sqrt_nonneg _) hr)
  rw [mul_pow,show 4 = 2 * 2 by rfl,pow_mul,pow_mul (√_), sq_sqrt (by unfold Record.size; positivity)]
  calc
    _ ≤ (∑ u, t u ^ 2)^2 := pow_le_pow_left₀ (sq_nonneg _) a _
    _ ≤ _ := b.trans ((mul_le_mul_of_nonneg_left c (by positivity)).trans (by
      unfold Record.size
      convert mul_le_mul_of_nonneg_left hk (by positivity :
        0 ≤ (Fintype.card U : ℝ)^2 * Fintype.card J) using 1 <;> ring))

theorem norm_bound [Nonempty U] [Nonempty J] (L : U → J → D)
    (μ σ r : ℝ) (hm : 0 ≤ μ) (hs : 0 ≤ σ) (hr : 0 ≤ r)
    (hk : 3 ≤ (Fintype.card J : ℝ) * r^4)
    (z : (J → U) → J → U → J → ℝ) (hz : ∀ g i, Moments (z g i))
    (he : ∀ f g u j, matrix L f g u j = μ + σ * z g (f u) u j) :
    rho L ≤ √(Record.size U J) * (μ + σ * r) := by
  obtain ⟨u⟩ := ‹Nonempty U›
  obtain ⟨j⟩ := ‹Nonempty J›
  apply csSup_le
  · exact ⟨_,(fun _ => j),(fun _ => u),_,_,deltaUnit u,deltaUnit j,rfl⟩
  rintro _ ⟨f,g,x,y,hx,hy,rfl⟩
  have base : (∑ a, x a) * (∑ b, y b) ≤ √(Record.size U J) := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (sqrt_nonneg _)
    rw [mul_pow,sq_sqrt (by unfold Record.size; positivity)]
    exact mul_le_mul (sum_sq hx) (sum_sq hy) (sq_nonneg _) (by positivity)
  calc
    _ = μ * ((∑ a, x a) * (∑ b, y b)) + σ * (∑ a, x a * ∑ b, y b * z g (f a) a b) := by
      simp only [form,he,mul_add,sum_add_distrib,mul_sum,sum_mul]
      congr 1
      · rw [sum_comm (s := (univ : Finset J)) (t := (univ : Finset U))]
        apply sum_congr rfl; intro a _
        apply sum_congr rfl; intro b _
        ring
      · apply sum_congr rfl; intro a _
        apply sum_congr rfl; intro b _
        ring
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left base hm)
      (mul_le_mul_of_nonneg_left (deviation (hz g) f hx hy hr hk) hs)).trans_eq (by ring)

end HB
