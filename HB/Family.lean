module
public import HB.Rates

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB.Family
variable {D J : Type} [Fintype D] [Fintype J] [Nonempty D] [Nonempty J]

def lookup (u : J → D) (j : J) := u j
def center (x d : D) := hit x d - 1 / (Fintype.card D : ℝ)

theorem centered (d : D) : ∑ x, center x d = 0 := by
  simp [center,hit,sum_sub_distrib,Fintype.card_ne_zero]

private def exchange (a : J) : Equiv.Perm ((J → D) × D) :=
  let f := fun p : (J → D) × D => (Function.update p.1 a p.2, p.1 a)
  have e : Function.Involutive f := by intro p; simp [f]
  ⟨f,f,e,e⟩

omit [Nonempty J] in
theorem cancellation (a : J) (d : D) (f : (J → D) → ℝ)
    (h : ∀ u x, f (Function.update u a x) = f u) :
    ∑ u, center (u a) d * f u = 0 := by
  have t := Equiv.sum_comp (exchange (D := D) a)
    (fun p => center (p.1 a) d * f p.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at t
  simp only [exchange,Equiv.coe_fn_mk,Function.update_self,h,← sum_mul,centered,zero_mul,
    sum_const_zero,sum_const,card_univ,nsmul_eq_mul] at t
  simp only [mul_assoc,← mul_sum] at t
  exact (mul_eq_zero.mp t.symm).resolve_left (by positivity)

omit [Nonempty J] in
theorem balanced : Balanced (lookup (D := D) (J := J)) := by
  intro a d
  have t := cancellation a d (fun _ => 1) (by simp)
  simp only [center,hit,mul_one,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sum_boole] at t
  rw [Fintype.card_subtype]
  have eq := sub_eq_zero.mp t
  rw [← mul_div_assoc,mul_one] at eq
  unfold lookup
  exact_mod_cast (eq_div_iff (by positivity : (Fintype.card D : ℝ) ≠ 0)).mp eq

omit [Nonempty J] in
theorem moments (d : J → D) : Moments (fun (u : J → D) j => center (u j) (d j)) := by
  constructor
  · intro u j
    have h : 1 ≤ (Fintype.card D : ℝ) := by exact_mod_cast (Fintype.card_pos (α := D))
    have l := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) h
    have p : 0 ≤ 1/(Fintype.card D : ℝ) := by positivity
    rw [abs_le]
    simp only [center,hit]
    split <;> constructor <;> linarith
  intro a b c e h
  let z := fun (u : J → D) j => center (u j) (d j)
  have single (i j k l : J) (ij : j ≠ i) (ik : k ≠ i) (il : l ≠ i) :
      ∑ u, z u i * (z u j * z u k * z u l) = 0 :=
    cancellation i (d i) (fun u => z u j * z u k * z u l)
      (by intros; simp [z,ij,ik,il])
  have perm : (b ≠ a ∧ c ≠ a ∧ e ≠ a) ∨ (a ≠ b ∧ c ≠ b ∧ e ≠ b) ∨
      (a ≠ c ∧ b ≠ c ∧ e ≠ c) ∨ (a ≠ e ∧ b ≠ e ∧ c ≠ e) := by
    unfold Paired at h
    grind
  rcases perm with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩
  all_goals
    refine Eq.trans ?_ (single _ _ _ _ h₁ h₂ h₃)
    apply sum_congr rfl
    intros
    unfold z
    ring

theorem norm (h : 3 * (Fintype.card D)^4 ≤ Fintype.card J) :
    rho (lookup (D := D) (J := J)) ≤ 2 * √(Record.size (J → D) J) / Fintype.card D := by
  let q := (Fintype.card D : ℝ)
  have qp : 0 < q := by unfold q; positivity
  have hk : 3 ≤ (Fintype.card J : ℝ) * (1 / q)^4 := by
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    unfold q
    exact_mod_cast h
  let z := fun (g : J → J → D) (i : J) (u : J → D) (j : J) => center (u j) (g j i)
  have he (f : (J → D) → J) (g : J → J → D) (u : J → D) (j : J) :
      matrix lookup f g u j = 1/q + 1 * z g (f u) u j := by
    simp [z,matrix,lookup,q,center,hit]; rfl
  exact (norm_bound lookup _ _ _ (by positivity) (by positivity) (by positivity) hk z
    (fun g i => moments (fun j => g j i)) he).trans_eq (by unfold q; ring)

def GapAt (q : ℕ) : Prop :=
    ∃ (U J D : Type) (_ : Fintype U) (_ : Fintype J) (_ : Fintype D) (_ : Nonempty U) (_ : Nonempty J)
      (L : U → J → D), Fintype.card D = q ∧ Balanced L ∧ (Record.source L).deterministic ∧
      ((lg q / ((2 : ℕ) : ℝ) - 1 : ℝ) : EReal) ≤
      hbRate (Record.source L) 0 0 - opRate (Record.source L) 0 0

theorem instantiate (D J : Type) [Fintype D] [Fintype J] [Nonempty D] [Nonempty J]
    (h : 3 * (Fintype.card D)^4 ≤ Fintype.card J) : GapAt (Fintype.card D) := by
  exact ⟨J → D,J,D,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    lookup,rfl,balanced,Record.deterministic _,Record.family_gap balanced (norm h)⟩

theorem unbounded (q : ℕ) (hq : 2 ≤ q) : GapAt q := by
  have hq' : 0 < q := by omega
  let : NeZero q := ⟨hq'.ne'⟩
  let : NeZero (3*q^4) := ⟨by positivity⟩
  simpa only [Fintype.card_fin] using instantiate (Fin q) (Fin (3*q^4)) (by simp)

end HB.Family
