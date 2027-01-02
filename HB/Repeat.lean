module
public import HB.Limits

@[expose] public section
noncomputable section
open Finset Real Filter
open scoped Classical
namespace HB
variable {Ω X Y Z A B : Type} [Fintype Ω] {n k : ℕ}

def block (w : Word X (k*n)) (i : Fin k) (j : Fin n) := w (finProdFinEquiv (i,j))

theorem Law.block_sum (p : Law Ω) (f : Word Ω n → ℝ) :
    (p.iid (k*n)).mean (fun w => ∑ i : Fin k, f (block w i)) =
      (k : ℝ) * (p.iid n).mean f := by
  let e : Word Ω (k*n) ≃ Word (Word Ω n) k :=
    (finProdFinEquiv.symm.arrowCongr (Equiv.refl Ω)).trans (Equiv.curry _ _ _)
  calc
    _ = ((p.iid n).iid k).mean (fun w => ∑ i, f (w i)) := by
      apply Fintype.sum_equiv e
      intro w
      have eq : e w = block w := rfl
      rw [eq]
      simp only [Law.iid]
      rw [← Equiv.prod_comp (finProdFinEquiv (m := k) (n := n)) (fun i => p.p (w i)),
        Fintype.prod_prod_type]
      rfl
    _ = _ := by rw [Law.mean_sum ((p.iid n).iid k) (fun i w => f (w i))]; simp [Law.iid_one]

def pack (k b : ℕ) : Word (Fin (2^b)) k ≃ Fin (2^(k*b)) :=
  Fintype.equivOfCardEq (by simp [Word,← pow_mul,Nat.mul_comm])

def repeatDec {b : ℕ} (d : Fin (2^b) → Word Y n → Word A n)
    (m : Fin (2^(k*b))) (y : Word Y (k*n)) (s : Fin (k*n)) :=
  let ij := finProdFinEquiv.symm s
  d ((pack k b).symm m ij.1) (block y ij.1) ij.2

def repeatEnc {b : ℕ} (e : Word X n → Fin (2^b)) (w : Word X (k*n)) :=
  pack k b (fun i => e (block w i))

theorem repeat_loss (p : Law Ω) (x : Ω → X) (y : Ω → Y) (loss : X → A → ℝ)
    {b : ℕ} (e : Word X n → Fin (2^b)) (d : Fin (2^b) → Word Y n → Word A n)
    (hk : 0 < k) :
    (p.iid (k*n)).mean (fun w => ∑ s, loss (x (w s))
      (repeatDec d (repeatEnc e (x ∘ w)) (y ∘ w) s)) / ↑(k*n) =
    (p.iid n).mean (fun w => ∑ s, loss (x (w s)) (d (e (x ∘ w)) (y ∘ w) s)) / ↑n := by
  let f := fun w : Word Ω n => ∑ s, loss (x (w s)) (d (e (x ∘ w)) (y ∘ w) s)
  have eq (w : Word Ω (k*n)) :
      (∑ s, loss (x (w s)) (repeatDec d (repeatEnc e (x ∘ w)) (y ∘ w) s)) =
      ∑ i : Fin k, f (block w i) := by
    rw [← Equiv.sum_comp (finProdFinEquiv (m := k) (n := n)),Fintype.sum_prod_type]
    simp only [repeatDec,repeatEnc,Equiv.symm_apply_apply]
    rfl
  simp_rw [eq]
  rw [p.block_sum f,Nat.cast_mul,mul_div_mul_left _ _ (by positivity : (k : ℝ) ≠ 0)]

theorem repeat_code (s : Source Ω X Y Z A B) (c : Code X Y Z A B n)
    (hn : 0 < n) (t : Triple) (h : Below (performance s c) t) : t ∈ operational s := by
  let a := fun k : ℕ => (⟨k*c.bits,repeatEnc c.enc,repeatDec c.dec₁,repeatDec c.dec₂⟩ :
    Code X Y Z A B (k*n))
  have eq (k : ℕ) (hk : 0 < k) : performance s (a k) = performance s c := by
    apply Prod.ext
    · change ((k*c.bits : ℕ) : ℝ) / ↑(k*n) = _
      rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ (by positivity : (k : ℝ) ≠ 0)]
      rfl
    · exact Prod.ext (repeat_loss s.law s.x s.y s.first c.enc c.dec₁ hk)
        (repeat_loss s.law s.x s.z s.second c.enc c.dec₂ hk)
  refine ⟨fun i => (i+1)*n,fun i => Nat.mul_pos (Nat.succ_pos i) hn,
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_right (i+1) hn) (tendsto_add_atTop_nat 1),
    fun i => a (i+1),?_⟩
  intro ε he
  apply Eventually.of_forall
  intro i
  rw [eq _ (Nat.succ_pos i)]
  exact ⟨h.1.trans (le_add_of_nonneg_right he.le),h.2.1.trans (le_add_of_nonneg_right he.le),
    h.2.2.trans (le_add_of_nonneg_right he.le)⟩

end HB
