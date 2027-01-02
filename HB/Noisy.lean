module
public import HB.Channel
public import HB.Repeat

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB
variable {X S Y W V R : Type} [Fintype X] [Fintype S]

def noisy (s : Source X X Y Y Y Y) (r : Law S) (f g : Y → S → Y) :
    Source (X × S) X Y Y Y Y where
  law := independent s.law r
  x i := i.1
  y i := f (s.y i.1) i.2
  z i := g (s.z i.1) i.2
  first := s.first
  second := s.second
  first_nonneg := s.first_nonneg
  second_nonneg := s.second_nonneg

open Channel

variable [Fintype Y] [Fintype W] [Fintype V] [Fintype R]

def fixSeed (a : Aux X Y Y Y Y W V R) (f g : Y → S → Y) (b : S) : Aux X Y Y Y Y W V R :=
  ⟨a.kernel,fun w u y => a.dec₁ w u (f y b),fun w v y => a.dec₂ w v (g y b)⟩

theorem channel_price (s : Source X X Y Y Y Y) (hx : s.x = id) (r : Law S) (f g : Y → S → Y)
    (a : Aux X Y Y Y Y W V R) (K b : ℝ)
    (h : ∀ t, let v := costs s (fixSeed a f g t)
              b ≤ v.1 + K * (v.2.1 + v.2.2)) :
    let v := costs (noisy s r f g) a
    b ≤ v.1 + K * (v.2.1 + v.2.2) := by
  let p := s.law
  let k := a.kernel
  let w := fun i : X × W × V × R => i.2.1
  let u := fun i : X × W × V × R => i.2.2.1
  let v := fun i : X × W × V × R => i.2.2.2
  let y := fun i : X × W × V × R => s.y i.1
  let z := fun i : X × W × V × R => s.z i.1
  let y' := fun i : Joint X S (W × V × R) => f (y (base i)) i.1.2
  let z' := fun i : Joint X S (W × V × R) => g (z (base i)) i.1.2
  have cy := degrade p r k w y f (fun x _ => s.y x) (by intros; rfl)
  have cz := degrade p r k w z g (fun x _ => s.z x) (by intros; rfl)
  have pu := degrade p r k u (fun i => (w i,y i)) (fun t c => (t.1,f t.2 c))
    (fun x t => (t.1,s.y x)) (by intros; rfl)
  have pv := degrade p r k v (fun i => (w i,z i)) (fun t c => (t.1,g t.2 c))
    (fun x t => (t.1,s.z x)) (by intros; rfl)
  let q := joint p r k
  let F := fun i => s.first (base i).1 (a.dec₁ (w (base i)) (u (base i)) (y' i))
  let G := fun i => s.second (base i).1 (a.dec₂ (w (base i)) (v (base i)) (z' i))
  let cost := max (cmi q (Prod.fst ∘ base) (w ∘ base) y')
    (cmi q (Prod.fst ∘ base) (w ∘ base) z') +
    cmi q (Prod.fst ∘ base) (u ∘ base) (fun i => (w (base i),y' i)) +
    cmi q (Prod.fst ∘ base) (v ∘ base) (fun i => (w (base i),z' i))
  change b ≤ cost + K * (q.mean F + q.mean G)
  unfold q
  rw [integrate,integrate,← Law.mean_add]
  let d := fun t => (p.extend k).mean (fun i => F ((i.1,t),i.2)) +
    (p.extend k).mean (fun i => G ((i.1,t),i.2))
  have he : cost + K * r.mean d = r.mean (fun t => cost + K * d t) := by
    rw [r.mean_add (fun _ => cost) (fun t => K * d t),Law.mean_const,Law.mean,Law.mean,mul_sum]
    congr 1
    apply sum_congr rfl; intros; ring
  rw [he,← r.mean_const b]
  apply r.mean_mono
  intro t
  have ht := h t
  dsimp only [costs,fixSeed] at ht
  rw [hx] at ht
  exact ht.trans (add_le_add (add_le_add (add_le_add (max_le_max cy cz) pu) pv)
    (le_refl (K * d t)))

namespace Record
variable {U J D : Type} [Fintype U] [Fintype J]

theorem noisy_lower (L : U → J → D) [Nonempty (Record L)]
    (r : Law S) (f g : U ⊕ J → S → U ⊕ J) (K : ℝ) (hk : 0 ≤ K)
    (t : Triple) (ht : t ∈ singleLetter (noisy (source L) r f g)) :
    lg (Fintype.card (Record L)) - lg (size U J) / 2 - lg (rho L) -
      2 * penalty (Fintype.card (U ⊕ J)) K ≤ t.1 + K * (t.2.1 + t.2.2) := by
  let b := lg (Fintype.card (Record L)) - lg (size U J) / 2 - lg (rho L) -
    2 * penalty (Fintype.card (U ⊕ J)) K
  have hc : IsClosed {s : Triple | b ≤ s.1 + K * (s.2.1 + s.2.2)} :=
    isClosed_le continuous_const (by fun_prop)
  refine closure_minimal ?_ hc ht
  rintro s ⟨W,V,R,i,j,k,a,hr,h₁,h₂⟩
  exact (channel_price (source L) rfl r f g a K b (fun t =>
    letter_bound (fixSeed a f g t) K)).trans
    (add_le_add hr (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hk))

end Record
end HB
