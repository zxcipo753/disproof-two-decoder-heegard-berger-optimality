module
public import HB.Records

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB.Record
variable {U J D Ω W : Type} [Fintype U] [Fintype J] {L : U → J → D}
  [Fintype Ω] (p : Law Ω) (x : Ω → Letter L)

omit [Fintype U] [Fintype J] in
private theorem reduce_side (w : Ω → W) (q : Bool → Record L → U ⊕ J)
    (tag : ∀ {a b}, obs q a = obs q b → a.1 = b.1) :
    let c := fun i => (w i,(x i).1)
    let y := fun i => obs q (x i)
    let a := fun i => demand q (x i)
    let g := fun i => (w i,y i)
    cond p x g - 2 * cond p a g =
      cond p (fun i => (x i).2) c + cond p y c - 2 * cond p (fun i => (a i,y i)) c := by
  intro c y a g
  have hc : H p (fun i => (y i,c i)) = H p g := by
    apply H_congr
    intro i j
    simp only [g,c,Prod.mk.injEq]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,tag h.2⟩⟩
  have ha : H p (fun i => ((a i,y i),c i)) = H p (fun i => (a i,g i)) := by
    apply H_congr
    intro i j
    simp only [g,c,Prod.mk.injEq]
    exact ⟨fun h => ⟨h.1.1,h.2.1,h.1.2⟩,fun h => ⟨⟨h.1,h.2.2⟩,h.2.1,tag h.2.2⟩⟩
  have hx : H p (fun i => ((x i).2,c i)) = H p (fun i => (x i,g i)) := by
    apply H_congr
    intro i j
    simp only [c,g,y,Prod.mk.injEq]
    constructor
    · rintro ⟨h,h',h''⟩
      have e := Prod.ext h'' h
      exact ⟨e,h',congrArg _ e⟩
    · rintro ⟨h,h',_⟩
      simp [h,h']
  unfold cond
  rw [hc,ha,hx]
  ring

variable [Nonempty (Record L)]

theorem average_post [Fintype W] (w : Ω → W) :
    let y := fun i => obs q₁ (x i)
    let z := fun i => obs q₂ (x i)
    let g := fun i => (w i,y i)
    let h := fun i => (w i,z i)
    (cond p x g + cond p x h) / 2 -
      cond p (demand q₁ ∘ x) g - cond p (demand q₂ ∘ x) h ≤ lg (rho L) := by
  intro y z g h
  let c := fun i => (w i,(x i).1)
  let f := fun i => (x i).2
  let Q := fun i => p.given f c (c i)
  have e := p.mean_le (f := fun i => H (Q i) id +
      (H (Q i) (q₁ (c i).2) + H (Q i) (q₂ (c i).2)) / 2 -
      H (Q i) (fun a => (q₁ (!(c i).2) a,q₁ (c i).2 a)) -
      H (Q i) (fun a => (q₂ (!(c i).2) a,q₂ (c i).2 a)))
    (fun i => postPoint (c i).2 (Q i))
  rw [p.mean_sub,p.mean_sub,p.mean_add,p.mean_div,p.mean_add] at e
  have e₀ := cond_split p f c (fun _ => id)
  have e₁ := cond_split p f c (fun b => q₁ b.2)
  have e₂ := cond_split p f c (fun b => q₂ b.2)
  have e₃ := cond_split p f c (fun b a => (q₁ (!b.2) a,q₁ b.2 a))
  have e₄ := cond_split p f c (fun b a => (q₂ (!b.2) a,q₂ b.2 a))
  unfold Q at e
  rw [← e₀,← e₁,← e₂,← e₃,← e₄] at e
  have r := reduce_side p x w q₁ tag₁
  have s := reduce_side p x w q₂ tag₂
  dsimp only [c,f,g,h,y,z,Function.comp_def,id,obs,demand] at r s e ⊢
  linarith only [r,s,e]

theorem average_prior (hx : H p x = 1 + lg (Fintype.card (Record L))) :
    (cond p x (obs q₁ ∘ x) + cond p x (obs q₂ ∘ x)) / 2 ≥
      lg (Fintype.card (Record L)) - lg (size U J) / 2 := by
  let t := fun i => (x i).1
  let f := fun i => (x i).2
  let Q := fun i => p.given f t (t i)
  have h := p.mean_le (f := fun i => H (Q i) (q₁ (t i)) + H (Q i) (q₂ (t i)))
    (fun i => priorPoint _ _)
  rw [p.mean_add] at h
  unfold Q at h
  rw [← cond_split p f t q₁, ← cond_split p f t q₂] at h
  have ht := maxH p t
  norm_num [lg,logb,div_self (log_pos (by norm_num : (1 : ℝ) < 2)).ne'] at ht
  have side (q : Bool → Record L → U ⊕ J)
      (tag : ∀ {a b}, obs q a = obs q b → a.1 = b.1) :
      cond p x (obs q ∘ x) = H p x - H p t - cond p (fun i => q (t i) (f i)) t := by
    have a : H p (fun i => (x i,(obs q ∘ x) i)) = H p x := by
      apply H_congr
      intro i j
      simp
      exact fun e => congrArg (obs q) e
    have b : H p (fun i => (q (t i) (f i),t i)) = H p (obs q ∘ x) := by
      apply H_congr
      intro i j
      simp only [Prod.mk.injEq,Function.comp_apply]
      exact ⟨fun h => h.1,fun h => ⟨h,tag h⟩⟩
    unfold cond
    rw [a,b]
    ring
  rw [side q₁ tag₁, side q₂ tag₂]
  linarith

end HB.Record
