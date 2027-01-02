module
public import HB.Witness

@[expose] public section
noncomputable section
open scoped Classical
namespace HB
open Binary

theorem binary_example : Record.BinaryWitness := by
  let F := GaloisField 2 8
  let : Fintype F := Fintype.ofFinite F
  have hc : Fintype.card F = 256 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 8 (by decide)
  have hd : Module.finrank (ZMod 2) (F × F) = Module.finrank (ZMod 2) Vec := by
    rw [Module.finrank_prod,Module.finrank_pi,Fintype.card_fin]
    have hf : Module.finrank (ZMod 2) F = 8 := GaloisField.finrank 2 (by decide)
    rw [hf]
  let φ := (LinearEquiv.ofFinrankEq _ _ hd).toAddEquiv
  obtain ⟨a,b⟩ := Binary.norm φ hc
  exact Record.binary_of_norm (Binary.lookup φ) (by simp [Vec,ZMod.card]) hc
    (ZMod.card _) (Binary.balanced φ) (a.trans_lt b)

/-- Theorem 1. Both finite witnesses and the entire unbounded family. -/
theorem main : Record.BinaryWitness ∧ ∀ q : ℕ, 2 ≤ q → Family.GapAt q :=
  ⟨binary_example,Family.unbounded⟩

end HB
