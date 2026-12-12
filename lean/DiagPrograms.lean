import DiagVote
import Mathlib.Computability.PartrecCode

/-!
# The program diagonal for finite batch complexity

Effectivity is stated as an enumeration of finite certificates. The
enumeration can run legal and illegal transcripts together. No decision
of the valid branches, or totality outside them, is required.
-/
namespace Diag.Batch
open Nat.Partrec.Code

def machine (n : ℕ) := Denumerable.ofNat Nat.Partrec.Code n

def Enumerated (T : ℕ → Tree) (a : Labels) :=
  ∃ W : ℕ → ℕ → Option ℕ, Computable₂ W ∧ ∀ n y,
    (∃ t, y ∈ W n t) ↔ (T n).Cert a empty y

theorem diagonal_round (T : ℕ → Tree) (B : Frame) (k r : ℕ) (hk : 2 ≤ k)
    (eff : Enumerated T B.tr) :
    ∃ n, ¬ (∀ f, Diagonal B.E f → Uses k f →
      ∃ y, (T n).run f k = some y ∧ y ≤ r ∧ y ∉ eval (machine n) n) := by
  obtain ⟨W,hw,lists⟩ := eff
  obtain ⟨c,hc⟩ := exists_code.mp (Partrec.nat_iff.mp (Partrec.rfindOpt hw))
  let n := Encodable.encode c
  refine ⟨n,fun cheap => ?_⟩
  obtain ⟨⟨y,_,proof⟩,sound⟩ :=
    Tree.eliminate (T n) B k r hk (fun u => u ∉ eval (machine n) n) cheap
  obtain ⟨t,ht⟩ := (lists n y).mpr proof
  have dom : (Nat.rfindOpt (W n)).Dom := Nat.rfindOpt_dom.mpr ⟨t,y,ht⟩
  obtain ⟨z,hz⟩ := Part.dom_iff_mem.mp dom
  have valid := sound z ((lists n z).mp (Nat.rfindOpt_spec hz))
  apply valid.2
  have ident : machine n = c := Denumerable.ofNat_encode _
  rw [ident,hc]
  exact hz

theorem expensive (T : ℕ → Tree) (B : Frame) (k r : ℕ) (hk : 2 ≤ k)
    (eff : Enumerated T B.tr)
    (sound : ∀ n f, Diagonal B.E f → Uses k f →
      ∀ y, (T n).run f k = some y → y ≤ r ∧ y ∉ eval (machine n) n) :
    ∃ n f, Diagonal B.E f ∧ Uses k f ∧ (T n).run f k = none := by
  obtain ⟨n,hn⟩ := diagonal_round T B k r hk eff
  by_contra bad
  apply hn
  intro f d u
  cases h : (T n).run f k with
  | none => exact (bad ⟨n,f,d,u,h⟩).elim
  | some y => exact ⟨y,rfl,sound n f d u y h⟩

end Diag.Batch

#print axioms Diag.Batch.diagonal_round
#print axioms Diag.Batch.expensive
