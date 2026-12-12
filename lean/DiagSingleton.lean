import DiagFloors

/-!
# Refining countably many closed alternatives to disjoint alternatives

For a valid number a, include the first length of a name that eliminates
all smaller numbers. This extra natural number makes the refinement
single-valued while preserving closedness of the slices.
-/
namespace Diag

theorem View.flip {p q : Input} {n : ℕ} (h : View p q n) : View q p n :=
  fun i hi => (h i hi).symm

theorem View.join {p q r : Input} {n : ℕ} (h : View p q n) (g : View q r n) :
    View p r n := fun i hi => (h i hi).trans (g i hi)

structure Closed (D : Input → Prop) where
  ok : ℕ → Input → Prop
  avail : ∀ p, D p → ∃ a, ok a p
  lost : ∀ a p, D p → ¬ok a p → ∃ n, ∀ q, D q → View q p n → ¬ok a q

namespace Closed
variable {D : Input → Prop} (C : Closed D)

def Before (a : ℕ) (p : Input) (n : ℕ) :=
  ∀ i < a, ∀ q, D q → View q p n → ¬C.ok i q

def Stage (a : ℕ) (p : Input) (n : ℕ) :=
  C.Before a p n ∧ ∀ j < n, ¬C.Before a p j

def Survives (p : Input) (c : ℕ) :=
  C.ok c.unpair.1 p ∧ C.Stage c.unpair.1 p c.unpair.2

theorem visible (a : ℕ) {p q : Input} {n : ℕ} (v : View q p n) :
    C.Before a p n → C.Before a q n :=
  fun h i hi u du vu => h i hi u du (vu.join v)

theorem move (a : ℕ) {p q : Input} {n : ℕ} (v : View q p n) :
    C.Stage a p n → C.Stage a q n :=
  fun h => ⟨C.visible a v h.1,fun j hj g =>
    h.2 j hj (C.visible a (v.flip.cut hj.le) g)⟩

theorem exists_survivor (p : Input) (dp : D p) : ∃ c, C.Survives p c := by
  classical
  have avail := C.avail p dp
  let a := Nat.find avail
  have early (i : Fin a) : ∃ n, ∀ q, D q → View q p n → ¬C.ok i q :=
    C.lost i p dp (Nat.find_min avail i.isLt)
  choose l hl using early
  have ex : ∃ n, C.Before a p n := by
    refine ⟨Finset.univ.sup l,fun i hi q dq v => hl ⟨i,hi⟩ q dq
      (v.cut (Finset.le_sup (Finset.mem_univ _)))⟩
  refine ⟨Nat.pair a (Nat.find ex),?_⟩
  rw [Survives,Nat.unpair_pair]
  exact ⟨Nat.find_spec avail,Nat.find_spec ex,fun _ h => Nat.find_min ex h⟩

theorem unique {p : Input} (dp : D p) {b c : ℕ} (hb : C.Survives p b)
    (hc : C.Survives p c) : b = c := by
  have same : b.unpair.1 = c.unpair.1 := by
    rcases lt_trichotomy b.unpair.1 c.unpair.1 with lt | eq | gt
    · exact (hc.2.1 _ lt p dp (fun _ _ => rfl) hb.1).elim
    · exact eq
    exact (hb.2.1 _ gt p dp (fun _ _ => rfl) hc.1).elim
  have stage := hb.2
  rw [same] at stage
  have time : b.unpair.2 = c.unpair.2 := by
    rcases lt_trichotomy b.unpair.2 c.unpair.2 with lt | eq | gt
    · exact (hc.2.2 _ lt stage.1).elim
    · exact eq
    exact (stage.2 _ gt hc.2.1).elim
  have e : b.unpair = c.unpair := Prod.ext same time
  simpa only [Nat.pair_unpair] using congrArg (fun z => Nat.pair z.1 z.2) e

theorem excluded (p : Input) (dp : D p) (c : ℕ) (bad : ¬C.Survives p c) :
    ∃ n, ∀ q, D q → View q p n → ¬C.Survives q c := by
  by_cases h : C.ok c.unpair.1 p
  · exact ⟨c.unpair.2,fun _ _ v ok => bad ⟨h,C.move _ v.flip ok.2⟩⟩
  obtain ⟨n,hn⟩ := C.lost _ p dp h
  exact ⟨n,fun q dq v ok => hn q dq v ok.1⟩

noncomputable def winner (p : Input) : ℕ := by
  classical
  exact if h : D p then (C.exists_survivor p h).choose else 0

theorem wins (p : Input) (dp : D p) : C.Survives p (C.winner p) := by
  rw [winner,dif_pos dp]
  exact (C.exists_survivor p dp).choose_spec

theorem reject (p : Input) (dp : D p) (c : ℕ) (ne : c ≠ C.winner p) :
    ∃ n, ∀ q, D q → View q p n → c ≠ C.winner q := by
  obtain ⟨n,hn⟩ := C.excluded p dp c (fun h => ne (C.unique dp h (C.wins p dp)))
  exact ⟨n,fun q dq v e => hn q dq v (e.symm ▸ C.wins q dq)⟩

end Closed
end Diag

#print axioms Diag.View.flip
#print axioms Diag.View.join
#print axioms Diag.Closed.visible
#print axioms Diag.Closed.move
#print axioms Diag.Closed.exists_survivor
#print axioms Diag.Closed.unique
#print axioms Diag.Closed.excluded
#print axioms Diag.Closed.wins
#print axioms Diag.Closed.reject
