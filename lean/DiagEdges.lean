import DiagAnchors

/-!
# Equivalence relations presented by graphs of partial functions

A vertex can point to at most one vertex. An undirected walk between
sinks forces equality, even in the presence of cycles elsewhere.
-/
namespace Diag

def Single (R : Rel) := ∀ x y z, R x y → R x z → y = z
def Sink (R : Rel) (x : ℕ) := ∀ y, ¬R x y

inductive Reaches (R : Rel) (a : ℕ) : ℕ → Prop
  | done : Reaches R a a
  | step {x y} : R x y → Reaches R a y → Reaches R a x

theorem reach_edge {R : Rel} (one : Single R) {a x y : ℕ}
    (sink : Sink R a) (e : R x y) : Reaches R a x ↔ Reaches R a y := by
  constructor
  · intro h
    cases h with
    | done => exact (sink y e).elim
    | step g r => exact one _ _ _ g e ▸ r
  exact Reaches.step e

theorem sinks {R : Rel} (one : Single R) {a b : ℕ}
    (sa : Sink R a) (sb : Sink R b) (eq : Relation.EqvGen R a b) : a = b := by
  have transfer {x y : ℕ} (h : Relation.EqvGen R x y) :
      Reaches R a x ↔ Reaches R a y := by
    induction h with
    | rel _ _ r => exact reach_edge one sa r
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h g => exact h.trans g
  have got := (transfer eq).mp Reaches.done
  cases got with
  | done => rfl
  | step g _ => exact (sb _ g).elim

abbrev Components (p : Input) : Rel := Relation.EqvGen (Forbid p)
theorem separate {p : Input} {i j : ℕ}
    (hi : p i = none) (hj : p j = none) (eq : Components p i j) : i = j := by
  refine sinks (R:=Forbid p) (fun _ _ _ a b => Forbid.unique a b) ?_ ?_ eq
  · rintro y ⟨t,ht⟩
    simp [hi] at ht
  rintro y ⟨t,ht⟩
  simp [hj] at ht

theorem components_open (p : Input) {i j : ℕ} (h : Components p i j) :
    ∃ n, ∀ q, View q p n → Components q i j := by
  induction h with
  | rel a b e =>
    obtain ⟨s,hs⟩ := e
    let n := max (a+1) (s+1)
    refine ⟨n,fun q near => Relation.EqvGen.rel a b ⟨s,?_⟩⟩
    have h := near a (by unfold n; omega)
    have ls : s < n := by unfold n; omega
    rw [hs] at h
    have shown : showAt n (some (s,b)) = some (s,b) := by simp [showAt,Option.filter,ls]
    have seen := h.trans shown
    simp [showAt] at seen
    exact seen.1
  | refl x => exact ⟨0,fun q _ => Relation.EqvGen.refl x⟩
  | symm x y _ ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n,fun q v => Relation.EqvGen.symm x y (hn q v)⟩
  | trans x y z _ _ ih jh =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨m,hm⟩ := jh
    exact ⟨max n m,fun q v => Relation.EqvGen.trans x y z (hn q (v.cut (le_max_left _ _)))
      (hm q (v.cut (le_max_right _ _)))⟩

end Diag

#print axioms Diag.reach_edge
#print axioms Diag.sinks
#print axioms Diag.separate
#print axioms Diag.components_open
