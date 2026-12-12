import DiagEdges
import Mathlib.Computability.Primrec

/-!
# A single relation for arbitrary, finite and bounded output

The graph reserves distinct even sinks. One kind of odd vertex tests
the raw output. Another tests an index into the current list of labels.
This version puts a newly found label at the front of the list.
-/
namespace Diag
namespace Universal

def basic (n : ℕ) := 4*n+1
def slot (L : List ℕ) (n : ℕ) := 4*Encodable.encode (L,n)+3
def even (i : ℕ) := 2*i

inductive Arrow (p : Input) : Rel
  | raw (n y : ℕ) : Forbid p n y → Arrow p (basic n) y
  | listed (L : List ℕ) (n i : ℕ) (hi : i < L.length) :
      Forbid p n i → Arrow p (slot L n) L[i]

abbrev Model (p : Input) := Relation.EqvGen (Arrow p)

theorem slot_injective {L M : List ℕ} {n m : ℕ} (e : slot L n = slot M m) :
    L = M ∧ n = m := by
  unfold slot at e
  have c : Encodable.encode (L,n) = Encodable.encode (M,m) := by omega
  exact Prod.mk.inj (Encodable.encode_injective c)

theorem unique (p : Input) : Single (Arrow p) := by
  intro x y z e f
  cases e with
  | raw n y h =>
    generalize eq : basic n = a at f
    cases f with
    | raw m z g =>
      unfold basic at eq
      have : n = m := by omega
      subst m
      exact h.unique g
    | listed => unfold basic slot at eq; omega
  | listed L n i hi h =>
    generalize eq : slot L n = a at f
    cases f with
    | raw => unfold basic slot at eq; omega
    | listed M m j hj g =>
      obtain ⟨rfl,rfl⟩ := slot_injective eq
      have := h.unique g
      subst j
      rfl

theorem sink (p : Input) (i : ℕ) : Sink (Arrow p) (even i) := by
  intro y e
  generalize eq : even i = x at e
  cases e with
  | raw => unfold even basic at eq; omega
  | listed => unfold even slot at eq; omega

theorem transversal (p : Input) (i j : ℕ) (h : Model p (even i) (even j)) :
    i = j := by
  have e := sinks (unique p) (sink p i) (sink p j) h
  unfold even at e
  omega

theorem open_event {p : Input} {i j : ℕ} (e : Forbid p i j) :
    ∃ n, ∀ q, View q p n → Forbid q i j := by
  obtain ⟨s,hs⟩ := e
  let n := max (i+1) (s+1)
  refine ⟨n,fun q h => ⟨s,?_⟩⟩
  have seen := h i (by unfold n; omega)
  rw [hs] at seen
  have shown : showAt n (some (s,j)) = some (s,j) := by
    simp [showAt,Option.filter,show s < n by unfold n; omega]
  have known := seen.trans shown
  simp [showAt] at known
  exact known.1

theorem positive (p : Input) {i j : ℕ} (e : Model p i j) :
    ∃ n, ∀ q, View q p n → Model q i j := by
  induction e with
  | rel x y h =>
    cases h with
    | raw n v g =>
      obtain ⟨l,hl⟩ := open_event g
      exact ⟨l,fun q h => Relation.EqvGen.rel _ _ (.raw n _ (hl q h))⟩
    | listed L n u hu g =>
      obtain ⟨l,hl⟩ := open_event g
      exact ⟨l,fun q h => Relation.EqvGen.rel _ _ (.listed L n u hu (hl q h))⟩
  | refl x => exact ⟨0,fun _ _ => Relation.EqvGen.refl x⟩
  | symm x y _ ih =>
    obtain ⟨l,hl⟩ := ih
    exact ⟨l,fun q h => Relation.EqvGen.symm x y (hl q h)⟩
  | trans x y z _ _ ih jh =>
    obtain ⟨l,hl⟩ := ih
    obtain ⟨m,hm⟩ := jh
    exact ⟨max l m,fun q h => Relation.EqvGen.trans x y z
      (hl q (h.cut (le_max_left _ _))) (hm q (h.cut (le_max_right _ _)))⟩

def family : Family where
  E := Model
  eqv := fun p => Relation.EqvGen.is_equivalence (Arrow p)
  apart := fun p => ⟨even 0,even 1,fun h => Nat.zero_ne_one (transversal p 0 1 h)⟩
  positive := fun p _ _ => positive p

theorem raw_avoid {p : Input} {f : Labels} (d : Diagonal (Model p) f) :
    Avoid p (fun n => f (basic n)) := by
  intro n e
  exact d _ (Relation.EqvGen.rel _ _ (.raw n _ e))

theorem decode {p : Input} {f : Labels} (d : Diagonal (Model p) f)
    (n : ℕ) (L : List ℕ) (h : f (slot L n) ∈ L) :
    ¬Forbid p n (L.idxOf (f (slot L n))) := by
  intro e
  have b := List.idxOf_lt_length_iff.mpr h
  have r := Arrow.listed L n _ b e
  rw [List.getElem_idxOf b] at r
  exact d _ (Relation.EqvGen.rel _ _ r)

end Universal
end Diag

#print axioms Diag.Universal.slot_injective
#print axioms Diag.Universal.unique
#print axioms Diag.Universal.sink
#print axioms Diag.Universal.transversal
#print axioms Diag.Universal.open_event
#print axioms Diag.Universal.positive
#print axioms Diag.Universal.raw_avoid
#print axioms Diag.Universal.decode
