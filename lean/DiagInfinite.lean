import DiagAdvice

/-!
# Infinitely many classes without a supplied transversal

Preserve a finite initial segment. A fresh point can be joined to any
one of its earlier labels. Larger labels split according to parity,
so that every label is caught on some continuation but each continuation
still has infinitely many sinks. The number of continuations is finite
at a given stage and is allowed to grow from stage to stage.
-/
namespace Diag

def Sparse (p : Input) := ∀ n, ∃ i ≥ n, p i = none

theorem infinite_classes {p : Input} (sp : Sparse p) :
    ∃ a : ℕ → ℕ, ∀ i j, Components p (a i) (a j) → i = j := by
  choose w le h using sp
  let a : ℕ → ℕ := Nat.rec (w 0) (fun _ v => w (v+1))
  have inc : StrictMono a := strictMono_nat_of_lt_succ
    (fun i => lt_of_lt_of_le (Nat.lt_succ_self _) (le (a i+1)))
  have sink (i : ℕ) : p (a i) = none := by
    cases i with
    | zero => exact h 0
    | succ i => exact h (a i+1)
  exact ⟨a,fun i j e => inc.injective (separate (sink i) (sink j) e)⟩

namespace Sparse

def base (p : Input) (x : ℕ) : Input :=
  fun i => if i < x then p i else none

def test (p : Input) (x t : ℕ) (j : Fin x) : Input :=
  fun i => if i < x then p i else if i = x then some (t,j.val)
    else if i % 2 = j.val then some (t,x) else none

theorem sparse_test (p : Input) (x t : ℕ) (j : Fin x) : Sparse (test p x t j) := by
  intro n
  let i := 2*(x+n+1) + (if j.val = 0 then 1 else 0)
  have gt : x < i := by unfold i; split <;> omega
  have neq : i % 2 ≠ j.val := by unfold i; split <;> omega
  exact ⟨i,by unfold i; split <;> omega,by simp [test,not_lt.mpr gt.le,gt.ne',neq]⟩

theorem later (p : Input) (x t : ℕ) (j : Fin x) (n : ℕ) (ht : n ≤ t) :
    View (test p x t j) (base p x) n := by
  intro i _
  by_cases hi : i < x
  · simp [test,base,hi]
  simp only [test,base,if_neg hi]
  split
  · simp [showAt,ht]
  split <;> simp [showAt,ht]

theorem covers (p : Input) (x : ℕ) (hx : 2 ≤ x) (y : ℕ) :
    ∃ j : Fin x, ∀ t, Components (test p x t j) x y := by
  rcases lt_trichotomy y x with h|h|h
  · exact ⟨⟨y,h⟩,fun t => Relation.EqvGen.rel x y ⟨t,by simp [test]⟩⟩
  · subst y
    exact ⟨⟨0,by omega⟩,fun _ => Relation.EqvGen.refl _⟩
  refine ⟨⟨y%2,by omega⟩,fun t => Relation.EqvGen.symm y x
    (Relation.EqvGen.rel y x ⟨t,?_⟩)⟩
  simp [test,not_lt.mpr h.le,h.ne']

theorem lost_somewhere (S : Advice Sparse Bounded) (a : ℕ) (p : Input) (n : ℕ) :
    ∃ q, Match q p n ∧ Sparse q ∧ ¬S.ok a q := by
  by_contra! all
  let x := n+2
  have sp : Sparse (base p x) := fun k =>
    ⟨max k x,le_max_left _ _,if_neg (not_lt.mpr (le_max_right _ _))⟩
  have keep : Match (base p x) p n := fun i hi => if_pos (by unfold x; omega)
  have valid (t : ℕ) (j : Fin x) : Sparse (test p x t j) ∧ S.ok a (test p x t j) :=
    ⟨sparse_test p x t j,all _ (fun i hi => if_pos (by unfold x; omega))
      (sparse_test p x t j)⟩
  exact S.obstruct (k:=x) (by unfold x; omega) (fun _ h => ⟨x+1,h⟩) a x (base p x) sp
    (all _ keep sp) (test p x) valid (later p x) (covers p x (by unfold x; omega))

/-- No natural-number advice and subsequent finite-range avoidance
procedure continuously solves the unrestricted diagonal on this family. -/
theorem obstruction (S : Advice Sparse Bounded) : False := by
  let P (a : ℕ) (z : Input) :=
    (∃ i ≥ a, z i = none) ∧ (Sparse z → ¬S.ok a z)
  have step (a : ℕ) (p : Input) (n : ℕ) :
      ∃ q m, n < m ∧ Match q p n ∧ ∀ z, Match z q m → P a z := by
    obtain ⟨q,here,sp,lost⟩ := lost_somewhere S a p n
    obtain ⟨i,hi,blank⟩ := sp a
    obtain ⟨l,hl⟩ := S.lost a q sp lost
    refine ⟨q,max (n+1) (max l (i+1)),by omega,here,fun z h =>
      ⟨⟨i,hi,(h i (by omega)).trans blank⟩,fun g => hl z g (h.cut (by omega)).view⟩⟩
  obtain ⟨z,_,hz⟩ := dense_meet P step (fun _ => none) 0
  have sp : Sparse z := fun n => (hz n).1
  obtain ⟨a,ha⟩ := S.exists_ok z sp
  exact (hz a).2 sp ha

end Sparse
end Diag

#print axioms Diag.infinite_classes
#print axioms Diag.Sparse.sparse_test
#print axioms Diag.Sparse.later
#print axioms Diag.Sparse.covers
#print axioms Diag.Sparse.lost_somewhere
#print axioms Diag.Sparse.obstruction
