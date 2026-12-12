import DiagRegular
import Mathlib.Data.Fintype.EquivFin

/-!
# An oracle history for batches of simultaneous queries

A test transcript uses a single fresh transversal value for all new
coordinates at each round. Previously answered coordinates are replayed.
These tests are only a subfamily of the possible replies.
-/
namespace Diag
namespace Batch

structure Frame where
  E : Rel
  eqv : Equivalence E
  tr : Labels
  apart : ∀ i j, E (tr i) (tr j) → i = j

structure Past where
  depth : ℕ
  seen : Finset ℕ
  data : Labels
  choice : Labels

def empty : Past := ⟨0,∅,fun _ => 0,fun _ => 0⟩
def label (a : Labels) (s : Past) (j : ℕ) := a (Nat.pair s.depth j)

def update (a : Labels) (s : Past) (Q : Finset ℕ) (j : ℕ) : Past :=
  ⟨s.depth+1,s.seen ∪ Q,
    fun i => if i ∈ s.seen then s.data i else label a s j,
    fun d => if d = s.depth then j else s.choice d⟩

def Extends (s : Past) (f : Labels) := ∀ i ∈ s.seen, f i = s.data i
def restrict (Q : Finset ℕ) (f : Labels) : Labels :=
  fun i => if i ∈ Q then f i else 0

theorem old {s : Past} {a f : Labels} {Q : Finset ℕ} {j : ℕ}
    (e : Extends (update a s Q j) f) : Extends s f := by
  intro i hi
  have h := e i (show i ∈ s.seen ∪ Q from Finset.mem_union_left Q hi)
  simpa [update,hi] using h

theorem new {s : Past} {a f : Labels} {Q : Finset ℕ} {j : ℕ}
    (e : Extends (update a s Q j) f) :
    restrict Q f = restrict Q (update a s Q j).data := by
  funext i
  by_cases hi : i ∈ Q
  · have h := e i (show i ∈ s.seen ∪ Q from Finset.mem_union_right s.seen hi)
    simp only [restrict,h]
  simp [restrict,hi]

namespace Frame
variable (B : Frame)

def Legal (k : ℕ) (s : Past) :=
  s.depth ≤ k ∧ ∀ i ∈ s.seen, ¬B.E i (s.data i) ∧
    ∃ r < s.depth, s.data i = B.tr (Nat.pair r (s.choice r))

def Safe (s : Past) (Q : Finset ℕ) (j : ℕ) :=
  ∀ i ∈ Q, ¬B.E i (label B.tr s j)

theorem pad {k : ℕ} (hk : 2 ≤ k) {s : Past} (live : B.Legal k s) :
    ∃ f, Extends s f ∧ Diagonal B.E f ∧ Uses k f := by
  classical
  let a (i : Fin k) := B.tr (Nat.pair i (s.choice i))
  have pick (x : ℕ) : ∃ j, ¬ B.E x (a j) := by
    by_contra! fail
    have e := B.eqv.trans (B.eqv.symm (fail ⟨0,by omega⟩)) (fail ⟨1,by omega⟩)
    exact Nat.zero_ne_one (Nat.pair_eq_pair.mp (B.apart _ _ e)).1
  choose v hv using pick
  let f (i : ℕ) := if i ∈ s.seen then s.data i else a (v i)
  refine ⟨f,fun i hi => if_pos hi, fun i => ?_,a,fun i => ?_⟩
  · by_cases hi : i ∈ s.seen
    · simpa [f,hi] using (live.2 i hi).1
    simpa [f,hi] using hv i
  by_cases hi : i ∈ s.seen
  · obtain ⟨r,hr,eq⟩ := (live.2 i hi).2
    exact ⟨⟨r,lt_of_lt_of_le hr live.1⟩,(if_pos hi).trans eq⟩
  exact ⟨v i,if_neg hi⟩

theorem extend {k : ℕ} {s : Past} {Q : Finset ℕ} {j : ℕ}
    (live : B.Legal k s) (left : s.depth < k) (safe : B.Safe s Q j) :
    B.Legal k (update B.tr s Q j) := by
  refine ⟨left,fun i hi => ?_⟩
  change i ∈ s.seen ∪ Q at hi
  by_cases h : i ∈ s.seen
  · obtain ⟨ok,r,hr,eq⟩ := live.2 i h
    exact ⟨by simpa [update,h] using ok,r,by simp [update]; omega,
      by simpa [update,h,hr.ne] using eq⟩
  have g := (Finset.mem_union.mp hi).resolve_left h
  exact ⟨by simpa [update,h] using safe i g,s.depth,Nat.lt_succ_self _,by simp [update,h,label]⟩

theorem one_bad {s : Past} {i j l : ℕ}
    (h : B.E i (label B.tr s j)) (g : B.E i (label B.tr s l)) : j = l :=
  (Nat.pair_eq_pair.mp (B.apart _ _ (B.eqv.trans (B.eqv.symm h) g))).2

theorem often_safe (s : Past) (Q : Finset ℕ) : Often (B.Safe s Q) := by
  classical
  have threshold (i : ℕ) : ∃ b, ∀ j ≥ b, ¬ B.E i (label B.tr s j) := by
    by_cases h : ∃ j, B.E i (label B.tr s j)
    · obtain ⟨j,hj⟩ := h
      exact ⟨j+1,fun l le e => (show j ≠ l by omega) (B.one_bad hj e)⟩
    exact ⟨0,fun l _ e => h ⟨l,e⟩⟩
  choose b hb using threshold
  intro n
  exact ⟨max n (Q.sup b),le_max_left _ _,fun i hi => hb i _
    (le_trans (Finset.le_sup hi) (le_max_right _ _))⟩

theorem good_vote {s : Past} {Q : Finset ℕ}
    {v : Fin (Q.card+1) → ℕ} (inj : Function.Injective v) :
    ∃ i, B.Safe s Q (v i) := by
  classical
  by_contra fail
  have bad (i : Fin (Q.card+1)) : ∃ x : Q, B.E x (label B.tr s (v i)) := by
    by_contra! safe
    exact fail ⟨i,fun x hx => safe ⟨x,hx⟩⟩
  choose x hx using bad
  have h : Function.Injective x := by
    intro i j e
    apply inj
    apply B.one_bad (hx i)
    rw [e]
    exact hx j
  have k := Fintype.card_le_of_injective x h
  simp at k
  omega

end Frame
end Batch
end Diag

#print axioms Diag.Batch.old
#print axioms Diag.Batch.new
#print axioms Diag.Batch.Frame.pad
#print axioms Diag.Batch.Frame.extend
#print axioms Diag.Batch.Frame.one_bad
#print axioms Diag.Batch.Frame.often_safe
#print axioms Diag.Batch.Frame.good_vote
