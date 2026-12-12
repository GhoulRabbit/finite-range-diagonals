import DiagBatch

/-!
# A finite certificate removes the oracle

The tree may stall on illegal histories. A certificate uses strictly
more distinct children than the number of questions at a node. No test
of the equivalence relation occurs in the certificate predicate.
-/
namespace Diag.Batch

inductive Tree
  | stop (value : Option ℕ)
  | ask (Q : Finset ℕ) (next : Labels → Tree)

namespace Tree

def run : Tree → Labels → ℕ → Option ℕ
  | .stop v, _, _ => v
  | .ask _ _, _, 0 => none
  | .ask Q c, f, r+1 => run (c (restrict Q f)) f r

def Cert (a : Labels) : Tree → Past → ℕ → Prop
  | .stop v, _, y => v = some y
  | .ask Q c, s, y =>
    ∃ v : Fin (Q.card+1) → ℕ, Function.Injective v ∧
      ∀ i, Cert a (c (restrict Q (update a s Q (v i)).data)) (update a s Q (v i)) y

def Solves (T : Tree) (B : Frame) (k r : ℕ) (P : ℕ → Prop) (s : Past) :=
  ∀ f, Extends s f → Diagonal B.E f → Uses k f →
    ∃ y, T.run f (k-s.depth) = some y ∧ y ≤ r ∧ P y

theorem many {P : ℕ → Prop} (h : Often P) (n : ℕ) :
    ∃ v : Fin n → ℕ, Function.Injective v ∧ ∀ i, P (v i) := by
  choose w ge ok using h
  let a : ℕ → ℕ := Nat.rec (w 0) fun _ j => w (j+1)
  have inc : StrictMono a :=
    strictMono_nat_of_lt_succ fun i => lt_of_lt_of_le (Nat.lt_succ_self _) (ge (a i+1))
  have ha (i : ℕ) : P (a i) := by
    cases i with
    | zero => exact ok 0
    | succ i => exact ok (a i+1)
  exact ⟨fun i => a i,fun _ _ eq => Fin.ext (inc.injective eq),fun i => ha i⟩

theorem votes (T : Tree) (B : Frame) (k r : ℕ) (hk : 2 ≤ k) (P : ℕ → Prop)
    (s : Past) (live : B.Legal k s) (ok : T.Solves B k r P s) :
    (∃ y ≤ r, T.Cert B.tr s y) ∧ (∀ y, T.Cert B.tr s y → y ≤ r ∧ P y) := by
  classical
  induction T generalizing s with
  | stop v =>
    obtain ⟨f,hf,d,u⟩ := B.pad hk live
    obtain ⟨y,e,h,p⟩ := ok f hf d u
    have eq : v = some y := by simpa [run] using e
    refine ⟨⟨y,h,eq⟩,fun z hz => ?_⟩
    rw [show z = y from Option.some.inj ((show v = some z from hz).symm.trans eq)]
    exact ⟨h,p⟩
  | ask Q c ih =>
    have left : s.depth < k := by
      by_contra! h
      obtain ⟨f,hf,d,u⟩ := B.pad hk live
      obtain ⟨_,e,_⟩ := ok f hf d u
      rw [Nat.sub_eq_zero_of_le h,run] at e
      contradiction
    let child (j : ℕ) := update B.tr s Q j
    let ans (j : ℕ) := restrict Q (child j).data
    have sub (j : ℕ) :
        (c (ans j)).Solves B k r P (child j) := by
      intro g e d u
      obtain ⟨y,hy,hp⟩ := ok g (old e) d u
      have cut : k-s.depth = (k-(child j).depth)+1 := by simp only [child,update]; omega
      rw [cut,run,new e] at hy
      exact ⟨y,hy,hp⟩
    have branch (j : ℕ) (safe : B.Safe s Q j) :=
      ih (ans j) (child j) (B.extend live left safe) (sub j)
    constructor
    · have pick (j : ℕ) :
          ∃ y ≤ r, B.Safe s Q j → (c (ans j)).Cert B.tr (child j) y := by
        by_cases h : B.Safe s Q j
        · obtain ⟨y,hy,v⟩ := (branch j h).1
          exact ⟨y,hy,fun _ => v⟩
        exact ⟨0,Nat.zero_le _,fun g => (h g).elim⟩
      choose y bound evidence using pick
      obtain ⟨z,hz,frequent⟩ := often_colour (B.often_safe s Q) y r bound
      obtain ⟨v,inj,good⟩ := many frequent (Q.card+1)
      refine ⟨z,hz,?_⟩
      rw [Cert]
      refine ⟨v,inj,fun i => ?_⟩
      have e := evidence (v i) (good i).1
      rw [(good i).2] at e
      exact e
    · intro y cert
      rw [Cert] at cert
      obtain ⟨v,inj,ch⟩ := cert
      obtain ⟨i,hi⟩ := B.good_vote (s:=s) inj
      exact (branch (v i) hi).2 y (ch i)

theorem eliminate (T : Tree) (B : Frame) (k r : ℕ) (hk : 2 ≤ k) (P : ℕ → Prop)
    (ok : ∀ f, Diagonal B.E f → Uses k f →
      ∃ y, T.run f k = some y ∧ y ≤ r ∧ P y) :
    (∃ y ≤ r, T.Cert B.tr empty y) ∧
    (∀ y, T.Cert B.tr empty y → y ≤ r ∧ P y) := by
  apply votes T B k r hk P
  · exact ⟨Nat.zero_le _,fun i hi => by simp [empty] at hi⟩
  exact fun f _ => ok f

end Tree
end Diag.Batch

#print axioms Diag.Batch.Tree.many
#print axioms Diag.Batch.Tree.votes
#print axioms Diag.Batch.Tree.eliminate
