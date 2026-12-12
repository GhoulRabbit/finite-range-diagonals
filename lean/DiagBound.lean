import DiagRegular

/-!
# Local boundedness on a product of variable fibres

We fuse both streams. At stage b a bad neighbourhood, if dense, forces
a value at least b. The same stage decides the b-th pair of the diagram
in the auxiliary topology. This ensures regularity even at the limit.
-/
namespace Diag
namespace Family
variable (A : Family)

abbrev Free (A : Family) (p : Input) (f : Labels) := Diagonal (A.E p) f

structure State (A : Family) where
  p : Input
  f : Labels
  reg : A.Regular p
  legal : A.Free p f

theorem bounded_patch (out : Input → Labels → Labels)
    (cont : Tracks (fun _ => True) A.Free out)
    (finite : ∀ p f, A.Free p f → ∃ b, ∀ i, out p f i < b) :
    ∃ (s : A.State) (n b : ℕ), ∀ u : A.State, Match u.p s.p n →
      Match u.f s.f n → ∀ i, out u.p u.f i < b := by
  classical
  by_contra! bad
  obtain ⟨p,_,reg⟩ := A.regular_near (fun _ => none) 0
  obtain ⟨f,hf⟩ := A.possible p
  let initial : A.State := ⟨p,f,reg,hf⟩
  let X (b : ℕ) := (Nat.unpair b).1
  let Y (b : ℕ) := (Nat.unpair b).2
  have step (b : ℕ) (s : A.State) (n : ℕ) :
      ∃ u : A.State, ∃ m, n < m ∧ Match u.p s.p n ∧ Match u.f s.f n ∧
        (∀ q, Match q u.p m → (A.E q (X b) (Y b) ↔ A.E u.p (X b) (Y b))) ∧
        ∀ q g, A.Free q g → Match q u.p m → Match g u.f m → ∃ i, b ≤ out q g i := by
    obtain ⟨u,hu,hv,i,hi⟩ := bad s n b
    obtain ⟨k,hk⟩ := u.reg (X b) (Y b)
    obtain ⟨l,hl⟩ := cont u.p u.f trivial u.legal i
    refine ⟨u,max (n+1) (max k l),by omega,hu,hv,fun q h => hk q (h.cut (by omega)),
      fun q g ok a c => ⟨i,?_⟩⟩
    rw [hl q g trivial ok (a.cut (by omega)).view (c.cut (by omega))]
    exact hi
  choose u m larger same same' decideAt force using step
  let chain : ℕ → A.State × ℕ :=
    Nat.rec (initial,0) fun i a => (u i a.1 a.2,m i a.1 a.2)
  let T (i : ℕ) := (chain i).1
  let N (i : ℕ) := (chain i).2
  have lt (i : ℕ) : N i < N (i+1) := larger i (T i) (N i)
  obtain ⟨z,hz⟩ := fuse (fun i => (T i).p) N lt (fun i => same i (T i) (N i))
  obtain ⟨y,hy⟩ := fuse (fun i => (T i).f) N lt (fun i => same' i (T i) (N i))
  have good : A.Regular z := by
    intro i j
    let b := Nat.pair i j
    have d : ∀ q, Match q (T (b+1)).p (N (b+1)) →
        (A.E q i j ↔ A.E (T (b+1)).p i j) := by
      have h := decideAt b (T b) (N b)
      simp only [X,Y,show Nat.unpair b = (i,j) from Nat.unpair_pair i j] at h
      exact h
    exact ⟨N (b+1),fun q a => (d q (a.trans (hz (b+1)))).trans (d z (hz (b+1))).symm⟩
  have ok : A.Free z y := by
    intro i e
    obtain ⟨l,hl⟩ := good i (y i)
    let t := max l (i+1)
    have le : t ≤ N t := (strictMono_nat_of_lt_succ lt).id_le _
    have il : i < N t := lt_of_lt_of_le (by unfold t; omega) le
    have a : l ≤ N t := le_trans (le_max_left _ _) le
    have h := (hl _ ((hz t).symm.cut a)).mpr e
    exact (T t).legal i (by rw [← hy t i il]; exact h)
  obtain ⟨b,hb⟩ := finite z y ok
  obtain ⟨i,hi⟩ := force b (T b) (N b) z y ok (hz (b+1)) (hy (b+1))
  exact (not_le.mpr (hb i)) hi

end Family
end Diag

#print axioms Diag.Family.bounded_patch
