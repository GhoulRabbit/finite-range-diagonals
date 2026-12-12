import DiagSync

/-!
# A class-count jump on a new hole

A previously marked row already has a large stable palette.
If all unmarked rows stay small at the limit, the synchronized
answers contradict continuity at a valid reply.
-/
namespace Diag.Power
variable {m r s : ℕ} (O : Oracles m r s) (hm : 2 ≤ m)
    (p : Input) (dp : Domain m s p) (q : ℕ → Fin m → Input)
    (dq : ∀ t j, Domain m s (q t j))
    (late : ∀ t j n, n ≤ t → View (q t j) p n)

include hm dp dq late in
theorem conflict (S : Solver O) (u : Fin s) (x : ℕ)
    (cover : ∀ y, ∃ j, ∀ t, Components (row (q t j) u) x y)
    (choices : ∀ i, ∃ c, Possible m (Allowed c (fun t j => O.E (q t j) i))) : False := by
  obtain ⟨c,f,hf⟩ := boards hm (fun i t j => O.E (q t j) i) choices
  let j₀ : Fin m := ⟨0,by omega⟩
  have valid : O.Reply p f := by
    intro i
    constructor
    · intro z hit
      obtain ⟨l,hl⟩ := O.positive p dp i z _ hit
      obtain ⟨t,ht,ok⟩ := hf (max l (Nat.pair i z+1))
      obtain ⟨g,e,hg⟩ := ok j₀
      apply (hg i).1 z
      rw [row,e _ (by omega)]
      exact hl _ (dq t j₀) (late t j₀ l (by omega))
    refine ⟨c i,fun z => ?_⟩
    obtain ⟨t,_,ok⟩ := hf (Nat.pair i z+1)
    obtain ⟨g,e,hg⟩ := ok j₀
    obtain ⟨l,hl⟩ := (hg i).2 z
    exact ⟨l,(e _ (Nat.lt_succ_self _)).symm.trans hl⟩
  obtain ⟨n,hn⟩ := S.cont u p f dp valid x
  obtain ⟨j,spoils⟩ := cover (S.out u p f x)
  obtain ⟨t,ht,ok⟩ := hf n
  obtain ⟨g,e,hg⟩ := ok j
  have vg : O.Reply (q t j) g := fun i => ⟨(hg i).1,c i,(hg i).2⟩
  apply S.correct u _ g (dq t j) vg x
  rw [hn _ g (dq t j) vg (late t j n ht) e]
  exact spoils t

include hm dp dq late in
theorem jump (S : Solver O) (u : Fin s) (x : ℕ)
    (cover : ∀ y, ∃ j, ∀ t, Components (row (q t j) u) x y)
    (G : Finset (Fin r))
    (low : ∀ i, ∃ a : Fin m → ℕ, Distinct (O.E p i) a ∧
      ∀ t j, Distinct (O.E (q t j) i) a)
    (high : ∀ i ∈ G, ∃ a : Fin (m+1) → ℕ, ∀ t j, Distinct (O.E (q t j) i) a) :
    ∃ i, i ∉ G ∧ ∃ a : Fin (m+1) → ℕ, Distinct (O.E p i) a := by
  by_contra bad
  apply conflict O hm p dp q dq late S u x cover
  intro i
  have eqv (t j) := O.eqv _ (dq t j) i
  by_cases mem : i ∈ G
  · obtain ⟨a,ha⟩ := high i mem
    exact ⟨a,large_sync a _ eqv ha⟩
  obtain ⟨a,d,ha⟩ := low i
  apply small_sync hm a _ eqv ha
  intro y
  have ex : ∃ l, O.E p i y (a l) := by
    by_contra! miss
    exact bad ⟨i,mem,Patch.extend_set (O.eqv p dp i) d y miss⟩
  obtain ⟨l,hl⟩ := ex
  obtain ⟨n,hn⟩ := O.positive p dp i y _ hl
  exact ⟨n,l,fun t ht j => hn _ (dq t j) (late t j n ht)⟩

end Diag.Power

#print axioms Diag.Power.conflict
#print axioms Diag.Power.jump
