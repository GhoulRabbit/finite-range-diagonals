import DiagSingleton

/-!
# Finite products of the two-count test

An input interleaves rows. Each row is a graph with m or m+1 components.
A panel fixes the positions of the current holes. All other non-roots
carry an arbitrary delayed assignment to a root.
-/
namespace Diag.Power

def row {α : Type} (p : ℕ → α) (i : ℕ) := fun x => p (Nat.pair i x)
def Domain (m s : ℕ) (p : Input) := ∀ i : Fin s, Counts m (row p i)

abbrev Holes := ℕ → Option ℕ

def panel {m : ℕ} (h : Holes) (v : Table m) : Input := fun n =>
  if n.unpair.2 < m ∨ h n.unpair.1 = some n.unpair.2 then none
  else some ((v n).1,(v n).2.val)

def add (h : Holes) (i x : ℕ) : Holes :=
  fun j => if j = i then some x else h j

def fill {m : ℕ} (v : Table m) (i x t : ℕ) (j : Fin m) : Table m :=
  fun k => if k = Nat.pair i x then (t,j) else v k

variable {m r s : ℕ} {h : Holes} {v w : Table m} {i x n : ℕ}

theorem panel_row (h : Holes) (v : Table m) (i x : ℕ) :
    row (panel h v) i x = if x < m ∨ h i = some x then none
      else some (((row v i) x).1,((row v i) x).2.val) := by
  simp [panel,row]

theorem no_hole (v : Table m) (e : h i = none) :
    row (panel h v) i = Counts.full (row v i) := by
  funext x
  simp [panel_row,Counts.full,e]

theorem legal (h : Holes) (v : Table m) : Domain m s (panel h v) := by
  intro j
  cases e : h j with
  | none => rw [no_hole v e]; exact .inl (Counts.count_full _)
  | some y =>
    by_cases big : m ≤ y
    · have same : row (panel h v) j = Counts.hole (row v j) y := by
        funext z
        by_cases f : z = y
        · simp [f,panel_row,e,Counts.hole]
        simp [f,Ne.symm f,panel_row,e,Counts.hole,Counts.full]
      rw [same]
      exact .inr (Counts.count_hole _ _ big)
    have same : row (panel h v) j = Counts.full (row v j) := by
      funext z
      by_cases f : z = y
      · simp [f,panel_row,e,Counts.full,not_le.mp big]
      simp [Ne.symm f,panel_row,e,Counts.full]
    rw [same]
    exact .inl (Counts.count_full _)

theorem same (h : Holes) (a : Match w v n) :
    View (panel h w) (panel h v) n := by
  apply Match.view
  intro k hk
  simp only [panel,a k hk]

theorem inside (a : Match w v n) (i : ℕ) (wide : n ≤ x) (t : ℕ) (j : Fin m) :
    Match (fill w i x t j) v n := by
  intro k hk
  have lt := lt_of_lt_of_le (lt_of_lt_of_le hk wide) (Nat.right_le_pair i x)
  rw [fill,if_neg lt.ne,a k hk]

theorem near (w : Table m) (e : h i = none) (t : ℕ) (j : Fin m) (small : n ≤ t) :
    View (panel h (fill w i x t j)) (panel (add h i x) w) n := by
  intro k _
  rcases lt_or_ge k.unpair.2 m with lt|ge
  · simp [panel,lt]
  by_cases a : k.unpair.1 = i
  · by_cases b : k.unpair.2 = x
    · have eq := Nat.pair_unpair' (Prod.ext a b)
      simp [panel,fill,add,a,b,e,eq,showAt,small]
    have ne : k ≠ Nat.pair i x := by
      intro eq
      subst k
      simp at b
    simp [panel,add,fill,a,ne,Ne.symm b,e]
  have ne : k ≠ Nat.pair i x := by
    intro eq
    subst k
    simp at a
  simp [panel,add,fill,a,ne]

theorem spoil (w : Table m) (e : h i = none) (hx : m ≤ x)
    (hm : 2 ≤ m) (y : ℕ) : ∃ j : Fin m, ∀ t,
      Components (row (panel h (fill w i x t j)) i) x y := by
  have hit (j : Fin m) (t : ℕ) :
      Components (row (panel h (fill w i x t j)) i) x j.val :=
    Relation.EqvGen.rel _ _ ⟨t,by simp [panel_row,e,row,fill,panel,not_lt.mpr hx]⟩
  by_cases lt : y < m
  · exact ⟨⟨y,lt⟩,fun t => hit _ t⟩
  by_cases eq : y = x
  · subst y
    exact ⟨⟨0,by omega⟩,fun _ => Relation.EqvGen.refl _⟩
  let j := (w (Nat.pair i y)).2
  refine ⟨j,fun t => Relation.EqvGen.trans _ _ _ (hit j t)
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨(w (Nat.pair i y)).1,?_⟩))⟩
  have ne : Nat.pair i y ≠ Nat.pair i x :=
    fun eq' => eq (congrArg Prod.snd (show (i,y) = (i,x) from
      by simpa only [Nat.unpair_pair] using congrArg Nat.unpair eq'))
  simp [panel,row,fill,e,lt,ne,j]

/-- We allow the oracle relations to be entirely different on each input. -/
structure Oracles (m r s : ℕ) where
  E : Input → Fin r → Rel
  eqv : ∀ p, Domain m s p → ∀ i, Equivalence (E p i)
  many : ∀ p, Domain m s p → ∀ i, ∃ a : Fin m → ℕ, Distinct (E p i) a
  positive : ∀ p, Domain m s p → ∀ i x y, E p i x y →
    ∃ n, ∀ q, Domain m s q → View q p n → E q i x y

def Oracles.Reply (O : Oracles m r s) (p : Input) (f : Labels) :=
  ∀ i : Fin r, Diagonal (O.E p i) (row f i) ∧ Uses (m+1) (row f i)

structure Solver (O : Oracles m r s) where
  out : Fin s → Input → Labels → Labels
  cont : ∀ i, Tracks (Domain m s) O.Reply (out i)
  correct : ∀ (i : Fin s) p f, Domain m s p → O.Reply p f →
    Diagonal (Components (row p i)) (out i p f)

end Diag.Power

#print axioms Diag.Power.panel_row
#print axioms Diag.Power.no_hole
#print axioms Diag.Power.legal
#print axioms Diag.Power.same
#print axioms Diag.Power.inside
#print axioms Diag.Power.near
#print axioms Diag.Power.spoil
