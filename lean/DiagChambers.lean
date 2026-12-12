import DiagPanels

/-!
# Closed palettes on an open set of tables

Every marked component has an extra representative. All previously
fixed tuples persist on passing to a new hole by positive continuity.
-/
namespace Diag.Power
variable {m r s : ℕ}

theorem patch {α : Type} [Encodable α] (v : Table m) (n : ℕ) (Q : α → Table m → Prop)
    (cover : ∀ w, Match w v n → ∃ a, Q a w)
    (closed : ∀ a w, ¬Q a w → ∃ k, ∀ z, Match z w k → ¬Q a z) :
    ∃ a w k, n ≤ k ∧ Match w v n ∧ ∀ z, Match z w k → Q a z := by
  classical
  obtain ⟨a₀,_⟩ := cover v (Match.self _ _)
  letI : Inhabited α := ⟨a₀⟩
  let code (i : ℕ) : α := (Encodable.decode i).iget
  by_contra! bad
  let P (i : ℕ) (w : Table m) := Match w v n → ¬Q (code i) w
  have step (i : ℕ) (w : Table m) (k : ℕ) :
      ∃ z l, k < l ∧ Match z w k ∧ ∀ u, Match u z l → P i u := by
    by_cases inside : ∃ p, Match p v n ∧ Match p w k
    · obtain ⟨p,pv,pw⟩ := inside
      obtain ⟨z,eq,miss⟩ := bad (code i) p (max n k) (le_max_left _ _) pv
      obtain ⟨l,hl⟩ := closed _ _ miss
      exact ⟨z,max l (k+1),by omega,(eq.cut (le_max_right _ _)).trans pw,
        fun u hu _ => hl u (hu.cut (by omega))⟩
    exact ⟨w,k+1,by omega,Match.self _ _,fun u hu uv =>
      (inside ⟨u,uv,hu.cut (by omega)⟩).elim⟩
  obtain ⟨w,wv,all⟩ := dense_meet P step v n
  obtain ⟨a,qa⟩ := cover w wv
  exact all (Encodable.encode a) wv (by simpa [code] using qa)

variable (O : Oracles m r s)

theorem loses (h : Holes) {k : ℕ} (a : Fin k → ℕ) (i : Fin r)
    (v : Table m) (bad : ¬ Distinct (O.E (panel h v) i) a) :
    ∃ b, ∀ w, Match w v b → ¬Distinct (O.E (panel h w) i) a := by
  unfold Distinct at bad
  push_neg at bad
  obtain ⟨x,y,e,ne⟩ := bad
  obtain ⟨b,hb⟩ := O.positive _ (legal _ _) i _ _ e
  exact ⟨b,fun w eq d => ne (d x y (hb _ (legal _ _) (same _ eq)))⟩

theorem holds {h : Holes} {v : Table m} {n i x k : ℕ} (a : Fin k → ℕ) (u : Fin r)
    (e : h i = none) (wide : n ≤ x)
    (ok : ∀ w, Match w v n → Distinct (O.E (panel h w) u) a)
    (w : Table m) (wv : Match w v n) (hm : 2 ≤ m) :
    Distinct (O.E (panel (add h i x) w) u) a := by
  intro b c hit
  obtain ⟨t,ht⟩ := O.positive _ (legal _ _) u _ _ hit
  let j : Fin m := ⟨0,by omega⟩
  exact ok _ (inside wv i wide t j) b c
    (ht _ (legal _ _) (near (x:=x) w e t j le_rfl))

structure Chamber (d : ℕ) where
  h : Holes
  fresh : ∀ i ≥ d, h i = none
  v : Table m
  n : ℕ
  G : Finset (Fin r)
  card : G.card = d
  low : ∀ i, ∃ a : Fin m → ℕ, ∀ w, Match w v n → Distinct (O.E (panel h w) i) a
  high : ∀ i ∈ G, ∃ a : Fin (m+1) → ℕ, ∀ w, Match w v n → Distinct (O.E (panel h w) i) a

theorem start (hm : 2 ≤ m) : Nonempty (Chamber O 0) := by
  let v : Table m := fun _ => (0,⟨0,by omega⟩)
  let h : Holes := fun _ => none
  let Q (a : Fin r → Fin m → ℕ) (w : Table m) := ∀ i, Distinct (O.E (panel h w) i) (a i)
  have cover (w : Table m) (_ : Match w v 0) : ∃ a, Q a w := by
    choose a ha using O.many (panel h w) (legal _ _)
    exact ⟨a,ha⟩
  have closed (a w) (bad : ¬Q a w) : ∃ k, ∀ z, Match z w k → ¬Q a z := by
    obtain ⟨i,miss⟩ := not_forall.mp bad
    obtain ⟨k,hk⟩ := loses O h (a i) i w miss
    exact ⟨k,fun z eq ok => hk z eq (ok i)⟩
  obtain ⟨a,w,n,_,_,ok⟩ := patch v 0 Q cover closed
  exact ⟨⟨h,fun _ _ => rfl,w,n,∅,rfl,fun i => ⟨a i,fun z eq => ok z eq i⟩,
    fun _ mem => by simp at mem⟩⟩

end Diag.Power

#print axioms Diag.Power.patch
#print axioms Diag.Power.loses
#print axioms Diag.Power.holds
#print axioms Diag.Power.start
