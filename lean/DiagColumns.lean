import DiagSingleton

/-!
# Hiding a closed choice in the quotient

Use 0 as the base point. Only the winning column has any chance to
contribute a new class. The relation inside it is allowed to depend on
the winner. A diagonal reveals the column with a single evaluation at 0.
-/
namespace Diag.Column

def place (a x : ℕ) := Nat.pair a x + 1
def col (z : ℕ) := (z-1).unpair.1
def project (a z : ℕ) := if z ≠ 0 ∧ col z = a then (z-1).unpair.2 else 0

theorem back (a x : ℕ) : project a (place a x) = x := by
  simp [project,place,col]

theorem base (a : ℕ) : project a 0 = 0 := by simp [project]

def read (f : Labels) := col (f 0)
def restrict (f : Labels) : Labels := fun x => project (read f) (f (place (read f) x))

def Lift (a : ℕ) (E : Rel) : Rel := fun x y => E (project a x) (project a y)

theorem eqv {E : Rel} (e : Equivalence E) (a : ℕ) : Equivalence (Lift a E) :=
  ⟨fun _ => e.refl _,fun h => e.symm h,fun g h => e.trans g h⟩

theorem keep {E : Rel} {m : ℕ} {b : Fin m → ℕ} (d : Distinct E b) (a : ℕ) :
    Distinct (Lift a E) (place a ∘ b) := by
  intro i j h
  exact d i j (by simpa [Lift,back] using h)

theorem reveals {E : Rel} (e : Equivalence E) {a : ℕ} {f : Labels}
    (h : Diagonal (Lift a E) f) : read f = a := by
  by_contra ne
  apply h 0
  simp [Lift,project,show col (f 0) ≠ a from ne,e.refl]

theorem projects {E : Rel} (e : Equivalence E) {a : ℕ} {f : Labels}
    (h : Diagonal (Lift a E) f) : Diagonal E (restrict f) := by
  intro x hit
  apply h (place a x)
  rw [Lift,back]
  simpa only [restrict,reveals e h] using hit

theorem costs {k : ℕ} {f : Labels} (u : Uses k f) : Uses k (restrict f) := by
  obtain ⟨a,h⟩ := u
  refine ⟨project (read f) ∘ a,fun x => ?_⟩
  obtain ⟨j,hj⟩ := h (place (read f) x)
  exact ⟨j,congrArg (project (read f)) hj⟩

theorem tracks (f : Labels) (n : ℕ) :
    ∃ b, ∀ g, Match g f b → read g = read f ∧ Match (restrict g) (restrict f) n := by
  let S := (Finset.range n).sup (place (read f))
  refine ⟨S+1,fun g h => ?_⟩
  have same : read g = read f := congrArg col (h 0 (Nat.succ_pos S))
  refine ⟨same,fun i hi => ?_⟩
  have lt : place (read f) i < S+1 :=
    Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_range.mpr hi))
  rw [restrict,restrict,same,h _ lt]

variable {D : Input → Prop} (C : Closed D)

theorem zero_on_change {p : Input} (dp : D p) (x : ℕ) :
    ∃ n, ∀ q, D q → View q p n → C.winner q ≠ C.winner p →
      project (C.winner q) x = 0 := by
  by_cases eq : col x = C.winner p
  · exact ⟨0,fun q _ _ ne => if_neg (fun h => ne (h.2.symm.trans eq))⟩
  obtain ⟨n,hn⟩ := C.reject p dp _ eq
  exact ⟨n,fun q dq v _ => if_neg (fun h => hn q dq v h.2)⟩

theorem positive (E : Input → Rel) (e : ∀ p, D p → Equivalence (E p))
    (openAt : ∀ p, D p → ∀ i j, E p i j →
      ∃ n, ∀ q, D q → View q p n → C.winner q = C.winner p → E q i j)
    (p : Input) (dp : D p) (x y : ℕ) (h : Lift (C.winner p) (E p) x y) :
    ∃ n, ∀ q, D q → View q p n → Lift (C.winner q) (E q) x y := by
  obtain ⟨l,hl⟩ := zero_on_change C dp x
  obtain ⟨m,hm⟩ := zero_on_change C dp y
  obtain ⟨n,hn⟩ := openAt p dp _ _ h
  refine ⟨max n (max l m),fun q dq v => ?_⟩
  by_cases same : C.winner q = C.winner p
  · rw [same]
    exact hn q dq (v.cut (by omega)) same
  rw [Lift,hl q dq (v.cut (by omega)) same,hm q dq (v.cut (by omega)) same]
  exact (e q dq).refl 0

end Diag.Column

#print axioms Diag.Column.back
#print axioms Diag.Column.base
#print axioms Diag.Column.eqv
#print axioms Diag.Column.keep
#print axioms Diag.Column.reveals
#print axioms Diag.Column.projects
#print axioms Diag.Column.costs
#print axioms Diag.Column.tracks
#print axioms Diag.Column.zero_on_change
#print axioms Diag.Column.positive
