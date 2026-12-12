import DiagLower
import DiagBoost
import DiagInfinite
import DiagSpeculation
import DiagPrograms
import DiagPowers

/-!
# The classification on positive families

The first inequality compares allowed ranges. The second checks
whether the input has all representatives that the target could need.
Beyond a fixed range cap, adding classes has no further effect.
-/
namespace Diag.Spec
variable {A B : Spec}

theorem direct (cap : A.cap.Covers B.cap) (le : ∀ i, B.needs i → A.needs i) :
    A.Reduces B := by
  intro D U
  let V : B.Instance D := ⟨U.E,U.eqv,fun p h i hi =>
    U.enough p h i (le i hi),U.positive⟩
  refine ⟨V,fun _ f => f,?_,fun _ _ _ h => ⟨h.1,Cap.relax cap h.2⟩⟩
  exact fun _ _ _ _ x => ⟨x+1,fun _ _ _ _ _ same => same x (Nat.lt_succ_self _)⟩

theorem promote (cap : A.cap.Covers B.cap) {m : ℕ} {hm : 2 ≤ m+1}
    (b : B.cap = .fixed (m+1) hm) (room : A.needs (m+1)) : A.Reduces B := by
  intro D U
  let W := U.wide room
  let V : B.Instance D := {
    E := W.lifted
    eqv := fun p _ => Column.eqv (Universal.family.eqv (W.array p)) _
    enough := fun p _ i _ => W.large p i
    positive := W.positive_lifted }
  have size {p f} (h : V.Sol p f) : Uses (m+1) f := by
    have u := h.2
    rw [b] at u
    exact u
  refine ⟨V,fun _ f => Wide.extract m f,?_,?_⟩
  · intro p f _ h x
    obtain ⟨n,hn⟩ := Wide.extract_open (size h) x
    exact ⟨n,fun _ g _ _ _ same => hn g same⟩
  intro p f dp h
  have ans := W.recovers dp h.1 (size h)
  exact ⟨ans.1,Cap.relax cap (by rw [b]; exact ans.2)⟩

theorem sufficiency (h : A.Fits B) : A.Reduces B := by
  cases b : B.cap with
  | free | finite =>
    exact direct h.1 (fun i hi => h.2 i hi (by rw [b]; trivial))
  | fixed k hk =>
    by_cases small : B.needs k
    · have room := h.2 k small (by rw [b]; exact le_rfl)
      cases k with
      | zero => omega
      | succ t => exact promote h.1 b room
    apply direct h.1
    intro i hi
    have lt : i < k := lt_of_not_ge (fun ge => small (cut hi ge))
    exact h.2 i hi (by rw [b]; exact lt.le)

theorem classification (A B : Spec) : A.Reduces B ↔ A.Fits B :=
  ⟨necessity,sufficiency⟩

end Diag.Spec

#print axioms Diag.Spec.direct
#print axioms Diag.Spec.promote
#print axioms Diag.Spec.sufficiency
#print axioms Diag.Spec.classification
