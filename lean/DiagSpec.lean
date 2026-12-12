import DiagApply
import DiagFloors

/-!
# Problems on positive diagrams

An instance on D is any family of equivalence relations on D whose
positive facts are open. A reduction works for every such family and is
continuous on legal pairs of names. Taking the family of all names gives
the usual continuous reduction, via the positive representation.
-/
namespace Diag

inductive Cap
  | fixed (k : ℕ) (h : 2 ≤ k)
  | finite
  | free

namespace Cap

def accepts : Cap → Labels → Prop
  | .fixed k _, f => Uses k f
  | .finite, f => ∃ k, Uses k f
  | .free, _ => True

def admits : Cap → ℕ → Prop
  | .fixed k _, i => i ≤ k
  | .finite, _ => True
  | .free, _ => True

def Covers (a b : Cap) :=
  (b = .free → a = .free) ∧ ∀ i, b.admits i → a.admits i

theorem grant {a : Cap} {f : Labels} {i : ℕ} (allow : a.admits i)
    (u : Uses i f) : a.accepts f := by
  cases a with
  | fixed _ _ => exact uses_mono u allow
  | finite => exact ⟨i,u⟩
  | free => trivial

theorem relax {a b : Cap} (h : a.Covers b) {f : Labels} (u : b.accepts f) :
    a.accepts f := by
  cases b with
  | fixed i hi => exact grant (h.2 i le_rfl) u
  | finite =>
    obtain ⟨i,hi⟩ := u
    exact grant (h.2 i trivial) hi
  | free => rw [h.1 rfl]; trivial

theorem cut {b : Cap} {i k : ℕ} (h : b.admits i) (le : k ≤ i) :
    b.admits k := by
  cases b with
  | fixed _ _ => exact le_trans le h
  | finite | free => trivial

theorem finite_of_ne {b : Cap} (h : b ≠ .free) {f : Labels} (u : b.accepts f) :
    ∃ k, Uses k f := by
  cases b with
  | fixed k _ => exact ⟨k,u⟩
  | finite => exact u
  | free => contradiction

end Cap

structure Spec where
  floor : Option ℕ
  valid : ∀ m, floor = some m → 2 ≤ m
  cap : Cap

namespace Spec

def needs (A : Spec) (i : ℕ) := ∀ m, A.floor = some m → i ≤ m

def Has (A : Spec) (E : Rel) :=
  ∀ i, A.needs i → ∃ a : Fin i → ℕ, Distinct E a

structure Instance (A : Spec) (D : Input → Prop) where
  E : Input → Rel
  eqv : ∀ p, D p → Equivalence (E p)
  enough : ∀ p, D p → A.Has (E p)
  positive : ∀ p, D p → ∀ x y, E p x y → ∃ n, ∀ q, D q → View q p n → E q x y

variable {A B : Spec} {D : Input → Prop}

def Instance.Sol (U : A.Instance D) (p : Input) (f : Labels) :=
  Diagonal (U.E p) f ∧ A.cap.accepts f

def Reduces (A B : Spec) :=
  ∀ D, ∀ U : A.Instance D, ∃ V : B.Instance D, ∃ out : Input → Labels → Labels,
    Tracks D V.Sol out ∧ ∀ p f, D p → V.Sol p f → U.Sol p (out p f)

/-- The right-hand instance cannot require a new relevant representative. -/
def Fits (A B : Spec) :=
  A.cap.Covers B.cap ∧ ∀ i, B.needs i → B.cap.admits i → A.needs i

theorem two (A : Spec) : A.needs 2 := A.valid

theorem cut (h : A.needs i) (le : k ≤ i) : A.needs k :=
  fun m e => le_trans le (h m e)

theorem shorter {E : Rel} {a : Fin m → ℕ} (h : Distinct E a) (le : i ≤ m) :
    ∃ b : Fin i → ℕ, Distinct E b :=
  ⟨fun j => a (j.castLE le),fun _ _ h' => Fin.ext (congrArg (fun z : Fin m => z.val) (h _ _ h'))⟩

def Instance.family (U : A.Instance (fun _ => True)) : Family where
  E := U.E
  eqv := fun p => U.eqv p trivial
  apart := by
    intro p
    obtain ⟨a,d⟩ := U.enough p trivial 2 A.two
    exact ⟨a 0,a 1,fun h => (by decide : (0 : Fin 2) ≠ 1) (d 0 1 h)⟩
  positive := by
    intro p i j h
    obtain ⟨n,hn⟩ := U.positive p trivial i j h
    exact ⟨n,fun q v => hn q trivial v⟩

def Instance.wide (U : A.Instance D) {i : ℕ} (h : A.needs i) : Wide D i :=
  ⟨U.E,U.eqv,fun p dp => U.enough p dp i h,U.positive⟩

def hard (A : Spec) : A.Instance (fun _ => True) where
  E := Universal.Model
  eqv := fun p _ => Universal.family.eqv p
  enough := fun p _ i _ => ⟨fun j => Universal.even j,fun j k h =>
    Fin.ext (Universal.transversal p j k h)⟩
  positive := by
    intro p _ i j h
    obtain ⟨n,hn⟩ := Universal.positive p h
    exact ⟨n,fun q _ v => hn q v⟩

def narrow (A : Spec) {m : ℕ} (eq : A.floor = some m) :
    A.Instance (Counts m) where
  E := Components
  eqv := fun p _ => Relation.EqvGen.is_equivalence (Forbid p)
  enough := by
    intro p dp i hi
    have le := hi m eq
    rcases dp with ⟨_,d,_⟩ | ⟨_,d,_⟩
    · exact shorter d le
    exact shorter d (by omega)
  positive := by
    intro p _ i j h
    obtain ⟨n,hn⟩ := components_open p h
    exact ⟨n,fun q _ v => hn q v⟩

end Spec
end Diag

#print axioms Diag.Cap.grant
#print axioms Diag.Cap.relax
#print axioms Diag.Cap.cut
#print axioms Diag.Cap.finite_of_ne
#print axioms Diag.Spec.two
#print axioms Diag.Spec.cut
#print axioms Diag.Spec.shorter
