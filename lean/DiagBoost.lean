import DiagColumns
import DiagRepeat

/-!
# Promoting an oracle input to infinitely many classes

On the surviving column use the universal graph on the exclusion array
for the selected tuple. The array itself may change discontinuously.
The lifted positive diagram is continuous, as proved below.
-/
namespace Diag.Wide
noncomputable section
variable {D : Input → Prop} {m : ℕ} (A : Wide D (m+1))

def options : Closed D := ⟨A.Good,A.choose,A.lost⟩
def number (p : Input) := (A.options.winner p).unpair.1

theorem good_number (p : Input) (dp : D p) : A.Good (A.number p) p :=
  (A.options.wins p dp).1

def array (p : Input) : Input := by
  classical
  exact fun x => if h : ∃ i, A.Ban (A.number p) p x i then some (0,h.choose) else none

theorem signals {p : Input} (dp : D p) (x y : ℕ) :
    Forbid (A.array p) x y ↔ A.Ban (A.number p) p x y := by
  classical
  by_cases h : ∃ i, A.Ban (A.number p) p x i
  · have atx : A.array p x = some (0,h.choose) := dif_pos h
    have e : Forbid (A.array p) x h.choose := ⟨0,atx⟩
    constructor
    · intro f
      rw [Forbid.unique f e]
      exact h.choose_spec
    intro b
    rw [A.unique _ _ dp (A.good_number p dp) x y h.choose b h.choose_spec]
    exact e
  have atx : A.array p x = none := dif_neg h
  exact ⟨fun ⟨_,bad⟩ => (by rw [atx] at bad; contradiction),
    fun b => (h ⟨y,b⟩).elim⟩

theorem persist {p : Input} (dp : D p) {x y : ℕ} (h : Forbid (A.array p) x y) :
    ∃ n, ∀ q, D q → View q p n → A.options.winner q = A.options.winner p →
      Forbid (A.array q) x y := by
  have b := (A.signals dp x y).mp h
  obtain ⟨n,hn⟩ := A.positive p dp _ _ b.2
  refine ⟨n,fun q dq v same => (A.signals dq x y).mpr ?_⟩
  rw [show A.number q = A.number p by rw [number,number,same]]
  exact ⟨b.1,hn q dq v⟩

theorem graph_open (p : Input) (dp : D p) (i j : ℕ)
    (e : Universal.Model (A.array p) i j) :
    ∃ n, ∀ q, D q → View q p n → A.options.winner q = A.options.winner p →
      Universal.Model (A.array q) i j := by
  induction e with
  | rel x y h =>
    cases h with
    | raw n v g =>
      obtain ⟨l,hl⟩ := A.persist dp g
      exact ⟨l,fun q dq h eq => Relation.EqvGen.rel _ _ (.raw n _ (hl q dq h eq))⟩
    | listed L n u hu g =>
      obtain ⟨l,hl⟩ := A.persist dp g
      exact ⟨l,fun q dq h eq =>
        Relation.EqvGen.rel _ _ (.listed L n u hu (hl q dq h eq))⟩
  | refl x => exact ⟨0,fun _ _ _ _ => Relation.EqvGen.refl x⟩
  | symm x y _ ih =>
    obtain ⟨l,hl⟩ := ih
    exact ⟨l,fun q dq h eq => Relation.EqvGen.symm x y (hl q dq h eq)⟩
  | trans x y z _ _ ih jh =>
    obtain ⟨l,hl⟩ := ih
    obtain ⟨k,hk⟩ := jh
    exact ⟨max l k,fun q dq h eq => Relation.EqvGen.trans x y z
      (hl q dq (h.cut (le_max_left _ _)) eq) (hk q dq (h.cut (le_max_right _ _)) eq)⟩

def lifted (p : Input) :=
  Column.Lift (A.options.winner p) (Universal.Model (A.array p))

theorem positive_lifted (p : Input) (dp : D p) (x y : ℕ) (h : A.lifted p x y) :
    ∃ n, ∀ q, D q → View q p n → A.lifted q x y :=
  Column.positive A.options (fun q => Universal.Model (A.array q))
    (fun q _ => Universal.family.eqv (A.array q)) A.graph_open p dp x y h

theorem large (p : Input) (k : ℕ) :
    ∃ a : Fin k → ℕ, Distinct (A.lifted p) a :=
  ⟨_,Column.keep (b:=fun i : Fin k => Universal.even i)
    (fun i j e => Fin.ext (Universal.transversal (A.array p) i j e)) _⟩

def extract (m : ℕ) (f : Labels) : Labels :=
  pick m (Column.read f).unpair.1 ∘ Universal.answer (Column.restrict f)

theorem recovers {p : Input} (dp : D p) {f : Labels} (h : Diagonal (A.lifted p) f)
    (u : Uses (m+1) f) : A.Walker p (extract m f) := by
  have e := Universal.family.eqv (A.array p)
  have g := Column.projects e h
  have v := Universal.bounded_decode g (Column.costs u)
  rw [extract,Column.reveals e h]
  exact A.replay (A.number p) p _ v.1 (fun x b => v.2.1 x ((A.signals dp _ _).mpr b))

theorem extract_open {m : ℕ} {f : Labels} (u : Uses (m+1) f) (x : ℕ) :
    ∃ n, ∀ g, Match g f n → extract m g x = extract m f x := by
  obtain ⟨l,hl⟩ := Universal.continuous_at (Column.costs u) x
  obtain ⟨n,hn⟩ := Column.tracks f l
  refine ⟨n,fun g h => ?_⟩
  obtain ⟨same,agree⟩ := hn g h
  simp only [extract,Function.comp_apply,same,hl _ agree]

end
end Diag.Wide

#print axioms Diag.Wide.good_number
#print axioms Diag.Wide.signals
#print axioms Diag.Wide.persist
#print axioms Diag.Wide.graph_open
#print axioms Diag.Wide.positive_lifted
#print axioms Diag.Wide.large
#print axioms Diag.Wide.recovers
#print axioms Diag.Wide.extract_open
