import DiagPrefix

/-!
# Delayed announcements and common replies

A signal either remains blank or announces one value at a specified time.
The ordinary name reveals only events seen by that time. The auxiliary
topology used for category arguments fixes whole signals at finitely many
coordinates, including their possible permanent silence.
-/
namespace Diag

abbrev Signal := Option (ℕ × ℕ)
abbrev Input := ℕ → Signal

def showAt (n : ℕ) (v : Signal) : Signal :=
  v.filter fun p => decide (p.1 < n)
def View (p q : Input) (n : ℕ) : Prop :=
  ∀ i < n, showAt n (p i) = showAt n (q i)
def Forbid (p : Input) (i v : ℕ) := ∃ s, p i = some (s,v)
def Avoid (p : Input) (h : Labels) := ∀ i, ¬Forbid p i (h i)
def Prompt (p : Input) (x t j : ℕ) : Input :=
  fun i => if i = x then some (t,j) else p i

theorem Forbid.unique {p : Input} {i a b : ℕ} (h : Forbid p i a)
    (g : Forbid p i b) : a = b := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := g
  exact (Prod.mk.inj (Option.some.inj (hs.symm.trans ht))).2

theorem Match.view {p q : Input} {n : ℕ} (h : Match p q n) : View p q n :=
  fun i hi => congrArg (showAt n) (h i hi)

theorem prompt_blank {p : Input} {x t j n : ℕ} (hx : p x = none) (ht : n ≤ t) :
    View (Prompt p x t j) p n := by
  intro i _
  by_cases h : i = x
  · subst i
    simp [Prompt,showAt,hx,ht]
  simp [Prompt,h]

theorem prompt_match {p : Input} {x t j n : ℕ} (hx : n ≤ x) :
    Match (Prompt p x t j) p n :=
  fun i hi => if_neg (show i ≠ x by omega)

theorem prompt_forbid (p : Input) (x t j : ℕ) : Forbid (Prompt p x t j) x j :=
  ⟨t,by simp [Prompt]⟩

/-- Local continuity, required only where the procedure has a legal input.
The domain restriction is kept separate from the response predicate. -/
def Tracks (D : Input → Prop) (R : Input → Labels → Prop)
    (out : Input → Labels → Labels) :=
  ∀ p f, D p → R p f → ∀ x, ∃ n, ∀ q g, D q → R q g →
    View q p n → Match g f n → out q g x = out p f x

/-- Each finite observation receives the same reply for all the tests at
that stage. Every proposed value is spoiled by at least one of the tests. -/
theorem clash {k : ℕ} {p : Input} {x : ℕ}
    {D : Input → Prop} {R : Input → Labels → Prop}
    {out : Input → Labels → Labels} (continuous : Tracks D R out)
    (here : D p)
    (q : ℕ → Fin k → Input) (g : ℕ → Labels)
    (near : ∀ t j n, n ≤ t → View (q t j) p n)
    (legal : ∀ t j, D (q t j) ∧ R (q t j) (g t))
    (cluster : ∃ f, Acc g f ∧ R p f)
    (spoil : ∀ y, ∃ j : Fin k, ∃ l, ∀ t ≥ l, out (q t j) (g t) x ≠ y) : False := by
  obtain ⟨f,acc,hf⟩ := cluster
  obtain ⟨m,hm⟩ := continuous p f here hf x
  obtain ⟨j,l,hl⟩ := spoil (out p f x)
  obtain ⟨t,ht,same⟩ := acc (max (max l m) k)
  exact hl t (by omega) (hm (q t j) (g t) (legal t j).1 (legal t j).2
    (near t j m (by omega)) (same.cut (by omega)))

/-- Finite sets of output labels, measured by the number of actual
values rather than their numerical magnitudes. -/
def Uses (k : ℕ) (f : Labels) : Prop :=
  ∃ a : Fin k → ℕ, ∀ x, ∃ j, f x = a j

theorem Uses.bound {k : ℕ} {f : Labels} (h : Uses k f) :
    ∃ b, ∀ i, f i < b := by
  obtain ⟨a,ha⟩ := h
  refine ⟨Finset.univ.sup a + 1,fun i => ?_⟩
  obtain ⟨j,hj⟩ := ha i
  rw [hj]
  exact Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ j))

theorem uses_mono {k m : ℕ} {f : Labels} (u : Uses k f) (le : k ≤ m) : Uses m f := by
  obtain ⟨a,ha⟩ := u
  refine ⟨fun i => if h : i.val < k then a ⟨i.val,h⟩ else 0,fun x => ?_⟩
  obtain ⟨j,hj⟩ := ha x
  exact ⟨j.castLE le,by simpa [j.isLt] using hj⟩

end Diag

#print axioms Diag.Forbid.unique
#print axioms Diag.Match.view
#print axioms Diag.prompt_blank
#print axioms Diag.prompt_match
#print axioms Diag.prompt_forbid
#print axioms Diag.clash
#print axioms Diag.Uses.bound
#print axioms Diag.uses_mono
