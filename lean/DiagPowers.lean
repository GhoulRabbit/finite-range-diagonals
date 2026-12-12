import DiagChambers
import DiagJump

/-!
# No compression of finite products

Each source row can force one more oracle row to have a stable extra
class, on a subcylinder with an additional hole. Counting the marked
rows proves the lower bound without needing a uniform choice of labels.
-/
namespace Diag.Power
variable {m r s : ℕ} {O : Oracles m r s}

theorem advance (hm : 2 ≤ m) (S : Solver O) {d : ℕ} (lt : d < s)
    (B : Chamber O d) : Nonempty (Chamber O (d+1)) := by
  classical
  let u : Fin s := ⟨d,lt⟩
  let x := max B.n m
  have wide : B.n ≤ x := le_max_left _ _
  have big : m ≤ x := le_max_right _ _
  have e := B.fresh d le_rfl
  let h := add B.h d x
  let Q (z : Fin r × (Fin (m+1) → ℕ)) (w : Table m) :=
    z.1 ∉ B.G ∧ Distinct (O.E (panel h w) z.1) z.2
  have cover (w : Table m) (wv : Match w B.v B.n) : ∃ z, Q z w := by
    let q (t : ℕ) (j : Fin m) := panel B.h (fill w d x t j)
    have low (i : Fin r) : ∃ a : Fin m → ℕ, Distinct (O.E (panel h w) i) a ∧
        ∀ t j, Distinct (O.E (q t j) i) a := by
      obtain ⟨a,ha⟩ := B.low i
      exact ⟨a,holds O a i e wide ha w wv hm,
        fun t j => ha _ (inside wv d wide t j)⟩
    have high (i : Fin r) (mem : i ∈ B.G) :
        ∃ a : Fin (m+1) → ℕ, ∀ t j, Distinct (O.E (q t j) i) a := by
      obtain ⟨a,ha⟩ := B.high i mem
      exact ⟨a,fun t j => ha _ (inside wv d wide t j)⟩
    obtain ⟨i,ne,a,ha⟩ := jump O hm (panel h w) (legal _ _) q
      (fun _ _ => legal _ _) (fun t j _ => near w e t j) S u x
      (spoil w e big hm) B.G low high
    exact ⟨(i,a),ne,ha⟩
  have closed (z w) (bad : ¬Q z w) : ∃ n, ∀ v, Match v w n → ¬Q z v := by
    by_cases mem : z.1 ∈ B.G
    · exact ⟨0,fun _ _ a => a.1 mem⟩
    obtain ⟨n,hn⟩ := loses O h z.2 z.1 w (fun a => bad ⟨mem,a⟩)
    exact ⟨n,fun v eq a => hn v eq a.2⟩
  obtain ⟨z,w,n,le,wv,ok⟩ := patch B.v B.n Q cover closed
  have ne := (ok w (Match.self _ _)).1
  refine ⟨⟨h,?_,w,n,insert z.1 B.G,?_,?_,?_⟩⟩
  · intro i hi
    rw [show h = add B.h d x from rfl,add,if_neg (by omega),B.fresh i (by omega)]
  · rw [Finset.card_insert_of_not_mem ne,B.card]
  · intro i
    obtain ⟨a,ha⟩ := B.low i
    exact ⟨a,fun v eq => holds O a i e wide ha v ((eq.cut le).trans wv) hm⟩
  intro i mem
  rcases Finset.mem_insert.mp mem with rfl | prev
  · exact ⟨z.2,fun v eq => (ok v eq).2⟩
  obtain ⟨a,ha⟩ := B.high i prev
  exact ⟨a,fun v eq => holds O a i e wide ha v ((eq.cut le).trans wv) hm⟩

theorem no_compression (hm : 2 ≤ m) (S : Solver O) : s ≤ r := by
  have build (d : ℕ) (le : d ≤ s) : Nonempty (Chamber O d) := by
    induction d with
    | zero => exact start O hm
    | succ d ih =>
      obtain ⟨B⟩ := ih (by omega)
      exact advance hm S le B
  obtain ⟨B⟩ := build s le_rfl
  have le := Finset.card_le_univ B.G
  rwa [B.card,Fintype.card_fin] at le

end Diag.Power

#print axioms Diag.Power.advance
#print axioms Diag.Power.no_compression
