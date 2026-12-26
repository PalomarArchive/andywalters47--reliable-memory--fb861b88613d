module

public import Cont.Cluster
public import Cont.Spaced

/-! **Every clean strip settles.** No condition on conversions or on retirements is left. All conversions to one base lie
in one short burst. Before it the row is bare. After it the row is whole for a long window, or bare to the end of the
strip, within 98·10⁹ upper dwells for each pitch. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a N n m S : ℕ}

theorem whole_shift : whole j z (a+m) n ↔ whole j z a (m+n) := by
  unfold whole touch
  simp only [date_shift]

/-- The row is decided at a date up to n: whole for S dates, or bare to the end N. -/
def decidedBy (j : Stage p d) (z : ℤ) (a N S n : ℕ) : Prop := ∃ q ≤ n, q+S ≤ N ∧
  ((∀ m, q ≤ m → m ≤ q+S → whole j z a m) ∨ ∀ m, q ≤ m → m ≤ N → bare j z (date a m))

theorem Clean.after (C : Clean j z a N) (wide : 160000000000000000 ≤ j.s.Q) (hS : 4*S ≤ j.s.Q*highN j.s)
    (m1 : highN j.s ≤ m) (fit : m+warmup j+Window.seekN j ≤ N) (no : ∀ i ≤ N, m ≤ i+highN j.s → ¬hot j z a i) :
    decidedBy j z a N S (m+Window.seekN j) := by
  obtain ⟨n,rfl⟩ : ∃ n, N = m+(warmup j+n) := ⟨N-m-warmup j,by omega⟩
  obtain ⟨q,_,q2,q3,h⟩ := (C.dry (m := m) (n := warmup j+n) m1 le_rfl fun i x y => no i y x).window.long_or_bare wide
    (by omega) hS
  refine ⟨m+q,by omega,by omega,h.imp (fun h i x y => ?_) fun h i x y => ?_⟩
  · obtain ⟨i,rfl⟩ : ∃ k, i = m+k := ⟨i-m,by omega⟩
    exact whole_shift.mp (h i (by omega) (by omega))
  · obtain ⟨i,rfl⟩ : ∃ k, i = m+k := ⟨i-m,by omega⟩
    rw [← date_shift]
    exact h i (by omega) (by omega)

/-- **The strip theorem.** -/
theorem Clean.settles (C : Clean j z a N) (wide : 160000000000000000 ≤ j.s.Q) (short : N ≤ reachN j)
    (hS : 4*S ≤ j.s.Q*highN j.s) (fit : highN j.s+warmup j+Window.seekN j ≤ N) :
    decidedBy j z a N S (highN j.s+Window.seekN j) ∨ ∃ h ≤ N, hot j z a h ∧ (∀ m, m+burst j ≤ h → bare j z (date a m)) ∧
      (h+burst j+highN j.s+1+warmup j+Window.seekN j ≤ N → decidedBy j z a N S (h+burst j+highN j.s+1+Window.seekN j)) := by
  by_cases ex : ∃ n, n ≤ N ∧ hot j z a n
  · right
    have R := C.rowsites
    have f := Nat.find_spec ex
    have least := fun n h => Nat.find_min' ex (m := n) h
    generalize Nat.find ex = h at *
    refine ⟨h,f.1,f.2,fun m mh k => R.before short f.1 f.2 mh k,fun room => ?_⟩
    refine C.after wide hS (by omega) room fun i iN x on => ?_
    have := R.cluster short iN f.2 on
    omega
  · exact .inl (C.after wide hS le_rfl fit fun i iN _ on => ex ⟨i,iN,on⟩)

end
end Gacs.Paper.SteadyBirth
