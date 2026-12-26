module

public import Gacs.Paper.S17.LastResident

/-! G → 16.1. The real last-age episode on a nonmember is bounded even under demand, pressure and damaged initial timers. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

/-- A clock whose charge applies only on actual surviving
nonmember updates at the last age. -/
structure LastClock (A : Scene s S D) where
  work : S → ℕ
  positive : ∀ z, 1 ≤ work z ∧ work z ≤ 266
  charge : ∀ w z, liveChange A w z → (A.F w).kind ≠ .member →
    (A.F w).age.val = s.U-1 → (A.F z).kind ≠ .member →
    (A.F z).age.val = s.U-1 ∧ work z < work w

/-- The actual coupled switch obeys the clock law at all levels,
including arbitrary stored frozen and two-phase death fields. -/
def realClock {p : Frontier.Design} {d : ℝ} (j : Frontier.Stage p d) : LastClock j.A where
  work x := Frontier.dueOld (j.cell x).2
  positive x := Frontier.dueOld_bounds _
  charge := by
    rintro w z ⟨a,l,m⟩ old terminal late
    obtain ⟨_,_,tr⟩ := j.side a
    exact Frontier.terminal_old tr l old terminal m late

/-- The terminal age cannot be escaped while a live column
continues as a nonmember. This is a statement about actual
old- and new-letter writes, independent of a switch mesh. -/
theorem Holding.terminal (h : Holding A x u v) (law : Table A)
    (clock : LastClock A)
    (last : (atCell A ⟨x,u⟩).age.val = s.U-1)
    (later : (atCell A ⟨x,v⟩).kind ≠ .member) :
    (atCell A ⟨x,v⟩).age.val = s.U-1 := by
  let r (i : ℕ) := (A.F (h.letters i)).toCell
  have locked (n : ℕ) (l : n ≤ h.n) (e : (r n).kind ≠ .member) :
      (r n).age.val = s.U-1 := by
    induction n with
    | zero =>
      unfold r
      rw [h.first]
      exact last
    | succ n ih =>
      have step := h.move n l
      have same : (r n).kind = (r (n+1)).kind := by
        rcases law.switch _ _ step with keep|finish
        · exact keep.1
        exact (finish_survives finish step.2.2).2.2.2.2.resolve_left e
      have no : (r n).kind ≠ .member := same ▸ e
      exact (clock.charge _ _ step no (ih (by omega) no) e).1
  unfold atCell at later ⊢
  rw [←h.last] at later ⊢
  exact locked h.n le_rfl later

/-- Count the remaining actions only while the state is live
and nonmember. Every alternative outcome terminates this service. -/
def LastClock.pending (k : LastClock A) (z : S) :=
  if (A.F z).kind.live ∧ (A.F z).kind ≠ .member then k.work z else 0

/-- A continuing terminal-age nonmember cannot be observed for
267 upper dwells, including a stale initial freeze. -/
theorem LastClock.cleared (k : LastClock A)
    (run : IntervalChecks A.M A.h x a t)
    (all : ∀ u ∈ Set.Icc a t, (atCell A ⟨x,u⟩).kind.live ∧
      (atCell A ⟨x,u⟩).kind ≠ .member ∧ (atCell A ⟨x,u⟩).age.val = s.U-1)
    (elapsed : a+267*A.M.P.upper ≤ t) : False := by
  have size (z : S) : k.pending z ≤ 266 := by
    unfold pending
    split
    · exact (k.positive _).2
    exact Nat.zero_le _
  have acts : Fourteen.acts A.M A.h x a t k.pending := by
    intro u z l r act
    have now := all _ ⟨l,r⟩
    unfold pending
    split
    · rename_i obs
      right
      rw [ite_eq_left ⟨now.1,now.2.1⟩]
      exact (k.charge _ _ ⟨⟨_,rfl,act⟩,now.1,obs.1⟩ now.2.1 now.2.2 obs.2).2
    exact Or.inl rfl
  have none := Fourteen.ready run size acts (by norm_num [tau]; exact elapsed)
  have e := all t ⟨le_self_add.trans elapsed,le_rfl⟩
  rw [pending,ite_eq_left ⟨e.1,e.2.1⟩] at none
  exact (k.positive (A.h x t)).1.not_gt (by omega)

end
end Gacs.Paper.Seventeen.Locus
