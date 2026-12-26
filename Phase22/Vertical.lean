module

public import Phase22.Corridor

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Phase
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage

variable {g : Goal} {j : MachineStage g} {o x y X : ℤ} {a b t v u w h r l z c : Time}
    {i m n k q D : ℕ} {e : j.New}

theorem backwards {s : Level} {m n : Age s} (t : |Fourteen.offset m n| ≤ 1) :
    dist m ≤ dist n+1 := by
  have l := long_age s
  have : NeZero s.U := ⟨by omega⟩
  have rev : Fourteen.offset n m = - Fourteen.offset m n := by
    apply (ZMod.valMinAbs_spec _ _).mpr
    have z : ((Fourteen.offset m n:ℤ):ZMod s.U) =
        (n.val:ZMod s.U) - (m.val:ZMod s.U) := (Eight.representative _).2.2
    rw [abs_le] at t
    exact ⟨by rw [Int.cast_neg,z,neg_sub], ⟨by omega, by omega⟩⟩
  exact charge (by rw [rev,abs_neg]; exact t)

theorem priorPiece (run : MemberRun j.A x a b) (span : b ≤ a+10000000000*j.s.high) :
    phase j x a ≤ phase j x b + 20000000002 := by
  obtain ⟨grid⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have cap := j.grid_span run grid (n:=10000000000) (by simpa using span)
  let p (i : ℕ) := phase j x (grid.date i)
  have back (i : ℕ) (l : i ≤ grid.n) : p 0 ≤ p i + i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have prev := ih (Nat.le_of_succ_le l)
      have next : p i ≤ p (i+1) + 1 := backwards (j.pin_step run grid l)
      omega
  have fin := back grid.n le_rfl
  simp only [p,grid.first,grid.last] at fin
  omega

/-- The earlier observation can fall after the switch that supplied
    the input to the first putative exit. Use the held input in that case. -/
theorem through (col : Seventeen.Locus.Column j.A x a b)
    (late : startRim j.s a < u) (stop : v ≤ b)
    (before : (atCell j.A ⟨x,u⟩).kind = .member)
    (alive : Seventeen.Locus.Column.unbroken j.A x (startRim j.s a) v) :
    ∀ t ∈ Set.Icc u v, (atCell j.A ⟨x,t⟩).kind = .member := by
  intro t time
  by_contra failed
  let P := fun c : j.L.S => (j.cell c).2.kind = .member
  obtain ⟨h,early,last,act,lost,held⟩ := Seventeen.firstExit (x:=x) (P:=P)
    j.ground.regular.right j.ground.regular.finite time.1 before failed
  have hv := last.trans time.2
  have live := alive h ⟨late.trans early,hv⟩ act
  have warm : a+j.A.M.P.upper < h := (warmRim j.s a).1.trans (late.trans early)
  obtain ⟨r,_,_,next,q,_,eq,call⟩ := col.previous warm (hv.trans stop) act live
  have prior : P (j.h x r) := by
    have same : j.h x (max r u) = j.h x r :=
      throughout j.ground.regular.right next (le_max_left _ _) (max_lt next.1 early)
    exact same ▸ held _ (le_max_right _ _) (max_lt next.1 early)
  have fromQ : (atCell j.A ⟨x,q⟩).kind = .member := by
    change j.h x q = j.h x r at eq
    change P (j.h x q)
    rwa [eq]
  have old : (atCell j.A ⟨x,q⟩).kind.live := by rw [fromQ];trivial
  have move := (j.table (Sprout.funds j)).switch _ _ (Table.vertical call old live)
  apply lost
  change (atCell j.A ⟨x,h⟩).kind = .member
  rcases move with step|cut
  · exact step.1.symm.trans fromQ
  exact (finish_survives cut live).2.2.2.2.resolve_right (fun same => lost (same.symm.trans fromQ))

theorem testRun (w : RimTests j.A o y true a b) (cap : i ≤ 120)
    (start : a ≤ u) (dates : u ≤ v) (last : v ≤ b)
    (held : ∀ t ∈ Set.Icc u v, (atCell j.A ⟨(ray j.s y true).place i,t⟩).kind = .member) :
    MemberRun j.A ((ray j.s y true).place i) u v := by
  refine ⟨j.ground,dates,held,?_⟩
  intro t h
  exact (w.see i cap t ⟨start.trans h.1,h.2.trans last⟩ t le_rfl
    (lt_add_of_pos_right _ (Damage.positive j.s))).2

end
end Gacs.Paper.Frontier.Cradle.Glass.Phase
