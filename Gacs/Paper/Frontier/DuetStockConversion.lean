module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetStockPath

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}


open Stage.RecoveryWindow


open Spread
variable {m : ℕ} {dir : Bool}

/-- A live nonmember can only convert by finishing, which resets
its age. This uses the actual prescription even for immature inputs. -/
theorem stockReset (start : j.startBirth) {m : ℕ}
    (seenAt : viewed j.A (pitch j o i) ((m:Time)+1)) 
    (prior : (atCell j.A ⟨pitch j o i,(m:Time)⟩).kind.live)
    (former : (atCell j.A ⟨pitch j o i,(m:Time)⟩).kind ≠ .member)
    (next : (atCell j.A ⟨pitch j o i,(m:Time)+1⟩).kind = .member) :
    posAge j (pitch j o i) ((m:Time)+1) = 0 := by
  let z := pitch j o i
  let y := (m:Time)+1
  have guard : Fourteen.guard j.M j.h z y true :=
    (seenAt _ le_rfl (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))).2
  have born : (j.data z y).kind = .member := next
  have up : (j.data z y).kind.live := by simp [born,Kind.live]
  have diff : j.h z y ≠ j.h z (m:Time) := by
    intro eq
    change (j.cell (j.h z y)).2.kind = .member at born
    rw [eq] at born
    exact former born
  obtain ⟨s,ms,sy,fired⟩ := change_between j.ground.regular.right
    (show (m:Time) ≤ y from le_self_add) diff
  have sw : switch j.h z y := by
    obtain ⟨k,rfl⟩ := switches_integer j.gridline fired
    have li : m < k := Nat.cast_lt.mp ms
    have hs : k ≤ m+1 := Nat.cast_le (α:=Time) |>.mp (by simpa [y] using sy)
    rwa [show y = (k:Time) by rw [show k=m+1 by omega,Nat.cast_add,Nat.cast_one]]
  have notFirst : ¬Control.firstRead (j.data z y) := fun h => up.2 h.1
  have on : j.present z y := ((Assembly.receiver.design g).present _ _).mpr up.1
  obtain ⟨r,stamp,pair,present,_,_⟩ := Stage.trace_old start guard sw on notFirst
  obtain ⟨e,rq,_,_,seen,act⟩ := Fourteen.observation j.ok.2 j.ground.regular.right
    j.ground.regular.finite stamp pair present guard
  have cut : r ≤ (m:Time) := by
    obtain ⟨u,rfl⟩ := switches_integer j.gridline stamp
    have lt : u < m+1 := Nat.cast_lt (α:=Time) |>.mp (by simpa [y] using pair.1)
    exact Nat.cast_le.mpr (by omega)
  have same : j.h z (m:Time) = j.h z r :=
    throughout j.ground.regular.right pair cut (by unfold y;simp)
  change j.h z e = j.h z r at seen
  have equal : j.data z e = j.data z (m:Time) :=
    congrArg (fun c => (j.cell c).2) (seen.trans same.symm)
  have was : (j.data z e).kind.live := equal.symm ▸ (show (j.data z (m:Time)).kind.live from prior)
  have off : (j.data z e).kind ≠ .member := by rw [equal];exact former
  have call := j.physical _ _ _ act
  have head := call.head up.1
  rcases (call.survivor was up).2 with ⟨_,old⟩|⟨_,_,endAt⟩
  · rw [old] at head
    have eq := congrArg Head.kind head
    change (j.data z y).kind = (j.data z e).kind at eq
    exact (off (eq.symm.trans born)).elim
  rw [endAt] at head
  have last := congrArg (fun h => h.age.val) head
  exact last


/-- If the old column is live but not a member at c, its last
conversion to member lies in this same column. The grid is integral
at every level even though c and b can be fractional. -/
theorem stockConversion (read : StockRead (g:=g) j o u v)
    (start : u ≤ c) (stop : b ≤ v) (soon : c ≤ b)
    (old : belonging j.A o x b) (off : (atCell j.A ⟨x,c⟩).kind ≠ .member)
    (held : ∀ z ∈ Set.Icc c b, (atCell j.A ⟨x,z⟩).kind.live)
    (home : ∀ z ∈ Set.Icc c b, (atCell j.A ⟨x,z⟩).kind = .member → belonging j.A o x z) :
    posAge j x b ≤ 20000000002 := by
  obtain ⟨i,on,rfl⟩ := Cradle.Splice.spot old
  let x := pitch j o i
  have tick (q : Time) : atCell j.A ⟨x,q⟩ = atCell j.A ⟨x,⌊q⌋₊⟩ :=
    congrArg (fun m => (j.cell m).2.core.val) (j.gridline x q)
  let P (k : ℕ) := (atCell j.A ⟨x,(k:Time)⟩).kind ≠ .member
  have bad : P ⌊c⌋₊ := by unfold P;rw [←tick c];exact off
  let k := Nat.findGreatest P ⌊b⌋₊
  have found : P k := Nat.findGreatest_spec (P:=P) (Nat.floor_mono soon) bad
  have early : ⌊c⌋₊ ≤ k := Nat.le_findGreatest (Nat.floor_mono soon) bad
  have prev : k < ⌊b⌋₊ := by
    refine lt_of_le_of_ne (Nat.findGreatest_le (P:=P) _) ?_
    intro eq
    apply found
    rw [eq,← tick b]
    exact old.2
  have paid : (k:Time)+1 ≤ b := by
    simpa using (Nat.cast_le (α:=Time) |>.mpr (Nat.succ_le_of_lt prev)).trans (Nat.floor_le zero_le)
  have begun : c ≤ (k:Time)+1 := (Nat.lt_floor_add_one c).le.trans
    (add_le_add_left (Nat.cast_le.mpr early) _)
  have live : (atCell j.A ⟨x,(k:Time)⟩).kind.live := by
    rcases early.eq_or_lt with eq|lt
    · rw [←eq,← tick c]
      exact held c ⟨le_rfl,soon⟩
    exact held _ ⟨(Nat.lt_floor_add_one c).le.trans (by exact_mod_cast (Nat.succ_le_of_lt lt)),
      le_self_add.trans paid⟩
  have last (z : Time) (hz : z ∈ Set.Icc ((k:Time)+1) b) : belonging j.A o x z := by
    apply home z ⟨begun.trans hz.1,hz.2⟩
    by_contra notMem
    have f : P ⌊z⌋₊ := by unfold P;rw [←tick z];exact notMem
    have newer : k+1 ≤ ⌊z⌋₊ := Nat.le_floor (by simpa using hz.1)
    exact (not_le_of_gt (Nat.lt_succ_self _)) (newer.trans (Nat.le_findGreatest (Nat.floor_mono hz.2) f))
  have reset := stockReset read.birth (read.see old ⟨start.trans begun,paid.trans stop⟩) live found
    (last _ ⟨le_rfl,paid⟩).2
  have fee := read.price (start.trans begun) paid stop last
  change posAge j x ((k:Time)+1) = 0 at reset
  rwa [reset,zero_add] at fee

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

