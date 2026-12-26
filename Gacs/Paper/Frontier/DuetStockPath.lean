module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetCutoffCoverage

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


/-- The age argument only uses the short final ancestry window. -/
structure StockRead (j : MachineStage g) (o : ℤ) (u v : Time) : Prop where
  birth : j.startBirth
  dry : Coverage (g:=g) j o u v
  floor : 2*j.s.high ≤ u
  span : v ≤ u+10000000000*j.s.high
  paid : v ≤ u+reachSpan j.s
  prior : ∀ x t, t ∈ Set.Icc u v → belonging j.A o x t →
    posAge j x t < j.s.U-1

theorem StockRead.see (read : StockRead (g:=g) j o u v) (home : belonging j.A o x b)
    (date : z ∈ Set.Icc u v) : Gap15.viewed j.A x z := by
  obtain ⟨k,on,rfl⟩ := Cradle.Splice.spot home
  exact ((read.dry.paid le_rfl le_rfl read.floor read.paid).check k on _ (by simp)).2 _ date

theorem StockRead.price (read : StockRead (g:=g) j o u v)
    (start : u ≤ a) (order : a ≤ b) (stop : b ≤ v)
    (live : ∀ z ∈ Set.Icc a b, belonging j.A o x z) :
    posAge j x b ≤ posAge j x a + 20000000002 := by
  have run : Seventeen.MemberRun j.A x a b := by
    refine ⟨j.ground,order,fun z t => (live z t).2,?_⟩
    intro z hz
    have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
    exact (read.see (live z hz) ⟨start.trans hz.1,hz.2.trans stop⟩ z le_rfl
      (lt_add_of_pos_right _ pos)).2
  have drift := j.body_drift run (n:=10000000000) (by
    rw [Nat.cast_ofNat]
    exact stop.trans (read.span.trans (add_le_add_left start _)))
    (fun z hz => read.prior _ z ⟨start.trans hz.1,hz.2.trans stop⟩ (live z hz))
  change posAge j x b ≤ posAge j x a + 2*10000000000 + 2 at drift
  rwa [add_assoc,show (2:ℕ)*10000000000+2=20000000002 by decide] at drift

theorem StockRead.path (read : StockRead (g:=g) j o u v) {y z : Event}
    (p : Seventeen.Locus.Path j.A u o y z n) (endAt : z.t ≤ v) :
    posAge j z.x z.t ≤ posAge j y.x y.t + n*20000000002 := by
  induction p with
  | root => simp
  | @extend x r s t n dir h col step ih =>
    have prev := ih ((le_self_add.trans step.read).trans (step.latest.trans endAt))
    have charge := read.price (step.first.le.trans (le_self_add.trans step.read))
      step.latest endAt step.kept
    have eq : posAge j (Gap15.near j.A x dir) r = posAge j x s :=
      congrArg Fin.val (step.grant.copy (j.table (Sprout.funds j)) col.width).2.2.2
    change posAge j (Gap15.near j.A x dir) r ≤ _ at prev
    change posAge j x t ≤ _
    omega

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

