module

public import Gacs.Paper.Frontier.DuetInkRead

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1200000
variable {s : Level} {P : Tower} {n i k : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ}
variable {x o : ℤ} {q t : Time} {d : Bool}
open Splice
variable {b : Bool} {u v₀ w : Time} {r : ℕ}
open Ribbon RS
variable {l : Fin 3} {z : ℕ}
open Gap15 Seventeen.Locus
variable {h : Time}

variable {p₀ : ℕ}


/-- First change of either occupancy or the observed utility bit.
We do not require that an address retains its original occupant. -/
theorem retainedAtPoll :
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {w h : Time} {i : ℕ},
    Polled j o w → 0 < i → i+1 < j.s.Q → w ≤ h → h ≤ w+reachSpan j.s →
    Watch (a:=a) j o i w h → Sheltered (a:=a) j o (pitch j o i) w h →
    ∀ b, (Caller.bank a.frame j.n (j.h (pitch j o i) h)).narrow (Slot.box Slot.util b) =
      (Caller.bank a.frame j.n (j.h (pitch j o i) w)).narrow (Slot.box Slot.util b) := by
  intro g K a δ j o w h i row left right start span watch safe b
  let x := pitch j o i
  let rail := fun z : j.L.S => (Caller.bank a.frame j.n z).narrow (Slot.box Slot.util b)
  let I := fun z : j.L.S => (j.cell z).2.kind ≠ .vac ∧ rail z = rail (j.h x w)
  have site : i < j.s.Q := by omega
  have init : I (j.h x w) := ⟨(watch.seed i site).1.1,rfl⟩
  suffices final : I (j.h x h) from final.2
  by_contra lost
  obtain ⟨t,after,finish,fired,fail,good⟩ := Seventeen.firstExit
    (x:=x) (P:=I) j.ground.regular.right j.ground.regular.finite start init lost
  have zoom : arrives j.s i i t h := by simpa [arrives] using finish
  have vis := (watch.clear i site t after zoom t le_rfl (lt_add_of_pos_right _
    (j.M.P.pos.trans_le j.M.P.ordered))).2
  obtain ⟨z,atZ,interval,_⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt after) fired
  have eq : j.h x (max w z) = j.h x z :=
    throughout j.ground.regular.right interval (le_max_right _ _) (max_lt after interval.1)
  have prev : I (j.h x z) := eq ▸ good _ (le_max_left _ _) (max_lt after interval.1)
  have occupied : j.M.L.present (j.h x z) := (a.design.present _ _).mpr prev.1
  obtain ⟨q,zq,lag,short,same,call⟩ := observation j.ground.tests j.ground.regular.right
    j.ground.regular.finite atZ interval occupied vis
  change j.h x q = j.h x z at same
  have qt : q < t := (lt_add_of_pos_right _ (div_pos j.M.P.pos (by norm_num) :
    0 < j.M.P.lower/4)).trans_le lag
  have read : PhysicalRead j.A x q t := by
    refine ⟨qt,short,call,fun _ l r => (throughout j.ground.regular.right interval
      (zq.le.trans l) r).trans same.symm,?_⟩
    exact fun j p z q => z.not_ge (interval.2.2 j (zq.trans p) q)
  have old : I (j.h x q) := same.symm ▸ prev
  have atT : t ∈ Set.Ioc w h := ⟨after,finish⟩
  obtain ⟨alive,equal⟩ := watch.paidRead row left right span read old.1 atT lag
    (safe t atT fired q read lag) b
  exact fail ⟨alive,equal.trans old.2⟩

theorem retention : RetentionGoal := by
  intro g K a δ j o d u w h i row
  exact retainedAtPoll a j ⟨fun k ok => row.clear k ok w ⟨row.inside.le,le_rfl⟩,row.high⟩
#print axioms retention

end
end Gacs.Paper.Frontier.Cradle.Glass

