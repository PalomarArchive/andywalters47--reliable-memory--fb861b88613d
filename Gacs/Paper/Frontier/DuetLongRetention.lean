module

public import Gacs.Paper.Frontier.DuetDryClockGoal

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


def Timely (j : Stage a.design δ) (o : ℤ) (i : ℕ) (w h : Time) :=
  ∀ v ∈ Set.Icc w h, let x := pitch j o i
    (j.data x v).kind.live → (j.data x v).kind ≠ .member → Rain.base j.s ≤ posAge j x v →
    v+j.s.low/4 ≤ w+reachSpan j.s

theorem Watch.restrictEnd (watch : Watch (a:=a) j o i w h)
    (small : q ≤ h) : Watch (a:=a) j o i w q :=
  ⟨watch.floor,small.trans_lt watch.soon,fun k on v late walks =>
    watch.clear k on v late (le_trans walks small),watch.seed⟩

theorem Watch.atDate (watch : Watch (a:=a) j o i w h) (row : Polled j o w)
    (left : 0 < i) (right : i+1 < j.s.Q) (span : Timely (a:=a) j o i w h)
    (read : PhysicalRead j.A (pitch j o i) q t)
    (old : (j.data (pitch j o i) q).kind ≠ .vac) (range : t ∈ Set.Ioc w h)
    (cost : q+j.s.low/4 ≤ t)
    (safe : ¬Exposure (a:=a) j o (pitch j o i) q t) (b : Bool) :
    (j.data (pitch j o i) t).kind ≠ .vac ∧
    (Caller.bank a.frame j.n (j.h (pitch j o i) t)).narrow (Slot.box Slot.util b) =
      (Caller.bank a.frame j.n (j.h (pitch j o i) q)).narrow (Slot.box Slot.util b) := by
  let x := pitch j o i
  have site : i < j.s.Q := by omega
  by_cases lat : (j.data x q).kind = .latent
  · have new : (j.data x t).kind ≠ .vac := fun v => safe (.inl ⟨lat,v⟩)
    exact ⟨new,savedStep read old new (.inl lat) b⟩
  have live : (j.data x q).kind.live := ⟨old,lat⟩
  have new : (j.data x t).kind ≠ .vac := (j.physical _ _ _ read.called).remains live
  refine ⟨new,?_⟩
  rcases le_total q w with le|le
  · have state : j.data x w = j.data x q := by
      exact congrArg (fun c => (j.cell c).2) (read.held w le range.1)
    refine savedStep read old new ?_ b
    change Settled (j.data x q)
    rw [←state]
    exact .inr (.inl ⟨(watch.seed i site).2,.inr (row.high i site)⟩)
  by_cases member : (j.data x q).kind = .member
  · refine savedStep read old new (.inr (.inr ⟨member,?_⟩)) b
    by_contra! late
    have home : belonging j.A o x q :=
      ⟨Classical.byContradiction fun diff => safe (.inr (.inl ⟨member,diff,late⟩)),member⟩
    have watchQ : arrives j.s i i q h := by simpa [arrives] using read.before.le.trans range.2
    have paid := regrants a j watch i site q le watchQ home
    exact (paid.trans_lt (watchQ.date.trans_lt watch.soon)).not_ge
      (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr late) zero_le) _)
  refine outerPaid read live member safe (fun high => ?_) b
  have price := span q ⟨le,read.before.le.trans range.2⟩ live member high
  exact (watch.restrictEnd (cost.trans range.2)).pollPaid row left right le_rfl price
    le live member high

theorem longRetention :
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {w h : Time} {i : ℕ},
    Polled j o w → 0 < i → i+1 < j.s.Q → w ≤ h → Timely (a:=a) j o i w h →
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
  obtain ⟨alive,equal⟩ := watch.atDate row left right span read old.1 atT lag
    (safe t atT fired q read lag) b
  exact fail ⟨alive,equal.trans old.2⟩


end
end Gacs.Paper.Frontier.Cradle.Glass

