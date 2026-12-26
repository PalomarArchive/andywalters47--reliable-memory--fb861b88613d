module

public import Blank22.Cluster

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Blank
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}
structure Route (j : MachineStage g) (e : j.New) (c : Time) (X : ℤ)
    (z : Time) (x : ℤ) (b : Time) : Prop where
  init : j.startBirth
  missing : ¬ ∃ d, RecentStamp j e.x d e.v
  date : bookStart j e.v = c
  cluster : Cluster j e.x c e.v X z
  owner : LastOwner (g:=g) j e.x x b e.v

namespace Route
variable (route : Route j e c X z x b)
include route

omit route in
theorem now (e : j.New) : cohort j.r j.h e.x e.v :=
  e.cap.1.2.2

theorem earlyFloor : 4*j.s.high < c :=
  (book_floor j e.v).trans_eq route.date



theorem recent : e.v ≤ c+2*j.s.next.high := by
  rw [←route.date]
  exact book_recent j e.v

theorem history : (c = 200*j.s.high ∧ z = c) ∨ e.v = c+2*j.s.next.high := by
  rcases book_cases j e.v with start|late
  · have eq := route.date.symm.trans start
    rcases route.cluster.anchor with dummy|hit
    · exact .inl ⟨eq,dummy⟩
    exact (startup_clear route.recent eq hit).elim
  exact .inr (by rw [←route.date];exact late)

theorem long (time : e.v ≤ b+cycleCost j) :
    (z = c ∧ c+130*cycleCost j < b) ∨ c+263*cycleCost j ≤ b := by
  have pos := Damage.positive j.s
  have large := room j
  have fee := reserveCost j
  have price := duration j
  have first : j.s.next.high < e.v := le_add_self.trans_lt e.late
  rcases route.history with ⟨start,eq⟩|late
  · refine .inl ⟨eq,?_⟩
    rify at pos large fee price time first start ⊢
    linarith only [pos,large,fee,price,time,first,start]
  right
  rify at late price time ⊢;linarith only [late,price,time]

theorem window (past : c+101*cycleCost j ≤ a) (ap : a ≤ p) (stop : p ≤ e.v)
    (fee : p+20*j.s.high ≤ z) :
    ∃ p₀, bandStart j c ≤ p₀ ∧ p₀ ≤ c+101*cycleCost j ∧ p₀ ≤ a ∧ ReturnWindow j e.x p₀ p := by
  have pre := route.cluster.pre stop fee
  have dry : j.clearBand e.x c p := by
    intro y on q lo hi
    exact pre y on q (lo.trans_le (add_le_add_right
      (mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 6) zero_le) _)) hi
  have endAt := bandCharge j c
  obtain ⟨p₀,small,broken⟩ := break_in_band dry (endAt.trans (past.trans ap))
  exact ⟨p₀,broken.paid,small.trans endAt,(small.trans endAt).trans past,broken.window⟩

theorem prePaid (start : c+10*j.s.high ≤ a) (stop : p ≤ e.v) (fee : p+20*j.s.high ≤ z)
    (span : p ≤ a+reachSpan j.s) : PaidRow (g:=g) j e.x a p := by
  obtain ⟨l,eq⟩ := exists_add_of_le (show 2*j.s.high ≤ c from
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le).trans route.earlyFloor.le)
  rw [add_comm] at eq
  have dry := (route.cluster.pre stop fee).dry eq.symm le_rfl
  have low : l ≤ c := le_self_add.trans eq.ge
  exact (checked_from dry).paid ((add_le_add_left low _).trans start) le_rfl
    ((mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 10) zero_le).trans
      (le_add_self.trans start)) span

end Route


theorem Route.collar (route : Route j e c X z x b) (fits : Fits (g:=g) j e scar) :
    Recent.Shield j e.x c e.v scar :=
  fits c route.recent


end
end Gacs.Paper.Frontier.Cradle.Glass.Blank
