module

public import Shoal23.AgeFloor23
public import Shoal23.Fence23

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Shoal
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Fence Gap15 Seventeen.Locus WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical ENNReal Control
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New} {x y : ℤ}
local notation "H" => j.M.P.upper
local notation "B₀" => (j.M.B:ℤ)
variable {a t b u v w : Time} {l k n : ℕ} {r : Soundings.Row j e}

theorem watched (r : Soundings.Row j e) : j.protectedBand r.o e.a e.a r.T := by
  have price := passage_room j.s (Assembly.receiver.room g)
  have wide := Tide.large_half j
  have pos := Damage.positive j.s
  have before := r.signal.1
  have stop : e.v ≤ e.a+2*j.s.next.high := e.soon
  apply j.flank_watch e.wideAt r.near
  · rify at price wide pos ⊢;linarith only [price,wide,pos]
  rify at stop before price wide pos ⊢;linarith only [stop,before,price,wide,pos]

theorem beforeHit (date : a+20*j.s.high = r.z) : j.clearBand r.o e.a a := by
  have pos := Damage.positive j.s
  have off := r.offset
  have byT := (le_self_add.trans off : r.z ≤ r.T)
  have hit : j.strike r.o e.a r.T r.x r.z := ⟨r.reachAt,r.start,byT.trans le_self_add,r.hit⟩
  intro i reach t lo hi bad
  have step := (j.near_hit (watched r) hit
    ⟨reach,lo,hi.trans (add_le_add_left ((le_self_add.trans date.le).trans byT) _),bad⟩).2.2
  rify at step hi date pos
  linarith only [step,hi,date,pos]

theorem room : 2*(1+1000000000000*j.s.Q+3) < j.s.U := by
  have R : 1000000000000000000000000000000 ≤ j.s.plan.R :=
    (show 1000000000000000000000000000000 ≤ Lift21.wideEnough by decide).trans (Assembly.receiver.room g)
  have p : 0 < j.s.next.P := by
    change 0 < Eleven.P j.s.plan.R (j.s.n+1)
    rw [(Eleven.pack_eq j.s.plan _).1]
    exact pow_pos (lt_of_lt_of_le (by decide) j.s.plan.wide) _
  have w : 1000000000000000000000000000000*j.s.Q ≤ Residual.allot j.s :=
    Nat.mul_le_mul_right _ (R.trans (Nat.le_mul_of_pos_right _ p))
  have k : Residual.allot j.s ≤ j.s.compute := by
    unfold Level.compute Residual.allot
    rw [mul_assoc j.s.plan.K,mul_assoc j.s.plan.K]
    exact Nat.le_mul_of_pos_left _ j.s.plan.positive
  have Q := (stages j.s).1
  unfold Level.U Level.stop Level.growing Level.process
  omega

theorem seedOfYoung (none : ¬Soundings.Prior r) (date : a+20*j.s.high=r.z) : Seed r a := by
  obtain ⟨X,b,owner⟩ := FirstInk.latest (g:=g) (j:=j) r.mem
  have size := Tide.large_half j
  have pos := Damage.positive j.s
  have prior : r.z < b+13000000000*halfRead j.s :=
    lt_of_not_ge fun h => none ⟨X,b,owner,h⟩
  have gap : e.a+j.s.next.high < e.v := e.late
  have fee := r.cost
  have empty (y : ℤ) (t : Time) (early : t < b) (close : b ≤ t+600*halfRead j.s) :
      ¬belonging j.A r.o y t := by
    apply owner.1.2 y t early
    simpa only [halfRead,mul_assoc] using close
  rcases lt_or_ge a b with young|paid
  · intro t y recent upto here
    have late := r.owners X b owner
    apply (empty y t (upto.trans_lt young) _ here).elim
    rify at late date recent size pos ⊢;linarith only [late,date,recent,size,pos]
  have funded : e.a+10*j.s.high+3*j.s.high ≤ b := by
    rify at fee gap prior size pos ⊢;linarith only [fee,gap,prior,size,pos]
  obtain ⟨d,anchor⟩ := exists_add_of_le (le_add_self.trans funded : 3*j.s.high ≤ b)
  rw [add_comm] at anchor
  have warm := le_of_add_le_add_right (funded.trans anchor.le)
  have seed : ∀ t y, d ≤ t+2*j.s.high → t ≤ d → belonging j.A r.o y t →
      Turn.splitAt 1 3 (j.data y t).core.val.age := by
    intro t y recent upto here
    have early : t < b := by rify at anchor upto pos ⊢;linarith only [anchor,upto,pos]
    apply (empty y t early _ here).elim
    rify at anchor recent size pos ⊢;linarith only [anchor,recent,size,pos]
  let N := 1000000000000*j.s.Q
  have budget : 14000000000*halfRead j.s < (N:Time)*(j.s.low/4) := by
    have units : 0 < (j.s.Q:Time) := by exact_mod_cast (show 0 < j.s.Q by have := (stages j.s).1;omega)
    have ratio := (limits j.s).2.2.2.2
    unfold halfRead N
    push_cast
    rify at ratio pos units ⊢
    nlinarith only [mul_pos units pos,mul_le_mul_of_nonneg_left ratio units.le]
  have within : a < d+(N:Time)*(j.s.low/4) := by
    apply lt_trans _ (add_lt_add_right budget _)
    rify at anchor date size pos prior ⊢;linarith only [anchor,date,size,pos,prior]
  intro t y recent upto here
  have beginAt : d ≤ a := (le_self_add.trans anchor.ge).trans paid
  have result := Turn.stays (N:=N) (beforeHit date) warm room (by decide) seed
    N le_rfl t y upto (beginAt.trans recent) (upto.trans_lt within) here
  have q := (stages j.s).1
  unfold Turn.splitAt N at result
  unfold Turn.splitAt
  omega

end
end Gacs.Paper.Frontier.Cradle.Glass.Shoal
