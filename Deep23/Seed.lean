module

public import Deep23.Pin
public import Shoal23.Result

/-! A parent-free arrival gives the narrow allowance because the
initial split in the age proof is at three. The latest signal is not
an upper bound on another reading selected inside the badge window. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}

set_option maxHeartbeats 3000000
set_option maxRecDepth 4300
namespace Deep
open Shoal WorkBand.Cycle.Shelter.Duet
variable {r : Soundings.Row j e} {a : Time}

theorem narrowEntry (none : ¬Soundings.Prior r) (date : a+20*j.s.high=r.z) : Basin.Seed r a := by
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

theorem prepared {init : j.startBirth} (far : Basin.Far r init) : Basin.Seeded r := by
  rcases far.2.1 with none|seed
  · have warm : e.a+1000*j.s.high < r.z := warmUp r
    have pos := Damage.positive j.s
    obtain ⟨a,date⟩ := exists_add_of_le (show 20*j.s.high ≤ r.z by
      rify at warm pos ⊢;linarith only [warm,pos,NNReal.coe_nonneg e.a])
    rw [add_comm] at date
    exact ⟨a,date.symm,narrowEntry none date.symm⟩
  exact seed

theorem throughBadge (a : Soundings.Row j e) : j.clearBand a.o (a.z+18*j.s.high) a.W := by
  have price := passage_room j.s (Assembly.receiver.room g)
  have wide := Tide.large_half j
  have pos := Damage.positive j.s
  have before := a.early
  have stop : e.v ≤ e.a+2*j.s.next.high := e.soon
  have whole : j.protectedBand a.o e.a e.a a.W := by
    apply j.flank_watch e.wideAt a.near
    · rify at price wide pos ⊢;linarith only [price,wide,pos]
    rify at stop before price wide pos ⊢;linarith only [stop,before,price,wide,pos]
  have strike : j.strike a.o e.a a.W a.x a.z :=
    ⟨a.reachAt,a.start,a.recent,a.hit⟩
  intro w hr q l u bad
  have low := a.start
  have left : e.a < q+3*j.s.high := by rify at l low pos ⊢;linarith only [l,low,pos]
  have soon := (j.near_hit whole strike ⟨hr,left,u,bad⟩).2.1
  rify at soon l;linarith only [soon,l]

theorem secondSeed (seed : Basin.Seeded r) :
    ∀ t y, r.z+10000*j.s.high ≤ t+2*j.s.high → t ≤ r.z+10000*j.s.high →
      belonging j.A r.o y t →
        Turn.splitAt (10000000000000000000000000000*j.s.Q) (8000*j.s.Q)
          (j.data y t).core.val.age := by
  obtain ⟨a,date,small⟩ := seed
  have sameU : ((Assembly.receiver.design g).lev j.n).U = j.s.U := rfl
  have thin := thin_at r
  have cost := stockWidth j
  have wall : Bounded r (9000000000000000000000000000*j.s.Q) (7000*j.s.Q) := by
    refine bounded date thin (by omega) ?_
    rintro t x lo hi ⟨mem,age⟩
    have split := small t x lo hi mem
    unfold Turn.splitAt at split
    unfold mid at age
    omega
  have before : r.z+10000*j.s.high ≤ r.T := by
    have size := Tide.large_half j
    have offset := r.offset
    have pos := Damage.positive j.s
    rify at offset size pos ⊢;linarith only [offset,size,pos]
  intro t y recent stop mem
  by_contra bad
  refine noMiddle date thin wall recent stop (stop.trans before) ⟨mem,?_⟩
  unfold Turn.splitAt at bad
  unfold mid
  omega

end Deep
end
end Gacs.Paper.Frontier.Cradle.Glass
