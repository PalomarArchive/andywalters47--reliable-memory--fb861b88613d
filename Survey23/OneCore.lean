module

public import Gacs.Paper.Frontier.DuetChainRamp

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


namespace Spine

variable {y : ℤ}

namespace Passage

namespace OneCore

def mid (j : MachineStage g) (o x : ℤ) :=
  ∃ k : ℤ, x=o+k*j.s.B ∧ |k-Twelve.center j.s|≤200

/-- The time allowance is only for the meeting of the exceptional middle.
One member anywhere in this middle at the top must yield a long-held root. -/
def survivor (j : MachineStage g) (o : ℤ) (u : Time) :=
  ∃ y, mid (g:=g) j o y ∧
    ∀ z ∈ Set.Icc u (u+60000000000*j.s.high), belonging j.A o y z

/-- Temporary input to test. A new grant on a score plateau has no firm
edge away from its donor, and the wall argument would force one after this time. -/
def bill (j : MachineStage g) (o : ℤ) (a u v : Time) :=
  ∀ {x l p q D}, mid (g:=g) j o x → l ≤ v → u < q →
    Taken j.A x (startRim j.s a) l o p q D → l < q+145000000*j.s.high

theorem coreGrant (L : Lane (g:=g) j o x a b)
    (here : mid (g:=g) j o x) (tb : t ≤ b)
    (e : Taken j.A x (startRim j.s a) t o p w D) :
    mid (g:=g) j o (near j.A x D) := by
  have parent := e.parent (j.table (Sprout.funds j)) (L.scan tb)
  have z := (e.grant.issued (e.kept w ⟨le_rfl,e.latest⟩).2 (j.protocol (Sprout.funds j)).heal).2.2.1
  have give := z.2.2.1
  change directionOK D (j.fields.repair _).toActor.toCell at give
  rw [j.fields.actor] at give
  obtain ⟨k,pos,side⟩ := here
  have hr := matchPitch (c:=atCell j.A ⟨near j.A x D,p⟩) pos parent.1 _ (offsetPitch j x D)
  change directionOK (s:=j.s) D (atCell j.A ⟨near j.A x D,p⟩) at give
  unfold directionOK towards at give
  rw [hr] at give
  refine ⟨k+sign D,?_,?_⟩
  · rw [offsetPitch,pos,add_mul,add_assoc]
  cases D <;> simp [sign,Twelve.delta,abs_le] at give side ⊢ <;> omega

theorem recover (area : ∀ y, mid (g:=g) j o y → Lane (g:=g) j o y a b)
    (beg : beginRim j.s a ≤ u) (endAt : v ≤ b) (price : bill (g:=g) j o a u v)
    (here : mid (g:=g) j o x) (seen : belonging j.A o x v)
    (space : u+70000000000*j.s.high ≤ v) : survivor (g:=g) j o u := by
  let due (m : ℕ) := u+60000000000*j.s.high+(m:Time)*(145000001*j.s.high)
  have floor : ∀ l, u+60000000000*j.s.high ≤ due l := fun _ => le_self_add
  have early : due 43 ≤ v := by
    refine le_trans ?_ space
    unfold due
    rw [←mul_assoc,add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  suffices h : ∀ m : ℕ, ∀ t x, due m ≤ t → t ≤ v → mid (g:=g) j o x →
      belonging j.A o x t → loadAt j.fields ⟨x,t⟩ ≤ m → survivor (g:=g) j o u from
    h 43 v x early le_rfl here seen (load_bound _ _)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro t x low tv hx hit left
    have stop := (floor m).trans low
    have ut : u ≤ t := le_self_add.trans stop
    have L := area x hx
    have limit := tv.trans endAt
    rcases L.story (beg.trans ut) limit hit with old|⟨p,q,D,gift⟩
    · exact ⟨x,hx,fun _ date => old _ ⟨beg.trans date.1,date.2.trans stop⟩⟩
    rcases le_or_gt q u with later|recent
    · exact ⟨x,hx,fun _ date => gift.kept _ ⟨later.trans date.1,date.2.trans stop⟩⟩
    have short := price hx tv recent gift
    have bound : t < q+(Boundary.clearDelay:Time)*j.s.low :=
      short.trans (add_lt_add_right ((mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans_lt
        (beforeRelease j.s)) q)
    have fee := (gift.price (L.scan limit) (j.protocol (Sprout.funds j)) j.clearClock).resolve_right bound.not_ge
    have prior := gift.parent (j.table (Sprout.funds j)) (L.scan limit)
    have cost := gift.early
    rw [L.column.high] at cost
    rw [fee] at left
    cases m with
    | zero => omega
    | succ m =>
      have prev : due m ≤ p := by
        have room : due m + 145000001*j.s.high ≤ t := by
          unfold due at low ⊢
          rwa [Nat.cast_succ,add_mul,one_mul,←add_assoc] at low
        have eq : t < p+145000001*j.s.high := by
          refine short.trans_le ((add_le_add_left cost.le _).trans ?_)
          rw [add_assoc,←one_add_mul]
          norm_num
        exact le_of_add_le_add_right (room.trans eq.le)
      exact ih m (by omega) p _ prev (gift.prior.le.trans (gift.latest.trans tv))
        (coreGrant L hx limit gift) prior (by omega)

end OneCore
end Passage
end Spine
end FirstInk
end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
