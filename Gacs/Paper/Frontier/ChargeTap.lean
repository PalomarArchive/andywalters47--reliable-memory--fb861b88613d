module

public import Gacs.Paper.Frontier.ChargeCommands
public import Gacs.Paper.Frontier.ChargePrepare

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Banks.Patch
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3900
set_option maxHeartbeats 1350000

variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ} {o : ℤ} {lo hi t v q : Time}
    {i k pivot α β : ℕ} {r : Fin 3}
open Loading.Serving Pulse Pulse.BusRun
open scoped Control
variable {d e n l : ℕ} {u w : Time}
open Parity.Height Cycle.Deposit

open RoundCast Crossing
open Ballots (beginAge endAge hops nextPitch closer)
variable {B : Prop}

variable (b : Pass j o lo hi pivot r B) (z : Working j o lo hi pivot r)
    (mouth : Wave.mouth j.s+1 < j.s.Q)
    (live : ∀ u ∈ Set.Icc lo hi,
      beginAge j.s r ≤ heightAt j o (Wave.mouth j.s+1) u →
      heightAt j o (Wave.mouth j.s+1) u < beginAge j.s r + 4*j.s.Q + 2*Wave.mouth j.s →
      Caller.Field.terminal a.frame j.n (j.h (point j o (Wave.mouth j.s+1)) u) = true)
include b z mouth live

theorem nextBit (date : t ∈ Set.Icc lo hi)
    (start : beginAge j.s r + 1 ≤ heightAt j o (Wave.mouth j.s+1) t)
    (cut : heightAt j o (Wave.mouth j.s+1) t < beginAge j.s r + 4*j.s.Q+2*Wave.mouth j.s) :
    bank r (memory a j o (Wave.mouth j.s+1) t).votes % 2 =
      1 := by
  let next := Wave.mouth j.s+1
  have on : next < j.s.Q := mouth
  have small : heightAt j o next lo + 7000 < beginAge j.s r := z.small on
  obtain ⟨u,low,mid,call,edge⟩ := b.passage.previous on date.1 date.2
    (by unfold next at *; omega)
  have op : beginAge j.s r ≤ heightAt j o next u := by unfold next at *; omega
  have date' : u ∈ Set.Icc lo hi := ⟨low,mid.trans date.2⟩
  have lift := z.heated on low date'.2 op
  have mono : heightAt j o next u ≤ heightAt j o next t :=
    z.strip.monotone on lift.le mid date.2
  have got := takeBit b on date' date call op
    (by unfold next at *; omega) (Nat.le_succ _) le_rfl
  dsimp only [next] at got
  rw [live u date' op (mono.trans_lt cut),Bool.toNat_true] at got
  omega

theorem mouthRead (prior : u ∈ Set.Icc lo hi)
    (date : t ∈ Set.Icc lo hi) (call : Gap15.producedAt j.A (point j o (Wave.mouth j.s)) u t)
    (start : beginAge j.s r + 2 ≤ heightAt j o (Wave.mouth j.s) u)
    (gather : heightAt j o (Wave.mouth j.s) u + 2 <
      beginAge j.s r + 4*j.s.Q+2*Wave.mouth j.s) :
    tag false (bank r (memory a j o (Wave.mouth j.s) t).votes) := by
  have next := mouth
  have on := Nat.lt_of_succ_lt next
  have first : heightAt j o (Wave.mouth j.s) u ≤ heightAt j o (Wave.mouth j.s+1) u + 1 :=
    pitch_distance (s:=j.s) (n:=1) (z.strip.rows u prior).2.1 next _ on (by omega) (by omega)
  have last : heightAt j o (Wave.mouth j.s+1) u ≤ heightAt j o (Wave.mouth j.s) u + 1 :=
    pitch_distance (s:=j.s) (n:=1) (z.strip.rows u prior).2.1 on _ next (by omega) (by omega)
  have hiBit := nextBit b z mouth live prior (by omega) (by omega)
  have got := takeBit b on prior date call (r:=r) (by omega) gather le_rfl (Nat.le_succ _)
  rw [adjacentBank b prior true on next (j.pitch_next o _).1] at got
  have k : 2 ∣ (2:ℕ)^(Store.wide j.s-1) := by
    have := WorkBand.Orders.width j.s
    exact pow_dvd_pow 2 (show 1 ≤ Store.wide j.s-1 by omega)
  have e := Nat.mod_mod_of_dvd (bank r (memory a j o (Wave.mouth j.s+1) u).votes) k
  unfold tag
  rw [ite_eq_right (by decide)]
  have bound := Bool.toNat_le (Caller.Field.terminal a.frame j.n (j.h (point j o (Wave.mouth j.s)) u))
  omega

end
end Gacs.Paper.Frontier.WorkBand.Banks.Patch
