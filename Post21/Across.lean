module

public import Post21.Prefix

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Post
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
open Live.Desk Stage.Doom WorkBand.Loading WorkBand.Loading.Adj Stage.RecoveryWindow Spread Impact
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c : Time} {l : Fin 3} {m : ℕ} {dye : Bool}


variable {e : j.New} {d : Time} {scar : Fin 2 → ℕ}

theorem bankAcross (survey : Splice.Survey j o a b) (span : b ≤ a+reachSpan j.s)
    (past : a+j.s.high < u) (wait : u+31980*j.s.high ≤ b)
    (k : ℕ) (dest : k < j.s.Q) (l : ℕ) (site : l < j.s.Q) (fwd : l ≤ k+60) (rev : k ≤ l+60)
    (base : Twelve.colony (pitch j o l) (atCell j.A ⟨pitch j o l,b⟩).toHead = o)
    (stock : Mature (atCell j.A ⟨pitch j o l,b⟩) (15012000*j.s.Q)) :
    Cradle.Splice.Dye j.A (pitch j o k) o a u (atCell j.A ⟨pitch j o l,b⟩).color := by
  have funds := Gap15.affordable (s:=j.s) (room_of_width j.s (Assembly.receiver.room g))
  let x := pitch j o l
  have here : Seventeen.Locus.residue j.A x b = (l:ℤ) := by
    let f := Seventeen.Locus.residue j.A x b
    have eq : o+(l:ℤ)*j.s.B-f*j.s.B = o := base
    have nz : (j.s.B:ℤ) ≠ 0 := by exact_mod_cast (limits j.s).2.1.ne'
    apply mul_right_cancel₀ nz
    change f*(j.s.B:ℤ) = (l:ℤ)*j.s.B
    linarith only [eq]
  obtain ⟨i,dir,step⟩ := signed_reach (l:ℤ) k
  have path : Seventeen.Locus.Approach j.A o x (pitch j o k) b dir i := by
    refine ⟨base,?_,?_⟩
    · change (o+(k:ℤ)*j.s.B) = (o+(l:ℤ)*j.s.B)+(i:ℤ)*sign dir*j.s.B
      rw [←step]
      ring
    rw [here,step]
    change innerAddr j.s (k:ℤ)
    unfold innerAddr;omega
  have small : i ≤ 60 := by cases dir <;> simp [sign] at step <;> omega
  have inspected : Cradle.Splice.Sight j.A (pitch j o k) dir i a b := by
    intro n low
    let r := (k:ℤ)-(n:ℤ)*sign dir
    have interior : innerAddr j.s r := by
      unfold innerAddr r
      cases dir <;> simp [sign] at step ⊢ <;> omega
    have atR := survey.site interior
    unfold r at atR
    rw [sub_mul,←add_sub_assoc] at atR
    exact atR
  have room : 15012000*j.s.Q+1203*i+15000000*j.s.Q ≤ lossJ j.s := by
    have size := (stages j.s).1
    unfold lossJ budgetJ
    rw [show attribUnits = 846302829 by decide]
    omega
  have charge : oldLag j.s i ≤ 31980*j.s.high := by
    have count : (i:Time) ≤ 60 := by exact_mod_cast small
    unfold oldLag
    have cap : (i:Time)*533 ≤ 31980 := by
      exact le_trans (mul_le_mul_of_nonneg_right count zero_le) (by norm_num)
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right cap zero_le
  exact Cradle.Splice.bank (Cradle.Splice.fixed j) (j.table funds) j.orders (realClock j)
    (actualPurge j) inspected span path stock room past
    ((add_le_add_right charge _).trans wait) le_rfl


namespace Prefix
variable (pre : Prefix j o c z v u p)
include pre

theorem remote (cluster : Cluster j o c t X z) (endAt : z+1000*j.s.high ≤ t)
    (site : i < j.s.Q) (far : 30*(j.s.B:ℤ) ≤ |X-pitch j o i|) :
    Seventeen.Locus.Column j.A (pitch j o i) v (z+1000*j.s.high) ∧
      ∀ q ∈ Set.Icc v (z+1000*j.s.high), viewed j.A (pitch j o i) q := by
  have cv : c ≤ v := le_self_add.trans (le_self_add.trans (pre.begin.trans pre.paid))
  have clean := (cluster.columns (l:=v) rfl (cv.trans le_self_add) i site far).inside le_rfl endAt
  exact ⟨j.quiet_column clean pre.floor,fun _ date => j.quiet_see clean pre.floor date.1 date.2⟩

theorem ink (cluster : Cluster j o c t X z) (endAt : z+1000*j.s.high ≤ t)
    (mark : Cradle.Splice.Mark j o (z+1000*j.s.high) dye (12000*j.s.Q)) :
    Ink (g:=g) j o v u dye := by
  have warm := pre.warm
  have pay := pre.pay
  have span := pre.span
  intro k dest
  have past : v+j.s.high < u := (add_le_add_right
    (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 267)) _).trans_lt warm
  let b := u+31980*j.s.high
  have stop : b+20*j.s.high ≤ z := by
    rw [←pay];unfold b;rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have bw : b ≤ z+1000*j.s.high := (le_self_add.trans stop).trans le_self_add
  obtain ⟨i,site,safe,fwd,rev⟩ := shortBridge (g:=g) j o X k dest
  have thread := flow mark site span (pre.remote cluster endAt site safe)
  have first := past.trans_le (show u ≤ b from le_self_add)
  obtain ⟨_,base,⟨hold⟩⟩ := thread.1 b first bw
  have earlier := hold.older_role (j.table (Sprout.funds j)) (mark i site).1
  have old : Mature (atCell j.A ⟨pitch j o i,b⟩) (15012000*j.s.Q) := by
    refine ⟨earlier.live,earlier.former,earlier.age.trans (Nat.add_le_add_left ?_ _)⟩
    have bound : hold.n ≤ 15000000*j.s.Q := hold.charges
    omega
  rw [←thread.2 b first bw]
  have survey : Splice.Survey j o v b :=
    pre.window.survey le_rfl (pre.paid.trans ((le_self_add.trans past.le).trans
      (le_self_add.trans le_self_add))) pre.floor (bw.trans span)
  exact bankAcross survey (bw.trans span) past le_rfl
    k dest i site fwd rev base old

end Prefix

end
end Gacs.Paper.Frontier.Cradle.Glass.Post
