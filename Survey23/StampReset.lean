module

public import Crest23.DryDate
public import Centre22.Result
public import Spent21.Result
public import Blank22.Result
public import Recent22.Result
public import Blackout22.Result

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Recent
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

open Spine.Passage.Chain





theorem groundSwitch {g : Goal} {j : MachineStage g} {o : ℤ} {T : Time}
    {z b w t h : Time} {y : ℤ} {i p₀ : ℕ}
    (dry : j.clearBand o (z+40*j.s.high) T)
    (owner : LastOwner (g:=g) j o y b T)
    (far : z+2000000*j.s.high ≤ b)
    (date : w+200000*j.s.high = b) (read : h ≤ T)
    (soon : h < w+(j.s.compute:Time)*j.s.low)
    (site : i < j.s.Q) (start : w < t) (cone : arrives j.s p₀ i t h)
    (fired : switch j.h (pitch j o i) t)
    (before : ∀ u, w ≤ u → u < t → ∀ n < j.s.Q, arrives j.s p₀ n u h →
      Meter (a:=Ribbon.receiver305 g) j o n w u) :
    Meter (a:=Ribbon.receiver305 g) j o i w t := by
  intro mem
  let a := Ribbon.receiver305 g
  have pos := Damage.positive j.s
  have size := Glass.Barrier.huge j
  have floor : 2*j.s.high ≤ w := by
    rify at date far pos ⊢; linarith only [date,far,pos,show (0:ℝ) ≤ z from z.2]
  have cost : b ≤ w+600*(j.s.Q:Time)*j.s.high := by
    unfold halfRead at size
    rify at date size pos ⊢; linarith only [date,size,pos]
  have absent : ∀ y, ¬belonging j.A o y w := by
    intro u
    apply owner.1.2 u w _ cost
    rify at pos date ⊢; linarith only [pos,date]
  have after : b ≤ t := by
    by_contra! bad
    exact owner.1.2 _ t bad (cost.trans (add_le_add_left start.le _)) mem
  have cov : Coverage (g:=g) j o (z+50*j.s.high) T := by
    rw [show z+50*j.s.high = z+40*j.s.high+10*j.s.high by ring]
    exact checked_from dry
  have paid : z+50*j.s.high ≤ t := by
    apply le_trans _ after
    rify at far pos ⊢; linarith only [far,pos]
  have seen : viewed j.A (pitch j o i) t :=
    ((cov.paid paid (cone.date.trans read) (floor.trans start.le) le_self_add).check
      i site _ (by simp)).2 t ⟨le_rfl,le_rfl⟩
  let x := pitch j o i
  have now : (j.data x t).kind = .member := mem.2
  have active : (j.data x t).kind.live := by rw [now];trivial
  have vis := (seen t le_rfl (lt_add_of_pos_right _
    (j.M.P.pos.trans_le j.M.P.ordered))).2
  obtain ⟨z,atZ,interval,_⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt start) fired
  have occupied : j.M.L.present (j.h x z) := by
    by_contra empty
    have born : Ten.birth j.M.L j.h x t :=
      ⟨(a.design.present _ _).mpr active.1,j.h x z,
        ⟨z,interval.1,fun _ l r => throughout j.ground.regular.right interval l.le r⟩,empty⟩
    have late : j.M.P.upper < t :=
      (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 2)).trans
        floor |>.trans_lt start
    have latent := (Stage.initialized (Stage.late_valid late vis born) born).1
    exact Kind.noConfusion (now.symm.trans latent)
  obtain ⟨q,zq,lag,short,same,call⟩ := observation j.ground.tests j.ground.regular.right
    j.ground.regular.finite atZ interval occupied vis
  change j.h x q = j.h x z at same
  have qt : q < t := (lt_add_of_pos_right _ (div_pos j.M.P.pos (by norm_num) :
    0 < j.M.P.lower/4)).trans_le lag
  have constant : holdsUntil j.A x q t := fun v range =>
    (throughout j.ground.regular.right interval (zq.le.trans range.1) range.2).trans same.symm
  have eq : j.h x (max w z) = j.h x z :=
    throughout j.ground.regular.right interval (le_max_right _ _) (max_lt start interval.1)
  have funds := Gap15.affordable (s:=j.s)
    (Stage.Pending.room_of_width j.s a.margins.smallGap)
  have law := j.table funds
  by_cases live : (j.data x q).kind.live
  case neg =>
    have wq : w ≤ q := by
      change t < q+j.s.high at short
      rify at date after short pos ⊢; linarith only [date,after,short,pos]
    rcases law.inward (x:=x) (u:=q) (t:=t) call constant live active (.inr now) with germ|⟨k,grant⟩
    · exact Kind.noConfusion (germ.1.symm.trans now)
    obtain ⟨_,base,kind,age⟩ := grant.copy law rfl
    have source : belonging j.A o (Gap15.near j.A x k) q :=
      ⟨base.trans mem.1,kind.trans mem.2⟩
    have past := sideCredit cone lag (before q wq qt) source
    have cost : posAge j (Gap15.near j.A (pitch j o i) k) q = posAge j x t := congrArg Fin.val age
    erw [cost] at past
    exact past.trans qt.le
  rcases law.switch _ _ (Table.vertical (A:=j.A) (x:=x) (u:=q) (t:=t) call live active) with stay|cut
  · have old : (j.data x q).kind = .member := stay.1.trans now
    have oldAtQ : belonging j.A o x q := by
      refine ⟨?_,old⟩
      change x - (j.A.F (j.A.h x q)).addr.val*j.s.B = o
      rw [stay.2]
      exact mem.1
    have oldAtZ : belonging j.A o x z := by
      change Twelve.origin x (j.data x z).core.val.toHead = o ∧ (j.data x z).kind = .member
      unfold Stage.data;rw [←same];exact oldAtQ
    have wz : w < z := by
      by_contra! atMost
      apply absent x
      rw [max_eq_left atMost] at eq
      change Twelve.origin x (j.data x w).core.val.toHead = o ∧ (j.data x w).kind = .member
      unfold Stage.data;rw [eq];exact oldAtZ
    have past := before z wz.le interval.1 i site (cone.earlier interval.1.le) oldAtZ
    have all := before q (wz.trans zq).le qt
    have prior := all i site (cone.earlier qt.le) oldAtQ
    have young : posAge j x q < j.s.compute := by
      have b := prior.trans_lt (qt.le.trans_lt (cone.date.trans_lt soon))
      by_contra! bad
      exact b.not_ge (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bad) zero_le) _)
    have less : posAge j x q < j.s.U-1 := by
      have := half j.s
      omega
    have bound : posAge j x t ≤ posAge j x q+1 :=
      earlyHeight j (j.physical _ _ _ call) old (youngSide soon cone lag all oldAtQ)
        less now
    have age : posAge j x q = posAge j x z :=
      congrArg (fun c => (j.cell c).2.core.val.age.val) same
    have last : z+j.s.low ≤ t :=
      Fourteen.lower j.ground.tests atZ interval occupied (own_guard _ vis)
    rw [age] at bound
    refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr bound) zero_le) w) ?_
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
    exact (add_le_add_left past _).trans last
  have zero : posAge j (pitch j o i) t = 0 := (finish_survives cut active).2.1
  erw [zero,Nat.cast_zero,zero_mul,add_zero]
  exact start.le
section
variable {T : Time}
    (dry : j.clearBand o (z+40*j.s.high) T) (owner : LastOwner (g:=g) j o y b T)
    (far : z+2000000*j.s.high ≤ b)
include dry owner far
theorem stampMeter (date : w+200000*j.s.high = b) (read : h ≤ T)
    (soon : h < w+(j.s.compute:Time)*j.s.low)
    (p : ℕ) (site : i < j.s.Q) (start : w ≤ t) (cone : arrives j.s p i t h) :
    Meter (a:=Ribbon.receiver305 g) j o i w t := by
  let a := Ribbon.receiver305 g
  have cap : ∃ n : ℕ, ⌊t⌋₊ ≤ n := ⟨_,le_rfl⟩
  obtain ⟨n,cap⟩ := cap
  induction n using Nat.strong_induction_on generalizing i t with
  | ind n less =>
    let x := pitch j o i
    obtain ⟨v,vt,sw,same,last⟩ := Thirteen.latest j.ground.regular.right
      j.ground.regular.finite x t
    by_cases step : w < v
    · have paid : Meter (a:=a) j o i w v := by
        refine groundSwitch dry owner far date read soon site step (cone.earlier vt) sw ?_
        intro y lo hi k on inside
        obtain ⟨m,rfl⟩ := switches_integer j.gridline sw
        have mh : m ≤ n := le_trans (Nat.le_floor vt) cap
        exact less ⌊y⌋₊ (lt_of_lt_of_le ((Nat.floor_lt zero_le).mpr hi) mh) (i:=k) (t:=y) on lo inside le_rfl
      change Twelve.origin x (j.cell (j.h x t)).2.core.val.toHead = o ∧
        (j.cell (j.h x t)).2.kind = .member →
          w+((j.cell (j.h x t)).2.core.val.age.val:Time)*j.s.low ≤ t
      change j.h x t = j.h x v at same
      rw [same]
      exact fun h => (paid h).trans vt
    have held : j.h x t = j.h x w := by
      by_contra ne
      obtain ⟨r,wr,rt,atR⟩ := change_between j.ground.regular.right start ne
      exact step (wr.trans_le (last _ rt atR))
    intro cur
    have old : belonging j.A o x w := by
      change Twelve.origin x (j.data x w).core.val.toHead = o ∧ (j.data x w).kind = .member
      unfold Stage.data
      rw [←held]
      exact cur
    have pos := Damage.positive j.s
    have size := Glass.Barrier.huge j
    refine (owner.1.2 x w ?_ ?_ old).elim
    · rify at date pos ⊢;linarith only [date,pos]
    rw [mul_assoc]
    change b ≤ w+600*halfRead j.s
    rify at date pos size ⊢;linarith only [date,pos,size]

theorem stampClock (date : s+200000*j.s.high = b) : Clock j o b T s := by
  have openAt : z+50*j.s.high ≤ s := by
    have positive := Damage.positive j.s
    rify at positive far date ⊢;linarith only [positive,far,date]
  refine ⟨date,((show Coverage (g:=g) j o (z+50*j.s.high) T from by
    rw [show z+50*j.s.high = z+40*j.s.high+10*j.s.high by ring]
    exact checked_from dry)).later openAt,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 50) zero_le).trans
      (le_add_self.trans openAt)
  intro v i start last soon on mem
  have paid := stampMeter dry owner far date last soon i on start (by simp [arrives]) mem
  by_contra! violation
  exact (paid.trans_lt soon).not_ge
    (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr violation) zero_le) _)

end

end
end Gacs.Paper.Frontier.Cradle.Glass.Recent
