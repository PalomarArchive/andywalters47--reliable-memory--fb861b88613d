module

public import Gacs.Paper.Frontier.DuetPeerClock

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

theorem Watch.meterAt (watch : Watch (a:=a) j o p₀ w h)
    (site : i < j.s.Q) (start : w < t) (cone : arrives j.s p₀ i t h)
    (fired : switch j.h (pitch j o i) t)
    (before : ∀ u, w ≤ u → u < t → ∀ n < j.s.Q, arrives j.s p₀ n u h →
      Meter (a:=a) j o n w u) :
    Meter (a:=a) j o i w t := by
  intro mem
  let x := pitch j o i
  have now : (j.data x t).kind = .member := mem.2
  have active : (j.data x t).kind.live := by rw [now];trivial
  have vis := (watch.clear i site t start cone t le_rfl (lt_add_of_pos_right _
    (j.M.P.pos.trans_le j.M.P.ordered))).2
  obtain ⟨z,atZ,interval,_⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt start) fired
  have occupied : j.M.L.present (j.h x z) := by
    by_contra empty
    have born : Ten.birth j.M.L j.h x t :=
      ⟨(a.design.present _ _).mpr active.1,j.h x z,
        ⟨z,interval.1,fun _ l r => throughout j.ground.regular.right interval l.le r⟩,empty⟩
    have late : j.M.P.upper < t :=
      (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 2)).trans
        watch.floor |>.trans_lt start
    have latent := (Stage.initialized (Stage.late_valid late vis born) born).1
    exact Kind.noConfusion (now.symm.trans latent)
  obtain ⟨q,zq,lag,_,same,call⟩ := observation j.ground.tests j.ground.regular.right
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
    have wz : w < z := by
      by_contra! e
      apply live
      unfold Stage.data;rw [same,←eq,max_eq_left e]
      exact (watch.seed i site).1
    rcases law.inward (x:=x) (u:=q) (t:=t) call constant live active (.inr now) with germ|⟨k,grant⟩
    · exact Kind.noConfusion (germ.1.symm.trans now)
    obtain ⟨_,base,kind,age⟩ := grant.copy law rfl
    have source : belonging j.A o (Gap15.near j.A x k) q :=
      ⟨base.trans mem.1,kind.trans mem.2⟩
    have past := sideCredit cone lag (before q (wz.trans zq).le qt) source
    have cost : posAge j (Gap15.near j.A x k) q = posAge j x t := congrArg Fin.val age
    rw [cost] at past
    exact past.trans qt.le
  rcases law.switch _ _ (Table.vertical (A:=j.A) (x:=x) (u:=q) (t:=t) call live active) with stay|cut
  · have old : (j.data x q).kind = .member := stay.1.trans now
    have wz : w < z := by
      by_contra! e
      apply (watch.seed i site).2
      change (j.cell (j.h x w)).2.kind = .member
      rw [←max_eq_left e,eq,←same]
      exact old
    have oldAtQ : belonging j.A o x q := by
      refine ⟨?_,old⟩
      change x - (j.A.F (j.A.h x q)).addr.val*j.s.B = o
      rw [stay.2]
      exact mem.1
    have oldAtZ : belonging j.A o x z := by
      change Twelve.origin x (j.data x z).core.val.toHead = o ∧ (j.data x z).kind = .member
      unfold Stage.data;rw [←same];exact oldAtQ
    have past := before z wz.le interval.1 i site (cone.earlier interval.1.le) oldAtZ
    have all := before q (wz.trans zq).le qt
    have prior := all i site (cone.earlier qt.le) oldAtQ
    have young : posAge j x q < j.s.compute := by
      have b := prior.trans_lt (qt.le.trans_lt (cone.date.trans_lt watch.soon))
      by_contra! bad
      exact b.not_ge (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bad) zero_le) _)
    have less : posAge j x q < j.s.U-1 := by
      have := half j.s
      omega
    have bound : posAge j x t ≤ posAge j x q+1 :=
      earlyHeight j (j.physical _ _ _ call) old (peerClock watch cone lag all oldAtQ)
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
  rw [zero,Nat.cast_zero,zero_mul,add_zero]
  exact start.le
end
end Gacs.Paper.Frontier.Cradle.Glass

