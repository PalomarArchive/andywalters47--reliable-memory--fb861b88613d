module

public import Bind22.NoCrack
public import Bind22.BackDates
public import Mine.LinkQuick
public import Gacs.Paper.S17.Recoil
public import Gacs.Paper.S17.Relight.SupportTrace
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {a b c t w u T : Time} {dir : Bool}
abbrev balance (j : Stage p d) (x : ℤ) (t : Time) := (j.data x t).residence.val
abbrev idx (j : Stage p d) (x : ℤ) (t : Time) := index (j.A.F (j.A.h x t)).toHead
def seatDir (j : Stage p d) (x : ℤ) (t : Time) := decide (j.idx x t < center j.s)

/-- Project the credit upper bounds used in the backward reads. -/
def SeatWrites (j : Stage p d) : Prop :=
  ∀ x u t, producedAt j.A x u t → member j.A x t → 0 < j.balance x t →
    member j.A x u ∧ j.balance x t ≤ j.balance x u + 1 ∧
    ∀ r, j.seatDir x u = r → member j.A (near j.A x r) u ∧ j.contact x r u ∧
      j.balance x t ≤ max 17 (j.balance (near j.A x r) u) + 1

structure Tape (j : Stage p d) (x : ℤ) (dir : Bool) (n : ℕ) (a t : Time) (r : ℕ → Time) : Prop where
  seq : Monotone r
  start : a+j.M.P.upper ≤ r 0
  stop : r n = t
  span : t ≤ r 0 + (n:Time)*(2*j.M.P.upper)
  gap : ∀ i < n, r (i+1) < r i + 2*j.M.P.upper
  switches : ∀ i < n, ∃ c, r i < c ∧ c ≤ r (i+1) ∧ switch j.A.h x c
  samples : ∀ i < n, member j.A x (r i) ∧ member j.A (Gap15.near j.A x dir) (r i) ∧ j.contact x dir (r i) ∧
    j.balance x (r (i+1)) ≤ max 17 (j.balance (Gap15.near j.A x dir) (r i)) + 1

set_option maxHeartbeats 1300000 in
theorem pull_tape (f : funded j.s) (law : SeatWrites j) (test : FrontTests j.A x a T) (n : ℕ)
    (early : a+j.M.P.upper + (n:Time)*(2*j.M.P.upper) ≤ t) (limit : t ≤ T)
    (mem : member j.A x t) (face : j.seatDir x t = dir) (budget : n ≤ j.balance x t) :
    ∃ r, Tape j x dir n a t r := by
  induction n generalizing t with
  | zero =>
    refine ⟨fun _ => t,monotone_const,by simpa using early,rfl,by simp,?_,?_,?_⟩ <;> intro i h <;> omega
  | succ n ih =>
    have act : (j.A.F (j.A.h x t)).kind.live := by
      rw [show (j.A.F _).kind = .member from mem]; trivial
    have warm := le_self_add.trans early
    obtain ⟨u,ut,tu,made⟩ := recent_input j.ground (Support.inspect test (le_self_add.trans warm) limit)
      act (le_add_self.trans warm)
    obtain ⟨old,cost,read⟩ := law _ _ _ made mem (by omega)
    have stay : j.idx x t = j.idx x u := by
      have was : (j.A.F (j.A.h x u)).kind.live := by
        rw [show (j.A.F _).kind = .member from old]; trivial
      rcases (j.protocol f).table.switch _ _ (Gap15.Table.vertical made was act) with same|fin
      · unfold idx index; rw [←same.2]
      have h := (Fifteen.finish_survives fin act).2.2.1
      change (j.A.F (j.A.h x t)).addr.val % (j.s.Q:ℤ) = _
      rw [h]; exact Int.emod_emod _ _
    have rear : j.seatDir x u = dir := by unfold seatDir at face ⊢; rwa [stay] at face
    obtain ⟨other,link,far⟩ := read _ rear
    have flip : j.A.h x t ≠ j.A.h x u := by
      have occ : (j.data x t).kind ≠ .vac := by
        change (j.A.F (j.A.h x t)).kind ≠ .vac
        rw [show (j.A.F _).kind = .member from mem]; decide
      have run := j.physical (atTime j.A.h u) x _ made
      obtain ⟨bits,done⟩ := run.on occ
      have eq := congrArg (fun y : Control.D j.s => y.tick) done
      rw [Control.put_tick] at eq
      change (j.cell (j.A.h x t)).2.tick = (!(j.cell (j.A.h x u)).2.tick) at eq
      intro bad
      rw [bad] at eq
      cases e : (j.cell (j.A.h x u)).2.tick <;> rw [e] at eq <;> contradiction
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at early
    obtain ⟨r,g⟩ := ih (t:=u) (le_of_add_le_add_right (early.trans tu.le)) (ut.le.trans limit)
      old rear (by omega)
    let r' := fun m => if m ≤ n then r m else t
    have last : r' (n+1) = t := ite_eq_right (by omega)
    have prev (i) (hi : i ≤ n) : r' i = r i := ite_eq_left hi
    have birth : r' 0 = r 0 := prev 0 (Nat.zero_le _)
    refine ⟨r',?_,?_,last,?_,?_,?_,?_⟩
    · intro i k ik
      unfold r'
      split_ifs with h h' h'
      · exact g.seq ik
      · exact (g.seq h).trans (g.stop.le.trans ut.le)
      · omega
      exact le_rfl
    · rw [birth]; exact g.start
    · rw [birth,Nat.cast_succ,add_mul,one_mul,←add_assoc]
      exact tu.le.trans (add_le_add_left g.span _)
    · intro i l
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with h|h
      · rw [h,last,prev _ le_rfl,g.stop]; exact tu
      rw [prev _ h,prev _ h.le]; exact g.gap i h
    · intro i l
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with h|h
      · rw [h,last,prev _ le_rfl,g.stop]
        exact change_between j.ground.regular.right ut.le flip
      rw [prev _ h,prev _ h.le]; exact g.switches i h
    · intro i l
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with h|h
      · rw [h,last,prev _ le_rfl,g.stop]
        exact ⟨old,other,link,far⟩
      rw [prev _ h,prev _ h.le]; exact g.samples i h


private theorem taped_run (tests : FrontTests j.A x a T)
    (early : a+j.M.P.upper ≤ u) (order : u ≤ t) (cap : t ≤ u+36*j.M.P.upper) (limit : t ≤ T)
    (first : member j.A x u) (last : member j.A x t) : MemberRun j.A x u t := by
  have H : 0 < j.M.P.upper := j.M.P.pos.trans_le j.M.P.ordered
  refine ⟨j.ground,order,?_,fun w hw => tests.check (.inl rfl) ((le_self_add.trans early).trans hw.1) (hw.2.trans limit)⟩
  exact still_member (j:=j) (x:=x) ((le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 3)).trans tests.warm)
    early (fun _ hw => tests.check (.inl rfl) hw.1 (hw.2.trans limit))
    (fun r _ hw => tests.check (.inr ⟨r,rfl⟩) hw.1 (hw.2.trans limit))
    first order (cap.trans_lt (add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) H) _)) last

/- The last read of a positive chain leaves a donor with the two-dwell margin
needed for grant_lock. The rear can be inspected at an earlier date than that
read. In particular the conclusion can be used before assuming no interruption. -/
set_option maxHeartbeats 1200000 in
theorem paid_link (f : funded j.s) (law : SeatWrites j)
    (test : FrontTests j.A x a T) (next : FrontTests j.A (near j.A x dir) a T)
    (early : a+j.M.P.upper + 36*j.M.P.upper ≤ t) (limit : t ≤ T)
    (mem : member j.A x t) (face : j.seatDir x t = dir) (budget : 18 ≤ j.balance x t) :
    ∃ v s, a+j.M.P.upper ≤ v ∧ v+2*j.M.P.upper ≤ s ∧ s < t ∧ t < s+2*j.M.P.upper ∧
      MemberRun j.A x v t ∧ member j.A (near j.A x dir) s ∧ j.contact x dir s ∧
      j.balance x t ≤ max 17 (j.balance (near j.A x dir) s)+1 ∧
      ∀ w ≤ T, s ≤ w+j.M.P.upper → seatedTo j x t w → seatedTo j (near j.A x dir) s w →
        member j.A x w ∧ member j.A (near j.A x dir) w ∧ j.contact x dir w := by
  obtain ⟨r,g⟩ := pull_tape f law test 18 (by norm_num; rw [←mul_assoc]; norm_num; exact early)
    limit mem face budget
  have end₀ : r 17 < t := by
    obtain ⟨d,l,h,_⟩ := g.switches 17 (by decide)
    exact l.trans_le (h.trans g.stop.le)
  have span : t ≤ r 0+36*j.M.P.upper := by
    have h := g.span
    rw [←mul_assoc] at h
    norm_num at h
    exact h
  have start := g.samples 0 (by decide)
  have finish := g.samples 17 (by decide)
  have row := taped_run test g.start ((g.seq (show 0 ≤ 18 by decide)).trans g.stop.le) span limit start.1 mem
  have peer := taped_run next g.start (g.seq (show 0 ≤ 17 by decide)) (end₀.le.trans span) (end₀.le.trans limit)
    start.2.1 finish.2.1
  have long : r 0 + 2*j.M.P.upper ≤ r 17 := by
    obtain ⟨s,l,e,c⟩ := g.switches 0 (by decide)
    obtain ⟨s',l',e',c'⟩ := g.switches 1 (by decide)
    obtain ⟨s'',l'',e'',c''⟩ := g.switches 2 (by decide)
    obtain ⟨s₃,l₃,e₃,c₃⟩ := g.switches 3 (by decide)
    have ab := row.separated_calls l.le (e.trans_lt l') (e'.trans ((g.seq (by decide)).trans g.stop.le)) c c'
    have bc := row.separated_calls (l.le.trans (e.trans l'.le)) (e'.trans_lt l'')
      (e''.trans ((g.seq (by decide)).trans g.stop.le)) c' c''
    have cd := row.separated_calls (l.le.trans (e.trans (l'.le.trans (e'.trans l''.le))))
      (e''.trans_lt l₃) (e₃.trans ((g.seq (by decide)).trans g.stop.le)) c'' c₃
    have path : r 0 + j.M.P.lower + j.M.P.lower + j.M.P.lower ≤ s₃ :=
      (add_le_add_left ((add_le_add_left ((add_le_add_left l.le _).trans ab) _).trans bc) _).trans cd
    have rate : 2*j.M.P.upper ≤ 3*j.M.P.lower := (limits j.s).2.2.2.2
    rw [show (3:Time)*j.M.P.lower = j.M.P.lower+j.M.P.lower+j.M.P.lower by ring] at rate
    rw [add_assoc,add_assoc] at path; rw [add_assoc] at rate
    exact (add_le_add_right rate _).trans (path.trans (e₃.trans (g.seq (by decide))))
  have jump := g.gap 17 (by decide)
  have cost := finish.2.2.2
  rw [g.stop] at jump cost
  refine ⟨r 0,r 17,g.start,long,end₀,jump,row,finish.2.1,finish.2.2.1,cost,?_⟩
  intro w wT due here there
  have first : r 0 ≤ w := le_of_add_le_add_right
    ((add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 2)) _).trans (long.trans due))
  have early₀ := le_self_add.trans g.start
  have rear : MemberRun j.A (near j.A x dir) (r 0) w := by
    rcases le_total w (r 17) with h|h
    · exact peer.until first h
    exact peer.paste ⟨j.ground,h,there,fun t ht => next.check (.inl rfl) (early₀.trans (peer.first.trans ht.1))
      (ht.2.trans wT)⟩
  have front : MemberRun j.A x (r 0) (max t w) := by
    rcases le_total w t with h|h
    · rw [max_eq_left h]; exact row
    rw [max_eq_right h]
    exact row.paste ⟨j.ground,h,here,fun q hq => test.check (.inl rfl) (early₀.trans (row.first.trans hq.1))
      (hq.2.trans wT)⟩
  exact ⟨front.live w ⟨first,le_max_right _ _⟩,rear.live w ⟨first,le_rfl⟩,
    back_dates f r g.seq (fun i hi => (g.gap i (by omega)).le) (fun i hi => g.switches i (by omega))
      (fun i hi => (g.samples i hi).2.2.1) front rear (end₀.le.trans (le_max_left _ _)) (le_max_right _ _) due⟩

end
end Gacs.Paper.Frontier.Stage
