module

public import Wait.WindowSplit

/-! CLAUDE_1, 22 December 2026. §§5, 19.5, 20.3. A stretch clean from time zero is an ordinary
entry: nothing can be old by twelve hundred dwells, and no colony can have formed before the end of
one ancestral search. Its first owner therefore leaves a dated source. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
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
open Ridge Ridge.Barrier
open Stage.Doom
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {b t v u w h r p q T : Time}
    {i k n : ℕ} {dye : Bool}

/-- `youngAt` without a window: the age bound for the first four dwells of one clean column. -/
theorem youngBy (init : j.startBirth) (sight : deepPast j.s j.L j.h x T)
    (small : T ≤ reachSpan j.s) (near : 25*|y-x| ≤ (j.s.next.B:ℤ)) (date : t ≤ T)
    (low : t ≤ 4*j.s.high) (alive : (j.data y t).kind.live) :
    (j.data y t).kind = .germ ∧ (j.data y t).core.val.age.val ≤ 6 := by
  have width : 210*(j.s.B:ℤ) ≤ (j.s.next.B:ℤ) := by
    rw [(limits j.s).1]
    exact_mod_cast Nat.mul_le_mul_right j.s.B (show 210 ≤ j.s.Q from (stages j.s).1)
  have pos : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have clear : FirstHue.cone j y 6 t := by
    intro z edge w when
    apply Fourteen.cover
    rintro r _ cost ⟨l,inside,bad⟩
    have dist : 100*|l-x| ≤ 9*(j.s.next.B:ℤ) := by
      change |z-y| ≤ ((6:ℕ):ℤ)*j.s.B at edge
      change l ∈ Ten.I j.s.B z true at inside
      have bound := Ten.in_I.mp inside
      simp only [ite_true] at bound
      rw [abs_le] at edge
      have before : 25*(y-x) ≤ (j.s.next.B:ℤ) :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) (by decide : (0:ℤ) ≤ 25)).trans near
      have after : 25* -(y-x) ≤ (j.s.next.B:ℤ) :=
        (mul_le_mul_of_nonneg_left (neg_le_abs _) (by decide : (0:ℤ) ≤ 25)).trans near
      rcases le_total 0 (l-x) with b|b
      · rw [abs_of_nonneg b];omega
      rw [abs_of_nonpos b];omega
    have span : T < attribSpan j.s := lt_of_lt_of_le
      (lt_add_of_le_of_pos small (by positivity : 0 < 6*j.s.high)) (inside_full j.s)
    exact sight l dist r (cost.trans (add_le_add_left (when.trans date) _))
      (span.trans_le le_add_self) bad
  have funds := (Sprout.funds j).cover
  unfold lossJ budgetJ at funds
  rw [show attribUnits = 846302829 by decide] at funds
  have n := (stages j.s).1
  have early : t < ((6+1:ℕ):Time)*j.s.low := by
    have rate := (limits j.s).2.2.2.2
    have wait := (limits j.s).2.2.1
    norm_num
    rw [← NNReal.coe_le_coe] at rate low
    rw [← NNReal.coe_lt_coe] at wait ⊢
    push_cast at rate low wait ⊢
    linarith only [low,rate,wait]
  have present : j.present y t := ((Assembly.receiver.design g).present _ _).mpr alive.1
  exact Cradle.Splice.young j init (by omega) clear early present alive

theorem bandSight (dry : j.clearBand o 0 t) (done : q ≤ t) (on : i < j.s.Q) :
    deepPast j.s j.L j.h (Nineteen.place j.s o i) q := by
  intro z near u date _
  have inside : z ∈ Ten.I j.s.next.B o false :=
    protected_pitch on (by rw [sub_self,abs_zero];exact_mod_cast (limits j.s).2.1) near
  apply dry z _ u ((by have := Damage.positive j.s;positivity : (0:Time) < 3*j.s.high).trans_le le_add_self)
    (date.trans (add_le_add_left done _))
  rw [Ten.in_I] at inside
  simp only [Bool.false_eq_true,ite_false] at inside
  unfold Stage.reach
  omega

/-- No member can appear before one whole ancestral search has elapsed. -/
theorem noMember (init : j.startBirth) (dry : j.clearBand o 0 t) (done : q ≤ t)
    (small : q ≤ reachSpan j.s) (mem : belonging j.A o X q) : False := by
  obtain ⟨i,on,rfl⟩ := Cradle.Splice.spot mem
  have clear := bandSight dry done on
  have funds := Sprout.funds j
  have paid := funds.cover
  unfold lossJ budgetJ at paid
  rw [show attribUnits = 846302829 by decide] at paid
  have size := (stages j.s).1
  have pos := Damage.positive j.s
  have nonmember (y : ℤ) (near : 25*|y-Nineteen.place j.s o i| ≤ (j.s.next.B:ℤ)) (w : Time)
      (date : w ≤ q) (low : w ≤ 4*j.s.high) :
      (j.data y w).kind ≠ .member := by
    intro yes
    have germ := youngBy init clear small near date low (by rw [yes];decide)
    exact Kind.noConfusion (yes.symm.trans germ.1)
  have floor : 4*j.s.high < q := by
    by_contra! l
    exact nonmember (Nineteen.place j.s o i) (by rw [sub_self,abs_zero,mul_zero];omega) _ le_rfl l mem.2
  have first : 2*j.s.high ≤ q := (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans floor.le
  have g₀ : Search j.s j.L j.h (Nineteen.place j.s o i) (2*j.s.high) q :=
    ⟨clear,le_rfl,small.trans le_add_self⟩
  have scan := strip_scan (r:=j.r) (c:=j.c) (M:=j.M)
    rfl rfl rfl rfl j.ground clear g₀.old g₀.span
  obtain ⟨k,old⟩ := rooted (j.protocol funds) j.clearClock j.orders scan mem first g₀.span
  have near := k.inside g₀.span
  have root := (scan k.old.x near).short k.dates.2
  by_cases soon : k.old.t ≤ 4*j.s.high
  · exact nonmember _ near _ k.dates.2 soon k.mem.2
  have later := (not_le.mp soon).le
  have past : 2*j.s.high+j.s.high < 4*j.s.high := by rify at pos ⊢;linarith
  have h := initial_segment root (j.table funds) old k.mem past later
  have seen := j.see g₀ near (t:=4*j.s.high) (le_self_add.trans past.le) floor.le
  have live := h.2.2 (4*j.s.high) ⟨le_rfl,later⟩
  have age := (youngBy init clear small near floor.le le_rfl live).2
  obtain ⟨calls⟩ := h.history root past le_rfl seen (k.dates.2.trans g₀.span)
  have price := calls.old (j.table funds) (nonmember _ near _ floor.le le_rfl) k.mem.2
  change j.s.U-1 ≤ (j.data k.old.x (4*j.s.high)).core.val.age.val + calls.n at price
  have count : calls.n ≤ 15000000*j.s.Q := calls.charges
  omega

/-- A clean start supplies the restart at twelve hundred dwells. -/
theorem startEntry (init : j.startBirth) (dry : j.clearBand o 0 t) (room : 1200*j.s.high ≤ t) :
    Entry j o 0 (1200*j.s.high) t := by
  have pos := Damage.positive j.s
  have size := stockWidth j
  have funds := Sprout.funds j
  have paid := funds.cover
  unfold lossJ budgetJ at paid
  rw [show attribUnits = 846302829 by decide] at paid
  refine ⟨dry,?_,⟨le_rfl,?_,fun q done _ i on => bandSight dry done on⟩,?_⟩
  · rw [zero_add];exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  · intro dye mark
    have on : 0 < j.s.Q := by omega
    obtain ⟨old,base,_⟩ := mark 0 on
    have small : 1200*j.s.high ≤ reachSpan j.s := by
      unfold reachSpan
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1200 ≤ 10000000*j.s.Q by omega)) zero_le
    have g₀ : Search j.s j.L j.h (Nineteen.place j.s o 0) (2*j.s.high) (1200*j.s.high) :=
      ⟨bandSight dry room on,le_rfl,small.trans le_add_self⟩
    have col := strip_scan (r:=j.r) (c:=j.c) (M:=j.M)
      rfl rfl rfl rfl j.ground g₀.dry g₀.old g₀.span _ (by simp : 25*|Nineteen.place j.s o 0-Nineteen.place j.s o 0| ≤ _)
    have before : 4*j.s.high ≤ 1200*j.s.high := mul_le_mul_of_nonneg_right (by norm_num) zero_le
    have fit : 12000*j.s.Q+15000000*j.s.Q ≤ lossJ j.s := by
      unfold lossJ budgetJ;rw [show attribUnits = 846302829 by decide];omega
    have bank := Splice.rewind (j.table funds) j.orders col
      (fun _ d => j.see g₀ (by simp) d.1 d.2) g₀.span base old
      fit before le_rfl
    have now := (bank (4*j.s.high) (by change _+j.s.high < _;rify at pos ⊢;linarith) le_rfl).1
    have age : (j.data (Nineteen.place j.s o 0) (4*j.s.high)).core.val.age.val ≤ 6 :=
      (youngBy init (bandSight dry room on) small (by simp) before le_rfl now.live).2
    have cost : j.s.U-1 ≤
        (j.data (Nineteen.place j.s o 0) (4*j.s.high)).core.val.age.val + lossJ j.s := now.age
    unfold lossJ budgetJ at cost
    rw [show attribUnits = 846302829 by decide] at cost
    omega
  intro v _ done y _ hi ⟨z,zone,bad⟩
  refine dry z ?_ y ((by positivity : (0:Time) < 3*j.s.high).trans_le le_add_self)
    (hi.trans (add_le_add_left done _)) bad
  rw [Ten.in_I] at zone
  simp only [Bool.false_eq_true,ite_false] at zone
  unfold Stage.reach
  omega

/-- From a clean start some site must have been old enough to found the colony. -/
theorem startStocked (init : j.startBirth) (dry : j.clearBand o 0 t)
    (row : cohort j.r j.h o t) :
    ¬Spent (g:=g) j o (1200*j.s.high+2400*(j.s.Q:Time)*j.s.high) t := by
  intro spent
  have pos := Damage.positive j.s
  have size := stockWidth j
  have terminal := Sprout.stamped row (show 0 < j.s.Q by omega)
  let w := 1200*j.s.high+2400*(j.s.Q:Time)*j.s.high
  have wide : j.s.high ≤ (j.s.Q:Time)*j.s.high :=
    le_mul_of_one_le_left zero_le (by exact_mod_cast (show 1 ≤ j.s.Q by omega))
  have fee : 1200*j.s.high ≤ (j.s.Q:Time)*j.s.high :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1200 ≤ j.s.Q by omega)) zero_le
  have cap : w+600*(j.s.Q:Time)*j.s.high ≤ reachSpan j.s := by
    unfold w reachSpan
    rw [mul_assoc,mul_assoc,mul_assoc]
    rify at fee pos ⊢
    nlinarith only [fee,pos]
  have wt : w+600*(j.s.Q:Time)*j.s.high < t := by
    by_contra! small
    exact noMember init dry le_rfl (small.trans cap) terminal
  obtain ⟨Y,n,st,finish,act⟩ := firstFrom terminal (le_self_add.trans wt.le) (.inr
    fun X q _ hi mem => noMember init dry (hi.trans wt.le) (hi.trans cap) mem)
  have late : w+600*(j.s.Q:Time)*j.s.high < n := by
    by_contra! small
    exact noMember init dry finish (small.trans cap) act.1
  have floor : 3*j.s.high ≤ (n:Time) :=
    ((mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 1200) zero_le).trans le_self_add).trans st
  rcases Reset.source j o Y n floor act with ⟨Z,r,site,_,hi,bad⟩|⟨_,r,rn,nr,read⟩
  · obtain ⟨k,on,addr⟩ := Cradle.Splice.spot act.1
    rw [addr] at site
    have room : (210:ℤ)*j.s.B ≤ (j.s.next.B:ℤ) := by
      rw [(limits j.s).1]
      exact_mod_cast Nat.mul_le_mul_right j.s.B (stages j.s).1
    have inside : Z ∈ Ten.I j.s.next.B o false := test_interior on (by
      change |Z-Nineteen.place j.s o k| ≤ _ at site
      omega)
    refine dry Z ?_ r ((by positivity : (0:Time) < 3*j.s.high).trans_le le_add_self)
      (hi.trans (add_le_add_left finish _)) bad
    rw [Ten.in_I] at inside
    simp only [Bool.false_eq_true,ite_false] at inside
    unfold Stage.reach
    omega
  have after : w ≤ r := by
    rw [mul_assoc] at late
    rify at late wide nr ⊢
    have := NNReal.coe_nonneg j.s.high
    linarith only [late,wide,nr,this]
  exact spent r ⟨after,rn.le.trans finish⟩ _ read.base
    ⟨read.stock.live,read.stock.former,
      read.stock.age.trans (Nat.add_le_add_left (Nat.zero_le _) _)⟩

end
end Gacs.Paper.Frontier.Cradle.Glass

#print axioms Gacs.Paper.Frontier.Cradle.Glass.startEntry
#print axioms Gacs.Paper.Frontier.Cradle.Glass.startStocked
