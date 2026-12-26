module

public import Wait.WindowStart

/-! CLAUDE_1, 24 December 2026. §§5, 19.5. The clean start of `Wait/WindowStart`, when only the home of the colony is
clean from time zero. The rest of its reach may be hit early. -/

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
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {b d t v u w h r p q T : Time}
    {i k n : ℕ} {dye : Bool}

/-- Nothing hits the home of the colony up to the end. -/
def Calm (j : MachineStage g) (o : ℤ) (t : Time) : Prop :=
  ∀ z ∈ Ten.I j.s.next.B o false, ∀ u, u ≤ t+3*j.s.high → j.h z u ∉ j.L.L.bad

theorem Calm.sight (calm : Calm (g:=g) j o t) (done : q ≤ t) (on : i < j.s.Q) :
    deepPast j.s j.L j.h (Nineteen.place j.s o i) q := by
  intro z near u date _
  have inside : z ∈ Ten.I j.s.next.B o false :=
    protected_pitch on (by rw [sub_self,abs_zero];exact_mod_cast (limits j.s).2.1) near
  exact calm z inside u (date.trans (add_le_add_left done _))

/-- No member can appear before one whole ancestral search has elapsed. -/
theorem noMember_calm (init : j.startBirth) (calm : Calm (g:=g) j o t) (done : q ≤ t)
    (small : q ≤ reachSpan j.s) (mem : belonging j.A o X q) : False := by
  obtain ⟨i,on,rfl⟩ := Cradle.Splice.spot mem
  have clear := calm.sight done on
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
theorem startEntry_calm (init : j.startBirth) (calm : Calm (g:=g) j o t) (dry : j.clearBand o d t)
    (dp : d+10*j.s.high ≤ 1200*j.s.high) (room : 1200*j.s.high ≤ t) : Entry j o d (1200*j.s.high) t := by
  have pos := Damage.positive j.s
  have size := stockWidth j
  have funds := Sprout.funds j
  have paid := funds.cover
  unfold lossJ budgetJ at paid
  rw [show attribUnits = 846302829 by decide] at paid
  refine ⟨dry,?_,⟨le_rfl,?_,fun q done _ i on => calm.sight done on⟩,?_⟩
  · exact dp
  · intro dye mark
    have on : 0 < j.s.Q := by omega
    obtain ⟨old,base,_⟩ := mark 0 on
    have small : 1200*j.s.high ≤ reachSpan j.s := by
      unfold reachSpan
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1200 ≤ 10000000*j.s.Q by omega)) zero_le
    have g₀ : Search j.s j.L j.h (Nineteen.place j.s o 0) (2*j.s.high) (1200*j.s.high) :=
      ⟨calm.sight room on,le_rfl,small.trans le_add_self⟩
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
      (youngBy init (calm.sight room on) small (by simp) before le_rfl now.live).2
    have cost : j.s.U-1 ≤
        (j.data (Nineteen.place j.s o 0) (4*j.s.high)).core.val.age.val + lossJ j.s := now.age
    unfold lossJ budgetJ at cost
    rw [show attribUnits = 846302829 by decide] at cost
    omega
  intro v _ done y _ hi ⟨z,zone,bad⟩
  exact calm z zone y (hi.trans (add_le_add_left done _)) bad

/-- From a clean start some site must have been old enough to found the colony. -/
theorem startStocked_calm (init : j.startBirth) (calm : Calm (g:=g) j o t)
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
    exact noMember_calm init calm le_rfl (small.trans cap) terminal
  obtain ⟨Y,n,st,finish,act⟩ := firstFrom terminal (le_self_add.trans wt.le) (.inr
    fun X q _ hi mem => noMember_calm init calm (hi.trans wt.le) (hi.trans cap) mem)
  have late : w+600*(j.s.Q:Time)*j.s.high < n := by
    by_contra! small
    exact noMember_calm init calm finish (small.trans cap) act.1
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
    exact calm Z inside r (hi.trans (add_le_add_left finish _)) bad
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
#print axioms Gacs.Paper.Frontier.Cradle.Glass.startEntry_calm
#print axioms Gacs.Paper.Frontier.Cradle.Glass.startStocked_calm
