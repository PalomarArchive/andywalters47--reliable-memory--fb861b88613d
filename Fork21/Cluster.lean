module

public import Fork21.Coverage
public import Loss21.Half
public import Gacs.Paper.Frontier.CradleYoung

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Damage
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen Seventeen.Locus
open Stage WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 6000

variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {s : Level}
    {a b c d h l p q r t u v w z : Time} {m n i k : ℕ} {e : j.New}


/-- The eight-H margin covers all tests used to derive the initial
four-H lower bound on the capture. -/
def Hit (j : MachineStage g) (o : ℤ) (c v : Time) (X : ℤ) (h : Time) : Prop :=
  j.reach o X ∧ c < h+8*j.s.high ∧ h ≤ v+3*j.s.high ∧ j.h X h ∈ j.L.L.bad

structure Cluster (j : MachineStage g) (o : ℤ) (c v : Time) (X : ℤ) (h : Time) : Prop where
  anchor : h = c ∨ Hit j o c v X h
  close : ∀ {y q}, Hit j o c v y q →
    Restore.near (12*(j.s.B:ℤ)) X y ∧ q < h+15*j.s.high ∧ h < q+15*j.s.high

theorem cluster_of (last : LastStamp j e.x c e.v) (hit : Hit j e.x c e.v X h) :
    Cluster j e.x c e.v X h := by
  let l := c-5*j.s.high
  have pos := positive j.s
  have room : 8*j.s.high ≤ j.s.next.high :=
    (mul_le_mul_of_nonneg_right (by norm_num : (8:Time) ≤ 56000001) zero_le).trans
      (le_add_self.trans (loss_room j))
  have paid : j.protectedBand e.x e.a l e.v := by
    apply j.flank_watch e.wideAt (by simp)
    · have left : c ≤ l+5*j.s.high := le_tsub_add
      have low : e.a+j.s.next.high < e.v := e.late
      have high := last.recent
      rify at room left low high ⊢
      linarith only [room,left,low,high]
    have high : e.v ≤ e.a+2*j.s.next.high := e.soon
    rify at room high pos ⊢
    linarith only [room,high,pos]
  have strip {y : ℤ} {q : Time} (bad : Hit j e.x c e.v y q) :
      j.strike e.x l e.v y q := by
    refine ⟨bad.1,?_,bad.2.2⟩
    rcases le_total c (5*j.s.high) with early|late
    · unfold l
      rw [tsub_eq_zero_of_le early]
      exact add_pos_of_nonneg_of_pos zero_le (mul_pos (by norm_num) pos)
    have eq : l+5*j.s.high = c := tsub_add_cancel_of_le late
    have low := bad.2.1
    rify at eq low ⊢
    linarith only [eq,low]
  exact ⟨.inr hit,fun bad => j.near_hit paid (strip hit) (strip bad)⟩

theorem cluster_exists (last : LastStamp j e.x c e.v) :
    ∃ X h, Cluster j e.x c e.v X h := by
  by_cases any : ∃ X h, Hit j e.x c e.v X h
  · obtain ⟨X,h,hit⟩ := any
    exact ⟨X,h,cluster_of last hit⟩
  exact ⟨e.x,c,.inl rfl,fun {y q} hit => (any ⟨y,q,hit⟩).elim⟩

theorem Cluster.far_safe (cluster : Cluster j o c v X h)
    (on : i < j.s.Q) (far : 30*(j.s.B:ℤ) ≤ |X-Splice.pitch j o i|)
    (near : |y-Splice.pitch j o i| ≤ 12*(j.s.B:ℤ))
    (lo : c < q+8*j.s.high) (hi : q ≤ v+3*j.s.high) : j.h y q ∉ j.L.L.bad := by
  have width : (210:ℤ)*j.s.B ≤ j.s.next.B := by
    rw [(limits j.s).1,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (stages j.s).1) (by positivity)
  have site := in_reach (o:=o) (y:=y) j on (by omega)
  intro bad
  have short := (cluster.close ⟨site,lo,hi,bad⟩).1
  unfold Restore.near at short
  rw [abs_le] at near
  rcases le_total X (Splice.pitch j o i) with left|right
  · rw [abs_of_nonpos (sub_nonpos.mpr left)] at far;omega
  rw [abs_of_nonneg (sub_nonneg.mpr right)] at far;omega

theorem Cluster.old_enough (cluster : Cluster j o c v X h)
    (init : j.startBirth) (last : LastStamp j o c v) : 4*j.s.high < c := by
  by_contra! small
  have size := (stages j.s).1
  obtain ⟨i,on,far,_⟩ := shortBridge j o X 0 (by omega)
  let y := Splice.pitch j o i
  have mem : (j.data y c).kind = .member := (last.stamp.1.2.2.2 i on).2
  have cone : FirstHue.cone j y 7 c := by
    intro x dist t endAt
    apply Fourteen.cover
    rintro q _ high ⟨z,whereZ,bad⟩
    change |x-y| ≤ (7:ℤ)*j.s.B at dist
    have box := Ten.in_I.mp whereZ
    change 10*x-31*(j.s.B:ℤ) ≤ 10*z ∧ 10*z < 10*x+41*(j.s.B:ℤ) at box
    have near : |z-y| ≤ 12*(j.s.B:ℤ) := by
      rw [abs_le] at dist ⊢;omega
    have lo : c < q+8*j.s.high := small.trans_lt
      ((mul_lt_mul_of_pos_right (by norm_num : (4:Time) < 8) (positive j.s)).trans_le le_add_self)
    exact cluster.far_safe on far near lo
      (high.trans (add_le_add_left (endAt.trans last.strict.le) _)) bad
  have big : 7+1 < j.s.U := by
    have paid := (funds j).cover
    unfold lossJ budgetJ at paid
    rw [show attribUnits = 846302829 by decide] at paid
    omega
  have early : c < ((7+1:ℕ):Time)*j.s.low := by
    have ratio := (limits j.s).2.2.2.2
    have pos := (limits j.s).2.2.1
    rify at small ratio pos ⊢
    linarith only [small,ratio,pos]
  have alive : j.present y c := (last.stamp.1.2.2.2 i on).1
  have germ := Splice.young j init big cone early alive (by rw [mem];decide)
  exact Kind.noConfusion (mem.symm.trans germ.1)

end
end Gacs.Paper.Frontier.Cradle.Glass.Damage
