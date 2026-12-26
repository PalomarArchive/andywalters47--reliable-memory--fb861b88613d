module

public import Door22.Line
public import Door22.OuterGate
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

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus Gap15
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {a b s t u v w T : Time}
  {i k g n m : ℕ} {x y z O : ℤ} {c : Bool} {r : Rims j.s}

theorem unique_column {x y O B i k : ℤ} (hx : x-i*B=O) (hy : y-k*B=O)
    (pos : 0 < B) (near : |x-y| < B) : x = y := by
  rw [abs_lt] at near
  rcases lt_trichotomy i k with l|same|r
  · have h := mul_le_mul_of_nonneg_right (by omega : i+1 ≤ k) pos.le
    rw [add_mul,one_mul] at h
    omega
  · rw [same] at hx
    omega
  have h := mul_le_mul_of_nonneg_right (by omega : k+1 ≤ i) pos.le
  rw [add_mul,one_mul] at h
  omega

namespace DoorLine
variable (l : DoorLine e O c n g)
include l

/-- A nonmember at or beyond the cut cannot be close to Finish. -/
theorem no_old (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (first : g ≤ m) (small : m ≤ 108)
    (day : v+22*j.s.high ≤ t) (last : t ≤ v+60000000*j.s.high)
    (occ : hosted j.A O (xDoor j.s O c n m) t)
    (absent : ¬belonging j.A O (xDoor j.s O c n m) t) :
    ¬Seventeen.durable (atCell j.A ⟨xDoor j.s O c n m,t⟩) (15000000*j.s.Q) := by
  apply q.near_lee_old f init big (c:=c) (m:=m) l.diff l.on l.close (by omega)
    (q.land.drySide.le.trans (le_self_add.trans day)) last (fun _ _ h => l.safe first h) occ
  intro mem
  obtain ⟨w,_,eq,warm,_⟩ := q.near_absent f init big l.diff l.close
  have wt : w ≤ t := (show w ≤ b by rw [eq]; exact le_self_add).trans
    (q.land.drySide.le.trans (le_self_add.trans day))
  have see : viewed j.A (xDoor j.s O c n m) t :=
    fun z zt tz => q.wide_test f eq warm (c:=c) ((l.along small).trans (by omega))
      (fun _ _ h => l.free (by omega) h) (wt.trans_lt tz) (zt.trans last)
  obtain ⟨_,_,_,act⟩ := recent_input j.ground see occ.1
    ((le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 22)).trans (le_add_self.trans day))
  have good := (Twelve.placed (xDoor j.s O c n m) _ ((j.protocol f).table.place _ _ act occ.1)).1 mem
  exact absent ⟨good.symm.trans occ.2,mem⟩

end DoorLine

namespace DoorBank
variable {lo hi : ℤ} (l : DoorBank e r O c n g k lo hi)
include l

theorem at_bank : xDoor j.s O c n (g-1) ∈ Set.Ico lo hi := by
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have edge := l.cut
  have span := l.span
  have h := door_next j O c n (g-1)
  rw [Nat.sub_add_cancel (by have := l.line.low;omega)] at h
  rw [Set.mem_Ico]
  cases c <;> simp [sign] at edge h <;> omega

theorem inner (loc : x ∈ Set.Ico lo hi) (off : Gap15.near j.A x c ∉ Set.Ico lo hi) :
    |Gap15.near j.A x c-Nineteen.place j.s e.y k| < (j.s.B:ℤ) := by
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have rule : Gap15.near j.A x c = if c then x+j.s.B else x-j.s.B := rfl
  have pt := l.protectedAt
  have height := l.span
  rw [Set.mem_Ico] at loc off
  rw [abs_lt]
  cases c <;> simp only [ite_true,ite_false,Bool.false_eq_true] at rule pt <;> omega

theorem stuck (loc : x ∈ Set.Ico lo hi) (h : hosted j.A O x t) :
    ¬endCell (!c) (atCell j.A ⟨x,t⟩).toHead := by
  intro atEnd
  have eq : x-index (atCell j.A ⟨x,t⟩).toHead*j.s.B = O := h.2
  have edge := l.cut
  obtain ⟨base,top⟩ := l.host
  rw [Set.mem_Ico] at loc
  cases c
  · change index (atCell j.A ⟨x,t⟩).toHead = (j.s.Q:ℤ)-1 at atEnd
    rw [atEnd] at eq
    simp only [Bool.false_eq_true,ite_false] at edge
    omega
  change index (atCell j.A ⟨x,t⟩).toHead = 0 at atEnd
  rw [atEnd,zero_mul] at eq
  simp only [ite_true] at edge
  omega

theorem outer (loc : x ∈ Set.Ico lo hi) (off : Gap15.near j.A x (!c) ∉ Set.Ico lo hi)
    (occ : hosted j.A O (Gap15.near j.A x (!c)) t) : Gap15.near j.A x (!c) = xDoor j.s O c n g := by
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have step : Gap15.near j.A x (!c) = if c then x-j.s.B else x+j.s.B := by cases c <;> rfl
  have host : Gap15.near j.A x (!c)-index (atCell j.A ⟨Gap15.near j.A x (!c),t⟩).toHead*j.s.B = O := occ.2
  apply unique_column host (k:=(n:ℤ)-(g:ℤ)*sign c) (by unfold xDoor; ring) pos
  have edge := l.cut
  rw [Set.mem_Ico] at loc off
  rw [abs_lt]
  cases c <;> simp only [ite_true,ite_false,Bool.false_eq_true] at step edge <;> omega

theorem pen (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (cover : e.nearClear r)
    (last : T ≤ v+60000000*j.s.high) (seen : e.planted r a T) (end₀ : u ≤ T)
    (absent : ∀ t ∈ Set.Icc (v+22*j.s.high) u, ¬belonging j.A O (xDoor j.s O c n g) t) :
    Nonempty (SidePen j.fields (Set.Ico lo hi) c O (v+20*j.s.high) (v+22*j.s.high) u) := by
  refine ⟨q.bankRange f c l.low l.high l.span.le last (fun _ loc off _ date =>
    q.kept_bank f cover last seen l.face date (l.inner loc off) l.line.diff.symm)
    (fun _ loc _ h => l.stuck loc h) end₀ ?_⟩
  intro x loc off t day occ old
  have out := l.outer loc off occ
  rw [out] at occ old
  refine l.line.no_old q f init big le_rfl (by have := l.line.high;omega) day.1
    (day.2.trans (end₀.trans last)) occ (absent t day) ?_
  have size := q.core.size
  exact old.imp_right (fun h => by omega)

end DoorBank
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow

