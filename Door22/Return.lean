module

public import Door22.Banks
public import Door22.DoorBirth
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

namespace DoorBank
variable {lo hi : ℤ} (l : DoorBank e r O c n g k lo hi) (q : e.Urgent i v a b)
    (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (cover : e.nearClear r) (last : T ≤ v+60000000*j.s.high) (seen : e.planted r a T)
include l q f init big

theorem past (edge : if c then (n:ℤ) ≤ center j.s+86 else center j.s ≤ (n:ℤ)+86)
    (first : g ≤ m+2) (small : m ≤ 108) (lo : b ≤ t+10*j.s.high) (hi : t+3*j.s.high ≤ b) :
    ¬belonging j.A O (xDoor j.s O c n m) t := by
  intro own
  have bound := l.line.low
  by_cases deep : if c then (n:ℤ)+22 ≤ center j.s else center j.s+22 ≤ (n:ℤ)
  · refine q.past_inner f init big (c:=c) (m:=m) l.line.diff l.line.on l.line.close deep (by omega) own
      (lo.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)) ?_
    rcases q.land.choice with same|gone
    · exact .inl (hi.trans same.le)
    exact .inr ((add_le_add_left (le_self_add.trans hi) _).trans gone.le)
  exact q.center_past f big Contested.clip_clear (c:=c) (m:=m) l.line.diff l.line.on l.line.close (by
    cases c <;> simp only [Bool.false_eq_true,ite_true,ite_false] at edge deep ⊢ <;> omega)
    (by omega) small lo hi own

include cover last seen
set_option maxHeartbeats 1500000 in
/-- No inward return, on both orientations of the foreign lattice.
The early case uses three genuine, dated births. The late case uses
a pen of the same 21 pitches at each earlier read. -/
theorem blocked (edge : if c then (n:ℤ) ≤ center j.s+86 else center j.s ≤ (n:ℤ)+86)
    (first : g ≤ m) (small : m ≤ 108) (day : v+22*j.s.high ≤ t) (stop : t ≤ T) :
    ¬belonging j.A O (xDoor j.s O c n m) t := by
  have dl := l.line
  have low := dl.low
  have high := dl.high
  obtain ⟨w,_,eq,warm,_⟩ := q.near_absent f init big dl.diff dl.close
  let A := w+299999999987*j.s.high
  have ref : A+3*j.s.high+10*j.s.high = b := by unfold A;rw [eq];ring
  have pay : v ≤ A+33*j.s.high := q.land.room.trans_eq (by rw [←ref];ring)
  have begin₀ : A+3*j.s.high ≤ v+22*j.s.high :=
    (le_self_add.trans_eq ref).trans (q.land.drySide.le.trans le_self_add)
  have opened : GateTrack j O c v A T (xDoor j.s O c n) g 108 := by
    refine ⟨by omega,by omega,pay,door_in j O c n,door_out j O c n,?_,?_,?_⟩
    · intro z τ
      have wz : w < z+j.s.high := (show w ≤ A from le_self_add).trans_lt
        (τ.1.trans_lt (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered)))
      have zT : z ≤ T := τ.2.trans ((add_le_add_right
        (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans (begin₀.trans (day.trans stop)))
      exact q.wide_test f eq warm (c:=c) ((dl.along (m:=g-1) (by omega)).trans (by omega))
        (fun _ _ h => dl.free (by omega) h) wz (zT.trans last)
    · intro p front bound t₀ early done own
      have before : b ≤ t₀+10*j.s.high := ref.ge.trans (add_le_add_left early _)
      obtain ⟨dir,u,w,birth,parent,rest,way⟩ := q.cross_step f init big (c:=c) (g:=(n:ℤ)-p*sign c)
        ref dl.diff dl.on dl.close (y:=xDoor j.s O c n p)
        (fun _ _ h => dl.free (by omega) h) (fun way _ _ h => dl.beside front way h)
        rfl (dl.along bound) (fun _ lo hi => l.past q f init big edge front bound lo hi)
        own before (done.trans last)
      refine ⟨dir,u,w,birth,parent,rest,?_⟩
      intro ne
      cases c <;> cases dir <;> simp [sign] at way edge ne <;> omega
    · intro u _ done absent
      exact ⟨_,l.at_bank,l.pen q f init big cover last seen done absent⟩
  exact opened.safe f begin₀ first small (begin₀.trans day) stop

/-- Uniform foreign-letter bound on a true overhang. Deep central
overlap also clears every pitch out to the enlarged cut. -/
theorem no_foreign (first : g ≤ m) (small : m ≤ 22)
    (day : t ∈ Set.Icc (v+22*j.s.high) T)
    (occ : hosted j.A O (xDoor j.s O c n m) t) :
    ¬Seventeen.durable (atCell j.A ⟨xDoor j.s O c n m,t⟩) (15000000*j.s.Q) := by
  refine l.line.no_old q f init big first (by omega) day.1 (day.2.trans last) occ ?_
  by_cases edge : if c then (n:ℤ) ≤ center j.s+86 else center j.s ≤ (n:ℤ)+86
  · exact l.blocked q f init big cover last seen edge first (by omega) day.1 day.2
  intro own
  refine q.narrow_early f init big (c:=c) (m:=m) l.line.diff l.line.on l.line.close
    (by omega) ?_ own ?_ (day.2.trans last) (fun _ _ h => l.line.safe first h)
  · cases c <;> simp only [ite_true,ite_false,Bool.false_eq_true] at edge ⊢ <;> omega
  exact q.land.drySide.le.trans (le_self_add.trans (day.1.trans le_self_add))

end DoorBank
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow

