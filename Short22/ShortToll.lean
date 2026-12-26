module

public import Short22.WallSharp
public import Short22.WallToll
public import Mine.TracesFirm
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

namespace Gacs.Paper.Frontier.Front
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open scoped Classical
noncomputable section
variable {L R : ℤ} {h z₀ z₁ s E : ℝ} {M J : ℤ → ℝ → Prop} {D : ℤ → ℝ → ℝ → Prop} {Ev : Finset ℝ}
  {A : ℤ → ℝ → ℕ} {B C : ℤ → ℝ → Prop}

set_option maxHeartbeats 1400000 in
theorem short_toll (W : World L R h z₀ z₁ M J D Ev)
    (G : Slow h s M D) (T : Ties L R s E M J)
    (F : Frame L R h s E M J D A B C)
    (F' : Frame (1-R) (1-L) h s E (fun m => M (-m)) (fun m => J (1-m)) (fun y => D (-y)) (fun m => A (-m))
      (fun m => C (-m)) (fun m => B (-m)))
    (K : WallEnd L R h s E M J C) (X : EndCauses R h s E M J D A)
    (thin : R ≤ L+21) (low : z₀ ≤ s) (top : E ≤ z₁) {n : ℤ} {t w : ℝ}
    (d : D n t w) (late : s+6200*h < w) (room : w+11431*h ≤ E) :
    ∃ m t' w', D m t' w' ∧ s ≤ w' ∧ (∀ u, s ≤ u → u < w' → M m u) ∧
        w ≤ w'+6200*h ∧ w' ≤ w+11300*h := by
  have pos := W.pos
  have V : Wall L R s s (E-31*h) M J C := by
    constructor
    · intro x o y z Lx xR so oy yz _ zE away stay
      obtain ⟨b,ob,by',run,new,side⟩ := F.born Lx xR so (oy.trans yz) (by linarith) away (stay z yz le_rfl)
      have by₀ : b ≤ y := by
        by_contra! yb
        obtain ⟨c,yc,cb,no⟩ := new y yb
        exact no (stay _ yc (cb.le.trans by'))
      have sb := so.trans_lt ob
      obtain ⟨tie,_,_,pre,_,left₀⟩ := kid_left W T F' Lx xR sb (by linarith)
        (side.resolve_right (K.shallow (by omega))) new so ob
      have initial (u : ℝ) (bu : b ≤ u) (u₃ : u ≤ b+3*h) (uz : u ≤ z) : left J L x u := by
        intro m lm mx
        rcases lt_or_eq_of_le mx with m'|rfl
        · exact left₀ u (by linarith) (by linarith) m lm (by omega)
        by_contra lost
        obtain ⟨q,t',w',hq,lq,_,d',a,c⟩ := W.cut Lx xR.le (low.trans sb.le) bu (by linarith) tie lost
        apply (W.short d').2.2.2
        rcases hq with rfl|rfl
        · exact run _ a.le (c.trans uz)
        exact (W.ends (left₀ w' (by linarith) (by linarith) _ lq le_rfl)).2
      intro u yu uz
      rcases le_total z (b+3*h) with small|big
      · exact initial u (by₀.trans yu) (uz.trans small) uz
      exact W.firm_left xR (low.trans sb.le) (by linarith : z ≤ z₁) run
        (fun j a c => initial j a c (c.trans big)) u (by₀.trans yu) uz
    intro x b _ Lx _ _ _ _ _ _ _
    exact K.shallow (by omega)
  by_cases old : ∀ u, s ≤ u → u < w → M n u
  · exact ⟨n,t,w,d,by linarith,old,by linarith,by linarith⟩
  push Not at old
  obtain ⟨o,so,ow,no⟩ := old
  have X' : EndCauses R h s (E-31*h) M J D A :=
    fun ev a c l ne => X ev a c (by linarith) ne
  obtain ⟨ln,nr⟩ := F.band d
  rcases toll_right W G V (F.shorter (by linarith)) X' low (by linarith)
    (by omega) 21 (by omega) d so ow no (by linarith) with early|up|down
  · norm_num at early
    linarith
  · obtain ⟨_,m,t',w',d',⟨p,u,c,f,_⟩,e,g⟩ := up
    exact ⟨m,t',w',d',c.trans f.le,p,by linarith,g⟩
  obtain ⟨m,t',w',d',⟨p,u,c,f,_⟩,_,e,g⟩ := down
  have mr := (F.band d').2
  have small : (m:ℝ)-n ≤ 21 := by
    rw [←Int.cast_sub]
    exact_mod_cast (show m-n ≤ 21 by omega)
  have price := mul_le_mul_of_nonneg_right small (show 0 ≤ 268*h by positivity)
  exact ⟨m,t',w',d',c.trans f.le,p,by linarith,by linarith⟩

end
end Gacs.Paper.Frontier.Front
