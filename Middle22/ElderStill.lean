module

public import Middle22.Still
public import Middle22.ElderToll
public import Middle22.TracesElder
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

/-! A stretch without a loss, from the support rule and one date after which no original member retires. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g o s t u v w x z E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s} {dir : Bool}

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (lane : e.Bay r) (seen : e.planted r c (dusk55 j v)) (lends : j.Lends) (Td : T ≤ dusk55 j v)
  (gd : dawn j v+j.s.high ≤ g) (loyal : e.centreUnretired r v g T)
include q f init big lane seen lends Td gd loyal

/-- `Front.toll` for the physical band, in real dates. -/
theorem Urgent.toll (gs : g+25333*j.s.high ≤ s) (ET : E+40*j.s.high ≤ T) {n : ℤ} {t w : ℝ}
    (h : e.CentreLost r v T g n t w) (late : s+23500*j.s.high ≤ w) (room : w+5800*j.s.high ≤ E) :
    (∃ m t' w', e.CentreLost r v T g m t' w' ∧ (∀ u, (s:ℝ) ≤ u → u < w' → e.Mem m u) ∧ w' ≤ w+5700*j.s.high ∧
      w ≤ w'+22900*j.s.high) ∨
    ∃ z, w ≤ z+22900*j.s.high ∧ z ≤ w+5700*j.s.high ∧ ∀ y t' w', e.CentreLost r v T g y t' w' → ¬z < w' := by
  have ll := lane.l
  have hh := lane.h
  have thin : r.R ≤ r.L+21 := by
    have := r.middle (by omega) (by omega)
    unfold delta at this
    omega
  have ET' : E ≤ T := le_self_add.trans ET
  have gs₁ : g+133*j.s.high+25200*j.s.high ≤ s := by
    refine le_trans (le_of_eq ?_) gs
    ring
  have gs₀ : g+133*j.s.high ≤ s := le_self_add.trans gs₁
  obtain ⟨Ev,W⟩ := q.world55 f init big lane seen Td gd loyal
  have G₀ := q.settled f init big lane seen lends Td gd loyal (s:=g+133*j.s.high) le_rfl ET
  have G := q.settled f init big lane seen lends Td gd loyal gs₀ ET
  have low : (g:ℝ) ≤ (g+133*j.s.high:Time) := by exact_mod_cast (le_self_add : g ≤ g+133*j.s.high)
  have top : (E:ℝ) ≤ T := by exact_mod_cast ET'
  have ties₀ : Front.Ties (r.L:ℤ) (r.R:ℤ) (((g+133*j.s.high:Time):ℝ)+25200*j.s.high) (E:ℝ) e.Mem e.Tie := G₀.ties W (by exact_mod_cast thin) low top
  have low₁ : ((g+133*j.s.high:Time):ℝ)+25200*j.s.high ≤ s := by exact_mod_cast gs₁
  have ties : Front.Ties (r.L:ℤ) (r.R:ℤ) (s:ℝ) (E:ℝ) e.Mem e.Tie :=
    fun a b c d e' f' => ties₀ a b (low₁.trans c) d e' f'
  exact Front.toll W ⟨G.late⟩ ties (q.half_left f init big lane seen lends Td gd loyal gs₀ ET)
    (q.half_right f init big lane seen lends Td gd loyal gs₀ ET) (by exact_mod_cast thin)
    (by exact_mod_cast (le_self_add.trans gs₀ : g ≤ s)) top h late room
end

/-- Every loss is near the loss of a member that stood since s, near the last loss, or near dusk55. -/
theorem Urgent.tolled (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (lane : e.Bay r) (seen : e.planted r c (dusk55 j v)) (lends : j.Lends) (gd : dawn j v+j.s.high ≤ g)
    (loyal : e.centreUnretired r v g (dusk55 j v)) (gs : g+25333*j.s.high ≤ s) :
    ∃ T : Finset Time, T.card ≤ 2 ∧ e.Tolled r v s T := by
  have hh := lane.h
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have hp : (0:ℝ) < j.s.high := by exact_mod_cast pos
  have gs₀ : g ≤ s := le_self_add.trans gs
  obtain ⟨E,hE⟩ : ∃ E, E+40*j.s.high = dusk55 j v := ⟨v+3038775*j.s.high,by unfold dusk55; ring⟩
  -- the losses with no loss long after them
  let Z : Set Time := {w | w ≤ dusk55 j v ∧ (∃ n t, e.CentreLost r v (dusk55 j v) g n t w) ∧
    ∃ z : ℝ, z ≤ w+5700*j.s.high ∧ ∀ y t' w', e.CentreLost r v (dusk55 j v) g y t' w' → ¬z < w'}
  have bound : BddAbove Z := ⟨dusk55 j v,fun w h => h.1⟩
  refine ⟨{E-5800*j.s.high,sSup Z-5700*j.s.high},Finset.card_le_two,?_⟩
  intro k w kl kr wd h
  obtain ⟨sw,dead,c',sc,cw,live⟩ := h
  have sc₀ : s ≤ c' := le_self_add.trans sc
  obtain ⟨t,w',loss,cw',ww',alive⟩ := q.loss_between55 f init big lane seen le_rfl gd
    (fun k t w a b c d => loyal k t w a b c d) kl kr (gs₀.trans sc₀) cw.le wd (live c' ⟨le_rfl,cw⟩) dead
  obtain rfl : w = w' := by
    by_contra ne
    exact loss.gone (live w' ⟨cw'.le,lt_of_le_of_ne ww' (Ne.symm ne)⟩)
  have lost : e.CentreLost r v (dusk55 j v) g k t w := ⟨k,t,w,rfl,rfl,rfl,loss,(gs₀.trans sc₀).trans_lt cw⟩
  rcases lt_or_ge E (w+5800*j.s.high) with near₀|room
  · refine .inl ⟨_,Finset.mem_insert_self _ _,tsub_le_iff_right.mpr near₀.le,?_⟩
    have : E ≤ E-5800*j.s.high+5800*j.s.high := le_tsub_add
    refine wd.trans (hE ▸ (add_le_add_left this _).trans (le_trans (le_of_eq ?_) (add_le_add_right
      (mul_le_mul_of_nonneg_right (show (5840:Time) ≤ ((6000:ℕ):Time) by norm_num) zero_le) _)))
    ring
  have sw' : (s:ℝ)+24000*j.s.high < w := by exact_mod_cast sc.trans_lt cw
  rcases q.toll f init big lane seen lends le_rfl gd loyal gs hE.le lost (by linarith) (by exact_mod_cast room) with
    ⟨_,_,_,⟨m,t',o,rfl,rfl,rfl,old,go⟩,stay,ow,wo⟩|⟨z,wz,zw,none⟩
  · refine .inr ⟨m,o,old.lo,old.hi,⟨?_,?_,old.gone,fun u hu => ?_⟩,?_,?_⟩
    · have : (s:ℝ) < o := by linarith
      exact_mod_cast this
    · have tb : t' < o := old.act.before
      exact .inr ⟨_,⟨t',tb,fun u h₁ h₂ => old.act.held u h₁.le h₂⟩,fun eq => old.gone (by
        unfold member; rw [eq]; exact old.live)⟩
    · exact mem_iff.mp (stay u (by exact_mod_cast hu.1) (by exact_mod_cast hu.2))
    · have : (o:ℝ) ≤ w+6000*j.s.high := by linarith
      exact_mod_cast this
    have : (w:ℝ) ≤ o+24000*j.s.high := by linarith
    exact_mod_cast this
  have mem : w ∈ Z := ⟨wd,⟨k,t,lost⟩,z,zw,none⟩
  refine .inl ⟨_,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),?_,?_⟩
  · refine tsub_le_iff_right.mpr (csSup_le ⟨w,mem⟩ ?_)
    rintro w₁ ⟨-,⟨n₁,t₁,l₁⟩,-⟩
    have := none _ _ _ l₁
    push Not at this
    have : (w₁:ℝ) ≤ w+5700*j.s.high := this.trans zw
    exact_mod_cast this
  have lift : sSup Z ≤ sSup Z-5700*j.s.high+5700*j.s.high := le_tsub_add
  refine (le_csSup bound mem).trans (lift.trans ?_)
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

/-- A free slot in every bay, once no original member retires from a date at most 570000 dwells after dawn on. -/
theorem Urgent.bay_still_of_lends (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Bay r) (out : e.planted r a (GTargets.lastDate55 j v)) (lends : j.Lends)
    (dry : e.settledDry r (dawn j v) (dusk55 j v)) (gd : dawn j v+j.s.high ≤ g)
    (dg : g ≤ dawn j v+570000*j.s.high) (loyal : e.centreUnretired r v g (dusk55 j v)) :
    ∃ n, 1 ≤ n ∧ n ≤ 54 ∧ e.Still r a v n := by
  have dl : dusk55 j v ≤ GTargets.lastDate55 j v := (dusk_last55 j v) ▸ le_self_add
  have seen : e.planted r a (dusk55 j v) := fun k o z y => out k o z ⟨y.1,y.2.trans dl⟩
  obtain ⟨T,two,root⟩ := q.tolled f init big lane seen lends gd loyal le_rfl
  refine q.bay_still_of_free55 f init big lane out (q.tolled_stretch f init big lane seen dry two
    (le_self_add.trans (gd.trans le_self_add)) ?_ root)
  refine (add_le_add_left dg _).trans ?_
  rw [add_assoc,←add_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.bay_still_of_lends
