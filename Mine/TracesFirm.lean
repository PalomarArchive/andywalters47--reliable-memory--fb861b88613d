module

public import Mine.TracesWhole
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

/-! A member tied through to an end of the band for three dwells stays so until it is lost: the first pitch lost
of its chain would have been open on one side within its last three dwells. A newborn is tied to a donor that
announces only over 22 linked pitches, so it starts tied through. Then no refill is ever lost thin. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Front
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open scoped Classical
noncomputable section
variable {L R : ℤ} {h z₀ z₁ : ℝ} {M J : ℤ → ℝ → Prop} {D : ℤ → ℝ → ℝ → Prop} {Ev : Finset ℝ}

theorem World.firm_right (W : World L R h z₀ z₁ M J D Ev) {x : ℤ} {s E : ℝ} (lx : L ≤ x) (low : z₀ ≤ s)
    (top : E ≤ z₁) (stay : ∀ u, s ≤ u → u ≤ E → M x u)
    (start : ∀ z, s ≤ z → z ≤ s+3*h → right J R x z) : ∀ z, s ≤ z → z ≤ E → right J R x z := by
  have pos := W.pos
  let F := Ev.filter fun w => ∃ y t, x < y ∧ y < R ∧ D y t w ∧ s+3*h < w ∧ w ≤ E
  have breaks {z : ℝ} (sz : s ≤ z) (zE : z ≤ E) (gone : ¬right J R x z) :
      ∃ y t w, x < y ∧ y < R ∧ D y t w ∧ s+3*h < w ∧ w ≤ z := by
    have late : s+3*h ≤ z := by
      by_contra! no
      exact gone (start z sz no.le)
    unfold right at gone
    push Not at gone
    obtain ⟨m,xm,mR,gone⟩ := gone
    obtain ⟨y,t,w,-,xy,yR,d,a,b⟩ := W.break_right lx (by linarith) late (by linarith)
      (fun u p q => stay u (by linarith) (by linarith)) xm mR (start _ (by linarith) le_rfl m xm mR) gone
    exact ⟨y,t,w,xy,yR,d,a,b⟩
  intro z sz zE
  by_contra gone
  have some₁ : F.Nonempty := by
    obtain ⟨y,t,w,xy,yR,d,a,b⟩ := breaks sz zE gone
    exact ⟨w,Finset.mem_filter.mpr ⟨(W.short d).2.2.1,y,t,xy,yR,d,a,by linarith⟩⟩
  obtain ⟨w,hw,least⟩ := Finset.exists_min_image F id some₁
  obtain ⟨-,y,t,xy,yR,d,sw,wE⟩ := Finset.mem_filter.mp hw
  obtain ⟨tw,wt,-,-⟩ := W.short d
  obtain ⟨o,p,q,open₀⟩ := W.wide d (t-2*h) (by linarith) (by linarith)
  have whole : right J R x o := by
    by_contra gone
    obtain ⟨y',t',w',xy',yR',d',a,b⟩ := breaks (by linarith) (by linarith) gone
    have := least w' (Finset.mem_filter.mpr ⟨(W.short d').2.2.1,y',t',xy',yR',d',a,by linarith⟩)
    simp only [id] at this
    linarith
  exact open₀ ⟨whole _ (by omega) (by omega),whole _ (by omega) (by omega)⟩

theorem World.firm_left (W : World L R h z₀ z₁ M J D Ev) {x : ℤ} {s E : ℝ} (xR : x < R) (low : z₀ ≤ s)
    (top : E ≤ z₁) (stay : ∀ u, s ≤ u → u ≤ E → M x u)
    (start : ∀ z, s ≤ z → z ≤ s+3*h → left J L x z) : ∀ z, s ≤ z → z ≤ E → left J L x z := by
  intro z a b
  exact flip_right.mp (W.flip.firm_right (x:=-x) (by omega) low top (fun u p q => by simpa using stay u p q)
    (fun z a b => flip_right.mpr (start z a b)) z a b)
end
end Gacs.Paper.Frontier.Front
namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g o s t u v w z E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s}

/-- For its first four dwells a refill is tied through to one end of the band. -/
def FirmBirth (e : j.RecoveryWindow) (r : Rims j.s) (v : Time) : Prop :=
  ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ dusk j v → e.Refill v k a t w →
    (∀ z ∈ Set.Icc a (a+4*j.s.high), e.toRight r k z) ∨ ∀ z ∈ Set.Icc a (a+4*j.s.high), e.toLeft r k z

/-- No original band member leaves under an order to retire after g, by w. Such a departure needs a band member
already doomed at dawn at an age above U-2Q, while the outside has just passed age 0 (`bay_age` leaves it at most
1126800 steps behind the lips around the circle); it stays doomed and leaves at age U-1. -/
def unretired (e : j.RecoveryWindow) (r : Rims j.s) (v g w : Time) : Prop :=
  ∀ k t w', r.L ≤ k → k < r.R → g < w' → w' ≤ w → e.original v k w' →
    PhysicalRead j.A (Seventeen.baseAt j.A e.y k) t w' → ¬e.orders k t

/-- The member of pitch k is tied through to one end of the band for four dwells from g on. -/
def anchored (e : j.RecoveryWindow) (r : Rims j.s) (k : ℕ) (g : Time) : Prop :=
  (∀ z ∈ Set.Icc g (g+4*j.s.high), e.toRight r k z) ∨ ∀ z ∈ Set.Icc g (g+4*j.s.high), e.toLeft r k z

/-- A refill lost thin more than 900 dwells after every root was anchored once in its life, and no original band
member retired between then and the loss. A retirement in the last 900 dwells is itself a root. -/
def Anchors (e : j.RecoveryWindow) (r : Rims j.s) (v : Time) (T : Finset Time) : Prop :=
  ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ dusk j v → e.Refill v k a t w → ∀ side,
    ¬supportsAt (Control.cells (j.readControl (Seventeen.baseAt j.A e.y k) t)) side →
      ((j.readControl (Seventeen.baseAt j.A e.y k) t).center.2.depth (!side)).val ≤ delta →
        e.nearRoot r v T (grace r k) w ∨ ∃ g, a ≤ g ∧ g+62*j.s.high ≤ t ∧ e.anchored r k g ∧ e.unretired r v g w

/-- No refill that was anchored once is lost thin, if no original band member has retired since. -/
theorem Urgent.never_thin (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Bay r) (seen : e.planted r c (dusk j v)) (kl : r.L ≤ k) (kr : k < r.R)
    (hw : w ≤ dusk j v) (h : e.Refill v k a t w) (ag : a ≤ g) (gt : g+62*j.s.high ≤ t) (firm : e.anchored r k g)
    (loyal : e.unretired r v g w) (side : Bool)
    (bare : ¬supportsAt (Control.cells (j.readControl (Seventeen.baseAt j.A e.y k) t)) side) :
    delta < ((j.readControl (Seventeen.baseAt j.A e.y k) t).center.2.depth (!side)).val := by
  have ll := lane.l
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have hp : (0:ℝ) < j.s.high := by exact_mod_cast pos
  have loss := q.refill_loss f init big lane seen hw kl kr le_rfl h
  have long : a+260*j.s.high < t := by
    obtain ⟨dir,u,born⟩ := h.born
    exact last_margin h.run (born_full f born).ge (q.loss_ready lane hw loss).1
  have gd : dawn j v+j.s.high ≤ g+j.s.high := add_le_add_left (h.after.le.trans ag) _
  obtain ⟨Ev,W⟩ := q.world f init big lane seen hw gd
    (fun k t w' l r g h => loyal k t w' l r (le_self_add.trans_lt g) h)
  have da : (dawn j v:ℝ) ≤ a := by exact_mod_cast h.after.le
  have ag' : (a:ℝ) ≤ g := by exact_mod_cast ag
  have gt' : (g:ℝ)+62*j.s.high ≤ t := by exact_mod_cast gt
  have long' : (a:ℝ)+260*j.s.high < t := by exact_mod_cast long
  have tw : (t:ℝ) < w := by exact_mod_cast h.act.before
  have low : ((g+j.s.high:Time):ℝ) ≤ g+j.s.high := by push_cast; exact le_rfl
  have stay : ∀ u : ℝ, (g:ℝ)+j.s.high ≤ u → u ≤ t → e.Mem k u := by
    intro u au ut
    obtain ⟨u,rfl⟩ := real_date (g:=a) (z:=u) (by linarith)
    have au' : (a:ℝ) ≤ u := by linarith
    exact mem_iff.mpr (h.run.live u ⟨by exact_mod_cast au',by exact_mod_cast ut⟩)
  refine q.end_deep f lane seen hw gd loss ?_ ?_ side bare
  · refine firm.imp (fun G z lo zt => ?_) (fun G z lo zt => ?_) <;>
      have near₀ : (t:ℝ) ≤ z+44*j.s.high := by exact_mod_cast lo
    · refine right_iff.mp (W.firm_right (x:=k) (s:=g+j.s.high) (E:=t) (by omega) low tw.le stay (fun y l u => ?_) z
        (by linarith) (by exact_mod_cast zt))
      obtain ⟨y,rfl⟩ := real_date (g:=g) (z:=y) (by linarith)
      have l' : (g:ℝ) ≤ y := by linarith
      have u' : (y:ℝ) ≤ g+4*j.s.high := by linarith
      exact right_iff.mpr (G y ⟨by exact_mod_cast l',by exact_mod_cast u'⟩)
    refine (left_iff (by omega)).mp (W.firm_left (x:=k) (s:=g+j.s.high) (E:=t) (by omega) low tw.le stay (fun y l u => ?_) z
      (by linarith) (by exact_mod_cast zt))
    obtain ⟨y,rfl⟩ := real_date (g:=g) (z:=y) (by linarith)
    have l' : (g:ℝ) ≤ y := by linarith
    have u' : (y:ℝ) ≤ g+4*j.s.high := by linarith
    exact (left_iff (by omega)).mpr (G y ⟨by exact_mod_cast l',by exact_mod_cast u'⟩)
  have : ((g+j.s.high:Time):ℝ)+61*j.s.high ≤ t := by push_cast; linarith
  exact_mod_cast this

/-- The facts about single refills that are still open, with `thick` replaced by one anchor in the life of
the refill. -/
structure FirmFacts (e : j.RecoveryWindow) (r : Rims j.s) (v : Time) (T : Finset Time) : Prop where
  anchors : e.Anchors r v T
  tips : ∀ {k a t w s}, r.L ≤ k → k < r.R → w ≤ dusk j v → ∀ (h : e.Refill v k a t w), h.openOn s →
    (∃ o ∈ Set.Icc a t,
      (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) o)).healing.val = healSpan) → e.nearRoot r v T 1172 w

theorem Urgent.open_of_firm (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Bay r) (seen : e.planted r c (dusk j v)) {T : Finset Time}
    (h : e.FirmFacts r v T) : e.OpenFacts r v T :=
  ⟨fun kl kr hw g side bare thin => (h.anchors kl kr hw g side bare thin).elim id fun ⟨_,ag,gt,firm,loyal⟩ =>
    (thin.not_gt (q.never_thin f init big lane seen kl kr hw g ag gt firm loyal side bare)).elim,h.tips⟩
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical
noncomputable section

/-- `BayLocal` with `thick` replaced by anchors. -/
def BayFirm : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      offEnds e → ¬e.lit v → ∀ r', Inlet e r' →
        e.planted r' a (lastDate j v) ∧ (e.planted r' a (lastDate j v) →
          ∃ T : Finset Time, T.card ≤ 2 ∧ e.FirmFacts r' v T)

theorem local_of_firm (work : BayFirm) : BayLocal := by
  intro g j init e req i v a b r rem off dark r' shape
  obtain ⟨out,rest⟩ := work g j init e req rem off dark r' shape
  refine ⟨out,fun seen => ?_⟩
  obtain ⟨T,two,facts⟩ := rest seen
  have dl : dusk j v ≤ lastDate j v := (dusk_last j v) ▸ le_self_add
  exact ⟨T,two,rem.toUrgent.open_of_firm (Stage.paid (Assembly.receiver.room g) j) init
    (le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)) shape.bay
    (fun k o z y => seen k o z ⟨y.1,y.2.trans dl⟩) facts⟩

theorem actual_of_six_firm (work : BayFirm) (duel : EndDuel) (tight : NearBrinkArm) (reach : NearReachStill)
    (c : NearGaps) (d : NearEndSeams) : actualOn ‹_› :=
  actual_of_six_local (local_of_firm work) duel tight reach c d
end
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.GTargets.actual_of_six_firm
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.never_thin
