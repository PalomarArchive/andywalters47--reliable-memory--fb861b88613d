module

public import Gacs.Paper.Frontier.Healing
public import Gacs.Paper.Frontier.ReceiptWindowGoal
public import Gacs.Paper.Frontier.FloorMove
public import Gacs.Paper.Frontier.ShelterBind
public import Bind22.Result

@[expose] public section

/- Test #6605. The date of the original guard stays fixed. The switch
   can be later than the first observed one at that base. -/
set_option maxHeartbeats 2500000
set_option maxRecDepth 4200
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
namespace Gacs.Paper.Twenty
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L A : Layer} {r : Reader s L A} {h : History ℤ L.S}
    {a u v z : Time} {x : ℤ} {j : Bool}


def Segment (r : Reader s L A) (h : History ℤ L.S) (x : ℤ) (a u v : Time) : Prop :=
  (a ≤ u ∧ switch (decoded r h) x u) ∧ A.L.present (decoded r h x u) ∧
    Seven.nextSwitch (decoded r h) x u v ∧ v ≤ a+2*s.next.high

theorem seg_first (d : discrete h) (safe : protectedReads r h)
    (g : guarded r h x a j) (p : Segment r h x a u v) : captures r h x u := by
  have f := p.1
  exact (capture_at_switch r h d p.2.1 f.2
    (read_prior r h safe g f.1 (p.2.2.1.1.le.trans p.2.2.2))).1

/-- At the second endpoint any terminal stamp is current. The
guard starts early enough to exclude a conflict ending silently
between that stamp and the final reading. -/
theorem seg_terminal (d : discrete h) (safe : protectedReads r h)
    (g : guarded r h x a j) (p : Segment r h x a u v)
    (old : Nineteen.last r h x z v) : z = v := by
  rcases old.1.eq_or_lt with eq|lt
  · exact eq
  have w := p.2.2.1
  have clear := read_prior r h safe g ((p.1).1.trans w.1.le) p.2.2.2
  have read (b : Time) (l : z ≤ b) (e : b ≤ v) :
      decoded r h x b = fromRow r h x z := by
    have q := clear b e (old.2.1.trans_le (add_le_add_left l _))
    exact at_last r h d (earlier_last r h old l e) q.1 q.2
  have before : leftValue (decoded r h) x v (fromRow r h x z) :=
    ⟨z,lt,fun t l e => read t l.le e.le⟩
  rcases w.2.1 with eq|⟨_,b,k⟩
  · exact False.elim (lt.not_ge (eq.symm ▸ zero_le))
  exact False.elim (k ((read v old.1 le_rfl).trans (left_unique before b)))

/-- There is no switch caused by a refresh or an in-place
payload command. The last structural stamp at the final
switch always supplies a fresh packet, if it exists. -/
theorem seg_final (d : discrete h) (safe : protectedReads r h)
    (g : guarded r h x a j) (p : Segment r h x a u v)
    (old : Nineteen.last r h x z v) : captures r h x z := by
  have q := seg_terminal d safe g p old
  subst z
  have w := p.2.2.1
  have f := (p.1).1
  have clear := read_prior r h safe g (f.trans w.1.le) p.2.2.2 v le_rfl
    (old.2.1.trans_le (add_le_add_left old.1 _))
  apply capture_end d (seg_first d safe g p) w.1
    (p.2.2.2.trans (add_le_add_left f _)) p.2.1 _ _ clear old.2.2.1
  · intro t l
    exact throughout (right_discrete (decoded_grid r h d)) w l.1 l.2
  rcases w.2.1 with eq|⟨_,b,k⟩
  · exact False.elim (w.1.not_ge (eq.symm ▸ zero_le))
  exact fun e => k (e.trans (left_unique (unchanged r h d w) b))

end
end Gacs.Paper.Twenty
namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

namespace DateProof
variable {M : Ten.Rob L.S L.D} {c : Controls r}

theorem seg_report (d : discrete h) (safe : protectedReads r h)
    (g : guarded r h x a false) (p : Segment r h x a u v) :
    ∃ z, u ≤ z ∧ priorStamp r h x z v ∧
      Nineteen.storedAt r h x z ∧
      decoded r h x u = fromRow r h x z ∧
      ((candidate r h x v ∧ decoded r h x v = fromRow r h x v ∧
        fromRow r h x z ≠ fromRow r h x v) ∨
       (v = z+Nineteen.lookback s ∧
         (∀ t ∈ Set.Ioc z v, ¬candidate r h x t) ∧ decoded r h x v = U.L.vacancy.vac)) := by
  have fr := p.1
  have w := p.2.2.1
  have shown (t : Time) (q : t ∈ Set.Ico u v) :
      decoded r h x t = decoded r h x u := throughout (right_discrete (decoded_grid r h d)) w q.1 q.2
  obtain ⟨z,k,acc,same⟩ := cutoff d w.2.1 fr.2 w.1
    (fun t q => (shown t q).symm ▸ p.2.1)
  have uz := le_of_not_gt fun b => k.2.2.2 _ b w.1 (Twenty.seg_first d safe g p).1
  have ll : leftValue (decoded r h) x v (fromRow r h x z) :=
    ⟨z,k.1,fun t a b => same t ⟨max_le a.le (uz.trans a.le),b⟩⟩
  have read := Twenty.read_prior r h safe g (fr.1.trans w.1.le) p.2.2.2
    v le_rfl (lt_add_of_pos_right _ (positive s))
  exact ⟨z,uz,k,acc,left_unique (Twenty.unchanged r h d w) ll,
    effect d read.1 read.2 k (different w.2.1 ll)⟩

theorem segment_cases (d : discrete h) (reg : Regular L.L.vacancy s.B h)
    (same : M.L = L.L) (width : M.B = s.B) (large : M.P.upper = s.high)
    (ground : Fifteen.Ground (scene r h c M))
    (safe : protectedReads r h) (cover : guarded r h x a false)
    (p : Segment r h x a u v) :
    ∃ z, u ≤ z ∧ priorStamp r h x z v ∧
      Nineteen.storedAt r h x z ∧
      decoded r h x u = fromRow r h x z ∧
      ((candidate r h x v ∧ decoded r h x v = fromRow r h x v ∧
         fromRow r h x z ≠ fromRow r h x v) ∨
       (v = z+Nineteen.lookback s ∧ decoded r h x v = U.L.vacancy.vac ∧
         ∃ b ∈ ({z,z+halfRead s}:Set Time), secured s L h x b ∧
          ∀ t, middleRead s b t → ¬members r h x t ∧
            (Seventeen.addressed (scene r h c M) x t → ∀ i < s.Q,
              (stateRow r h x t i).age.val < s.Q ∨
                s.U ≤ (stateRow r h x t i).age.val+s.Q))) := by
  obtain ⟨z,uz,q,ready,prev,action⟩ := seg_report d safe cover p
  refine ⟨z,uz,q,ready,prev,action.imp_right ?_⟩
  rintro ⟨exp,absent,vac⟩
  have first := (p.1).1
  have pos := (limits s.next).2.2.1.trans_le (limits s.next).2.2.2.1
  have early : a < z+2*s.next.high :=
    (first.trans uz).trans_lt (lt_add_of_pos_right _ (by positivity))
  have time : z+Nineteen.lookback s ≤ a+3*s.next.high :=
    exp.symm.trans_le (p.2.2.2.trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _))
  rw [exp] at absent
  obtain ⟨b,k,free,failed⟩ :=
    empty_half reg same width large ground.tests cover early time absent
  exact ⟨exp,vac,b,k,free,fun t l =>
    ⟨failed _ l,fun q => cut_or_visible same width ground q (failed t l)⟩⟩

end DateProof

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}


structure Slice (j : Stage p d) where
  y : ℤ
  a : Time
  u : Time
  v : Time
  centered : Twenty.guarded j.r j.h y a false ∧ Twenty.Segment j.r j.h y a u v

namespace Slice
variable (e : j.Slice)

theorem next : Seven.nextSwitch (decoded j.r j.h) e.y e.u e.v := e.centered.2.2.2.1

theorem after_start (stamp : captures j.r j.h e.y e.u) :
    2*j.s.high < e.u := by
  by_contra! brief
  have edge : e.u ≤ 0 + 2*(atLevel p.base j.n).high := by simpa only [zero_add] using brief
  have row := (stamp.2.1 0 zero_le edge).1
  let i := Nineteen.place j.s e.y 0
  have q := row.2.2 0 (show 0 < j.s.Q from lt_of_lt_of_le (by decide) (stages j.s).1)
  have h : j.present i 0 := q.1
  have first := dormant_zero h
  have m : (j.data i 0).kind = .member := q.2
  exact Kind.noConfusion (first.1.symm.trans m)

def window : j.RecoveryWindow where
  y := e.y
  a := e.a
  u := e.u
  v := e.v
  guarded := e.centered.1
  early t h := by
    have edge : 4*j.s.high ≤ j.s.next.high := le_add_self.trans (Closed.look_margin _)
    have charge : 6*j.s.high ≤ 2*j.s.next.high := by
      calc
        _ ≤ (2*4)*j.s.high := mul_le_mul_of_nonneg_right (by norm_num) zero_le
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left edge zero_le
    exact (e.centered.2.1).1.trans_lt (h.trans_le (add_le_add_right charge _))
  past f t h := by
    have charge : attribSpan j.s ≤ 2*j.s.next.high :=
      (le_add_self.trans (history_paid f)).trans (by rw [two_mul]; exact le_self_add)
    exact (e.centered.2.1).1.trans_lt (h.trans_le (add_le_add_right charge _))
  stop := by
    have scale : 4*j.s.high ≤ j.s.next.high := le_add_self.trans (Closed.look_margin _)
    calc
      _ ≤ (e.a+2*j.s.next.high)+j.s.next.high := add_le_add e.centered.2.2.2.2
        ((mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 4) zero_le).trans scale)
      _ = _ := by ring
  after_start := e.after_start

theorem forced_late (c : Core j.s i) (safe : handover j.r j.h)
    (paid : ∀ t ∈ Set.Icc e.u e.v, (∀ w ∈ Set.Ico e.u t, j.belowAt e.y i w) →
      e.window.costed i t) :
    ∃ t ∈ Set.Icc e.u e.v, ¬j.belowAt e.y i t := by
  have discrete₀ := Nineteen.grid p.qread j.w j.n
  have visible : Twenty.protectedReads j.r j.h :=
    fun _ _ => transparent j.r j.h discrete₀ j.ground.regular safe
  obtain ⟨z,uz,w,_,_,action⟩ := DateProof.segment_cases (M:=j.M) (c:=j.c)
    discrete₀ j.ground.regular rfl rfl rfl j.ground visible
    e.centered.1 e.centered.2
  rcases action with h|⟨end',_,b,hb,clean,lost⟩
  · have latest : Nineteen.last j.r j.h e.y e.v e.v :=
      ⟨le_rfl,lt_add_of_pos_right _ (DateProof.positive _),h.1,
        fun _ l g => (l.not_ge g).elim⟩
    have f := seg_first discrete₀ visible e.centered.1 e.centered.2
    have q := seg_final discrete₀ visible e.centered.1 e.centered.2 latest
    have live (t : Time) (l : t ∈ Set.Ico e.u e.v) :
        j.U.L.present (decoded j.r j.h e.y t) := by
      erw [throughout (right_discrete (decoded_grid j.r j.h discrete₀)) e.next l.1 l.2]
      exact e.centered.2.2.1
    have init := (e.centered.2.1).1
    have p₀ : e.v ≤ e.u+2*j.s.next.high :=
      e.centered.2.2.2.2.trans (add_le_add_left init _)
    have link := covers_end discrete₀ f e.next.1.le p₀ live h.1
    obtain ⟨k,uk,kv,_,_,old,hi⟩ :=
      another_capture discrete₀ f q e.next.1 link.2.2.2
    exact ⟨k,⟨uk.le,kv.le⟩,c.late old hi⟩
  have lo : z ≤ b ∧ b+halfRead j.s ≤ e.v := by
    rw [end',two_halves,←add_assoc]
    rcases hb with h|h
    · rw [h]; exact ⟨le_rfl,le_self_add⟩
    rw [Set.mem_singleton_iff.mp h]
    exact ⟨le_self_add,le_rfl⟩
  by_contra! still
  have at_t := RecoveryWindow.internal_read c b
  have date : b+100000000*j.s.high ∈ Set.Icc e.u e.v :=
    ⟨(uz.trans lo.1).trans le_self_add,le_self_add.trans (at_t.2.trans lo.2)⟩
  exact (lost _ at_t).1 (Gacs.Paper.Frontier.rowOn.plain (e.window.internal_full c clean (paid _ date
    (fun w q => still w ⟨q.1,q.2.le.trans date.2⟩))))

theorem paid_duration (room : 400000000 ≤ j.s.plan.R) (safe : handover j.r j.h)
    (repair : e.window.recovery) : e.u+j.s.next.low ≤ e.v := by
  by_contra! short
  have grid := Nineteen.grid p.qread j.w j.n
  have visible : Twenty.protectedReads j.r j.h :=
    fun _ _ => transparent j.r j.h grid j.ground.regular safe
  have first := seg_first grid visible e.centered.1 e.centered.2
  have opening := e.window.opening_of_capture first
  obtain ⟨z,eq⟩ := e.window.window_start opening
  obtain ⟨k,site,shield⟩ := e.window.select_patch room eq.ge
  have paid {u : Time} (h : u ∈ Set.Icc e.u e.v)
      (ready : ∀ w ∈ Set.Ico e.u u, j.beforeEnd e.y k w) : e.window.costed k u := by
    apply e.window.costed_incident (Gap15.affordable room) _ site opening eq shield h
      (fun w g => (ready w g).below)
    intro w r s l g
    exact repair ⟨g,fun t date => ready t ⟨date.1,date.2.trans_lt l⟩,.inl rfl,e.window.unspread_still rfl _,.inl rfl⟩
  have late : ∃ w ∈ Set.Icc e.u e.v, ¬j.beforeEnd e.y k w := by
    by_contra! allEarly
    have complete (u : Time) (h : u ∈ Set.Icc e.u e.v) :=
      paid h (fun w d => allEarly w ⟨d.1,d.2.le.trans h.2⟩)
    obtain ⟨w,date,cut⟩ := e.forced_late site safe (fun u h _ => complete u h)
    exact cut (allEarly w date).below
  refine short.not_ge (paid_threshold (i:=k) (site.space.smaller (by decide))
    (shield.sub (by decide) (le_self_add.trans eq.le) le_rfl)
    (site.young first.2.1.now.1 first.2.1.now.2) ?_ late)
  intro w h b
  have q := paid h b
  exact ⟨q.1.plain,q.2.1⟩

end Slice
end Stage

namespace GTargets
theorem actual.anyWindow (run : actual) (g : Goal)
    (j : Stage (Assembly.receiver.design g) g.val) (init : j.startBirth)
    (e : j.RecoveryWindow) : e.recovery := by
  have asked : need e := trivial
  have paid := Stage.paid (Assembly.receiver.room g) j
  have big := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  apply e.recover_scar paid
  apply Stage.RecoveryWindow.discharge paid init big
  apply Stage.RecoveryWindow.use_slots paid init big
  apply Stage.RecoveryWindow.after_disruption paid init big
  apply Stage.RecoveryWindow.after_charge paid init big
  intro i v a b r incident pending disrupted losses
  by_cases paid : Stage.RecoveryWindow.Spread.exposure e v a
  · by_cases edge : e.Marginal v ∨ Stage.RecoveryWindow.Spread.twice e v a ∨
        Stage.RecoveryWindow.Spread.late e v
    · exact run g j init e asked incident pending disrupted losses paid edge
    obtain ⟨r₀,base⟩ := Stage.RecoveryWindow.fitRims v incident.hitSite (fun h => edge (.inl h))
    exact Stage.RecoveryWindow.Spread.repeatBound incident.toUrgent
      (Stage.paid (Assembly.receiver.room g) j) init
      (le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g))
      (incident.toUrgent.positioned base) (fun h => edge (.inr (.inl h)))
      (fun h => edge (.inr (.inr h)))
  exact Stage.RecoveryWindow.Spread.census incident.toUrgent
    (Stage.paid (Assembly.receiver.room g) j) init
    (le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g))
    incident.hitSite paid


end GTargets
namespace WorkBand.Cycle.MailTime
open Stage Gap15
variable (g : Goal) (j : Stage (Assembly.receiver.design g) g.val)
    (e : j.Task) {y : ℤ} {s t : Time} {side : Bool}

theorem home_dwell (init : j.startBirth) : e.u+j.s.next.low ≤ e.v := by
  let q := Stage.Closed.fromPair j e.x e.a e.u e.v e.openAt e.event
  have room := Assembly.receiver.room g
  exact q.paid_duration (Stage.Pending.room_of_width _ room) (j.guarded_handover room init)
    (GTargets.relight_bound.closed g j init q)

theorem neighbor_dwell (init : j.startBirth)
    (wide : Twenty.guarded j.r j.h e.x e.a true)
    (near : Ten.nearSide j.s.next.B e.x side y)
    (l : soon g j e s) (h : soon g j e t)
    (start : switch (decoded j.r j.h) y s)
    (here : j.U.L.present (decoded j.r j.h y s))
    (final : Seven.nextSwitch (decoded j.r j.h) y s t) :
    s + j.s.next.low ≤ t := by
  have room := Assembly.receiver.room g
  have sml : j.s.next.low/16 ≤ j.s.next.low := by
    rw [← NNReal.coe_le_coe]; push_cast; linarith [NNReal.coe_nonneg j.s.next.low]
  have before : t ≤ e.v := h.2.trans ((add_le_add_right sml _).trans (home_dwell g j e init))
  have left := (Twenty.first j.r j.h e.event).1.trans l.1.le
  let q : j.Slice := ⟨y,e.a,s,t,Floor.guardSide g j e wide near,⟨left,start⟩,here,final,
    before.trans e.event.2.2.2⟩
  exact q.paid_duration (Stage.Pending.room_of_width _ room) (j.guarded_handover room init)
    (GTargets.relight_bound.anyWindow g j init q.window)
end WorkBand.Cycle.MailTime
end
end Gacs.Paper.Frontier
