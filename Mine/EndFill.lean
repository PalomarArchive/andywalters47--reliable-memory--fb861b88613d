module

public import Mine.ReachBudget
public import Mine.ShoreStill
public import Mine.Sticky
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

/-! Holes near an end fill as fast as elsewhere. While no colony overlapping ours stands in the opening, a stretch of 2600
dwells without a loss or an arrival leaves no pitch empty, also in an opening that reaches an end. So the row is full
111,800 dwells after the last loss, and five quiet slots do what `NearReachRun` asked of 87. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d}

theorem RimLate.wider {o : ℤ} {a b c g : Time} (h : j.RimLate o c g) (ac : a ≤ c) (gb : g ≤ b) : j.RimLate o a b := by
  obtain ⟨y,z,v,t,h₁,h₂,h₃,h₄,h₅,av,vt,tv,tb,rest⟩ := h
  exact ⟨y,z,v,t,h₁,h₂,h₃,h₄,h₅,ac.trans av,vt,tv,tb.trans gb,rest⟩

namespace RecoveryWindow
variable {e : j.RecoveryWindow} {r : Rims j.s} {i k m n E : ℕ} {a b c g s t u v w : Time}

/-- `near_fixed` at an end. -/
theorem Urgent.brim_fixed (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (shape : e.Brim r) (later : v+45490*j.s.high ≤ u)
    (ord : purged j.A u ≤ t) (last : t ≤ v+60000000*j.s.high) (seen : e.planted r a t)
    (none : ∀ k, r.L ≤ k → k < r.R → ¬fell j e.y k (purged j.A u) t)
    (still : ¬e.arrival r (purged j.A u) t) (clean : j.Swept e.y r (purged j.A u) t) :
    Support.Fixed j e.y r (purged j.A u) t := by
  have date : v ≤ u := le_self_add.trans later
  have lo : a ≤ purged j.A u := le_self_add.trans
    (q.land.near.le.trans (q.land.drySide.le.trans (date.trans le_self_add)))
  have ext (k) (on : k < j.s.Q) (out : k < r.L ∨ r.R ≤ k) :=
    (seen k ⟨on,out⟩ _ ⟨lo,ord⟩).1
  refine ⟨ord,span_rows q.hit q.room date last,
    q.verge_kept f shape.clear date last seen clean ?_,ext,?_,?_⟩
  · intro n ln nr c uc _ live h ch ht
    exact stays_member (none n ln nr) uc ch ht live
  · intro k on z period here
    by_cases out : k < r.L ∨ r.R ≤ k
    · exact ext _ on out
    rcases period.1.eq_or_lt with eq|earlier
    · rwa [eq]
    exact Classical.byContradiction fun missing => still
      ⟨k,by omega,by omega,missing,z,⟨earlier,period.2⟩,here⟩
  intro k _ kr z d₀ d₁ other live
  have begin₀ : v+51190*j.s.high ≤ purged j.A u := by
    rw [show v+51190*j.s.high=v+45490*j.s.high+5700*j.s.high by ring]
    exact add_le_add_left later _
  exact (Nat.le_add_right _ _).trans_lt
    (q.after_clearance f init big (kr.trans_le r.inside) ⟨begin₀.trans d₀,d₁.trans last⟩ other live)

/-- No pitch is missing in a stretch of 2600 dwells with constant membership, also at an end. -/
theorem Urgent.brim_no_hole (q : e.Urgent i v a b) (f : funded j.s)
    (shape : e.Brim r) (h : Support.Fixed j e.y r c g)
    (later : v+5654*j.s.high ≤ c) (long : c+2600*j.s.high ≤ g)
    (last : g ≤ v+60000000*j.s.high)
    (clean : j.Swept e.y r c g) (rim : ¬j.RimLate e.y c g) :
    ∀ k < j.s.Q, member j.A (Seventeen.baseAt j.A e.y k) c := by
  by_contra! hole
  obtain ⟨k₀,on₀,gone₀⟩ := hole
  have inside : r.L ≤ k₀ ∧ k₀ < r.R := by
    by_contra out
    exact gone₀ (h.outside k₀ on₀ (by omega))
  obtain ⟨n₀,hn₀,at₀⟩ := r.covers inside.1 inside.2
  have some₀ : ∃ n, n < r.length ∧ ¬member j.A (r.point j.A e.y (n+1)) c :=
    ⟨n₀,hn₀,by unfold Rims.point; rw [at₀]; exact gone₀⟩
  obtain ⟨n,⟨turn,empty⟩,least⟩ : ∃ n, (n < r.length ∧ ¬member j.A (r.point j.A e.y (n+1)) c) ∧
      ∀ m < n, ¬(m < r.length ∧ ¬member j.A (r.point j.A e.y (m+1)) c) :=
    ⟨Nat.find some₀,Nat.find_spec some₀,fun m hm => Nat.find_min some₀ hm⟩
  have donor : member j.A (r.point j.A e.y n) c := by
    cases n with
    | zero => exact h.outside _ r.donor.1 r.donor.2.1
    | succ n =>
      by_contra no
      exact least n (Nat.lt_succ_self n) ⟨by omega,no⟩
  have big {s t : Time} (st : s ≤ t) : c+s*j.s.high ≤ c+t*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _
  have top : c+400*j.s.high+2174*j.s.high ≤ g := by
    rw [add_assoc,←add_mul]
    exact (big (by norm_num)).trans long
  have solo := h.solo f turn donor empty (c:=c+400*j.s.high) (big (by norm_num)) top
    (.inr fun t ht => h.deep_kept f turn (ht.2.trans top)
      (h.read_depth f turn donor empty ((big (by norm_num)).trans ht.1) (ht.2.trans top))
      t le_rfl (ht.2.trans top))
  let u : Time := c+400*j.s.high+4*j.s.high
  have ue : u = c+404*j.s.high := by change c+400*j.s.high+4*j.s.high = _; ring
  have fin : stepEnd j.A u = c+2306*j.s.high := by
    change c+400*j.s.high+4*j.s.high+1902*j.s.high = _; ring
  have cg : stepEnd j.A u+267*j.s.high ≤ g := by
    rw [fin,add_assoc,←add_mul]
    exact (big (by norm_num)).trans long
  have ug : stepEnd j.A u ≤ g := le_self_add.trans cg
  have vu : v ≤ u := by
    rw [ue]
    exact (le_self_add.trans later).trans le_self_add
  have aim := r.motion turn
  have shoulder := solo.shoulder j.fills (actualFast j) (actualStrict j).watch (actualReset j)
    j.writesFace (fun _ => rfl)
  have gap (t : Time) (ht : t ∈ Set.Icc c g) : ¬member j.A (r.point j.A e.y (n+1)) t :=
    fun m => empty (h.early _ (aim.2.1.trans_le r.inside) t ht m)
  have cu : c ≤ u := by rw [ue]; exact le_self_add
  have warm : v+20*j.s.high ≤ c :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans later
  have gu : c+2*j.s.high ≤ u := by rw [ue]; exact big (by norm_num)
  have big₂ {z : Time} (first : u ≤ z) : c+200*j.s.high ≤ z := by
    refine le_trans ?_ first
    rw [ue]
    exact big (by norm_num)
  have rivals : Rivals j.A j.portal (r.point j.A e.y (n+1)) r.rightward u (stepEnd j.A u) := by
    refine ⟨?_,?_,fun t first stop _ => q.brim_free f shape clean aim.1 aim.2.1 warm last
      (big₂ first) (cu.trans first) (stop.trans ug),?_⟩
    · intro y at₀ t first stop wait
      exact q.brim_rival f shape clean rim aim.1 aim.2.1 at₀ warm last (gu.trans first) (stop.trans ug) wait
    · intro right t first stop wait _ _ _ paid
      exact q.verge_other f clean aim.1 aim.2.1 shape.near q.core.size rfl right warm last ⟨cu.trans first,stop.trans ug⟩ wait.1 paid
    exact fun y at₀ t first stop => q.swept_weak f clean aim.1 aim.2.1 at₀ warm last ⟨cu.trans first,stop.trans ug⟩
  obtain ⟨t,ut,tu,done⟩ := Seventeen.turn (j:=r.rightward) (x:=r.point j.A e.y (n+1)) (a:=u)
    (j.protocol f) j.fills j.writesFace (fun _ => ⟨q.service_zone (aim.2.1.trans_le r.inside) vu
      (ug.trans last),by rw [r.neighbor j.A e.y turn]; exact shoulder,rivals⟩)
  exact gap t ⟨cu.trans ut,tu.trans ug⟩ done

theorem Urgent.brim_full_from (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (shape : e.Brim r) (last : t ≤ v+60000000*j.s.high)
    (out : e.planted r a t) (base : v+51190*j.s.high ≤ s) (few : (e.bare r s).card ≤ E)
    (long : pace j s (E+1) ≤ t) (none : ∀ k, r.L ≤ k → k < r.R → ¬fell j e.y k s t)
    (clean : j.Swept e.y r s t) (rim : ¬j.RimLate e.y s t) :
    ∀ w ∈ Set.Icc (pace j s (E+1)) t, ∀ k < j.s.Q, member j.A (Seventeen.baseAt j.A e.y k) w := by
  have first : pace j s 0 = s := by simp [pace]
  have low (n : ℕ) : s ≤ pace j s n := le_self_add
  have fin (n : ℕ) (hn : n ≤ E+1) : pace j s n ≤ t := (pace_mono j s hn).trans long
  obtain ⟨c,hc,same⟩ := still_count (e:=e) (r:=r) (E:=E) (pace_mono j s) (by rwa [first])
    (fun k lk kr bad => none k lk kr (fell_mono (low 0) long bad))
  have seen : e.planted r a (pace j s (c+1)) := fun k o z y =>
    out k o z ⟨y.1,y.2.trans (fin (c+1) (by omega))⟩
  obtain ⟨D,hD⟩ := exists_add_of_le (base.trans (low c))
  have pu : purged j.A (v+45490*j.s.high+D) = pace j s c := by
    rw [hD]; change v+45490*j.s.high+D+5700*j.s.high = _; ring
  have ord : pace j s c ≤ pace j s (c+1) := pace_mono j s (Nat.le_succ c)
  have fixed : Support.Fixed j e.y r (pace j s c) (pace j s (c+1)) := by
    have := q.brim_fixed (u:=v+45490*j.s.high+D) (t:=pace j s (c+1)) f init big shape le_self_add
      (by rw [pu]; exact ord) ((fin (c+1) (by omega)).trans last) seen
      (fun k lk kr bad => none k lk kr (fell_mono (by rw [pu]; exact low c)
        (fin (c+1) (by omega)) bad)) (by rw [pu]; exact same)
      (by rw [pu]; exact clean.shorter (low c) (fin (c+1) (by omega)))
    rwa [pu] at this
  have date : v+5654*j.s.high ≤ pace j s c :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans (base.trans (low c))
  have full := q.brim_no_hole f shape fixed date (le_of_eq (by unfold pace; push_cast; ring))
    ((fin (c+1) (by omega)).trans last)
    (clean.shorter (low c) (fin (c+1) (by omega))) (fun h => rim (h.wider (low c) (fin (c+1) (by omega))))
  have start : pace j s c ≤ pace j s (E+1) := pace_mono j s (by omega)
  intro w hw k on
  by_cases band : r.L ≤ k ∧ k < r.R
  · exact stays_member (none k band.1 band.2) (low c) (start.trans hw.1) hw.2 (full k on)
  exact (out k ⟨on,by omega⟩ w ⟨le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
    ((le_self_add.trans base).trans ((low _).trans hw.1)))),hw.2⟩).1


theorem EndCore.shorter (h : e.EndCore r a b) (ac : a ≤ c) (gb : g ≤ b) : e.EndCore r c g :=
  fun t ht => h t ⟨ac.trans ht.1,ht.2.trans gb⟩

/-- What is asked of an opening that reaches an end in the five slots from m on. -/
structure ReachShort (e : j.RecoveryWindow) (r : Rims j.s) (v : Time) (m : ℕ) : Prop where
  one : 1 ≤ m
  room : m ≤ 990
  /-- no pitch of the opening is lost -/
  quiet : ∀ k, r.L ≤ k → k < r.R → ¬fell j e.y k (slot j v m) (slot j v (m+4)+3700*j.s.high)
  /-- no colony with its centre close to the reached end has a member in the opening -/
  core : e.EndCore r (slot j v m) (slot j v (m+4)+3700*j.s.high)
  rim : ¬j.RimLate e.y (slot j v m) (slot j v (m+4)+3700*j.s.high)
  turned : (∀ t ∈ Set.Icc (j.observeAt (slot j v (m+2)) r) (j.warmEnd (slot j v (m+2)) r), ∀ k, k+1 < j.s.Q →
    joint j.A e.y t k) →
      j.EndTurned e.y r (j.observeAt (slot j v (m+2)) r) (j.warmEnd (slot j v (m+2)) r)

theorem ReachShort.pick (h : e.ReachShort r v m) (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (shape : e.Brim r) (seen : e.planted r a (slot j v (m+4)+3700*j.s.high))
    (clean : j.Swept e.y r (slot j v m) (slot j v (m+4)+3700*j.s.high)) :
    e.Still r a v (m+2) ∧ e.Still r a v (m+3) := by
  have step (n l : ℕ) (hnl : n ≤ l) : slot j v n+3700*j.s.high ≤ slot j v l+3700*j.s.high :=
    add_le_add_left (slot_mono j v hnl) _
  have base : v+51190*j.s.high ≤ slot j v m := by
    refine le_trans ?_ (slot_mono j v h.one)
    unfold slot
    rw [add_assoc,Nat.cast_one,one_mul,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have last : slot j v (m+4)+3700*j.s.high ≤ v+60000000*j.s.high := by
    refine (step (m+4) 1000 (by have := h.room; omega)).trans ?_
    unfold slot
    rw [show v+45490*j.s.high+((1000:ℕ):Time)*(54475*j.s.high)+3700*j.s.high = v+54524190*j.s.high by push_cast; ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have few : (e.bare r (slot j v m)).card ≤ 42 := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Nat.card_Ico]
    have := r.ends
    unfold delta at this
    omega
  have ready : pace j (slot j v m) (42+1) ≤ slot j v (m+2)+3700*j.s.high := by
    unfold pace slot
    rw [show v+45490*j.s.high+((m+2:ℕ):Time)*(54475*j.s.high)+3700*j.s.high =
      v+45490*j.s.high+(m:Time)*(54475*j.s.high)+112650*j.s.high by push_cast; ring,
      show (((42+1:ℕ)):Time)*(2600*j.s.high) = 111800*j.s.high by push_cast; ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have full := q.brim_full_from f init big shape last seen base few
    (ready.trans (step _ _ (by omega))) h.quiet clean h.rim
  have still (n : ℕ) (lo : m+2 ≤ n) (hi : n ≤ m+3) : e.Still r a v n := by
    refine ⟨fun k g u hu => seen k g u ⟨hu.1,hu.2.trans (step _ _ (by omega))⟩,fun k lk kr bad =>
      h.quiet k lk kr (fell_mono ((slot_mono j v (by omega)).trans le_self_add) (step _ _ (by omega)) bad),?_⟩
    rintro ⟨k,_,kr,gone,_⟩
    exact gone (full _ ⟨ready.trans (step _ _ lo),step _ _ (by omega)⟩ k (kr.trans_le r.inside))
  exact ⟨still (m+2) le_rfl (by omega),still (m+3) (by omega) le_rfl⟩
end RecoveryWindow
end
end Gacs.Paper.Frontier.Stage

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15 Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false

/-- NOT PROVED. `NearReachCore` with its clauses asked in one run of five slots, and without the clause on arrivals. -/
def NearReachShort : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      ¬offEnds e → ¬brink e → ∃ r' : Rims j.s, e.nearClear r' ∧ (r'.L = 0 ∨ r'.R = j.s.Q) ∧ e.Snug r' ∧
        ∃ m, e.planted r' a (slot j v (m+4)+3700*j.s.high) ∧ e.ReachShort r' v m

theorem near_core_of_short (h : NearReachShort) : NearReachCore := by
  intro g j init e req i v a b r rem tip dark off near
  obtain ⟨r',clear,edge,snug,m,seen,run⟩ := h g j init e req rem tip dark off near
  have q := rem.toUrgent
  have f := Stage.paid (Assembly.receiver.room g) j
  have large := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  have deep : 22 ≤ r'.length ∧ e.Apart true ∧ e.Apart false := by
    unfold brink at near
    push Not at near
    obtain ⟨⟨k,on,hit,far⟩,l,on',hit',far'⟩ := near
    have low : ¬(k < r'.L ∨ r'.R ≤ k) := fun h => clear k on h hit
    have low' : ¬(l < r'.L ∨ r'.R ≤ l) := fun h => clear l on' h hit'
    refine ⟨?_,apart_left far hit,apart_right (by omega) hit'⟩
    unfold Rims.length
    rcases edge with g|g <;> omega
  have base : v+22*j.s.high+6596*j.s.high ≤ slot j v m := by
    unfold Stage.RecoveryWindow.slot
    rw [add_assoc,add_assoc,←add_mul]
    exact add_le_add_right ((mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans le_self_add) _
  have last : slot j v (m+4)+3700*j.s.high ≤ v+60000000*j.s.high := by
    refine (add_le_add_left (slot_mono j v (show m+4 ≤ 1000 by have := run.room; omega)) _).trans ?_
    unfold Stage.RecoveryWindow.slot
    rw [show v+45490*j.s.high+((1000:ℕ):Time)*(54475*j.s.high)+3700*j.s.high = v+54524190*j.s.high by push_cast; ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have over := q.over_of_core f init large clear deep.1 snug deep.2.1 deep.2.2 base last seen run.core
  have sole := q.sole_of_over f init large clear edge deep.1 snug base last seen over
  have clean := q.sole_swept f clear ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans
    ((le_of_eq (by ring : v+6618*j.s.high = v+22*j.s.high+6596*j.s.high)).trans base)) last seen sole
  obtain ⟨one,two⟩ := run.pick q f init large (brim_of_end clear edge) seen clean
  have lo : slot j v m ≤ slot j v (m+2)+3700*j.s.high := (slot_mono j v (by omega)).trans le_self_add
  exact ⟨r',clear,edge,snug,m+2,by have := run.room; omega,one,two,run.core.shorter lo le_rfl,
    fun h => run.rim (h.wider lo le_rfl),run.turned⟩
end
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.GTargets.near_core_of_short
