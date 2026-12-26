module

public import Mine.TracesTide
public import Mine.WideGoal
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

/-! The count. If every loss in the band lies within 6500 dwells of the loss of an original member, there
is a stretch of 166,150 dwells without a loss before the end of slot 27, and so a still slot. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n E : ℕ} {a b c g o s t u v w : Time}
  {e : j.RecoveryWindow} {r : Rims j.s}

/-- 51,200 dwells after the strike: from here on nothing old arrives. -/
def dawn (j : Stage p d) (v : Time) : Time := v+51200*j.s.high
theorem dawn_late (j : Stage p d) (v : Time) : v+51190*j.s.high ≤ dawn j v :=
  add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
/-- 6500 dwells before the end of slot 27. -/
def dusk (j : Stage p d) (v : Time) : Time := v+1513515*j.s.high

theorem dusk_last (j : Stage p d) (v : Time) : dusk j v+6500*j.s.high = GTargets.lastDate j v := by
  unfold dusk GTargets.lastDate RecoveryWindow.slot
  push_cast; ring

/-- Pitch k has kept its member from dawn on and loses it at o. -/
def original (e : j.RecoveryWindow) (v : Time) (k : ℕ) (o : Time) : Prop :=
  dawn j v < o ∧ switch j.A.h (Seventeen.baseAt j.A e.y k) o ∧
    ¬member j.A (Seventeen.baseAt j.A e.y k) o ∧
    ∀ u ∈ Set.Ico (dawn j v) o, member j.A (Seventeen.baseAt j.A e.y k) u

theorem original.once (h : e.original v k o) (h' : e.original v k u) : o = u := by
  rcases lt_trichotomy o u with lt|eq|lt
  · exact absurd (h'.2.2.2 o ⟨h.1.le,lt⟩) h.2.2.1
  · exact eq
  exact absurd (h.2.2.2 u ⟨h'.1.le,lt⟩) h'.2.2.1

/-- Every loss in the band up to dusk lies within 6500 dwells of the loss of an original member. -/
def Tied (e : j.RecoveryWindow) (r : Rims j.s) (v : Time) : Prop :=
  ∀ k w, r.L ≤ k → k < r.R → w ≤ dusk j v → e.falls k (dawn j v) w →
    ∃ k' o, r.L ≤ k' ∧ k' < r.R ∧ e.original v k' o ∧ o ≤ GTargets.lastDate j v ∧
      w ≤ o+6500*j.s.high ∧ o ≤ w+6500*j.s.high

/-- n worn losses one after another between s and t. -/
def wornRow (e : j.RecoveryWindow) (r : Rims j.s) (t : Time) : ℕ → Time → Prop
  | 0, _ => True
  | n+1, s => ∃ s' g c b w k, s ≤ s' ∧ w ≤ t ∧ e.Worn r s' g c b w k ∧
    (∀ z ∈ Set.Icc c g, ∀ k, r.L ≤ k → k < r.R → ¬e.forged k z) ∧ wornRow e r t n w

theorem wornRow.back (h : e.wornRow r t n u) (su : s ≤ u) : e.wornRow r t n s := by
  cases n with
  | zero => trivial
  | succ n =>
    obtain ⟨s',g,c,b,w,k,us,rest⟩ := h
    exact ⟨s',g,c,b,w,k,su.trans us,rest⟩

def tally : ℕ → ℕ
  | 0 => 0
  | n+1 => tally n+((21-n)*2600+17001)

theorem tally_mono : Monotone tally := monotone_nat_of_le_succ (fun n => by
  change tally n ≤ tally n+_
  omega)

theorem tally_step (h : m < n) : tally m+((22-n)*2600+17001) ≤ tally n := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have := tally_mono (show m ≤ n by omega)
  change _ ≤ tally n+((21-n)*2600+17001)
  have : 22-(n+1) = 21-n := by omega
  rw [this]
  omega

theorem tally_top : tally 21 = 957621 := by decide

theorem tally_fits {x y z J : ℕ} (h : x+(y+17001) ≤ z) : 172650 ≤ z+(J+1)*166150 := by
  have : 166150 ≤ (J+1)*166150 := Nat.le_mul_of_pos_left _ (Nat.succ_pos J)
  have low : 17001 ≤ z := le_trans (le_trans (Nat.le_add_left _ y) (Nat.le_add_left _ x)) h
  exact le_trans (by norm_num) (Nat.add_le_add low this)

theorem spend {H Z : Time} {A c C : ℕ} (h : t ≤ s+(A:Time)*H) (le : A+c ≤ C)
    (room : s+(C:Time)*H ≤ Z) : t+(c:Time)*H ≤ Z := by
  refine le_trans ?_ room
  calc t+(c:Time)*H ≤ s+(A:Time)*H+(c:Time)*H := add_le_add_left h _
    _ = s+((A+c:ℕ):Time)*H := by push_cast; ring
    _ ≤ _ := by gcongr

theorem spare {H Z : Time} {c C : ℕ} (le : c ≤ C) (room : s+(C:Time)*H ≤ Z) :
    s+(c:Time)*H ≤ Z :=
  spend (A:=0) (by simp) (by omega) room

/-- A stretch of 166,150 dwells without a loss. -/
theorem Urgent.free_stretch (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Lane r) (out : e.planted r a (GTargets.lastDate j v))
    (dry : e.settledDry r (dawn j v) (dusk j v))
    (tied : e.Tied r v) :
    ∃ x, dawn j v ≤ x ∧ x+((166150:ℕ):Time)*j.s.high ≤ dusk j v ∧
      ∀ k w, r.L ≤ k → k < r.R → w ≤ x+((166150:ℕ):Time)*j.s.high → ¬e.falls k x w := by
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have width : r.R ≤ r.L+21 := by
    have := r.middle (by have := lane.l; omega) (by have := lane.h; omega)
    unfold delta at this
    omega
  have dl : dusk j v ≤ GTargets.lastDate j v := (dusk_last j v) ▸ le_self_add
  have budget : dusk j v ≤ v+60000000*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have seen : e.planted r a (dusk j v) := fun k o z y => out k o z ⟨y.1,y.2.trans dl⟩
  let O : Finset ℕ := (Finset.Ico r.L r.R).filter
    (fun k => ∃ o, o ≤ GTargets.lastDate j v ∧ e.original v k o)
  have pick : ∀ k, ∃ o, (k ∈ O → e.original v k o) := by
    intro k
    by_cases h : k ∈ O
    · obtain ⟨o,_,ho⟩ := (Finset.mem_filter.mp h).2
      exact ⟨o,fun _ => ho⟩
    exact ⟨0,fun h' => absurd h' h⟩
  choose D hD using pick
  let F (s : Time) : Finset ℕ := O.filter (fun k => s < D k+6500*j.s.high)
  have tie (s : Time) (ds : dawn j v ≤ s) (k w) (lk : r.L ≤ k) (kr : k < r.R) (hw : w ≤ dusk j v)
      (h : e.falls k s w) : ∃ k' ∈ F s, D k' ≤ w+6500*j.s.high := by
    obtain ⟨k',o,l',r',org,ol,wo,ow⟩ := tied k w lk kr hw (h.back ds)
    have mem : k' ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨l',r'⟩,o,ol,org⟩
    have eq := (hD k' mem).once org
    exact ⟨k',Finset.mem_filter.mpr ⟨mem,by rw [eq]; exact h.after.trans_le wo⟩,by rwa [eq]⟩
  have main : ∀ n, ∀ s J, n ≤ 21 → dawn j v ≤ s → (F s).card = n →
      ¬e.wornRow r (dusk j v) (J+1) s →
      s+((tally n+(J+1)*166150:ℕ):Time)*j.s.high ≤ dusk j v →
      ∃ x, dawn j v ≤ x ∧ x+((166150:ℕ):Time)*j.s.high ≤ dusk j v ∧
        ∀ k w, r.L ≤ k → k < r.R → w ≤ x+((166150:ℕ):Time)*j.s.high → ¬e.falls k x w := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro s J hn ds card chain room
    have free : s+((166150:ℕ):Time)*j.s.high ≤ dusk j v := spare (by omega) room
    rcases (F s).eq_empty_or_nonempty with none|some'
    · refine ⟨s,ds,free,fun k w lk kr hw h => ?_⟩
      obtain ⟨k',mem,_⟩ := tie s ds k w lk kr (hw.trans free) h
      rw [none] at mem
      exact absurd mem (Finset.notMem_empty _)
    obtain ⟨k₀,mem₀,least⟩ := Finset.exists_min_image (F s) D some'
    obtain ⟨on₀,near₀⟩ := Finset.mem_filter.mp mem₀
    have org := hD k₀ on₀
    obtain ⟨band₀,-⟩ := Finset.mem_filter.mp on₀
    obtain ⟨l₀,r₀⟩ := Finset.mem_Ico.mp band₀
    let s' : Time := D k₀+6500*j.s.high
    have fewer : (F s').card < n := by
      rw [←card]
      refine Finset.card_lt_card ⟨fun k hk => ?_,fun sub => ?_⟩
      · obtain ⟨x,y⟩ := Finset.mem_filter.mp hk
        exact Finset.mem_filter.mpr ⟨x,near₀.trans y⟩
      exact lt_irrefl _ (Finset.mem_filter.mp (sub mem₀)).2
    have step := tally_step fewer
    have ds' : dawn j v ≤ s' := ds.trans near₀.le
    by_cases far : s+((172650:ℕ):Time)*j.s.high < D k₀
    · refine ⟨s,ds,free,fun k w lk kr hw h => ?_⟩
      obtain ⟨k',mem,le⟩ := tie s ds k w lk kr (hw.trans free) h
      refine absurd (((least k' mem).trans le).trans (add_le_add_left hw _)) (not_le.mpr ?_)
      refine lt_of_le_of_lt (le_of_eq ?_) far
      push_cast; ring
    by_cases soon : D k₀ ≤ s+((((22-n)*2600+10501:ℕ)):Time)*j.s.high
    · refine ih _ fewer s' J (by omega) ds' rfl (fun h => chain (h.back near₀.le)) ?_
      refine spend (A:=(22-n)*2600+17001) ?_ (by omega) room
      refine (add_le_add_left soon _).trans (le_of_eq ?_)
      push_cast; ring
    push Not at far soon
    have sD : s < D k₀ := le_self_add.trans_lt soon
    have fits : 172650 ≤ tally n+(J+1)*166150 := tally_fits step
    have reach' : s+((172650:ℕ):Time)*j.s.high ≤ dusk j v := spare (c:=172650) fits room
    have top₀ : D k₀ ≤ dusk j v := le_trans far reach'
    obtain ⟨k,w,lk,kr,wt,bad,first⟩ := first_fall (e:=e) (s:=s) (t:=D k₀) r
      ⟨k₀,D k₀,l₀,r₀,le_rfl,org.2.1,org.2.2.1,s,le_rfl,sD,
        fun u hu => org.2.2.2 u ⟨ds.trans hu.1,hu.2⟩⟩
    have wd := wt.trans top₀
    obtain ⟨k',mem',le'⟩ := tie s ds k w lk kr wd bad
    have late : D k₀ ≤ w+6500*j.s.high := (least k' mem').trans le'
    have few : (e.bare r s).card ≤ 21-n := by
      have disj : Disjoint (e.bare r s) (F s) := by
        refine Finset.disjoint_left.mpr (fun x hx hx' => (Finset.mem_filter.mp hx).2 ?_)
        exact (hD x (Finset.mem_filter.mp hx').1).2.2.2 s ⟨ds,sD.trans_le (least x hx')⟩
      have sub : e.bare r s ∪ F s ⊆ Finset.Ico r.L r.R := by
        refine Finset.union_subset (Finset.filter_subset _ _) ?_
        exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have := Finset.card_le_card sub
      rw [Finset.card_union_of_disjoint disj,Nat.card_Ico] at this
      omega
    have long : pace j s (21-n+1)+4001*j.s.high ≤ w := by
      refine le_of_add_le_add_right (a:=6500*j.s.high) (le_trans (le_of_eq ?_) (soon.le.trans late))
      rw [show 22-n = 21-n+1 by omega]
      unfold pace
      push_cast; ring
    obtain ⟨g,c,b',worn,clean⟩ := q.worn_from f init big lane (wd.trans budget)
      (fun n o z y => seen n o z ⟨y.1,y.2.trans wd⟩) ((dawn_late j v).trans ds) few lk kr bad first
      (fun c b sc bw => dry c b (ds.trans sc) (bw.trans wd)) long
    have ws : w ≤ s' := wt.trans le_self_add
    cases J with
    | zero => exact absurd ⟨s,g,c,b',w,k,le_rfl,wd,worn,clean,trivial⟩ chain
    | succ J =>
      refine ih _ fewer s' J (by omega) ds' rfl
        (fun h => chain ⟨s,g,c,b',w,k,le_rfl,wd,worn,clean,h.back ws⟩) ?_
      refine spend (A:=179150) ?_ (by omega) room
      refine (add_le_add_left far _).trans (le_of_eq ?_)
      push_cast; ring
  have size : (F (dawn j v)).card ≤ 21 := by
    have := Finset.card_le_card ((Finset.filter_subset (fun k => dawn j v < D k+6500*j.s.high) O).trans
      (Finset.filter_subset _ _))
    rw [Nat.card_Ico] at this
    exact this.trans (by omega)
  refine main _ (dawn j v) 2 size le_rfl rfl ?_ ?_
  · rintro ⟨s₀,g₀,c₀,b₀,w₀,k₀,h₀,t₀,W₀,D₀,s₁,g₁,c₁,b₁,w₁,k₁,h₁,t₁,W₁,-,s₂,g₂,c₂,b₂,w₂,k₂,h₂,t₂,W₂,-,-⟩
    refine q.no_three_worn f init big lane (S:=![s₀,s₁,s₂]) (P:=![k₀,k₁,k₂]) (G:=![g₀,g₁,g₂])
      (C:=![c₀,c₁,c₂]) (B:=![b₀,b₁,b₂]) (W:=![w₀,w₁,w₂]) (t:=dusk j v) ?_
      (h₁.trans W₁.after) (h₂.trans W₂.after) (((dawn_late j v).trans h₀).trans W₀.after) t₂ budget ?_ seen D₀
    · intro n; fin_cases n <;> assumption
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have := tally_mono size
  rw [tally_top] at this
  refine (add_le_add_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show _ ≤ 1462315 by omega)) zero_le) _).trans (le_of_eq ?_)
  unfold dawn dusk
  push_cast; ring

/-- A stretch of 166,150 dwells without a loss holds a still slot. -/
theorem Urgent.still_of_free (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Lane r) (out : e.planted r a (GTargets.lastDate j v))
    (some₀ : ∃ x, dawn j v ≤ x ∧ x+((166150:ℕ):Time)*j.s.high ≤ dusk j v ∧
      ∀ k w, r.L ≤ k → k < r.R → w ≤ x+((166150:ℕ):Time)*j.s.high → ¬e.falls k x w) :
    ∃ n, 1 ≤ n ∧ n ≤ 26 ∧ e.Still r a v n := by
  obtain ⟨x,dx,xd,free⟩ := some₀
  have dl : dusk j v ≤ GTargets.lastDate j v := (dusk_last j v) ▸ le_self_add
  have budget : dusk j v ≤ v+60000000*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have some' : ∃ n, x+57200*j.s.high ≤ slot j v n+3700*j.s.high := by
    refine ⟨27,le_trans ?_ dl⟩
    refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_right ?_ zero_le) _) xd
    norm_num
  obtain ⟨n,lo,min⟩ : ∃ n, x+57200*j.s.high ≤ slot j v n+3700*j.s.high ∧
      ∀ m < n, ¬x+57200*j.s.high ≤ slot j v m+3700*j.s.high :=
    ⟨Nat.find some',Nat.find_spec some',fun _ h => Nat.find_min some' h⟩
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have one : 1 ≤ n := by
    by_contra! no
    obtain rfl : n = 0 := by omega
    refine absurd ((add_le_add_left dx _).trans lo) (not_le.mpr ?_)
    unfold dawn slot
    rw [show v+45490*j.s.high+((0:ℕ):Time)*(54475*j.s.high)+3700*j.s.high = v+49190*j.s.high by
      push_cast; ring,show v+51200*j.s.high+57200*j.s.high = v+108400*j.s.high by ring]
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) pos) _
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' one
  have before := not_le.mp (min m (by omega))
  have hi : slot j v (m+1+1)+3700*j.s.high ≤ x+((166150:ℕ):Time)*j.s.high := by
    rw [slot_step,slot_step]
    refine le_trans (le_of_eq ?_) ((add_le_add_left before.le (108950*j.s.high)).trans (le_of_eq ?_))
    · ring
    push_cast; ring
  have fin := hi.trans xd
  have small : m+1 ≤ 26 := by
    by_contra! no
    refine absurd (fin.trans_lt (?_ : dusk j v < GTargets.lastDate j v)) (not_lt.mpr
      (add_le_add_left (slot_mono j v (show 27 ≤ m+1+1 by omega)) _))
    rw [←dusk_last]
    exact lt_add_of_pos_right _ (mul_pos (by norm_num) pos)
  have none (k) (lk : r.L ≤ k) (kr : k < r.R) : ¬fell j e.y k x (slot j v (m+1+1)+3700*j.s.high) := by
    rintro ⟨w,hw,h⟩
    exact free k w lk kr (hw.2.trans hi) h
  have xs : x ≤ slot j v (m+1)+3700*j.s.high := le_self_add.trans lo
  have ss : slot j v (m+1)+3700*j.s.high ≤ slot j v (m+1+1)+3700*j.s.high :=
    add_le_add_left (slot_mono j v (Nat.le_succ _)) _
  have few : (e.bare r x).card ≤ 21 := by
    have := Finset.card_le_card (Finset.filter_subset
      (fun k => ¬member j.A (Seventeen.baseAt j.A e.y k) x) (Finset.Ico r.L r.R))
    rw [Nat.card_Ico] at this
    have width := r.middle (by have := lane.l; omega) (by have := lane.h; omega)
    unfold delta at width
    exact this.trans (by omega)
  have beat : pace j x (21+1) = x+57200*j.s.high := by unfold pace; push_cast; ring
  have full := q.full_from f init big lane (fin.trans budget)
    (fun k o z y => out k o z ⟨y.1,y.2.trans (fin.trans dl)⟩) ((dawn_late j v).trans dx) few
    (by rw [beat]; exact lo.trans ss) none
  refine ⟨m+1,one,small,fun k o z y => out k o z ⟨y.1,y.2.trans (fin.trans dl)⟩,
    fun k lk kr bad => none k lk kr (fell_mono xs le_rfl bad),?_⟩
  rintro ⟨k,lk,kr,missing,_⟩
  exact missing (full _ ⟨by rw [beat]; exact lo,ss⟩ k (by have := lane.h; omega))

/-- A still slot between slot 1 and slot 26. -/
theorem Urgent.still_of_tied (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Lane r) (out : e.planted r a (GTargets.lastDate j v))
    (dry : e.settledDry r (dawn j v) (dusk j v))
    (tied : e.Tied r v) : ∃ n, 1 ≤ n ∧ n ≤ 26 ∧ e.Still r a v n :=
  q.still_of_free f init big lane out (q.free_stretch f init big lane out dry tied)
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section

/-- The three facts for one strike and one band: the outside stands to the end of slot 27, no band member
is forged late in a full constant stretch of 4000 dwells, and every loss is tied to that of an original member. -/
structure TideFacts {D : Design} {δ : ℝ} {j : Stage D δ} (e : j.RecoveryWindow) (r : Rims j.s)
    (v a : Time) : Prop where
  stands : e.planted r a (lastDate j v)
  dry : e.settledDry r (dawn j v) (dusk j v)
  tied : e.Tied r v

def TideInput : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      ¬nearTipL e → ¬e.lit v →
        ∃ r', e.Lane r' ∧ 130 ≤ r'.L ∧ r'.R+130 ≤ j.s.Q ∧ TideFacts e r' v a

theorem lit_of_tide {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} (init : j.startBirth)
    {e : j.RecoveryWindow} (req : need e) {i v a b r} (rem : e.Remaining i v a b r)
    (tip : ¬nearTipL e) {r' : Rims j.s} (shape : e.Lane r') (l : 130 ≤ r'.L) (hr : r'.R+130 ≤ j.s.Q)
    (facts : TideFacts e r' v a) : e.lit v := by
  have large := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  have paid := Stage.paid (Assembly.receiver.room g) j
  obtain ⟨n,one,small,still⟩ := rem.toUrgent.still_of_tied paid init large shape facts.stands
    facts.dry facts.tied
  exact lit_of_calm init req rem tip shape l hr (by omega : n < 1100)
    (still.calm rem.toUrgent paid init large shape one (by omega))

theorem actual_of_tide (work : TideInput) (three : NearTipL) : actualOn ‹_› := by
  intro g j init e req i v a b r rem _ _ _ _ _
  by_cases tip : nearTipL e
  · exact three g j init e req rem tip
  by_contra dark
  obtain ⟨r',shape,l,hr,facts⟩ := work g j init e req rem tip dark
  exact dark (lit_of_tide init req rem tip shape l hr facts)
end
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.still_of_tied
#print axioms Gacs.Paper.Frontier.GTargets.actual_of_tide
