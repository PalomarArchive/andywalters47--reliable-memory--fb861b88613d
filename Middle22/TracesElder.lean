module

public import Middle22.Still
public import Mine.TracesTally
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

/-! The count of `TracesCount` from a later date g, at most 600000 dwells after dawn. The members that stand
at g take the place of the original members. -/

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

/-- Pitch k has kept its member from g on and loses it at o. -/
def elder (e : j.RecoveryWindow) (g : Time) (k : ℕ) (o : Time) : Prop :=
  g < o ∧ switch j.A.h (Seventeen.baseAt j.A e.y k) o ∧ ¬member j.A (Seventeen.baseAt j.A e.y k) o ∧
    ∀ u ∈ Set.Ico g o, member j.A (Seventeen.baseAt j.A e.y k) u

theorem elder.once (h : e.elder g k o) (h' : e.elder g k u) : o = u := by
  rcases lt_trichotomy o u with lt|eq|lt
  · exact absurd (h'.2.2.2 o ⟨h.1.le,lt⟩) h.2.2.1
  · exact eq
  exact absurd (h.2.2.2 u ⟨h'.1.le,lt⟩) h'.2.2.1

/-- Every loss of the band later than 24000 dwells after g comes at most 6000 dwells after a date of T,
or lies between 6000 dwells before and 24000 dwells after the loss of a member that stood since g. -/
def Tolled (e : j.RecoveryWindow) (r : Rims j.s) (v g : Time) (T : Finset Time) : Prop :=
  ∀ k w, r.L ≤ k → k < r.R → w ≤ dusk55 j v → e.falls k (g+((24000:ℕ):Time)*j.s.high) w →
    (∃ o ∈ T, o ≤ w ∧ w ≤ o+((6000:ℕ):Time)*j.s.high) ∨
    ∃ k' o, r.L ≤ k' ∧ k' < r.R ∧ e.elder g k' o ∧ o ≤ w+((6000:ℕ):Time)*j.s.high ∧
      w ≤ o+((24000:ℕ):Time)*j.s.high

def dues : ℕ → ℕ
  | 0 => 0
  | n+1 => dues n+((21-n)*2600+34001)

theorem dues_mono : Monotone dues := monotone_nat_of_le_succ (fun n => by
  change dues n ≤ dues n+_
  omega)

theorem dues_step (h : m < n) : dues m+((22-n)*2600+34001) ≤ dues n := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have := dues_mono (show m ≤ n by omega)
  change _ ≤ dues n+((21-n)*2600+34001)
  have : 22-(n+1) = 21-n := by omega
  rw [this]
  omega

theorem dues_top : dues 21 = 1314621 := by decide

/-- The account from a later start still fits before dusk55. -/
theorem toll_fits {L x : ℕ} (hL : L ≤ 1314621) (hx : x ≤ 2) :
    600000+24000+(L+x*67201+(4+1)*166150) ≤ 2987615 := by omega

/-- A stretch of 166,150 dwells without a loss. -/
theorem Urgent.tolled_stretch (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Bay r) (out : e.planted r a (dusk55 j v))
    (dry : e.settledDry r (dawn j v) (dusk55 j v)) {T : Finset Time} (few : T.card ≤ 2)
    (dg : dawn j v ≤ g) (gd : g ≤ dawn j v+((600000:ℕ):Time)*j.s.high) (root : e.Tolled r v g T) :
    ∃ x, dawn j v ≤ x ∧ x+((166150:ℕ):Time)*j.s.high ≤ dusk55 j v ∧
      ∀ k w, r.L ≤ k → k < r.R → w ≤ x+((166150:ℕ):Time)*j.s.high → ¬e.falls k x w := by
  have width : r.R ≤ r.L+21 := by
    have := r.middle (by have := lane.l; omega) (by have := lane.h; omega)
    unfold delta at this
    omega
  have budget : dusk55 j v ≤ v+60000000*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  let B : Finset ℕ := (Finset.Ico r.L r.R).filter (fun k => ∃ o, e.elder g k o)
  have pick : ∀ k, ∃ o, (k ∈ B → e.elder g k o) := by
    intro k
    by_cases h : k ∈ B
    · obtain ⟨o,ho⟩ := (Finset.mem_filter.mp h).2
      exact ⟨o,fun _ => ho⟩
    exact ⟨0,fun h' => absurd h' h⟩
  choose D hD using pick
  let F (s : Time) : Finset ℕ := B.filter (fun k => s < D k+((24000:ℕ):Time)*j.s.high)
  let X (s : Time) : Finset Time := T.filter (fun o => s < o+((6000:ℕ):Time)*j.s.high)
  have Fmono {s s' : Time} (h : s ≤ s') : F s' ⊆ F s := fun k hk => by
    obtain ⟨x,y⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨x,h.trans_lt y⟩
  have Xmono {s s' : Time} (h : s ≤ s') : X s' ⊆ X s := fun k hk => by
    obtain ⟨x,y⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨x,h.trans_lt y⟩
  let O (s : Time) : Finset Time :=
    (X s).image (fun o => o+((6000:ℕ):Time)*j.s.high) ∪ (F s).image D
  -- every loss after s comes at most 6000 dwells before a mark still open at s
  have tie (s : Time) (ds : g+((24000:ℕ):Time)*j.s.high ≤ s) (k w) (lk : r.L ≤ k)
      (kr : k < r.R) (hw : w ≤ dusk55 j v) (h : e.falls k s w) :
      ∃ o ∈ O s, o ≤ w+((6000:ℕ):Time)*j.s.high := by
    rcases root k w lk kr hw (h.back ds) with ⟨o,mem,ow,wo⟩|⟨k',o,l',r',org,ow,wo⟩
    · exact ⟨o+((6000:ℕ):Time)*j.s.high,Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨o,Finset.mem_filter.mpr ⟨mem,h.after.trans_le wo⟩,rfl⟩),add_le_add_left ow _⟩
    have mem : k' ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨l',r'⟩,o,org⟩
    have eq := (hD k' mem).once org
    exact ⟨o,Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨k',Finset.mem_filter.mpr ⟨mem,by rw [eq]; exact h.after.trans_le wo⟩,eq⟩),ow⟩
  have main : ∀ N, ∀ s J, g+((24000:ℕ):Time)*j.s.high ≤ s → (F s).card+(X s).card = N →
      (F s).card ≤ 21 → ¬e.wornRow r (dusk55 j v) (J+1) s →
      s+((dues (F s).card+(X s).card*67201+(J+1)*166150:ℕ):Time)*j.s.high ≤ dusk55 j v →
      ∃ x, dawn j v ≤ x ∧ x+((166150:ℕ):Time)*j.s.high ≤ dusk55 j v ∧
        ∀ k w, r.L ≤ k → k < r.R → w ≤ x+((166150:ℕ):Time)*j.s.high → ¬e.falls k x w := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro s J ds card hn chain room
    have gs₀ : g ≤ s := le_self_add.trans ds
    have ds₀ : dawn j v ≤ s := dg.trans gs₀
    have one : 166150 ≤ (J+1)*166150 := Nat.le_mul_of_pos_left _ (Nat.succ_pos J)
    have free : s+((166150:ℕ):Time)*j.s.high ≤ dusk55 j v :=
      spare (le_trans one (Nat.le_add_left _ _)) room
    rcases (O s).eq_empty_or_nonempty with none|some'
    · refine ⟨s,ds₀,free,fun k w lk kr hw h => ?_⟩
      obtain ⟨o,mem,_⟩ := tie s ds k w lk kr (hw.trans free) h
      rw [none] at mem
      exact absurd mem (Finset.notMem_empty _)
    obtain ⟨o,mem₀,least⟩ := Finset.exists_min_image (O s) id some'
    simp only [id] at least
    by_cases far : s+((172150:ℕ):Time)*j.s.high < o
    · refine ⟨s,ds₀,free,fun k w lk kr hw h => ?_⟩
      obtain ⟨o',mem,le⟩ := tie s ds k w lk kr (hw.trans free) h
      exact absurd (((least o' mem).trans le).trans
        (spend (A:=166150) (c:=6000) (C:=172150) hw (by norm_num) le_rfl)) (not_le.mpr far)
    -- the next start s' and its price P
    have step : ∃ s' : Time, ∃ P : ℕ, s < s' ∧ s' ≤ o+((24000:ℕ):Time)*j.s.high ∧ 34001 ≤ P ∧
        (o ≤ s+(((22-(F s).card)*2600+10001:ℕ):Time)*j.s.high → s' ≤ s+(P:Time)*j.s.high) ∧
        dues (F s').card+(X s').card*67201+P ≤ dues (F s).card+(X s).card*67201 ∧
        (F s').card+(X s').card < (F s).card+(X s).card := by
      rcases Finset.mem_union.mp mem₀ with h|h
      · obtain ⟨o₀,ho,eq⟩ := Finset.mem_image.mp h
        have eq : o₀+((6000:ℕ):Time)*j.s.high = o := eq
        have lt : s < o := by rw [←eq]; exact (Finset.mem_filter.mp ho).2
        have leF := Finset.card_le_card (Fmono lt.le)
        have ltX : (X o).card < (X s).card := by
          refine Finset.card_lt_card ⟨Xmono lt.le,fun sub => ?_⟩
          have := (Finset.mem_filter.mp (sub ho)).2
          rw [eq] at this
          exact lt_irrefl _ this
        have := dues_mono leF
        refine ⟨o,67201,lt,le_self_add,by norm_num,fun h => h.trans ?_,by omega,by omega⟩
        exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le) _
      obtain ⟨k,hk,eq⟩ := Finset.mem_image.mp h
      have lt : s < o+((24000:ℕ):Time)*j.s.high := by rw [←eq]; exact (Finset.mem_filter.mp hk).2
      have leX := Finset.card_le_card (Xmono lt.le)
      have ltF : (F (o+((24000:ℕ):Time)*j.s.high)).card < (F s).card := by
        refine Finset.card_lt_card ⟨Fmono lt.le,fun sub => ?_⟩
        have := (Finset.mem_filter.mp (sub hk)).2
        rw [eq] at this
        exact lt_irrefl _ this
      have := dues_step ltF
      obtain ⟨A,hA⟩ : ∃ A, A = (22-(F s).card)*2600+10001 := ⟨_,rfl⟩
      obtain ⟨P,hP⟩ : ∃ P, P = (22-(F s).card)*2600+34001 := ⟨_,rfl⟩
      rw [←hA]
      rw [←hP] at this
      refine ⟨o+((24000:ℕ):Time)*j.s.high,P,lt,le_rfl,by omega,fun h => ?_,by omega,by omega⟩
      exact spend (A:=A) (c:=24000) (C:=P) h (by omega) le_rfl
    obtain ⟨s',P,near₀,cap,Pmin,quick,pays,drop⟩ := step
    have leF := Finset.card_le_card (Fmono near₀.le)
    by_cases soon : o ≤ s+(((22-(F s).card)*2600+10001:ℕ):Time)*j.s.high
    · refine ih _ (by omega) s' J (ds.trans near₀.le) rfl (leF.trans hn)
        (fun h => chain (h.back near₀.le)) ?_
      exact spend (A:=P) (quick soon) (by omega) room
    push Not at far soon
    have sD : s < o := le_self_add.trans_lt soon
    by_cases bad : ∃ k w, r.L ≤ k ∧ k < r.R ∧ w ≤ s+((166150:ℕ):Time)*j.s.high ∧ e.falls k s w
    swap
    · exact ⟨s,ds₀,free,fun k w lk kr hw h => bad ⟨k,w,lk,kr,hw,h⟩⟩
    obtain ⟨k,w,lk,kr,wt,bad,first⟩ := first_fall (e:=e) (s:=s) r bad
    have wd := wt.trans free
    obtain ⟨o',mem',le'⟩ := tie s ds k w lk kr wd bad
    have late : o ≤ w+((6000:ℕ):Time)*j.s.high := (least o' mem').trans le'
    have few : (e.bare r s).card ≤ 21-(F s).card := by
      have disj : Disjoint (e.bare r s) (F s) := by
        refine Finset.disjoint_left.mpr (fun x hx hx' => (Finset.mem_filter.mp hx).2 ?_)
        have : o ≤ D x := least _ (Finset.mem_union_right _ (Finset.mem_image_of_mem D hx'))
        exact (hD x (Finset.mem_filter.mp hx').1).2.2.2 s ⟨gs₀,sD.trans_le this⟩
      have sub : e.bare r s ∪ F s ⊆ Finset.Ico r.L r.R := by
        refine Finset.union_subset (Finset.filter_subset _ _) ?_
        exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have := Finset.card_le_card sub
      rw [Finset.card_union_of_disjoint disj,Nat.card_Ico] at this
      omega
    have long : pace j s (21-(F s).card+1)+4001*j.s.high ≤ w := by
      refine le_of_add_le_add_right (a:=((6000:ℕ):Time)*j.s.high) ?_
      refine le_trans (le_of_eq ?_) (soon.le.trans late)
      rw [show 22-(F s).card = 21-(F s).card+1 by omega]
      unfold pace
      push_cast; ring
    obtain ⟨g,c,b',worn,clean⟩ := q.bay_worn_from f init big lane (wd.trans budget)
      (fun n o z y => out n o z ⟨y.1,y.2.trans wd⟩) ((dawn_late j v).trans ds₀) few lk kr bad first
      (fun c b sc bw => dry c b (ds₀.trans sc) (bw.trans wd)) long
    cases J with
    | zero => exact absurd ⟨s,g,c,b',w,k,le_rfl,wd,worn,clean,trivial⟩ chain
    | succ J =>
      let z : Time := max s' w
      have sz : s ≤ z := near₀.le.trans (le_max_left _ _)
      have leF' : (F z).card ≤ (F s').card := Finset.card_le_card (Fmono (le_max_left s' w))
      have leX' : (X z).card ≤ (X s').card := Finset.card_le_card (Xmono (le_max_left s' w))
      have tm := dues_mono leF'
      refine ih _ (by omega) z J (ds.trans sz) rfl (by omega)
        (fun h => chain ⟨s,g,c,b',w,k,le_rfl,wd,worn,clean,h.back (le_max_right _ _)⟩) ?_
      refine spend (A:=200151) ?_ (by omega) room
      exact max_le (cap.trans (spend (A:=172150) (c:=24000) far (by norm_num) le_rfl))
        (wt.trans (spare (by norm_num) le_rfl))
  have size : (F (g+((24000:ℕ):Time)*j.s.high)).card ≤ 21 := by
    have := Finset.card_le_card ((Finset.filter_subset
      (fun k => g+((24000:ℕ):Time)*j.s.high < D k+((24000:ℕ):Time)*j.s.high) B).trans
      (Finset.filter_subset _ _))
    rw [Nat.card_Ico] at this
    exact this.trans (by omega)
  have size' : (X (g+((24000:ℕ):Time)*j.s.high)).card ≤ 2 :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans few
  refine main _ (g+((24000:ℕ):Time)*j.s.high) 4 le_rfl rfl size ?_ ?_
  · rintro ⟨s₀,g₀,c₀,b₀,w₀,k₀,h₀,t₀,W₀,D₀,
      s₁,g₁,c₁,b₁,w₁,k₁,h₁,t₁,W₁,D₁,
      s₂,g₂,c₂,b₂,w₂,k₂,h₂,t₂,W₂,D₂,
      s₃,g₃,c₃,b₃,w₃,k₃,h₃,t₃,W₃,D₃,
      s₄,g₄,c₄,b₄,w₄,k₄,h₄,t₄,W₄,D₄,-⟩
    refine q.bay_no_five_worn55 f init big lane (S:=![s₀,s₁,s₂,s₃,s₄]) (P:=![k₀,k₁,k₂,k₃,k₄])
      (G:=![g₀,g₁,g₂,g₃,g₄]) (C:=![c₀,c₁,c₂,c₃,c₄]) (B:=![b₀,b₁,b₂,b₃,b₄])
      (W:=![w₀,w₁,w₂,w₃,w₄]) (t:=dusk55 j v) ?_ ?_
      (((dawn_late j v).trans (dg.trans (le_self_add.trans h₀))).trans W₀.after) t₄ budget ?_ out ?_
    · intro n; fin_cases n <;> assumption
    · intro n; fin_cases n
      · exact h₁.trans W₁.after
      · exact h₂.trans W₂.after
      · exact h₃.trans W₃.after
      exact h₄.trans W₄.after
    rotate_left
    · intro n; fin_cases n <;> assumption
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have := dues_mono size
  rw [dues_top] at this
  have fits := toll_fits this size'
  refine (add_le_add_left (add_le_add_left gd _) _).trans ?_
  have le := add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=Time).mpr fits)
    (zero_le (a:=j.s.high))) (dawn j v)
  refine le_trans (le_of_eq ?_) (le.trans (le_of_eq ?_))
  · push_cast; ring
  unfold dawn dusk55
  push_cast; ring
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.tolled_stretch
