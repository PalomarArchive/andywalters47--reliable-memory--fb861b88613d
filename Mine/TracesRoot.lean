module

public import Mine.TracesDoom
public import Mine.ShoreStill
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

/-! The count with roots. Every loss in the band comes at most 6800 dwells after a root: the loss of an
original member, or one of at most two further dates. This too leaves a stretch of 166,150 dwells
without a loss before the end of slot 27. -/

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

/-- Every loss in the band up to dusk comes at most 6800 dwells after the loss of an original member or
after a date in T. -/
def Rooted (e : j.RecoveryWindow) (r : Rims j.s) (v : Time) (T : Finset Time) : Prop :=
  ∀ k w, r.L ≤ k → k < r.R → w ≤ dusk j v → e.falls k (dawn j v) w →
    ∃ o, o ≤ w ∧ w ≤ o+6800*j.s.high ∧
      (o ∈ T ∨ ∃ k', r.L ≤ k' ∧ k' < r.R ∧ e.original v k' o)

def bill : ℕ → ℕ
  | 0 => 0
  | n+1 => bill n+((21-n)*2600+10801)

theorem bill_mono : Monotone bill := monotone_nat_of_le_succ (fun n => by
  change bill n ≤ bill n+_
  omega)

theorem bill_step (h : m < n) : bill m+((22-n)*2600+10801) ≤ bill n := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have := bill_mono (show m ≤ n by omega)
  change _ ≤ bill n+((21-n)*2600+10801)
  have : 22-(n+1) = 21-n := by omega
  rw [this]
  omega

theorem bill_top : bill 21 = 827421 := by decide

/-- One root fewer pays for one more round. -/
theorem bill_pays {n n' m m' : ℕ} (hn : n' ≤ n) (hm : m' ≤ m) (less : n' < n ∨ m' < m) :
    bill n'+m'*68001+((22-n)*2600+10801) ≤ bill n+m*68001 := by
  have top : (22-n)*2600+10801 ≤ 68001 := by omega
  rcases less with lt|lt
  · calc bill n'+m'*68001+((22-n)*2600+10801) = bill n'+((22-n)*2600+10801)+m'*68001 := by ring
      _ ≤ bill n+m*68001 := Nat.add_le_add (bill_step lt) (Nat.mul_le_mul_right _ hm)
  calc bill n'+m'*68001+((22-n)*2600+10801) ≤ bill n'+m'*68001+68001 := Nat.add_le_add_left top _
    _ = bill n'+(m'+1)*68001 := by ring
    _ ≤ bill n+m*68001 := Nat.add_le_add (bill_mono hn) (Nat.mul_le_mul_right _ lt)

/-- A stretch of 166,150 dwells without a loss. -/
theorem Urgent.root_stretch (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Bay r) (out : e.planted r a (dusk j v))
    (dry : e.settledDry r (dawn j v) (dusk j v)) {T : Finset Time} (two : T.card ≤ 2)
    (root : e.Rooted r v T) :
    ∃ x, dawn j v ≤ x ∧ x+((166150:ℕ):Time)*j.s.high ≤ dusk j v ∧
      ∀ k w, r.L ≤ k → k < r.R → w ≤ x+((166150:ℕ):Time)*j.s.high → ¬e.falls k x w := by
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have width : r.R ≤ r.L+21 := by
    have := r.middle (by have := lane.l; omega) (by have := lane.h; omega)
    unfold delta at this
    omega
  have budget : dusk j v ≤ v+60000000*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  let B : Finset ℕ := (Finset.Ico r.L r.R).filter (fun k => ∃ o, e.original v k o)
  have pick : ∀ k, ∃ o, (k ∈ B → e.original v k o) := by
    intro k
    by_cases h : k ∈ B
    · obtain ⟨o,ho⟩ := (Finset.mem_filter.mp h).2
      exact ⟨o,fun _ => ho⟩
    exact ⟨0,fun h' => absurd h' h⟩
  choose D hD using pick
  let F (s : Time) : Finset ℕ := B.filter (fun k => s < D k+6800*j.s.high)
  let X (s : Time) : Finset Time := T.filter (fun o => s < o+6800*j.s.high)
  have Fmono {s s' : Time} (h : s ≤ s') : F s' ⊆ F s := fun k hk => by
    obtain ⟨x,y⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨x,h.trans_lt y⟩
  have Xmono {s s' : Time} (h : s ≤ s') : X s' ⊆ X s := fun k hk => by
    obtain ⟨x,y⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨x,h.trans_lt y⟩
  let O (s : Time) : Finset Time := X s ∪ (F s).image D
  have tie (s : Time) (ds : dawn j v ≤ s) (k w) (lk : r.L ≤ k) (kr : k < r.R) (hw : w ≤ dusk j v)
      (h : e.falls k s w) : ∃ o ∈ O s, o ≤ w := by
    obtain ⟨o,ow,wo,src⟩ := root k w lk kr hw (h.back ds)
    have late : s < o+6800*j.s.high := h.after.trans_le wo
    refine ⟨o,?_,ow⟩
    rcases src with mem|⟨k',l',r',org⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem,late⟩)
    have mem : k' ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨l',r'⟩,o,org⟩
    have eq := (hD k' mem).once org
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨k',Finset.mem_filter.mpr ⟨mem,by rw [eq]; exact late⟩,eq⟩)
  have main : ∀ N, ∀ s J, dawn j v ≤ s → (F s).card+(X s).card = N → (F s).card ≤ 21 →
      ¬e.wornRow r (dusk j v) (J+1) s →
      s+((bill (F s).card+(X s).card*68001+(J+1)*166150:ℕ):Time)*j.s.high ≤ dusk j v →
      ∃ x, dawn j v ≤ x ∧ x+((166150:ℕ):Time)*j.s.high ≤ dusk j v ∧
        ∀ k w, r.L ≤ k → k < r.R → w ≤ x+((166150:ℕ):Time)*j.s.high → ¬e.falls k x w := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro s J ds card hn chain room
    have one : 166150 ≤ (J+1)*166150 := Nat.le_mul_of_pos_left _ (Nat.succ_pos J)
    have free : s+((166150:ℕ):Time)*j.s.high ≤ dusk j v :=
      spare (le_trans one (Nat.le_add_left _ _)) room
    rcases (O s).eq_empty_or_nonempty with none|some'
    · refine ⟨s,ds,free,fun k w lk kr hw h => ?_⟩
      obtain ⟨o,mem,_⟩ := tie s ds k w lk kr (hw.trans free) h
      rw [none] at mem
      exact absurd mem (Finset.notMem_empty _)
    obtain ⟨o,mem₀,least⟩ := Finset.exists_min_image (O s) id some'
    simp only [id] at least
    by_cases far : s+((166150:ℕ):Time)*j.s.high < o
    · refine ⟨s,ds,free,fun k w lk kr hw h => ?_⟩
      obtain ⟨o',mem,le⟩ := tie s ds k w lk kr (hw.trans free) h
      exact absurd (((least o' mem).trans le).trans hw) (not_le.mpr far)
    let s' : Time := o+6800*j.s.high
    have near₀ : s < s' := by
      rcases Finset.mem_union.mp mem₀ with h|h
      · exact (Finset.mem_filter.mp h).2
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hk).2
    have less : (F s').card < (F s).card ∨ (X s').card < (X s).card := by
      rcases Finset.mem_union.mp mem₀ with h|h
      · right
        refine Finset.card_lt_card ⟨Xmono near₀.le,fun sub => ?_⟩
        exact lt_irrefl _ (Finset.mem_filter.mp (sub h)).2
      left
      obtain ⟨k,hk,eq⟩ := Finset.mem_image.mp h
      refine Finset.card_lt_card ⟨Fmono near₀.le,fun sub => ?_⟩
      have := (Finset.mem_filter.mp (sub hk)).2
      rw [eq] at this
      exact lt_irrefl _ this
    have leF := Finset.card_le_card (Fmono near₀.le)
    have leX := Finset.card_le_card (Xmono near₀.le)
    have pays := bill_pays leF leX less
    have ds' : dawn j v ≤ s' := ds.trans near₀.le
    generalize hA : bill (F s').card+(X s').card*68001 = A' at pays
    generalize hA₀ : bill (F s).card+(X s).card*68001 = A₀ at pays room
    by_cases soon : o ≤ s+((((22-(F s).card)*2600+4001:ℕ)):Time)*j.s.high
    · refine ih _ (by omega) s' J ds' rfl (leF.trans hn) (fun h => chain (h.back near₀.le)) ?_
      rw [hA]
      refine spend (A:=(22-(F s).card)*2600+10801) ?_ (by omega) room
      refine (add_le_add_left soon _).trans (le_of_eq ?_)
      push_cast; ring
    push Not at far soon
    have sD : s < o := le_self_add.trans_lt soon
    have top₀ : o ≤ dusk j v := far.trans free
    by_cases bad : ∃ k w, r.L ≤ k ∧ k < r.R ∧ w ≤ s+((166150:ℕ):Time)*j.s.high ∧ e.falls k s w
    swap
    · exact ⟨s,ds,free,fun k w lk kr hw h => bad ⟨k,w,lk,kr,hw,h⟩⟩
    obtain ⟨k,w,lk,kr,wt,bad,first⟩ := first_fall (e:=e) (s:=s) r bad
    have wd := wt.trans free
    obtain ⟨o',mem',le'⟩ := tie s ds k w lk kr wd bad
    have late : o ≤ w := (least o' mem').trans le'
    have few : (e.bare r s).card ≤ 21-(F s).card := by
      have disj : Disjoint (e.bare r s) (F s) := by
        refine Finset.disjoint_left.mpr (fun x hx hx' => (Finset.mem_filter.mp hx).2 ?_)
        have : o ≤ D x := least _ (Finset.mem_union_right _ (Finset.mem_image_of_mem D hx'))
        exact (hD x (Finset.mem_filter.mp hx').1).2.2.2 s ⟨ds,sD.trans_le this⟩
      have sub : e.bare r s ∪ F s ⊆ Finset.Ico r.L r.R := by
        refine Finset.union_subset (Finset.filter_subset _ _) ?_
        exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have := Finset.card_le_card sub
      rw [Finset.card_union_of_disjoint disj,Nat.card_Ico] at this
      omega
    have long : pace j s (21-(F s).card+1)+4001*j.s.high ≤ w := by
      refine le_trans (le_of_eq ?_) (soon.le.trans late)
      rw [show 22-(F s).card = 21-(F s).card+1 by omega]
      unfold pace
      push_cast; ring
    obtain ⟨g,c,b',worn,clean⟩ := q.bay_worn_from f init big lane (wd.trans budget)
      (fun n o z y => out n o z ⟨y.1,y.2.trans wd⟩) ((dawn_late j v).trans ds) few lk kr bad first
      (fun c b sc bw => dry c b (ds.trans sc) (bw.trans wd)) long
    cases J with
    | zero => exact absurd ⟨s,g,c,b',w,k,le_rfl,wd,worn,clean,trivial⟩ chain
    | succ J =>
      let z : Time := max s' w
      have sz : s ≤ z := near₀.le.trans (le_max_left _ _)
      have leF' := Finset.card_le_card (Fmono (le_max_left s' w))
      have leX' := Finset.card_le_card (Xmono (le_max_left s' w))
      have pays' : bill (F z).card+(X z).card*68001+10801 ≤ A₀ := by
        rw [←hA₀]
        exact (Nat.add_le_add_left (Nat.le_add_left _ _) _).trans
          (bill_pays (leF'.trans leF) (leX'.trans leX) (less.imp leF'.trans_lt leX'.trans_lt))
      have fewer : (F z).card < (F s).card ∨ (X z).card < (X s).card :=
        less.imp leF'.trans_lt leX'.trans_lt
      have lf : (F z).card ≤ (F s).card := leF'.trans leF
      have lx : (X z).card ≤ (X s).card := leX'.trans leX
      generalize hB : bill (F z).card+(X z).card*68001 = B' at pays'
      refine ih _ (by omega) z J (ds.trans sz) rfl ((leF'.trans leF).trans hn)
        (fun h => chain ⟨s,g,c,b',w,k,le_rfl,wd,worn,clean,h.back (le_max_right _ _)⟩) ?_
      rw [hB]
      refine spend (A:=172950) ?_ (by omega) room
      refine max_le ((add_le_add_left far _).trans (le_of_eq ?_)) (wt.trans
        (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _))
      push_cast; ring
  have size : (F (dawn j v)).card ≤ 21 := by
    have := Finset.card_le_card ((Finset.filter_subset (fun k => dawn j v < D k+6800*j.s.high) B).trans
      (Finset.filter_subset _ _))
    rw [Nat.card_Ico] at this
    exact this.trans (by omega)
  have size' : (X (dawn j v)).card ≤ 2 := (Finset.card_le_card (Finset.filter_subset _ _)).trans two
  refine main _ (dawn j v) 2 le_rfl rfl size ?_ ?_
  · rintro ⟨s₀,g₀,c₀,b₀,w₀,k₀,h₀,t₀,W₀,D₀,s₁,g₁,c₁,b₁,w₁,k₁,h₁,t₁,W₁,-,s₂,g₂,c₂,b₂,w₂,k₂,h₂,t₂,W₂,-,-⟩
    refine q.bay_no_three_worn f init big lane (S:=![s₀,s₁,s₂]) (P:=![k₀,k₁,k₂]) (G:=![g₀,g₁,g₂])
      (C:=![c₀,c₁,c₂]) (B:=![b₀,b₁,b₂]) (W:=![w₀,w₁,w₂]) (t:=dusk j v) ?_
      (h₁.trans W₁.after) (h₂.trans W₂.after) (((dawn_late j v).trans h₀).trans W₀.after) t₂ budget ?_ out D₀
    · intro n; fin_cases n <;> assumption
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have := bill_mono size
  rw [bill_top] at this
  refine (add_le_add_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show _ ≤ 1462315 by omega)) zero_le) _).trans (le_of_eq ?_)
  unfold dawn dusk
  push_cast; ring
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.root_stretch
