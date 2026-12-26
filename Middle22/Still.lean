module

public import Middle22.Dates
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

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k l m n E : ℕ} {a b c g o s t u v w z T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s} {q₀ : ℕ} {side : Bool}

/-- Three worn losses, one after another, are impossible within 1,549,000 dwells. -/
theorem Urgent.bay_no_three_worn55 (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Bay r) {S P : Fin 3 → _} {G C B W : Fin 3 → Time}
    (worn : ∀ n, e.Worn r (S n) (G n) (C n) (B n) (W n) (P n))
    (step₁ : W 0 ≤ C 1) (step₂ : W 1 ≤ C 2) (start : v+51190*j.s.high ≤ C 0)
    (last : W 2 ≤ t) (budget : t ≤ v+60000000*j.s.high)
    (span : t ≤ C 0+((1549000:ℕ):Time)*j.s.high) (out : e.planted r a t)
    (dry : ∀ z ∈ Set.Icc (C 0) (G 0), ∀ k, r.L ≤ k → k < r.R → ¬e.forged k z) : False := by
  have GB (n) : G n ≤ B n := by rw [←(worn n).mark]; exact le_self_add
  have BW (n) : B n ≤ W n := (worn n).read.le
  have CG (n) : C n+1134*j.s.high = G n := by
    have h : C n+1134*j.s.high+266*j.s.high = G n+266*j.s.high := by
      rw [(worn n).mark,←(worn n).long]; ring
    exact add_right_cancel h
  have CW (n) : C n ≤ W n := (le_self_add.trans (CG n).le).trans ((GB n).trans (BW n))
  have order (n n' : Fin 3) (h : n < n') : W n ≤ C n' := by
    fin_cases n <;> fin_cases n' <;> simp at h ⊢
    · exact step₁
    · exact step₁.trans ((CW 1).trans step₂)
    · exact step₂
  have WT (n) : W n ≤ t := by
    fin_cases n
    · exact (order 0 2 (by decide)).trans ((CW 2).trans last)
    · exact step₂.trans ((CW 2).trans last)
    exact last
  have GT (n) : G n ≤ t := (GB n).trans ((BW n).trans (WT n))
  have rows := span_rows (u:=v+45490*j.s.high) q.hit q.room le_self_add budget
  have ps : purged j.A (v+45490*j.s.high) = v+51190*j.s.high := by
    change v+45490*j.s.high+5700*j.s.high = _; ring
  rw [ps] at rows
  have after (n) : C 0 ≤ C n := by
    rcases eq_or_ne n 0 with rfl|ne
    · exact le_rfl
    exact (CW 0).trans (order 0 n (Fin.pos_of_ne_zero ne))
  have tops (n) : G 0 ≤ G n := by rw [←CG 0,←CG n]; exact add_le_add_left (after n) _
  have near (n) : G n ≤ C 0+((1549000:ℕ):Time)*j.s.high := (GT n).trans span
  have run (n) : MemberRun j.A (Seventeen.baseAt j.A e.y (P n)) (C 0) (G n) := by
    have on : P n < j.s.Q := by have := (worn n).hi; have := lane.h; omega
    refine spent_resident f ((rows _ on).narrow start (GT n))
      (q.band_young f init big (worn n).hi start ((GT n).trans budget))
      ((after n).trans (le_self_add.trans (CG n).le)) (near n) ?_ (worn n).spent
    have on' := (worn n).fixed
    refine (on'.run on ⟨on'.order,le_rfl⟩ (worn n).live).live _ ⟨le_self_add.trans (CG n).le,GB n⟩
  have differ (n n' : Fin 3) (h : n < n') : P n ≠ P n' := by
    intro eq
    refine (worn n).gone ?_
    rw [eq]
    exact (run n').live _ ⟨(after n).trans (CW n),(order n n' h).trans (le_self_add.trans (CG n').le)⟩
  have inj : Function.Injective P := by
    intro n n' eq
    by_contra ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact differ n n' h eq
    exact differ n' n h eq.symm
  have big {s t : Time} (st : s ≤ t) : C 0+s*j.s.high ≤ C 0+t*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _
  have first := (worn 0).fixed.cut le_rfl (le_self_add.trans (CG 0).le) (GB 0)
  have mid : C 0+440*j.s.high ≤ G 0 := (big (by norm_num)).trans (CG 0).le
  have ac : a ≤ C 0 := le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
    (le_self_add.trans start)))
  have dry₀ : ∀ n < j.s.Q, ∀ z ∈ Set.Icc (C 0) (G 0), member j.A (Seventeen.baseAt j.A e.y n) z →
      Support.frayed j e.y n z →
      ¬((j.fields.repair (j.h (Seventeen.baseAt j.A e.y n) z)).doomed = true ∧
        j.s.U-2*j.s.Q < (j.fields.repair (j.h (Seventeen.baseAt j.A e.y n) z)).age.val) := by
    intro n on z hz live fray old
    have top := hz.2.trans (GT 0)
    by_cases band : r.L ≤ n ∧ n < r.R
    · exact dry z hz n band.1 band.2 ⟨live,old,fray⟩
    exact q.near_dry lane.cover.near_clear ⟨on,by omega⟩
      ⟨ac.trans hz.1,(top.trans budget).trans q.room.le⟩ (top.trans budget)
      (fun n o z' y => out n o z' ⟨y.1,y.2.trans top⟩) old
  refine q.bay_no_three f lane (first.cut le_rfl le_self_add mid)
    (big (by norm_num)) start ((mid.trans (GT 0)).trans budget)
    (fun k o z y => out k o z ⟨y.1,y.2.trans (mid.trans (GT 0))⟩) P inj
    (fun n => (worn n).lo) (fun n => (worn n).hi)
    (fun n => (run n).until le_self_add (mid.trans (tops n))) (fun n => ?_)
  refine first.bay_exposed_late f lane.l lane.h (worn n).lo (worn n).hi
    ((run n).until (le_self_add.trans (CG 0).le) (tops n)) dry₀ (fun z hz => ?_)
    (q.tied f lane.cover ac ((GT 0).trans budget) (fun k o z y => out k o z ⟨y.1,y.2.trans (GT 0)⟩))
    (big (by norm_num)) ?_
  · obtain ⟨i,_,lt,gt,open'⟩ := spent_open (run n) (near n) (worn n).spent
      ((big (by norm_num)).trans hz.1) (hz.2.trans (tops n))
    exact ⟨i,lt,gt,open'⟩
  rw [add_assoc,←add_mul]
  exact (big (by norm_num)).trans (CG 0).le

/-- Five worn losses, one after another, are impossible before v+3,141,190 dwells: three of them would lie within
1,549,000 dwells. -/
theorem Urgent.bay_no_five_worn55 (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Bay r) {S P : Fin 5 → _} {G C B W : Fin 5 → Time}
    (worn : ∀ n, e.Worn r (S n) (G n) (C n) (B n) (W n) (P n))
    (step : ∀ n : Fin 4, W n.castSucc ≤ C n.succ) (start : v+51190*j.s.high ≤ C 0)
    (last : W 4 ≤ t) (budget : t ≤ v+60000000*j.s.high)
    (span : t ≤ v+3141190*j.s.high) (out : e.planted r a t)
    (dry : ∀ n, ∀ z ∈ Set.Icc (C n) (G n), ∀ k, r.L ≤ k → k < r.R → ¬e.forged k z) : False := by
  have CW (n) : C n ≤ W n := (le_self_add.trans (worn n).long.le).trans (worn n).read.le
  have s₀ : W 0 ≤ C 1 := step 0
  have s₁ : W 1 ≤ C 2 := step 1
  have s₂ : W 2 ≤ C 3 := step 2
  have s₃ : W 3 ≤ C 4 := step 3
  have w₂ : W 2 ≤ t := s₂.trans ((CW 3).trans (s₃.trans ((CW 4).trans last)))
  have c₂ : v+51190*j.s.high ≤ C 2 := start.trans ((CW 0).trans (s₀.trans ((CW 1).trans s₁)))
  by_cases close : W 2 ≤ C 0+((1549000:ℕ):Time)*j.s.high
  · refine q.bay_no_three_worn55 f init big lane (S:=![S 0,S 1,S 2]) (P:=![P 0,P 1,P 2]) (G:=![G 0,G 1,G 2])
      (C:=![C 0,C 1,C 2]) (B:=![B 0,B 1,B 2]) (W:=![W 0,W 1,W 2]) (t:=W 2) ?_ s₀ s₁ start le_rfl
      (w₂.trans budget) close (fun k o z y => out k o z ⟨y.1,y.2.trans w₂⟩) (dry 0)
    intro n; fin_cases n
    · exact worn 0
    · exact worn 1
    exact worn 2
  push Not at close
  have near₂ : W 2 ≤ C 2+1401*j.s.high :=
    (worn 2).short.le.trans (le_of_eq (by rw [←(worn 2).long]; ring))
  have far : t ≤ C 2+((1549000:ℕ):Time)*j.s.high := by
    have low := close.trans_le near₂
    rw [←NNReal.coe_le_coe] at span start ⊢
    rw [←NNReal.coe_lt_coe] at low
    push_cast at span start low ⊢
    have := j.s.high.coe_nonneg
    linarith
  refine q.bay_no_three_worn55 f init big lane (S:=![S 2,S 3,S 4]) (P:=![P 2,P 3,P 4]) (G:=![G 2,G 3,G 4])
    (C:=![C 2,C 3,C 4]) (B:=![B 2,B 3,B 4]) (W:=![W 2,W 3,W 4]) (t:=t) ?_ s₂ s₃ c₂ last budget far out (dry 2)
  intro n; fin_cases n
  · exact worn 2
  · exact worn 3
  exact worn 4

/-- A stretch of 166,150 dwells without a loss holds a still slot. -/
theorem Urgent.bay_still_of_free55 (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Bay r) (out : e.planted r a (GTargets.lastDate55 j v))
    (some₀ : ∃ x, dawn j v ≤ x ∧ x+((166150:ℕ):Time)*j.s.high ≤ dusk55 j v ∧
      ∀ k w, r.L ≤ k → k < r.R → w ≤ x+((166150:ℕ):Time)*j.s.high → ¬e.falls k x w) :
    ∃ n, 1 ≤ n ∧ n ≤ 54 ∧ e.Still r a v n := by
  obtain ⟨x,dx,xd,free⟩ := some₀
  have dl : dusk55 j v ≤ GTargets.lastDate55 j v := (dusk_last55 j v) ▸ le_self_add
  have budget : dusk55 j v ≤ v+60000000*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have some' : ∃ n, x+57200*j.s.high ≤ slot j v n+3700*j.s.high := by
    refine ⟨55,le_trans ?_ dl⟩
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
  have small : m+1 ≤ 54 := by
    by_contra! no
    refine absurd (fin.trans_lt (?_ : dusk55 j v < GTargets.lastDate55 j v)) (not_lt.mpr
      (add_le_add_left (slot_mono j v (show 55 ≤ m+1+1 by omega)) _))
    rw [←dusk_last55]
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
  have full := q.bay_full_from f init big lane (fin.trans budget)
    (fun k o z y => out k o z ⟨y.1,y.2.trans (fin.trans dl)⟩) ((dawn_late j v).trans dx) few
    (by rw [beat]; exact lo.trans ss) none
  refine ⟨m+1,one,small,fun k o z y => out k o z ⟨y.1,y.2.trans (fin.trans dl)⟩,
    fun k lk kr bad => none k lk kr (fell_mono xs le_rfl bad),?_⟩
  rintro ⟨k,lk,kr,missing,_⟩
  exact missing (full _ ⟨by rw [beat]; exact lo,ss⟩ k (by have := lane.h; omega))
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
