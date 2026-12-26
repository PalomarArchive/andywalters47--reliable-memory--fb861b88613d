module

public import Centre22.Result

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Recall
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}
open Stage.Doom

open Shoulder (Pick)
open Spine.Passage.Chain

/-- A thawed member either turns or moves within the current period. -/
theorem advances {s : Level} {i : Ten.Input (Control.S s)} {d : Control.D s}
    (f : Control.Follows i d) (old : i.center.2.kind = .member) (new : d.kind = .member)
    (free : i.center.2.core.val.frozen.val = 0) :
    d.core.val.age.val = 0 ∨
    (i.center.2.core.val.age.val ≤ d.core.val.age.val ∧ d.core.val.age.val ≤ i.center.2.core.val.age.val+1) := by
  have live : i.center.2.kind.live := by rw [old]; trivial
  have endLive : d.kind.live := by rw [new]; trivial
  by_cases h : (Control.cells i).center.age.val < s.U-1
  · have motion := (open_motion f live endLive free h).2.2.1
    right
    change (Control.cells i).center.age.val ≤ d.repair.age.val ∧ d.repair.age.val ≤ (Control.cells i).center.age.val+1
    rw [← motion]
    rcases march_cases (Control.cells i) i.center.2.marchWait free h with
      ⟨same,_⟩|⟨same,_⟩|⟨same,_⟩ <;> rw [same] <;> omega
  by_cases zero : d.repair.age.val = 0
  · exact Or.inl zero
  have top : (Control.cells i).center.age.val = s.U-1 := by
    have := (Control.cells i).center.age.isLt
    omega
  have eq := (old_edge f old zero endLive free top).2.2.2.1
  right
  change (Control.cells i).center.age.val ≤ d.repair.age.val ∧ d.repair.age.val ≤ (Control.cells i).center.age.val+1
  rw [eq]
  omega

/-- When cold, descending from a marked terminal read never needs to pay elapsed
time against the final 2Q budget, even if a very distant column blocks March. -/
theorem cold_line (strip : j.Intact o a u) (on : i < j.s.Q) {m : Time} {R : ℕ}
    (after : m ∈ Set.Icc a u) (start : m = u ∨ a+2817*j.s.high < m)
    (edge : Stage.edgeAge R (stateRow j.r j.h o m i).age)
    (duration : u ≤ m+(n:Time)*j.s.high) :
    let x := pitch j o i
    (j.data x u).core.val.age.val ≤ R+2*n+2 ∨
      (j.s.U ≤ (j.data x u).core.val.age.val+R ∧
        j.s.U ≤ (j.data x m).core.val.age.val+R ∧
        (R < 2*j.s.Q → (j.data x u).core.val.doomed = true →
          (j.data x m).core.val.doomed = true)) := by
  let x := pitch j o i
  have range (t) (h : t ∈ Set.Icc m u) : t ∈ Set.Icc a u := ⟨after.1.trans h.1,h.2⟩
  have run : MemberRun j.A x m u :=
    ⟨j.ground,after.2,fun _ tm => ((strip.held _ (range _ tm)).2 i on).2,
      fun _ tm => strip.safe i on _ (range _ tm)⟩
  obtain ⟨q⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have cap := j.grid_span run q duration
  let D := fun (t : Time) => (j.data x t).core.val
  change (D m).age.val ≤ R ∨ j.s.U ≤ (D m).age.val+R at edge
  have each (l : ℕ) (lim : l ≤ q.n) :
      (D (q.date l)).age.val ≤ R+l ∨
        (j.s.U ≤ (D (q.date l)).age.val+R ∧ j.s.U ≤ (D m).age.val+R ∧
          (R < 2*j.s.Q → (D (q.date l)).doomed = true → (D m).doomed = true)) := by
    induction l with
    | zero =>
      rw [q.first,Nat.add_zero]
      exact edge.imp_right fun h => ⟨h,h,fun _ p => p⟩
    | succ l ih =>
      have old := ih (Nat.le_of_succ_le lim)
      by_cases eq : j.A.h x (q.date (l+1)) = j.A.h x (q.date l)
      · have same : D (q.date (l+1)) = D (q.date l) := congrArg (fun z => (j.cell z).2.core.val) eq
        rw [same]
        exact old.imp_left (fun f => by omega)
      obtain ⟨r,read,same⟩ := PairGrid.active (A:=j.A) q run lim eq
      have site := q.point (i:=l) (Nat.le_of_succ_le lim)
      have duty := strip.held _ (range _ ⟨site.1,site.2.1⟩)
      have mid : q.date l ∈ Set.Icc m u := ⟨site.1,site.2.1⟩
      have lt := q.strict _ _ (Nat.lt_succ_self _) lim
      have late : a+2817*j.s.high < q.date l := by
        rcases start with cut|bump
        · have stop := (q.point (i:=l+1) lim).2.1
          exact False.elim ((lt.trans_le stop).not_ge (cut ▸ site.1))
        exact bump.trans_le site.1
      have cold := j.cohort_cold strip.dry strip.safe strip.held late mid.2
        (j.cohort_resident duty on)
      have e : j.data x r = j.data x (q.date l) := congrArg (fun z => (j.cell z).2) same
      have hz : D r = D (q.date l) := congrArg (fun z => z.core.val) e
      have hOld : (j.data x r).kind = .member := by rw [e];exact (duty.2 i on).2
      have hNew : (j.data x (q.date (l+1))).kind = .member :=
        ((strip.held _ (range _ ⟨site.1.trans lt.le,(q.point lim).2.1⟩)).2 i on).2
      have free : (j.data x r).core.val.frozen.val = 0 := by rw [e];exact cold
      have step := advances (i:=j.readControl x r) (j.physical _ _ _ read.called) hOld hNew free
      change (D (q.date (l+1))).age.val = 0 ∨ ((D r).age.val ≤ (D (q.date (l+1))).age.val ∧
        (D (q.date (l+1))).age.val ≤ (D r).age.val+1) at step
      rw [hz] at step
      rcases step with z|⟨le,hi⟩
      · exact .inl (by omega)
      rcases old with small|⟨large,init,flag⟩
      · exact .inl (by omega)
      refine .inr ⟨by omega,init,?_⟩
      intro near yes
      apply flag near
      rw [←hz]
      apply (Shut.actual read hNew yes ?_).2.2.1
      change j.s.U-2*j.s.Q < (D (q.date (l+1))).age.val
      have space := split_room j.s (Assembly.receiver.room g)
      unfold newRange at space
      omega
  have f := each q.n le_rfl
  rw [q.last] at f
  exact f.imp_left fun h => h.trans (by omega)

/-- A late mark on either exit site has to predate thawing. -/
theorem cold_mark {c : ℕ} (strip : j.Intact o a u) (on : k < j.s.Q)
    (small : 4*Phase.phase j (pitch j o k) a+8000000000048 ≤ j.s.Q)
    (site : c < j.s.Q) (home : c = j.s.Q/2 ∨ c = j.s.Q/2+400)
    (f : Mark j o (pitch j o c) u n) (size : n < 2*j.s.Q)
    (au : a ≤ u) (stop : u ≤ a+((800000*j.s.Q+8:ℕ):Time)*j.s.high) :
    Mark j o (pitch j o c) (min u (a+2820*j.s.high)) j.s.Q := by
  have W := stockWidth j
  have space := split_room j.s (Assembly.receiver.room g)
  unfold newRange at space
  let m := min u (a+2820*j.s.high)
  have am : a ≤ m := le_min au le_self_add
  have mu : m ≤ u := min_le_left _ _
  have late : m = u ∨ a+2817*j.s.high < m := by
    rcases le_total u (a+2820*j.s.high) with h|h
    · exact .inl (min_eq_left h)
    right
    rw [show m = _ from min_eq_right h]
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) (Damage.positive j.s)) _
  let A := (stateRow j.r j.h o a k).age
  have young : 4*min A.val (j.s.U-A.val)+8000000000048 ≤ j.s.Q := small
  have ed : Stage.edgeAge (j.s.Q/4) A := by
    change A.val ≤ j.s.Q/4 ∨ j.s.U ≤ A.val+j.s.Q/4
    clear small
    rw [min_def] at young
    split at young <;> omega
  have base := Debit.onRow (s:=j.s) (k:=c) (i:=k) (n:=j.s.Q/2+401)
    (strip.held a ⟨le_rfl,au⟩).1 on site ed (by omega) (by omega)
  have run : MemberRun j.A (pitch j o c) a m :=
    ⟨j.ground,am,fun t tm => ((strip.held t ⟨tm.1,tm.2.trans mu⟩).2 c site).2,
      fun t tm => strip.safe c site t ⟨tm.1,tm.2.trans mu⟩⟩
  have dated : m ≤ a+(↑(2820:ℕ):Time)*j.s.high := by
    norm_num;exact min_le_right _ _
  have d := j.edge_drift run dated (k:=j.s.Q/4+(j.s.Q/2+401)) base
  have edge : Stage.edgeAge j.s.Q (stateRow j.r j.h o m c).age := by
    change Stage.edgeAge _ (stateRow j.r j.h o m c).age at d
    unfold Stage.edgeAge at d ⊢
    omega
  have carry := cold_line strip site ⟨am,mu⟩ late edge (n:=800000*j.s.Q+8)
    (stop.trans (add_le_add am le_rfl))
  have hi : j.s.U ≤ (j.data (pitch j o c) u).core.val.age.val+n := f.edge
  rcases carry with low|⟨_,past,flag⟩
  · change (j.data (pitch j o c) u).core.val.age.val ≤ _ at low
    omega
  exact ⟨Sprout.stamped (strip.held m ⟨am,mu⟩) site,flag (by omega) f.flag,past⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Recall
