module

public import Bind22.ReadTape
public import Bind22.FirstPair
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

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {o y : ℤ} {a b c t w u T : Time} {dir : Bool} {n : ℕ}
variable {x : ℕ → ℤ} {z : ℕ → Time} {l : ℕ → ℤ}

structure RimRear (j : Stage p d) (x : ℕ → ℤ) (l : ℕ → ℤ) (dir : Bool) (n : ℕ) (a T : Time) : Prop where
  test : ∀ i ≤ n, FrontTests j.A (x i) a T
  back : ∀ i < n, near j.A (x i) dir = x (i+1)
  position : ∀ i < n, l (i+1) = l i + sign dir
  face : ∀ i < n, decide (l i < center j.s) = dir
  off : ∀ i < n, ¬Control.midway j.s (l i)

structure Links (j : Stage p d) (x : ℕ → ℤ) (l : ℕ → ℤ) (dir : Bool) (n : ℕ) (a T : Time)
    (z : ℕ → Time) : Prop where
  day : ∀ i ≤ n, a ≤ z i ∧ z i ≤ T
  earlier : ∀ i < n, z (i+1) ≤ z i
  found : ∀ i ≤ n, member j.A (x i) (z i) ∧ j.idx (x i) (z i) = l i
  old : ∀ i < n, ∃ v, v + 2*j.M.P.upper ≤ z i ∧ MemberRun j.A (x i) v (z i)
  lock : ∀ i < n, ∀ w ≤ T, z (i+1) ≤ w+j.M.P.upper →
    seatedTo j (x i) (z i) w → seatedTo j (x (i+1)) (z (i+1)) w →
    member j.A (x i) w ∧ member j.A (x (i+1)) w ∧ j.contact (x i) dir w

theorem contact_idx {x : ℤ} (m : member j.A x t) (k : member j.A (near j.A x dir) t)
    (h : j.contact x dir t) : j.idx (near j.A x dir) t = j.idx x t + sign dir := by
  have r := j.open_match m k h
  change (j.markAt (near j.A x dir) t).addr.val % (j.s.Q:ℤ) = (j.markAt x t).addr.val % (j.s.Q:ℤ) + _
  rw [Int.emod_eq_of_lt r.that.2.1 r.that.2.2,Int.emod_eq_of_lt r.1.2.1 r.1.2.2]
  exact r.next

set_option maxHeartbeats 1000000 in
theorem rear_links (f : funded j.s) (law : SeatWrites j)
    (lane : RimRear j x l dir n a T)
    (warm : a+j.M.P.upper+36*j.M.P.upper+(n:Time)*(2*j.M.P.upper) ≤ t)
    (late : t ≤ T) (here : member j.A (x 0) t) (whereAt : j.idx (x 0) t = l 0)
    (bal : 0 < n → 17+n ≤ j.balance (x 0) t) :
    ∃ z, z 0 = t ∧ Links j x l dir n a T z := by
  have start : a ≤ t := le_self_add.trans (le_self_add.trans (le_self_add.trans warm))
  induction n generalizing x l t with
  | zero =>
    refine ⟨fun _ => t,rfl,fun _ _ => ⟨start,late⟩,?_,?_,?_,?_⟩
    · intro i h; omega
    · intro i h; rw [Nat.eq_zero_of_le_zero h]; exact ⟨here,whereAt⟩
    · intro i h; omega
    · intro i h; omega
  | succ n ih =>
    have back := lane.back 0 (by omega)
    have high := bal (by omega)
    have face : j.seatDir (x 0) t = dir := by unfold seatDir; rw [whereAt]; exact lane.face 0 (by omega)
    obtain ⟨v,s,lo,long,st,ts,run,m,meet,cost,key⟩ := paid_link f law (lane.test 0 (by omega))
      (next:=by rw [back]; exact lane.test 1 (by omega)) (le_self_add.trans warm) late here face (by omega)
    have old := run.live _ ⟨le_self_add.trans long,st.le⟩
    have ind := contact_idx old m meet
    have date : j.idx (x 0) s = l 0 := by
      refine Eq.trans ?_ whereAt
      exact ((run.during (le_self_add.trans long) st.le le_rfl).fixed (j.protocol f).table).symm
    rw [date,←lane.position 0 (by omega),back] at ind
    rw [back] at m cost key
    have shift : RimRear j (fun i => x (i+1)) (fun i => l (i+1)) dir n a T :=
      ⟨fun i h => lane.test _ (by omega), fun i h => lane.back _ (by omega),
       fun i h => lane.position _ (by omega),fun i h => lane.face _ (by omega),fun i h => lane.off _ (by omega)⟩
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at warm
    have day : a ≤ s := by exact le_self_add.trans (lo.trans (le_self_add.trans long))
    obtain ⟨z,base,h⟩ := ih shift (t:=s) (le_of_add_le_add_right (warm.trans ts.le)) (st.le.trans late)
      m ind (fun _ => by omega) day
    let g : ℕ → Time := Nat.rec t (fun i _ => z i)
    have z₀ : g 1 = s := base
    refine ⟨g,rfl,?_,?_,?_,?_,?_⟩
    · rintro (_|i) hi
      · exact ⟨start,late⟩
      exact h.day i (by omega)
    · rintro (_|i) hi
      · exact z₀.le.trans st.le
      exact h.earlier i (by omega)
    · rintro (_|i) hi
      · exact ⟨here,whereAt⟩
      exact h.found i (by omega)
    · rintro (_|i) hi
      · exact ⟨v,long.trans st.le,run⟩
      exact h.old i (by omega)
    · rintro (_|i) hi
      · rw [show 0+1=1 from rfl,z₀]; exact key
      exact h.lock i (by omega)

private theorem move_start (life : MemberRun j.A y t b)
    (kept : seatedTo j y b w) : seatedTo j y t w := by
  intro r hr
  rcases le_total r b with e|e
  · exact life.live _ ⟨hr.1,e⟩
  exact kept _ ⟨e,hr.2⟩

set_option maxHeartbeats 1200000 in
theorem bind_lip (f : funded j.s) (law : SeatWrites j)
    (g : Locus.Taken j.A y c T o u b dir) (test : FrontTests j.A y a T) (ac : a ≤ c)
    (lane : RimRear j x l dir n a T) (pos : 0 < n) (at₁ : near j.A y dir = x 0)
    (warm : a+j.M.P.upper+36*j.M.P.upper+(n:Time)*(2*j.M.P.upper) ≤ t)
    (at₂ : t < u) (nearby : u < t+2*j.M.P.upper)
    (was : member j.A (x 0) t) (start : j.idx (x 0) u = l 0)
    (credit : 17+n ≤ j.balance (x 0) t)
    (foot : seatedTo j (x n) a T) :
    j.contact y dir T ∧ ∀ i < n, j.contact (x i) dir T := by
  have lead := (le_self_add.trans g.read).trans g.latest
  have first := test.narrow ac le_rfl
  have m := (g.grant.issued (g.kept b ⟨le_rfl,g.latest⟩).2 (j.protocol f).heal).2.2.1.1
  change (j.fields.repair (j.A.h (near j.A y dir) u)).toActor.kind = .member at m
  rw [at₁] at m
  have live : member j.A (x 0) u := m
  have early : a+j.M.P.upper ≤ t := le_self_add.trans (le_self_add.trans warm)
  have run : MemberRun j.A (x 0) t u := by
    refine ⟨j.ground,at₂.le,?_,fun r hr => (lane.test 0 pos.le).check (.inl rfl)
      ((le_self_add.trans early).trans hr.1) (hr.2.trans lead)⟩
    have q := lane.test 0 pos.le
    exact still_member (j:=j) (x:=x 0) ((le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 3)).trans q.warm)
      early (fun _ hw => q.check (.inl rfl) hw.1 (hw.2.trans lead))
      (fun r _ hw => q.check (.inr ⟨r,rfl⟩) hw.1 (hw.2.trans lead))
      was at₂.le (nearby.trans_le (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)) live
  obtain ⟨z,base,h⟩ := rear_links f law lane warm (at₂.le.trans lead) was
    (((run.fixed (j.protocol f).table).symm).trans start) (fun _ => credit)
  obtain ⟨v,v₀,life⟩ := h.old 0 pos
  rw [base] at v₀ life
  have vu := life.paste run
  have ub : u ≤ b := le_self_add.trans g.read
  have real := first_pair (r:=v) f first g (by rw [at₁]; exact vu)
    (v₀.trans (at₂.le.trans ub))
  rw [at₁] at real
  have col : MemberRun j.A (x 0) t b :=
    real.2.1.during life.first (at₂.le.trans ub) le_rfl
  let X : ℕ → ℤ := Nat.rec y (fun i _ => x i)
  let Z : ℕ → Time := Nat.rec b (fun i _ => if i = 0 then b else z i)
  have later (i) (hi : 0 < i) : Z (i+1) = z i := ite_eq_right (by omega)
  have older (i) (_hi : i ≤ n) : z i ≤ Z (i+1) := by
    rcases Nat.eq_zero_or_pos i with rfl|p
    · rw [base]; exact col.first
    exact (later _ p).ge
  have keep (i) (hi : i ≤ n) : MemberRun j.A (x i) (z i) (Z (i+1)) := by
    rcases Nat.eq_zero_or_pos i with rfl|p
    · rw [base]; exact col
    rw [later i p]
    have r := h.day _ hi
    exact ⟨j.ground,le_rfl,fun _ hw => (le_antisymm hw.2 hw.1).symm ▸ (h.found _ hi).1,
      fun _ hw => (lane.test _ hi).check (.inl rfl) (r.1.trans hw.1) (hw.2.trans r.2)⟩
  have paid : SeenBand j X Z dir (n+1) T := by
    refine ⟨by omega,?_,?_,rfl,g.latest,?_,?_,?_,?_,?_,real.1,?_⟩
    · rintro (_|i) hi
      · exact at₁
      exact lane.back i (by omega)
    · rintro (_|i) hi
      · exact le_rfl
      exact (later (i+1) (by omega)).le.trans ((h.earlier i (by omega)).trans (older i (by omega)))
    · exact fun w hw => (g.kept w hw).2
    · rw [later _ pos]
      exact fun w hw => foot w ⟨(h.day _ le_rfl).1.trans hw.1,hw.2⟩
    · rintro (_|i) start' hi
      · omega
      have r := keep i (by omega)
      exact r.live _ ⟨r.first,le_rfl⟩
    · rintro (_|i) start' hi w before wT
      · omega
      have r := (h.day i (by omega)).1.trans ((older i (by omega)).trans before)
      exact ((lane.test i (by omega)).test _ (.inl rfl) _
        (r.trans_lt (add_lt_add_right (by change j.M.P.upper < 3*j.M.P.upper; simpa using (mul_lt_mul_of_pos_right (by norm_num : (1:Time)<3)
          (j.M.P.pos.trans_le j.M.P.ordered))) _)) wT).2
    · rintro (_|i) start' hi
      · omega
      intro bad
      apply lane.off i (by omega)
      rw [← (h.found i (by omega)).2.symm.trans ((keep i (by omega)).fixed (j.protocol f).table).symm] at bad
      exact bad
    · rintro (_|i) hi w wT due after left right
      · have bw : b ≤ w := after rfl
        exact ⟨left w ⟨bw,le_rfl⟩,right w ⟨bw,le_rfl⟩,real.2.2 w wT bw right⟩
      exact h.lock i (by omega) w wT ((older (i+1) (by omega)).trans due)
        (move_start (keep i (by omega)) left) (move_start (keep (i+1) (by omega)) right)
  have ties := (paid.closed f).2
  exact ⟨ties 0 (by omega),fun i hi => ties (i+1) (by omega)⟩
end
end Gacs.Paper.Frontier.Stage
