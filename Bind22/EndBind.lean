module

public import Bind22.LocalSeat
public import Bind22.SeedDate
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

private theorem move_start (life : MemberRun j.A y t b)
    (kept : seatedTo j y b w) : seatedTo j y t w := by
  intro r hr
  rcases le_total r b with e|e
  · exact life.live _ ⟨hr.1,e⟩
  exact kept _ ⟨e,hr.2⟩

set_option maxHeartbeats 1200000 in

theorem bind_live (f : funded j.s) (law : SeatWrites j)
    (g : Locus.Taken j.A y c T o u b dir) (test : FrontTests j.A y a T) (ac : a ≤ c)
    (lane : RimRear j x l dir n a T) (pos : 0 < n) (at₁ : near j.A y dir = x 0)
    (warm : a+j.M.P.upper+36*j.M.P.upper+(n:Time)*(2*j.M.P.upper) ≤ t)
    (at₂ : t < u) (nearby : u < t+2*j.M.P.upper)
    (was : member j.A (x 0) t) (start : j.idx (x 0) u = l 0)
    (credit : 17+n ≤ j.balance (x 0) t)
    (foot : seatedTo j (x n) a T) :
    (∀ i ≤ n, member j.A (x i) T) ∧ j.contact y dir T ∧ ∀ i < n, j.contact (x i) dir T := by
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
      exact fun bad => lane.off i (by omega) ((congrArg (Control.midway j.s)
        ((h.found i (by omega)).2.symm.trans ((keep i (by omega)).fixed (j.protocol f).table).symm)).mpr bad)
    · rintro (_|i) hi w wT due after left right
      · have bw : b ≤ w := after rfl
        exact ⟨left w ⟨bw,le_rfl⟩,right w ⟨bw,le_rfl⟩,real.2.2 w wT bw right⟩
      exact h.lock i (by omega) w wT ((older (i+1) (by omega)).trans due)
        (move_start (keep i (by omega)) left) (move_start (keep (i+1) (by omega)) right)
  obtain ⟨lives,ties⟩ := paid.closed f
  refine ⟨?_,ties 0 (by omega),fun i hi => ties (i+1) (by omega)⟩
  intro i hi
  refine lives (i+1) (by omega) T ⟨?_,le_rfl⟩
  rcases Nat.eq_zero_or_pos i with rfl|ip
  · exact g.latest
  rw [later i ip]
  exact (h.day _ hi).2
end
end Gacs.Paper.Frontier.Stage

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {a b s t u v w T : Time} {i k n m N : ℕ} {x y z O : ℤ}
  {r : Rims j.s}
namespace Urgent
variable (q : e.Urgent i v a b)
include q


theorem end_tests (on : k < j.s.Q) (last : T ≤ v+60000000*j.s.high) :
    FrontTests j.A (Seventeen.baseAt j.A e.y k) (v+40*j.s.high) T := by
  let y := Seventeen.baseAt j.A e.y k
  let g : ℤ := k
  have on : 0 ≤ g ∧ g < j.s.Q := ⟨by omega, by omega⟩
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have area := near_area (by omega : 4000 ≤ j.s.Q) q.hit q.room
  have ready : 2*j.A.M.P.upper ≤ v+20*j.s.high :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 20) zero_le) le_add_self
  have wide (y : ℤ) (h : y ∈ Set.Icc (e.y-22*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+22)*j.s.B)) :
      y ∈ Set.Icc (e.y-40*j.M.B) (e.y+((j.s.Q:ℤ)+40)*j.M.B) := by
    change y ∈ Set.Icc (e.y-40*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+40)*j.s.B)
    rw [Set.mem_Icc,add_mul] at h ⊢
    omega
  have by₁ (y : ℤ) (h : y ∈ Set.Icc (e.y-20*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+20)*j.s.B)) (c : Bool) :
      Gap15.near j.A y c ∈ Set.Icc (e.y-22*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+22)*j.s.B) := by
    rw [Set.mem_Icc,add_mul] at h ⊢
    have step : Gap15.near j.A y c = if c then y+j.s.B else y-j.s.B := rfl
    rw [step]
    cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  have mid (y : ℤ) (h : y ∈ Set.Icc (e.y-20*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+20)*j.s.B)) :
      y ∈ Set.Icc (e.y-22*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+22)*j.s.B) := by
    rw [Set.mem_Icc,add_mul] at h ⊢; omega
  have seen (y : ℤ) (h : y ∈ Set.Icc (e.y-22*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+22)*j.s.B)) (z : Time)
      (l : v+20*j.s.high < z+j.s.high) (r₀ : z ≤ T) :
      Fifteen.tested j.A ⟨y,z⟩ ∧ guard j.A.M j.A.h y z true :=
    area.testedAt ready (wide y h) l (r₀.trans last)

  have loc : y ∈ Set.Icc (e.y-20*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+20)*j.s.B) := by
    change e.y+g*(j.s.B:ℤ) ∈ _
    have lo := mul_nonneg on.1 pos.le
    have hi := mul_lt_mul_of_pos_right on.2 pos
    rw [Set.mem_Icc,add_mul]
    omega
  have cap : 3*j.s.high ≤ v+40*j.s.high := le_trans (mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 40) zero_le) le_add_self
  refine ⟨cap,?_⟩
  intro x xx t low high
  have paid : v+20*j.s.high < t+j.s.high := by
    change v+40*j.s.high < t+3*j.s.high at low
    apply lt_of_add_lt_add_right (a:=2*j.s.high)
    calc
      _ = v+22*j.s.high := by ring
      _ ≤ v+40*j.s.high := add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
      _ < t+3*j.s.high := low
      _ = _ := by ring
  rcases xx with h|⟨d,h⟩
  · rw [h]; exact seen y (mid y loc) t paid high
  rw [h]
  exact seen _ (by₁ y loc d) t paid high


set_option maxHeartbeats 1600000 in
/-- At the actual end grant, no exterior age or three-dwell assumption.
    The physical credit update and its check on offers are provisional. -/
theorem end_bind (f : funded j.s) (law : SeatWrites j) (edge : BoundWish j)
    (K : ℕ → ℕ) {dir : Bool} (plen : 0 < n) (small : n ≤ 21)
    (on : ∀ m ≤ n+1, K m < j.s.Q)
    (step : ∀ m ≤ n, (K (m+1):ℤ) = (K m:ℤ)+sign dir)
    (tip : if dir then K 0 ≤ 21 else j.s.Q ≤ K 0+22)
    (last : T ≤ v+60000000*j.s.high)
    (child : Locus.Taken j.A (Seventeen.baseAt j.A e.y (K 0)) (v+180*j.s.high) T e.y u w dir)
    (parent : belonging j.A e.y (Gap15.near j.A (Seventeen.baseAt j.A e.y (K 0)) dir) u)
    (heel : ∀ t ∈ Set.Icc a T, member j.A (Seventeen.baseAt j.A e.y (K (n+1))) t) :
    ∀ m ≤ n, e.tied (if dir then K m else K (m+1)) T := by
  let B (m : ℕ) := Seventeen.baseAt j.A e.y (K m)
  let x (m : ℕ) := B (m+1)
  let l (m : ℕ) : ℤ := K (m+1)
  let A := v+40*j.s.high
  have size := q.core.size
  have slide (m) (hm : m ≤ n) : Gap15.near j.A (B m) dir = B (m+1) := by
    have adj := step m hm
    cases dir <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at adj
    · have h := (j.pitch_next e.y (K (m+1))).2
      rw [show K (m+1)+1 = K m by omega] at h
      exact h
    have h := (j.pitch_next e.y (K m)).1
    rw [show K m+1 = K (m+1) by omega] at h
    exact h
  have line (m) (hm : m ≤ n+1) : (K m:ℤ) = (K 0:ℤ)+m*sign dir := by
    induction m with
    | zero => simp
    | succ m ih => rw [step m (by omega),ih (by omega)];push_cast;ring
  have stern (m) (hm : m < n) : (decide (l m < center j.s) = dir) ∧ ¬Control.midway j.s (l m) := by
    have adj := line (m+1) (by omega)
    cases dir <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at adj tip
    · have h : center j.s < l m := by unfold center l; omega
      exact ⟨decide_eq_false (not_lt_of_ge h.le),by unfold Control.midway center l; omega⟩
    have h : l m < center j.s := by unfold center l; omega
    exact ⟨decide_eq_true h,by unfold Control.midway center l; omega⟩
  have lane : RimRear j x l dir n A T :=
    ⟨fun m hm => q.end_tests (on _ (Nat.succ_le_succ hm)) last,
     fun m hm => slide (m+1) hm,fun m hm => step (m+1) hm,
     fun m hm => (stern m hm).1,fun m hm => (stern m hm).2⟩
  have zero : Gap15.near j.A (B 0) dir = x 0 := slide 0 (by omega)
  have start : j.idx (Gap15.near j.A (B 0) dir) u = l 0 := by
    rw [idx_raw parent.2]
    have pos : (j.A.F (j.A.h (Gap15.near j.A (B 0) dir) u)).addr.val = (K 0:ℤ)+sign dir :=
      matchPitch (c:=atCell j.A ⟨Gap15.near j.A (B 0) dir,u⟩) (y:=B 0) (o:=e.y) (g:=(K 0:ℤ)) rfl parent.1 (sign dir) (by
        unfold Gap15.near
        change Ten.shift (B 0) dir j.s.B = _
        cases dir <;> simp [Ten.shift,sign,sub_eq_add_neg])
    exact pos.trans (step 0 (by omega)).symm
  have close : j.idx (Gap15.near j.A (B 0) dir) u ≤ 22 ∨
      (j.s.Q:ℤ) ≤ j.idx (Gap15.near j.A (B 0) dir) u+23 := by
    rw [start]
    have k := step 0 (by omega)
    cases dir <;> simp only [sign,l,Bool.false_eq_true,ite_true,ite_false] at tip k ⊢ <;> omega
  have pre : A+3*j.M.P.upper ≤ v+180*j.s.high := by
    change v+40*j.s.high+3*j.s.high ≤ _
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  obtain ⟨t,tu,dt,live,rich⟩ := used_paid f edge child (by rw [zero]; exact lane.test 0 (by omega)) pre close
  have warm : A+j.M.P.upper+36*j.M.P.upper+(n:Time)*(2*j.M.P.upper) ≤ t := by
    have bd : (n:Time) ≤ 21 := by exact_mod_cast small
    refine le_of_add_le_add_right (a:=2*j.M.P.upper) ?_
    refine le_trans ?_ (child.first.le.trans dt.le)
    unfold A
    change v+40*j.s.high+j.s.high+36*j.s.high+n*(2*j.s.high)+2*j.s.high ≤ v+180*j.s.high
    rw [add_assoc v,add_assoc v,add_assoc v,add_assoc v]
    apply add_le_add_right
    calc
      _ ≤ 40*j.s.high+j.s.high+36*j.s.high+21*(2*j.s.high)+2*j.s.high := by gcongr
      _ = 121*j.s.high := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) zero_le
  change member j.A (Gap15.near j.A (B 0) dir) t at live
  change 38 ≤ j.balance (Gap15.near j.A (B 0) dir) t at rich
  rw [zero] at live rich start
  have foot : seatedTo j (x n) A T := by
    have av := le_self_add.trans (q.land.near.le.trans q.land.drySide.le)
    exact fun z hz => heel z ⟨av.trans (le_self_add.trans hz.1),hz.2⟩
  obtain ⟨memb,first,next⟩ := bind_live f law child (q.end_tests (on _ (by omega)) last)
    (le_self_add.trans pre) lane plen zero warm tu dt live start (by omega) foot
  have memberAt (m) (hm : m ≤ n+1) : member j.A (B m) T := by
    cases m with
    | zero => exact (child.kept T ⟨child.latest,le_rfl⟩).2
    | succ m => exact memb m (by omega)
  have linkAt (m) (hm : m ≤ n) : j.contact (B m) dir T := by
    cases m with
    | zero => exact first
    | succ m => exact next m (by omega)
  intro m hm
  have hd := memberAt m (by omega)
  have sd := memberAt (m+1) (by omega)
  have edge' := linkAt m hm
  have adj := step m hm
  unfold B at hd sd edge'
  cases dir <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at adj ⊢
  · exact ⟨sd,by rwa [show K (m+1)+1=K m by omega],joint_back.mpr (by rwa [show K (m+1)+1=K m by omega])⟩
  exact ⟨hd,by rwa [show K m+1=K (m+1) by omega],joint_contact.mpr edge'⟩
end Urgent
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
