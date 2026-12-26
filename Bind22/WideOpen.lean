module

public import Anchor22.Result
public import Bind22.EndRim
public import Bind22.WideOne
public import Bind22.WideSplit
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

/-! relight's open statement for wide end openings, down to one open pair. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Gap15
open Stage Stage.RecoveryWindow Stage.RecoveryWindow.Spread Stage.Chain
open scoped Classical ENNReal
set_option autoImplicit false

/-- The implication used at `seam_paid`. In a wide end opening it cannot be that for 3590 dwells all seats are held
by members with their own addresses and exactly one pair, at least 21 pitches from both ends, is open. -/
def NoSeam : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow) {i : ℕ} {v a b : Time}, e.Urgent i v a b → ∀ (r : Rims j.s), e.WideEnd r →
      ∀ (k : ℕ) (s : Time), 21 ≤ k → k+23 ≤ j.s.Q → r.L ≤ k+1 → k < r.R →
      a ≤ s → v+23*j.s.high ≤ s → s+3590*j.s.high ≤ v+60000000*j.s.high →
      e.heldFlanks r a (s+3590*j.s.high) →
      (∀ n < j.s.Q, MemberRun j.A (Seventeen.baseAt j.A e.y n) s (s+3590*j.s.high)) →
      (∀ w ∈ Set.Icc s (s+3590*j.s.high), ∀ n < j.s.Q, (Seventeen.row j.A e.y w n).addr.val = (n:ℤ)) →
      (∀ w ∈ Set.Icc s (s+3590*j.s.high), ∀ m, m+1 < j.s.Q → m ≠ k → joint j.A e.y w m) →
      (∀ t ∈ Set.Icc s (s+3590*j.s.high), ¬joint j.A e.y t k) → False

/-- In a wide end opening with m a quiet slot and P the purge of slot m+2, all seats are held by members
with their own addresses from P to the end of slot m+4. Then it cannot be that one pair, at least 21 pitches from both ends,
is open from 41 to 46950 dwells after P while all others are joined from 349 dwells after P on. -/
def SeamShut : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → ∀ r' : Rims j.s, e.WideEnd r' →
      e.heldFlanks r' a (dusk55 j v) → j.Swept e.y r' (eve_w j v) (dusk55 j v) →
      ∀ m, 1 ≤ m → m ≤ 990 → e.quietAt r' v ∅ m → slot j v (m+4)+3700*j.s.high ≤ dusk55 j v →
      ∀ P, P = slot j v m+114650*j.s.high → e.SeatHeld P (slot j v m+221600*j.s.high) →
      ∀ k, 21 ≤ k → k+23 ≤ j.s.Q → r'.L ≤ k+1 → k < r'.R →
      (∀ t ∈ Set.Icc (P+41*j.s.high) (P+46950*j.s.high), ¬joint j.A e.y t k) →
      (∀ n, n+1 < j.s.Q → n ≠ k → ∀ t ∈ Set.Icc (P+349*j.s.high) (slot j v m+221600*j.s.high), joint j.A e.y t n) → False

theorem wide_read_of_seam (shut : SeamShut) : WideRead := by
  intro g j init e req i v a b r rem r' shape held clean m one small quiet stop
  by_contra dark
  have q := rem.toUrgent
  have f := Stage.paid (Assembly.receiver.room g) j
  have big := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  have size := shape.size
  have long := shape.long
  have brim : e.Brim r' := ⟨by rcases shape.ends with ⟨h,-,-⟩|⟨h,-,-⟩ <;> omega,shape.clear⟩
  have after : v+51190*j.s.high ≤ slot j v m := by
    refine le_trans ?_ (slot_mono j v one)
    unfold Stage.RecoveryWindow.slot
    rw [show v+45490*j.s.high+((1:ℕ):Time)*(54475*j.s.high) = v+99965*j.s.high by push_cast; ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have start : eve_w j v ≤ slot j v m := by
    refine le_trans ?_ (slot_mono j v one)
    unfold Stage.RecoveryWindow.slot eve_w
    rw [show v+45490*j.s.high+((1:ℕ):Time)*(54475*j.s.high) = v+99965*j.s.high by push_cast; ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have fin : slot j v (m+4)+3700*j.s.high = slot j v m+221600*j.s.high := by unfold Stage.RecoveryWindow.slot; push_cast; ring
  have none := quiet.2
  rw [fin] at stop none
  have cap : slot j v m+221600*j.s.high ≤ v+60000000*j.s.high := stop.trans (dusk_room55 j v)
  have seen : e.heldFlanks r' a (slot j v m+221600*j.s.high) := fun n o w h => held n o w ⟨h.1,h.2.trans stop⟩
  have swept := clean.shorter start stop
  have rim := j.no_rim e.y (slot j v m) (slot j v m+221600*j.s.high)
  have full := q.wide_held f init big brim size after le_rfl cap seen none swept rim
  obtain ⟨k,k21,k23,lk,kr,cut,rest⟩ :=
    q.wide_one f init big brim size after le_rfl cap seen none swept rim (by omega) shape.edge dark
  exact shut g j init e req rem r' shape held clean m one small quiet (fin ▸ stop) _ rfl full k k21 k23 lk kr cut rest

/-- `SeamShut` from FRESH's shorter form. -/
theorem seam_shut_of_no_seam (no : NoSeam) : SeamShut := by
  intro g j init e req i v a b r rem r' shape held clean m one small quiet stop P hP full k k21 k23 lk kr cut rest
  subst hP
  have q := rem.toUrgent
  have after : v+51190*j.s.high ≤ slot j v m := by
    refine le_trans ?_ (slot_mono j v one)
    unfold Stage.RecoveryWindow.slot
    rw [show v+45490*j.s.high+((1:ℕ):Time)*(54475*j.s.high) = v+99965*j.s.high by push_cast; ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have fin : slot j v (m+4)+3700*j.s.high = slot j v m+221600*j.s.high := by unfold Stage.RecoveryWindow.slot; push_cast; ring
  rw [fin] at stop
  have cap : slot j v m+221600*j.s.high ≤ v+60000000*j.s.high := stop.trans (dusk_room55 j v)
  have seen : e.heldFlanks r' a (slot j v m+221600*j.s.high) := fun n o w h => held n o w ⟨h.1,h.2.trans stop⟩
  have av : a ≤ v := le_self_add.trans (q.land.near.le.trans q.land.drySide.le)
  have at' : slot j v m+114999*j.s.high = slot j v m+114650*j.s.high+349*j.s.high := by ring
  have up : slot j v m+114650*j.s.high ≤ slot j v m+114999*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have down : slot j v m+114999*j.s.high+3590*j.s.high ≤ slot j v m+221600*j.s.high := by
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  refine no g j init e q r' shape k (slot j v m+114999*j.s.high) k21 k23 lk kr
    (av.trans ((le_self_add.trans after).trans le_self_add))
    (((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans after).trans le_self_add)
    (down.trans cap) (fun n o w h => seen n o w ⟨h.1,h.2.trans down⟩)
    (fun n hn => (full.full n hn).during up le_self_add down)
    (fun w hw n hn => (full.placed ⟨up.trans hw.1,hw.2.trans down⟩ hn).2)
    (fun w hw n hn ne => rest n hn ne w ⟨at' ▸ hw.1,hw.2.trans down⟩)
    (fun t ht => cut t ⟨?_,ht.2.trans ?_⟩)
  · refine le_trans ?_ ht.1
    rw [at']
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  rw [at',add_assoc,←add_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

/-- The lab's `WideLate`, from two inputs: a strike near an end, not wholly in the last 21 pitches. No later loss is
needed. -/
theorem wide_late (binds : EndBinds) (shut : SeamShut)
    (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) (init : j.startBirth) (e : j.RecoveryWindow) (req : need e)
    {i : ℕ} {v a b : Time} {r : Rims j.s} (rem : e.Remaining i v a b r) (near : nearEnds e) (off : ¬brink e) : e.lit v := by
  obtain ⟨r',shape,held,clean,m,one,small,quiet,stop⟩ :=
    early_found_of_binds hit_twelve rim_never binds g j init e req rem near off
  exact wide_read_of_seam shut g j init e req rem r' shape held clean m one small quiet stop
end Gacs.Paper.Frontier.GTargets
