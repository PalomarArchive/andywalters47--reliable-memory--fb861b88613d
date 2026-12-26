module

public import Bind22.BandRealA
public import Bind22.LoadOwnA
public import Bind22.WallSettle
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

/-! Real cells of a band that may reach an end of the row. The donor of a birth far from the centre lies on the side of
the centre. A member open on one side for 267 dwells has read a stored depth above 21 on its other side. A stored depth
above N shows the pitch N steps on, at most 2N dwells earlier. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen Support
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g o s t u v w x z E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s} {dir side : Bool}

section
variable (q : e.Urgent i v c b) (f : funded j.s) (clear : e.nearClear r) (seen : e.heldFlanks r c (dusk55 j v))
  (Td : T ≤ dusk55 j v) (clean : j.Swept e.y r (eve_w j v) T) (gd : dawn j v+j.s.high ≤ g)
include q f clear seen Td clean gd

/-- The donor of a birth after g+133 is the member of the next pitch of the row, it could give, and it carries the
address of its pitch. -/
theorem Urgent.donor_addr (on : k < j.s.Q) (gx : g+133*j.s.high ≤ x) (xT : x ≤ T)
    (grant : Restored j.A (Seventeen.baseAt j.A e.y k) dir u x x) :
    onward j.s k dir ∧
      canGive (j.fields.repair (j.A.h (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) u)) dir ∧
      (j.fields.repair (j.A.h (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) u)).toCell.addr.val =
        ((Support.walk dir k 1:ℕ):ℤ) := by
  have low : v+45560*j.s.high ≤ g := (stride (by norm_num) v).trans (le_self_add.trans gd)
  have new : member j.A (Seventeen.baseAt j.A e.y k) x := grant.held x ⟨le_rfl,le_rfl⟩
  obtain ⟨-,-,can,-,-⟩ := grant.born.issued new (j.protocol f).heal
  have gu : g+132*j.s.high ≤ u := by
    refine le_of_add_le_add_right (a:=j.s.high) (le_trans (le_of_eq ?_) (gx.trans grant.short.le))
    ring
  have gu' : g ≤ u := le_self_add.trans gu
  have ux := grant.before
  have xd : x ≤ dusk55 j v := xT.trans Td
  have du : dawn j v ≤ u := le_self_add.trans (gd.trans gu')
  have inn := grant.inward_w j.ground (j.protocol f)
    (tests_narrow (q.early_tests on (xd.trans (dusk_room55 j v))) (low.trans gu') le_rfl) ux le_rfl
  have off : onward j.s k dir :=
    q.grant_onward_w f clear seen Td clean on ((eve_dawn_w j v).trans (du.trans ux.le)) xT new inn
  have on' := walk_on_w on off
  rw [beside_walk_w off] at can
  have there : member j.A (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) u := (actor_kind _).symm.trans can.1
  exact ⟨off,can,
    (congrArg (fun c => c.addr.val) (j.fields.actor (j.A.h (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) u))).trans
      (q.wall_addr_w f clear seen Td clean on' ((eve_dawn_w j v).trans du) (ux.le.trans xT) there)⟩

/-- A birth at 22 pitches or more to the right of the centre comes from the left neighbour. -/
theorem Urgent.donor_left (on : k < j.s.Q) (gx : g+133*j.s.high ≤ x) (xT : x ≤ T)
    (grant : Restored j.A (Seventeen.baseAt j.A e.y k) dir u x x) (far : j.s.Q+44 ≤ 2*k) : dir = false := by
  obtain ⟨off,can,ad⟩ := q.donor_addr f clear seen Td clean gd on gx xT grant
  by_contra ne
  obtain rfl : dir = true := by
    cases dir
    · exact absurd rfl ne
    rfl
  have way := canGive_towards can (by
    rw [ad]
    show ((21:ℕ):ℤ) < |((Support.walk true k 1:ℕ):ℤ)-(j.s.Q:ℤ)/2|
    simp only [Support.walk,ite_true]
    rw [lt_abs]
    left
    push_cast
    omega)
  have way' : (j.fields.repair (j.A.h (Seventeen.baseAt j.A e.y (Support.walk true k 1)) u)).toCell.addr.val ≤
      (j.s.Q:ℤ)/2 := way
  rw [ad] at way'
  simp only [Support.walk,ite_true] at way'
  push_cast at way'
  omega

/-- A birth at 22 pitches or more to the left of the centre comes from the right neighbour. -/
theorem Urgent.donor_right (on : k < j.s.Q) (gx : g+133*j.s.high ≤ x) (xT : x ≤ T)
    (grant : Restored j.A (Seventeen.baseAt j.A e.y k) dir u x x) (far : 2*k+44 ≤ j.s.Q) : dir = true := by
  obtain ⟨off,can,ad⟩ := q.donor_addr f clear seen Td clean gd on gx xT grant
  by_contra ne
  obtain rfl : dir = false := by
    cases dir
    · rfl
    exact absurd rfl ne
  have k₀ : 0 < k := by simpa [onward] using off
  have way := canGive_towards can (by
    rw [ad]
    show ((21:ℕ):ℤ) < |((Support.walk false k 1:ℕ):ℤ)-(j.s.Q:ℤ)/2|
    simp only [Support.walk,Bool.false_eq_true,ite_false]
    rw [lt_abs]
    right
    push_cast
    omega)
  have way' : (j.s.Q:ℤ)/2 ≤
      (j.fields.repair (j.A.h (Seventeen.baseAt j.A e.y (Support.walk false k 1)) u)).toCell.addr.val := way
  rw [ad] at way'
  simp only [Support.walk,Bool.false_eq_true,ite_false] at way'
  omega
end

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (clear : e.nearClear r) (seen : e.heldFlanks r c (dusk55 j v)) (Td : T ≤ dusk55 j v)
  (clean : j.Swept e.y r (eve_w j v) T) (gd : dawn j v+j.s.high ≤ g)
include q f init big clear seen Td clean gd

/-- A member open on one side for 267 dwells has read a stored depth above 21 on its other side. -/
theorem Urgent.band_deep (on : k < j.s.Q) (off : onward j.s k side) (gs : g ≤ s) (ET : s+271*j.s.high ≤ T)
    (stay : ∀ z ∈ Set.Icc s (s+271*j.s.high), member j.A (Seventeen.baseAt j.A e.y k) z)
    (bare : ∀ z ∈ Set.Icc s (s+267*j.s.high), ¬(member j.A (Seventeen.baseAt j.A e.y (Support.walk side k 1)) z ∧
      j.contact (Seventeen.baseAt j.A e.y k) side z)) :
    ∃ z ∈ Set.Icc s (s+266*j.s.high), delta < depthAt j.A (Seventeen.baseAt j.A e.y k) z (!side) := by
  have low : v+45560*j.s.high ≤ g := (stride (by norm_num) v).trans (le_self_add.trans gd)
  have Td' := Td.trans (dusk_room55 j v)
  have run : MemberRun j.A (Seventeen.baseAt j.A e.y k) s (s+266*j.s.high) := ⟨j.ground,le_self_add,
    fun z hz => stay z ⟨hz.1,hz.2.trans (stride (by norm_num) s)⟩,
    fun z hz => (q.early_tests on (((stride (by norm_num) s).trans ET).trans Td')).check (.inl rfl)
      (low.trans (gs.trans hz.1)) hz.2⟩
  obtain ⟨z,sz,zE,no⟩ := (actualPurge j).interrupt run.run le_rfl
  have zE : z ≤ s+266*j.s.high := zE
  have z₇ : z ≤ s+267*j.s.high := zE.trans (stride (by norm_num) s)
  have zT : z ≤ T := (z₇.trans (stride (by norm_num) s)).trans ET
  have zd := zT.trans Td
  have m : member j.A (Seventeen.baseAt j.A e.y k) z := stay z ⟨sz,z₇.trans (stride (by norm_num) s)⟩
  have live : (atCell j.A ⟨Seventeen.baseAt j.A e.y k,z⟩).kind.live := by
    rw [show (atCell j.A ⟨Seventeen.baseAt j.A e.y k,z⟩).kind = .member from m]; trivial
  have dz : dawn j v ≤ z := le_self_add.trans (gd.trans (gs.trans sz))
  have inner : ¬endCell side (j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) z)).toHead :=
    (q.wall_inner_w f clear seen Td clean on ((eve_dawn_w j v).trans dz) zT m side).mpr off
  have on' := walk_on_w on off
  have eq := beside_walk_w (j:=j) (x:=e.y) off
  refine ⟨z,⟨sz,zE⟩,?_⟩
  by_contra! small
  refine no ⟨side,⟨live,fun h => ?_,?_⟩,.inl small⟩
  · have sib := paired_sibling h.1
    have test₁ := q.early_tests on' (zd.trans (dusk_room55 j v))
    have back : near j.A (Seventeen.baseAt j.A e.y (Support.walk side k 1)) (!side) = Seventeen.baseAt j.A e.y k := by
      rw [←eq,opposite_pitch]
    have claim := actual_peer (j:= !side) test₁ j.ground (j.protocol f).table (low.trans (gs.trans sz)) le_rfl
      (q.old_young55 f init big on' zd)
    rw [back,Bool.not_not] at claim
    rw [eq] at sib
    have meet : j.contact (Seventeen.baseAt j.A e.y k) side z := by
      unfold contact
      rw [eq]
      exact sib
    exact bare z ⟨sz,z₇⟩ ⟨claim m inner sib,meet⟩
  intro h
  change protectedNow (atCell j.A ⟨Seventeen.baseAt j.A e.y k,z⟩) side at h
  rcases h with ⟨_,tip⟩|⟨ext,_⟩|⟨⟨k,g⟩,_⟩|⟨g,_⟩
  · exact inner tip
  · rw [show (atCell j.A ⟨Seventeen.baseAt j.A e.y k,z⟩).kind = .member from m] at ext
    simp [Kind.extension] at ext
  · exact Kind.noConfusion (m.symm.trans g)
  exact Kind.noConfusion (m.symm.trans g)

/-- A stored depth above N shows the member N pitches on, at most 2N dwells earlier. -/
theorem Urgent.raw_far (lends : j.Lends) (N : ℕ) : ∀ k s, k < j.s.Q → g+((N:ℕ):Time)*(2*j.s.high) ≤ s → s ≤ T →
    member j.A (Seventeen.baseAt j.A e.y k) s → N < depthAt j.A (Seventeen.baseAt j.A e.y k) s dir →
    ∃ u, u ≤ s ∧ s ≤ u+((N:ℕ):Time)*(2*j.s.high) ∧
      member j.A (Seventeen.baseAt j.A e.y (Support.walk dir k N)) u := by
  induction N with
  | zero =>
    intro k s _ _ _ live _
    refine ⟨s,le_rfl,le_self_add,?_⟩
    have : Support.walk dir k 0 = k := by cases dir <;> simp [Support.walk]
    rwa [this]
  | succ N ih =>
    intro k s on lo hi live deep
    have step : ((N+1:ℕ):Time)*(2*j.s.high) = ((N:ℕ):Time)*(2*j.s.high)+2*j.s.high := by push_cast; ring
    rw [step,←add_assoc] at lo
    have lo₂ : g+2*j.s.high ≤ s := (add_le_add_left le_self_add _).trans lo
    have off := q.deep_onward_w f init big clear seen Td clean gd on lo₂ hi live (lt_of_le_of_lt (by omega) deep)
    obtain ⟨u,us,su,-,-,mm,-,far,-⟩ := q.raw_link f init big Td gd lends on (walk_on_w on off) (beside_walk_w off)
      lo₂ hi live deep
    obtain ⟨u',a',b',m'⟩ := ih _ u (walk_on_w on off) (le_of_add_le_add_right (lo.trans su.le)) (us.le.trans hi) mm far
    refine ⟨u',a'.trans us.le,?_,?_⟩
    · rw [step,←add_assoc]
      exact su.le.trans (add_le_add_left b' _)
    have : Support.walk dir (Support.walk dir k 1) N = Support.walk dir k (N+1) := by
      cases dir <;> simp only [Support.walk,Bool.false_eq_true,ite_false,ite_true] <;> omega
    rwa [this] at m'
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
