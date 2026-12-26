module

public import Mine.NearPenHeld
public import Gacs.Paper.S17.RowTone
public import Gacs.Paper.S17.FencePort
public import Gacs.Paper.S17.Relight.EventUse
public import Finish.LostAt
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

/-! The refill front for an opening that keeps three pitches clear of each end, in place of 45. Three is what a
bid can reach. Generated from the library's files for 45 on top of `Mine/NearPen`. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {r : Rims s} {f : Gap15.Fields A} {z : Issuer s A.M} {p : Portal s A.M}

open Fifteen (atCell)
open Gap15 (near viewed belonging loadAt)
open Locus
variable {j tone : Bool} {n m : ℕ} {o : ℤ} {u v c : Time} {I : Set ℤ}

/-- A pen whose clean and protected border is three pitches wide, for off-grid bases too. -/
structure Broad (f : Gap15.Fields A) (I : Set ℤ) (o : ℤ) (a c b : Time) extends Pen f I o a c b where
  skirt : ∀ x ∈ I, ∀ y, |y-x| ≤ 3*(A.M.B:ℤ) → ∀ v ∈ Set.Icc a b, viewed A y v
  clear : ∀ x ∈ I, ∀ y, |y-x| ≤ 3*(A.M.B:ℤ) → y ∉ I → ∀ u ∈ Set.Icc c b, ¬stray A o y u

namespace Broad
variable (w : Broad f I o a c b)
include w

/-- The origin assertion is about the full raw address, not
just its residue, because the tested member is legal. -/
theorem based (kill : Purging A)
    (loc : ∃ y ∈ I, |x-y| ≤ 3*(A.M.B:ℤ)) (late : c+5632*A.M.P.upper ≤ t) (end' : t ≤ b)
    (mem : member A x t) : Fifteen.baseAt A ⟨x,t⟩ = o := by
  obtain ⟨y,hy,dist⟩ := loc
  have active : (atCell A ⟨x,t⟩).kind.live := by
    rw [show (atCell A ⟨x,t⟩).kind = .member from mem];trivial
  have date := w.warm.le.trans (le_self_add.trans late)
  have legal := w.toScan.head_ok (w.skirt y hy x dist _ ⟨le_self_add.trans date,end'⟩)
    (le_add_self.trans date) active
  refine ((placed x _ legal).1 mem).symm.trans ?_
  by_cases inside : x ∈ I
  · exact w.cleared kill inside late end' active (.inl mem)
  by_contra fail
  exact w.clear y hy x dist inside t ⟨le_self_add.trans late,end'⟩ ⟨active,fail⟩

/-- An actual neighboring member has integral displacement
from every pitch of the corrected row. -/
theorem offset (kill : Purging A)
    (inside : Seventeen.baseAt A o n ∈ I)
    (close : |x-Seventeen.baseAt A o n| ≤ 2*(A.M.B:ℤ))
    (late : c+5632*A.M.P.upper ≤ t) (end' : t ≤ b)
    (mem : member A x t) : ∃ k : ℤ, x-Seventeen.baseAt A o n = k*A.M.B := by
  have h := w.based kill ⟨_,inside,close.trans (by omega)⟩ late end' mem
  change x-(A.F (A.h x t)).addr.val*s.B=o at h
  rw [←w.width] at h
  exact ⟨(A.F (A.h x t)).addr.val-n,by rw [sub_mul,Seventeen.baseAt];omega⟩
/-- A port strictly between the target and its next regular
pitch cannot contain a wrong or misaligned member. -/
theorem weak (kill : Purging A)
    (inside : Seventeen.baseAt A o n ∈ I)
    (k : strip (Seventeen.baseAt A o n) A.M.B j x)
    (late : c+5632*A.M.P.upper ≤ t) (end' : t ≤ b) :
    ¬member A x t := by
  intro mem
  obtain ⟨z,eq⟩ := w.offset kill inside
    ((strip_radius k).le.trans (by omega)) late end' mem
  cases j
  · simp only [strip,Bool.false_eq_true,ite_false] at k
    have h := Fence.one_pitch (sub_pos.mpr k.2) (B:=(A.M.B:ℤ)) (by omega)
      (k:= -z) (by rw [neg_mul]; omega)
    omega
  simp only [strip,ite_true] at k
  have h := Fence.one_pitch (sub_pos.mpr k.1) (B:=(A.M.B:ℤ)) (by omega) eq
  omega

/-- Every member visible to a regular target across either
adjacent strip stands on the exact next pitch. -/
theorem next_pitch (kill : Purging A)
    (inside : Seventeen.baseAt A o n ∈ I)
    (k : Ten.nearSide A.M.B (Seventeen.baseAt A o n) j x)
    (late : c+5632*A.M.P.upper ≤ t) (end' : t ≤ b)
    (mem : member A x t) : x = Ten.shift (Seventeen.baseAt A o n) j A.M.B := by
  have close : |x-Seventeen.baseAt A o n| ≤ 2*(A.M.B:ℤ) := by
    cases j <;> simp [Ten.nearSide,abs_le] at k ⊢ <;> omega
  obtain ⟨z,eq⟩ := w.offset kill inside close late end' mem
  cases j
  · simp only [Ten.nearSide,Ten.shift,Bool.false_eq_true,ite_false] at k ⊢
    have h := Fence.one_pitch (sub_pos.mpr k.2) (B:=(A.M.B:ℤ)) (by omega)
      (k:= -z) (by rw [neg_mul]; omega)
    omega
  simp only [Ten.nearSide,Ten.shift,ite_true] at k ⊢
  have h := Fence.one_pitch (sub_pos.mpr k.1) (B:=(A.M.B:ℤ)) (by omega) eq
  omega
/-- Read a real visible member through the actual masking
operation. Hidden, dormant or absent letters yield a vacant
port and cannot be qualified competitors. -/
theorem other (kill : Purging A)
    (inside : Seventeen.baseAt A o n ∈ I)
    (late : c+5632*A.M.P.upper ≤ t) (end' : t ≤ b)
    (fields : ∀ d, (p.repair d).kind = (A.F d).kind)
    (present : A.M.L.present (A.h (Seventeen.baseAt A o n) t))
    (paid : offer (localView p A.h (Seventeen.baseAt A o n) t) j)
    (tint : ∀ d, (p.repair d).wish = (A.F d).wish) (keep : fastHue A) (rim : rimHue A I o tone c b) (join : joins A p)
    (lat : (p.repair (A.h (Seventeen.baseAt A o n) t)).kind = .latent)
    (give : complete p (A.h (Seventeen.giver A.M (Seventeen.baseAt A o n) j) t) (!j))
    (fit : A.M.L.fits (A.h (Seventeen.baseAt A o n) t) (A.h (Seventeen.giver A.M (Seventeen.baseAt A o n) j) t)) :
    (localView p A.h (Seventeen.baseAt A o n) t).adjacent j = true := by
  let y := Seventeen.baseAt A o n
  let view := Ten.neighborhood A.M.L A.M.B (atTime A.h t) y
  have seen : seenLetter A.M.L (view.side j) := by
    by_contra off
    have vacant : (p.repair A.M.L.vacancy.vac).kind = .vac := by
      by_contra fail
      rw [←p.kind] at fail
      exact (p.visible _).mpr fail A.M.L.vacancy.empty
    have h := paid.1.1
    change (p.repair ((ports A.M.L view).side j)).kind = .member at h
    simp [ports,off,vacant] at h
  have act : ∃ z, Ten.neighbor A.M.L A.M.B (atTime A.h t) y j z := by
    by_contra off
    have off' : view.side j = A.M.L.vacancy.vac :=
      congrArg Prod.fst (Ten.port_of_absent A.M.L off)
    rw [off'] at seen
    exact seen.1 A.M.L.vacancy.empty
  obtain ⟨z,h⟩ := act
  have eq := Ten.port_of_neighbor A.M.L (w.ground.regular.legal t) h
  obtain ⟨side,adj⟩ := unchanged A.M.L view j present seen
  have member₀ := paid.1.1
  change (p.repair ((ports A.M.L view).side j)).kind = .member at member₀
  rw [side,fields] at member₀
  have s₀ : view.side j = A.h z t := congrArg Prod.fst eq
  rw [s₀] at member₀
  have exact₀ := w.next_pitch kill inside h.2.2.1 late end' member₀
  change (ports A.M.L view).adjacent j = true
  rw [adj]
  subst exact₀
  refine (congrArg Prod.snd eq).trans (decide_eq_true ⟨rfl,?_⟩)
  have send := paid.2.1
  change (p.repair ((ports A.M.L view).side j)).wish (!j) = .member at send
  rw [side,s₀,tint] at send
  have width := A.M.width
  have early : a+A.M.P.upper ≤ c := w.warm.le
  have day : c+44*A.M.P.upper ≤ t :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans late
  have colony₀ (x : ℤ) (close : |x-Seventeen.baseAt A o n| ≤ 2*(A.M.B:ℤ)) (mem : member A x t) :
      Twelve.colony x (atCell A ⟨x,t⟩).toHead = o := by
    have day' := w.warm.le.trans (le_self_add.trans late)
    have legal := w.toScan.head_ok (w.skirt _ inside x (close.trans (by omega)) _ ⟨le_self_add.trans day',end'⟩)
      (le_add_self.trans day') (by rw [show (atCell A ⟨x,t⟩).kind = .member from mem]; trivial)
    exact ((placed x _ legal).1 mem).trans (w.based kill ⟨_,inside,close.trans (by omega)⟩ late end' mem)
  have mem₁ : member A (Seventeen.giver A.M (Seventeen.baseAt A o n) j) t := (fields _).symm.trans give.2.1.1
  have send₁ := give.2.2
  rw [tint] at send₁
  refine join _ _ _ present give.1.1 h.2.1 lat ?_ fit
  exact (w.toScan.bidder_tone keep rim early end' day mem₁ (colony₀ _ (shift_close _ _ _) mem₁) send₁).trans
    (w.toScan.bidder_tone keep rim early end' day member₀ (colony₀ _ (shift_close _ _ _) member₀) send).symm

/-- The remaining premise of the rival call is just the
liveness of advertised competitor credentials. No perfect
alignment assumption occurs in the charging proof. -/
theorem rivals (kill : Purging A)
    (inside : Seventeen.baseAt A o n ∈ I)
    (late : c+5632*A.M.P.upper ≤ u) (end' : t ≤ b)
    (fields : ∀ d, (p.repair d).kind = (A.F d).kind)
    (valid : ∀ y, y = Seventeen.baseAt A o n ∨ strip (Seventeen.baseAt A o n) A.M.B j y →
      ∀ v, u ≤ v → v ≤ t → awaiting p (A.h y v) → validRival p A.h y j v)
    (free : ∀ v, u ≤ v → v ≤ t → awaiting p (A.h (Seventeen.baseAt A o n) v) →
      ¬barred (localView p A.h (Seventeen.baseAt A o n) v) (!j))
    (tint : ∀ d, (p.repair d).wish = (A.F d).wish) (keep : fastHue A) (rim : rimHue A I o tone c b) (join : joins A p) :
    Rivals A p (Seventeen.baseAt A o n) j u t := by
  refine ⟨valid,?_,free,?_⟩
  · exact fun _ _ l h atY lat give fit bid => w.other kill inside (late.trans l)
      (h.trans end') fields atY.1 bid tint keep rim join lat give fit
  exact fun _ next _ l h => w.weak kill inside next (late.trans l) (h.trans end')
end Broad

end
end Gacs.Paper.Seventeen

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m n k : ℕ} {a b t u v : Time} {r : Rims j.s}

namespace RecoveryWindow
variable {e : j.RecoveryWindow}
/-- `Lane` with 3 pitches in place of 45. -/
structure Shoal (e : j.RecoveryWindow) (r : Rims j.s) : Prop where
  l : 3 ≤ r.L
  h : r.R+3 ≤ j.s.Q
  cover : e.contained r

theorem Shoal.pos (g : e.Shoal r) : 0 < r.L := lt_of_lt_of_le (by decide) g.l
theorem Shoal.top (g : e.Shoal r) : r.R < j.s.Q := by have := g.h; omega
theorem Shoal.clear (g : e.Shoal r) : e.nearClear r := g.cover.near_clear

/-- Three steps from the opening stay in the row. -/
theorem Shoal.body (g : e.Shoal r) {y : ℤ} (loc : x ∈ e.opening r) (dist : |y-x| ≤ 3*(j.A.M.B:ℤ)) :
    y ∈ Set.Ico e.y (e.y+(j.s.Q:ℤ)*j.M.B) := by
  obtain ⟨lo,hi⟩ := loc
  have lo' : 3*(j.M.B:ℤ) ≤ (r.L:ℤ)*j.M.B :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast g.l) (by positivity)
  have hi' : ((r.R:ℤ)+3)*j.M.B ≤ (j.s.Q:ℤ)*j.M.B :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast g.h) (by positivity)
  rw [add_mul] at hi'
  change e.y+(r.L:ℤ)*j.M.B ≤ x at lo
  change x < e.y+(r.R:ℤ)*j.M.B at hi
  change |y-x| ≤ 3*(j.M.B:ℤ) at dist
  rw [abs_le] at dist
  rw [Set.mem_Ico]
  omega

/-- One measured strike supplies the three-pitch border. -/
def Urgent.broad (q : e.Urgent i v a b) (f : funded j.s) (shape : e.Shoal r)
    (last : t ≤ v+60000000*j.s.high) (seen : e.planted r a t) :
    Broad j.fields (e.opening r) e.y (v+20*j.s.high) (v+22*j.s.high) t := by
  refine ⟨q.pen f shape.pos shape.top shape.clear last seen,fun x loc y dist w z => ?_,
    fun x loc y dist out w z => q.near_none f shape.clear last seen (shape.body loc dist) out w z⟩
  refine (q.search_area (l:=e.y) (h:=e.y+(j.s.Q:ℤ)*j.M.B) le_rfl le_rfl (x:=y) ?_).2 w ⟨z.1,z.2.trans last⟩
  have := shape.body loc dist
  rw [Set.mem_Ico] at this ⊢
  omega
end RecoveryWindow

/-- `donor_column` within three pitches of the opening. -/
theorem near_donor_column {I : Set ℤ} {o : ℤ} {c : Time}
    (w : Seventeen.Broad j.fields I o a c b) (loc : ∃ y ∈ I, |x-y| ≤ 3*(j.A.M.B:ℤ))
    (late : c+5632*j.s.high ≤ t) (stop : t ≤ b) (mem : member j.A x t) :
    x = o + (j.A.F (j.h x t)).addr.val * j.M.B := by
  have placed := w.based (actualPurge j) loc late stop mem
  change x-(j.A.F (j.h x t)).addr.val*j.s.B = o at placed
  exact sub_eq_iff_eq_add.mp placed

namespace Chain
theorem near_locate_at {e : j.RecoveryWindow} {c l : Time} {z : ℤ}
    (w : Seventeen.Broad j.fields (e.opening r) e.y l c b)
    (early : c+5632*j.s.high ≤ a)
    (way : r.rightward = true) (lo : r.L ≤ i) (hi : i < r.R)
    (absent : ¬member j.A (Seventeen.baseAt j.A e.y i) t)
    (late : a+2*j.s.high ≤ t) (stop : t ≤ b)
    (after : Seventeen.baseAt j.A e.y i < z)
    (before : z < Seventeen.baseAt j.A e.y i + 3*j.M.B)
    (seen : seenLetter j.M.L (j.h z t))
    (bid : (j.portal.repair (j.h z t)).wish false = .member)
    (gone : ¬canGive (j.portal.repair (j.h z t)) true) :
    LostAt j e.y r a b t := by
  have loc : ∃ y ∈ e.opening r, |z-y| ≤ 3*(j.A.M.B:ℤ) := by
    refine ⟨_,RecoveryWindow.in_opening lo hi,?_⟩
    change |z-Seventeen.baseAt j.A e.y i| ≤ 3*(j.M.B:ℤ)
    rw [abs_le];omega
  have atT : a ≤ t := le_self_add.trans late
  have read := w.skirt _ loc.choose_spec.1 _ loc.choose_spec.2 _ ⟨le_self_add.trans (w.warm.le.trans (le_self_add.trans (early.trans atT))),stop⟩
  exact locate_at way lo hi absent late stop after before seen read
    (fun v av vb live => near_donor_column w loc (early.trans av) vb live) bid gone

theorem near_locate_rival {e : j.RecoveryWindow} {c l : Time} {z : ℤ}
    (w : Seventeen.Broad j.fields (e.opening r) e.y l c b)
    (early : c+5632*j.s.high ≤ a)
    (way : r.rightward = true) (lo : r.L ≤ i) (hi : i < r.R)
    (absent : ¬member j.A (Seventeen.baseAt j.A e.y i) t)
    (late : a+2*j.s.high ≤ t) (stop : t ≤ b)
    (after : Seventeen.baseAt j.A e.y i < z)
    (before : z < Seventeen.baseAt j.A e.y i + 3*j.M.B)
    (seen : seenLetter j.M.L (j.h z t))
    (bid : (j.portal.repair (j.h z t)).wish false = .member)
    (gone : ¬canGive (j.portal.repair (j.h z t)) true) :
    LostBid j e.y r a b :=
  (near_locate_at w early way lo hi absent late stop after before seen bid gone).bid
end Chain

namespace RecoveryWindow
variable {e : j.RecoveryWindow}
namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- The two geometric trial guards follow without retaining
the original positions through the front. Only eligibility of
the actual competing announcements remains as a local input. -/
theorem near_front_rivals (f : funded j.s) (shape : e.Shoal r)
    (later : v ≤ u)
    (last : j.warmEnd u r ≤ v+60000000*j.s.high) (seen : e.planted r a (j.warmEnd u r)) (bids : e.issuing r u)
    (free : e.unbarred r u) (k₀ : k < r.length) (hole : missingAt j.A e.y r (purged j.A u) k) :
    Rivals j.A j.portal (r.point j.A e.y (k+1)) r.rightward
      (preparedAt j.A (purged j.A u) k) (testedUntil j.A (purged j.A u) k) := by
  have F := q.broad f shape last seen
  obtain ⟨lo,hi⟩ := service_time (u:=u) k₀
  have early : v+22*j.s.high+5632*j.A.M.P.upper ≤ purged j.A u := by
    change v+22*j.s.high+5632*j.s.high ≤ u+5700*j.s.high
    rw [add_assoc,←add_mul]
    exact add_le_add later (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  have ok := r.motion k₀
  exact F.rivals (actualPurge j) (in_opening ok.1 ok.2.1)
    (early.trans lo) hi j.fills.kind (bids k k₀ hole) (free k k₀ hole)
    (fun _ => rfl) j.fast_hue (q.rim_tone shape.cover seen (last.trans q.room.le) (le_self_add.trans
      (q.land.near.le.trans (q.land.drySide.le.trans le_self_add)))) j.joins

/-- The only survival input inside the aligned aperture concerns
actual occupants. Outside, two physical positions suffice. -/
theorem near_ridge_front (f : funded j.s) (shape : e.Shoal r)
    {u : Time} (later : v ≤ u)
    (last : j.warmEnd u r ≤ v+60000000*j.s.high)
    (seen : e.planted r a (j.warmEnd u r))
    (inside : ∀ n, r.L ≤ n → n < r.R →
      ∀ c, purged j.A u ≤ c → c ≤ j.warmEnd u r → member j.A (Seventeen.baseAt j.A e.y n) c →
      ∀ h, c ≤ h → h ≤ j.warmEnd u r → member j.A (Seventeen.baseAt j.A e.y n) h)
    (ready : ∀ i, i < r.length → workingAt j.A e.y r (purged j.A u) i →
      missingAt j.A e.y r (purged j.A u) i →
      Seventeen.Waiting (A:=j.A) j.portal (r.point j.A e.y i) r.rightward
        (preparedAt j.A (purged j.A u) i) (testedUntil j.A (purged j.A u) i))
    (bids : e.issuing r u) :
    Crossing j.A j.issuer j.portal e.y r (purged j.A u) (j.warmEnd u r) := by
  have lo : a ≤ purged j.A u := le_self_add.trans
    (q.land.near.le.trans (q.land.drySide.le.trans (later.trans le_self_add)))
  have spend : rounds j.A (purged j.A u) r.length ≤ j.warmEnd u r :=
    after_rounds.trans le_self_add
  refine ⟨spend,q.pen_held f shape.pos shape.top shape.clear later last seen inside,
    fun k h out => (seen k ⟨h,out⟩ _ ⟨lo,le_self_add.trans spend⟩).1,
    fun _ => rfl,?_,ready,
    fun _ h hole => q.near_front_rivals f shape later last seen bids
      (q.unbarred_front shape.cover shape.pos shape.top later last seen) h hole⟩
  intro k h
  obtain ⟨start,paid⟩ := service_time (u:=u) h
  exact q.service_zone ((r.motion h).2.1.trans_le r.inside)
    (later.trans (le_self_add.trans start)) (paid.trans last)

theorem near_bids_no_loss {u : Time}
    (f : funded j.s)
    (shape : e.Shoal r) (later : v+45490*j.s.high ≤ u)
    (last : j.warmEnd u r ≤ v+60000000*j.s.high)
    (seen : e.planted r a (j.warmEnd u r))
    (stable : ¬Chain.LostBid j e.y r (purged j.A u) (j.warmEnd u r)) :
    e.issuing r u := by
  have vu : v ≤ u := le_self_add.trans later
  have w := q.broad f shape last seen
  have early : v+22*j.s.high+5632*j.s.high ≤ purged j.A u := by
    change v+22*j.s.high+5632*j.s.high ≤ u+5700*j.s.high
    rw [add_assoc,←add_mul]
    exact add_le_add vu (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  dsimp only [issuing,validRival]
  intro n turn lost y near t first stop wait way occ wish
  rw [way] at near occ wish
  by_contra gone
  rw [way] at gone
  obtain ⟨z,lt,ht,read,bid,lostNow⟩ := changed_rival wait.1 occ wish gone
  have ok := r.motion turn
  have late : purged j.A u+2*j.s.high ≤ t :=
    (add_le_add le_self_add
      (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le)).trans first
  have no := lost t (le_self_add.trans first)
    (stop.trans (le_self_add.trans (advance_clock j.A _ n).symm.le))
  refine stable (Chain.near_locate_rival w early way ok.1 ok.2.1 no late
    (stop.trans (service_time (u:=u) turn).2) ?_ ?_ read bid lostNow)
  · change r.point j.A e.y (n+1) < z
    simp only [Seventeen.strip,ite_true] at near
    omega
  change z < r.point j.A e.y (n+1)+3*j.M.B
  simp only [Seventeen.strip,ite_true] at near
  omega
end Urgent

/-- Establish occupancy first. A seam cannot block the membership
conclusion, which precedes the synchronization proof in §17.2. -/
theorem near_front_of_live {u : Time} {r : Rims j.s} (q : e.Urgent i v a b)
    (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (shape : e.Shoal r) (start : v+45490*j.s.high ≤ u)
    (last : j.warmEnd u r ≤ v+60000000*j.s.high)
    (seen : e.planted r a (j.warmEnd u r))
    (stays : Chain.stays j e.y r (purged j.A u) (j.warmEnd u r))
    (owners : j.inherited e.y r (purged j.A u) (j.warmEnd u r))
    (bids' : ¬Chain.LostBid j e.y r (purged j.A u) (j.warmEnd u r)) :
    Crossing j.A j.issuer j.portal e.y r (purged j.A u) (j.warmEnd u r) := by
  have later : v ≤ u := le_self_add.trans start
  have watch := watch_attempt q.hit q.room later last
  have kept := q.pen_held f shape.pos shape.top shape.clear later last seen stays
  have outside : ∀ k, k+1 < j.s.Q → k+1 < r.L ∨ r.R ≤ k →
      ∀ t ∈ Set.Icc (purged j.A u) (j.warmEnd u r), j.heldPair e.y t k := by
    intro k on out t date
    have ab := (le_self_add.trans q.land.near.le).trans q.land.drySide.le
    have at' : a ≤ t :=
      ab.trans (later.trans (le_self_add.trans date.1))
    have l : flank (j:=j) r k := ⟨by omega,by omega⟩
    have h : flank (j:=j) r (k+1) := ⟨on,by omega⟩
    exact ⟨(seen k l _ ⟨at',date.2⟩).1,(seen _ h _ ⟨at',date.2⟩).1,
      q.ridge_joint f shape.cover on out ⟨at',date.2.trans (last.trans q.room.le)⟩
        (fun i c w d => seen i c w ⟨d.1,d.2.trans date.2⟩)⟩
  have rear : j.backingAt e.y (purged j.A u) r :=
    paid_backing f watch kept (q.paid_age f init big start last)
      (by have := shape.l;omega) (after_rounds.trans le_self_add) outside owners
  have far := far_backing (j:=j) (x:=e.y) (r:=r) (by have := shape.l;omega) (r.middle shape.pos shape.top)
    (after_rounds.trans le_self_add) outside
  have bids := q.near_bids_no_loss f shape start last seen bids'
  exact q.near_ridge_front f shape later last seen stays
    (fun _ k r m => q.band_wait f init big start last kept rear far k r m) bids


/-- A calm slot around an opening three pitches inside the row has every seat held. No bid, front or
seam is assumed. -/
theorem near_calm_held (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (shape : e.Shoal r) (index : n < 1000)
    (c : e.Calm r a (slot j v n)) : e.NearHeld r a (slot j v n) := by
  obtain ⟨start,last⟩ := near_dates (j:=j) (r:=r) v index
  have stay : Chain.stays j e.y r (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r) := by
    by_contra no
    obtain ⟨w,date,k,low,high,sw,gone,old,_⟩ := Chain.losing no
    exact c.held k low high ⟨w,date,sw,gone,old⟩
  have kept := q.pen_held f shape.pos shape.top shape.clear (le_self_add.trans start) last c.outside stay
  have fixed := fixedBand q f init big start last c.outside kept c.same
  have rear := fixed.inherited f (after_rounds.trans le_self_add)
  have front := near_front_of_live q f init big shape start last c.outside stay rear c.bids
  exact ⟨c.outside,kept,full_slot f fixed front⟩
end RecoveryWindow
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.near_calm_held
