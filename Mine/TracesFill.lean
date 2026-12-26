module

public import Mine.TracesDuty
public import Mine.TracesStill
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

/-! A band whose set of members does not change for 2600 dwells has no missing pitch. Otherwise take the
first missing pitch in the service order. The member before it has been open on that side throughout, so
one read outside a purge shows 21 links behind it, and a single turn of service puts a member in the
missing pitch. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {r : Rims j.s} {i k m n : ℕ}
  {a b c g t u v : Time}

namespace Support

/-- A member that faces a missing pitch has shown a full depth by 362 dwells into a
constant stretch. -/
theorem Fixed.read_depth (h : Fixed j x r a b) (f : funded j.s) (turn : k < r.length)
    (donor : member j.A (r.point j.A x k) a) (empty : ¬member j.A (r.point j.A x (k+1)) a)
    (early : a+362*j.s.high ≤ t) (stop : t ≤ b) :
    ReadDepth j x r a b t k 0 := by
  have run := h.run (r.on_grid turn) ⟨le_rfl,h.order⟩ donor
  have part := run.during (le_self_add : a ≤ a+96*j.s.high) (le_self_add (b:=266*j.s.high)) (by
    rw [add_assoc,←add_mul]
    refine le_trans (le_of_eq ?_) (early.trans stop)
    norm_num)
  obtain ⟨z,from₀,to₀,off⟩ := (actualPurge j).interrupt part.run le_rfl
  have now : z ≤ t := by
    refine to₀.trans (le_trans (le_of_eq ?_) early)
    rw [add_assoc,←add_mul]
    norm_num
  have az : a ≤ z := le_self_add.trans from₀
  have dz : z ∈ Set.Icc a b := ⟨az,now.trans stop⟩
  have live : member j.A (r.point j.A x k) z := run.live z dz
  have price : since j a 0 ≤ z := by
    refine le_trans ?_ from₀
    change a+41*j.s.high+(↑(21:ℕ):Time)*(2*j.s.high) ≤ _
    rw [← mul_assoc,add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  unfold ReadDepth
  rw [show r.behind k 0 = r.addr k by simp [Rims.behind],Nat.sub_zero]
  refine ⟨run,z,⟨price,now⟩,?_⟩
  have reach := r.can_aim turn (atCell j.A ⟨r.point j.A x k,z⟩)
    (h.stay.aligned _ (r.on_grid turn) z az dz.2 live) live
  have clear : ¬endCell r.rightward (j.A.F (j.A.h (r.point j.A x k) z)).toHead :=
    fun E => reach.2 (.inl ⟨live,E⟩)
  by_contra! shallow
  apply off
  refine ⟨r.rightward,⟨?_,?_,?_⟩,.inl shallow⟩
  · change (j.A.F (j.A.h (r.point j.A x k) z)).kind.live
    rw [show (j.A.F (j.A.h (r.point j.A x k) z)).kind = .member from live]
    trivial
  · intro supported
    have next := (r.motion turn).2.1.trans_le r.inside
    exact empty ((h.peer f next dz (r.aimed j.A x turn) live clear
      (pair_input supported)).live _ ⟨le_rfl,h.order⟩)
  change ¬protectedNow (j.A.F (j.A.h (r.point j.A x k) z)).toCell r.rightward
  simp [protectedNow,show (j.A.F (j.A.h (r.point j.A x k) z)).kind = .member from live,
    Kind.extension,clear]

/-- The rear of a member that faces a missing pitch, 362 dwells into a constant stretch. -/
theorem Fixed.rear (h : Fixed j x r a b) (f : funded j.s) (turn : k < r.length)
    (donor : member j.A (r.point j.A x k) a) (empty : ¬member j.A (r.point j.A x (k+1)) a)
    (early : a+362*j.s.high ≤ t) (stop : t ≤ b) (small : n < delta) :
    rearRow j.A x r k n t :=
  heldPair.rear turn small
    (h.chain f turn stop (h.read_depth f turn donor empty early stop) small)

/-- One turn of duty inside a constant stretch. -/
def Fixed.solo (h : Fixed j x r a b) (f : funded j.s) (turn : k < r.length)
    (donor : member j.A (r.point j.A x k) a) (empty : ¬member j.A (r.point j.A x (k+1)) a)
    (early : a+362*j.s.high ≤ c) (stop : c+2174*j.s.high ≤ b)
    (far : (∀ t ∈ Set.Icc c (c+2174*j.s.high),
      (r.behind k delta:ℤ) ≠ endAddr j.s (!r.rightward) → rearRow j.A x r k delta t) ∨
      ∀ t ∈ Set.Icc c (c+2174*j.s.high),
        delta < ((j.portal.repair (j.h (r.point j.A x k) t)).depth (!r.rightward)).val) :
    SoloDuty (A:=j.A) j.fields j.portal x r k c (c+2174*j.s.high) := by
  have ac : a ≤ c := le_self_add.trans early
  have date (t) (ht : t ∈ Set.Icc c (c+2174*j.s.high)) : t ∈ Set.Icc a b :=
    ⟨ac.trans ht.1,ht.2.trans stop⟩
  refine ⟨j.ground,j.protocol f,Control.releaseDelay,j.clearClock,actualLives j,fun _ => rfl,
    turn,rfl,fun n on t ht => h.stay.aligned n on t (date t ht).1 (date t ht).2,
    fun n hn t ht => h.safe.checks _ (r.enough turn hn.le) _ (date t ht),?_,
    fun t ht n hn => h.rear f turn donor empty (early.trans ht.1) (date t ht).2 hn,
    far.imp (fun row t ht => ⟨h.safe.checks _ (r.enough turn le_rfl) _ (date t ht),row t ht⟩)
      (fun known => known)⟩
  intro t ht paired₀
  have alive : member j.A (r.point j.A x k) t :=
    (h.run (r.on_grid turn) ⟨le_rfl,h.order⟩ donor).live t (date t ht)
  have law := r.can_aim turn (atCell j.A ⟨r.point j.A x k,t⟩)
    (h.stay.aligned _ (r.on_grid turn) t (date t ht).1 (date t ht).2 alive) alive
  have meet := portal_pair (A:=j.A) (fun _ => rfl) paired₀
  have next := (r.motion turn).2.1.trans_le r.inside
  exact empty ((h.peer f next (date t ht) (r.aimed j.A x turn) alive
    (fun w => law.2 (.inl ⟨alive,w⟩)) meet).live _ ⟨le_rfl,h.order⟩)
end Support

namespace RecoveryWindow
variable {e : j.RecoveryWindow}

/-- No pitch is missing in a stretch of 2600 dwells with constant membership. -/
theorem Urgent.no_hole (q : e.Urgent i v a b) (f : funded j.s)
    (lane : e.Lane r) (h : Support.Fixed j e.y r c g)
    (later : v+5654*j.s.high ≤ c) (long : c+2600*j.s.high ≤ g)
    (last : g ≤ v+60000000*j.s.high) (seen : e.planted r a g) :
    ∀ k < j.s.Q, member j.A (Seventeen.baseAt j.A e.y k) c := by
  by_contra! hole
  obtain ⟨k₀,on₀,gone₀⟩ := hole
  have l : 0 < r.L := by have := lane.l; omega
  have rr : r.R < j.s.Q := by have := lane.h; omega
  have inside : r.L ≤ k₀ ∧ k₀ < r.R := by
    by_contra out
    exact gone₀ (h.outside k₀ on₀ (by omega))
  obtain ⟨n₀,hn₀,at₀⟩ := r.covers inside.1 inside.2
  have some₀ : ∃ n, n < r.length ∧ ¬member j.A (r.point j.A e.y (n+1)) c :=
    ⟨n₀,hn₀,by unfold Rims.point; rw [at₀]; exact gone₀⟩
  obtain ⟨n,⟨turn,empty⟩,least⟩ : ∃ n, (n < r.length ∧ ¬member j.A (r.point j.A e.y (n+1)) c) ∧
      ∀ m < n, ¬(m < r.length ∧ ¬member j.A (r.point j.A e.y (m+1)) c) :=
    ⟨Nat.find some₀,Nat.find_spec some₀,fun m hm => Nat.find_min some₀ hm⟩
  have donor : member j.A (r.point j.A e.y n) c := by
    cases n with
    | zero => exact h.outside _ r.donor.1 r.donor.2.1
    | succ n =>
      by_contra no
      exact least n (Nat.lt_succ_self n) ⟨by omega,no⟩
  have big {s t : Time} (st : s ≤ t) : c+s*j.s.high ≤ c+t*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _
  have far : ∀ t ∈ Set.Icc (c+426*j.s.high) (c+426*j.s.high+2174*j.s.high),
      (r.behind n delta:ℤ) ≠ endAddr j.s (!r.rightward) → rearRow j.A e.y r n delta t := by
    intro t ht inner
    have tg : t ≤ g := ht.2.trans (by
      rw [add_assoc,←add_mul]
      exact (big (by norm_num)).trans long)
    have at' : a ≤ t := (le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
      (le_self_add.trans later)))).trans (le_self_add.trans ht.1)
    exact q.far_row f l rr lane.cover turn ⟨at',tg.trans (last.trans q.room.le)⟩
      (fun m o z y => seen m o z ⟨y.1,y.2.trans tg⟩) inner
  have solo := h.solo f turn donor empty (c:=c+426*j.s.high) (big (by norm_num)) (by
    rw [add_assoc,←add_mul]
    exact (big (by norm_num)).trans long) (.inl far)
  let u : Time := c+426*j.s.high+4*j.s.high
  have ue : u = c+430*j.s.high := by change c+426*j.s.high+4*j.s.high = _; ring
  have fin : stepEnd j.A u = c+2332*j.s.high := by
    change c+426*j.s.high+4*j.s.high+1902*j.s.high = _; ring
  have cg : stepEnd j.A u+267*j.s.high ≤ g := by
    rw [fin,add_assoc,←add_mul]
    exact (big (by norm_num)).trans long
  have ug : stepEnd j.A u ≤ g := le_self_add.trans cg
  have vu : v ≤ u := by
    rw [ue]
    exact (le_self_add.trans later).trans le_self_add
  have aim := r.motion turn
  have shoulder := solo.shoulder j.fills (actualFast j) (actualStrict j).watch (actualReset j)
    j.writesFace (fun _ => rfl)
  have gap (t : Time) (ht : t ∈ Set.Icc c g) : ¬member j.A (r.point j.A e.y (n+1)) t :=
    fun m => empty (h.early _ (aim.2.1.trans_le r.inside) t ht m)
  have w := (q.fence f lane.l lane.h lane.cover).through (ug.trans last)
  have border := q.protected_border f lane.l lane.h lane.cover (ug.trans last)
    (fun n o z y => seen n o z ⟨y.1,y.2.trans ug⟩)
  have early : v+22*j.s.high+5632*j.s.high ≤ c := by
    rw [add_assoc,←add_mul]
    exact le_trans (le_of_eq (by norm_num)) later
  have cu : c ≤ u := by rw [ue]; exact le_self_add
  have young : ∀ k < j.s.Q, r.R ≤ k → ∀ w ∈ Set.Icc c g,
      (stateRow j.r j.h e.y w k).age.on+4*j.s.Q < j.s.U := by
    intro k on rk w hw
    have aw : a ≤ w := le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
      ((le_self_add.trans later).trans hw.1)))
    exact q.long_young lane.cover ⟨on,.inr rk⟩ ⟨aw,(hw.2.trans last).trans q.room.le⟩
      (hw.2.trans last) (fun n o z y => seen n o z ⟨y.1,y.2.trans hw.2⟩)
  have clean : ∀ k < j.s.Q, r.R ≤ k → ∀ w ∈ Set.Icc c g, serene (stateRow j.r j.h e.y w k) := by
    intro k on rk w hw
    have aw : a ≤ w := le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
      ((le_self_add.trans later).trans hw.1)))
    exact q.exterior_calm lane.cover ⟨on,.inr rk⟩ ⟨aw,(hw.2.trans last).trans q.room.le⟩
      (fun n o z y => seen n o z ⟨y.1,y.2.trans hw.2⟩)
  have bond : ∀ k, r.R ≤ k → k+1 < j.s.Q → ∀ w ∈ Set.Icc c g, joint j.A e.y w k := by
    intro k rk on w hw
    have aw : a ≤ w := le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
      ((le_self_add.trans later).trans hw.1)))
    exact q.near_joint f lane.cover.near_clear on (.inr rk) ⟨aw,(hw.2.trans last).trans q.room.le⟩
      (fun n o z y => seen n o z ⟨y.1,y.2.trans hw.2⟩)
  have stable (t : Time) (ut : u ≤ t) := h.no_bid_at (c:=c+428*j.A.M.P.upper) (g:=stepEnd j.A u) (t:=t) f
    (by have := q.core.size; omega) l rr young clean bond le_self_add
    (le_trans (by
      change c+429*j.s.high ≤ c+426*j.s.high+4*j.s.high
      rw [add_assoc,←add_mul]
      exact big (by norm_num)) ut) cg
  have rivals : Rivals j.A j.portal (r.point j.A e.y (n+1)) r.rightward u (stepEnd j.A u) := by
    refine w.rivals (.inr border) (actualPurge j) (by decide) (in_opening aim.1 aim.2.1)
      (early.trans cu) le_rfl j.fills.kind ?_ (fun t first stop _ => q.lip_free lane.cover l rr aim.1 aim.2.1
        (T:=stepEnd j.A u) (fun n o z y => seen n o z ⟨y.1,y.2.trans ug⟩) ((add_le_add_right
          (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans (later.trans (cu.trans first))) stop (ug.trans last))
      (fun _ => rfl) j.fast_hue
      (q.rim_tone lane.cover (fun n o z y => seen n o z ⟨y.1,y.2.trans ug⟩) ((ug.trans last).trans q.room.le)
        (le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans le_self_add)))) j.joins
    intro y near t first stop wait way occ wish
    rw [way] at near occ wish
    by_contra gone
    rw [way] at gone
    obtain ⟨z,lt,ht,read,bid,lostNow⟩ := changed_rival wait.1 occ wish gone
    refine stable t first (Chain.fence_locate_at w border (early.trans le_self_add) way aim.1 aim.2.1
      (gap t ⟨cu.trans first,stop.trans ug⟩) ?_ stop ?_ ?_ read bid lostNow)
    · refine le_trans ?_ first
      change c+428*j.s.high+2*j.s.high ≤ c+426*j.s.high+4*j.s.high
      rw [add_assoc,add_assoc,←add_mul,←add_mul]
      exact big (by norm_num)
    · simp only [Seventeen.strip,ite_true] at near
      change y = Seventeen.baseAt j.A e.y (r.addr (n+1)) ∨ _ at near
      change _ ∨ Seventeen.baseAt j.A e.y (r.addr (n+1)) < y ∧ _ at near
      omega
    simp only [Seventeen.strip,ite_true] at near
    change y = Seventeen.baseAt j.A e.y (r.addr (n+1)) ∨
      _ ∧ y < Seventeen.baseAt j.A e.y (r.addr (n+1))+j.M.B at near
    omega
  obtain ⟨t,ut,tu,done⟩ := Seventeen.turn (j:=r.rightward) (x:=r.point j.A e.y (n+1)) (a:=u)
    (j.protocol f) j.fills j.writesFace (fun _ => ⟨q.service_zone (aim.2.1.trans_le r.inside) vu
      (ug.trans last),by rw [r.neighbor j.A e.y turn]; exact shoulder,rivals⟩)
  exact gap t ⟨cu.trans ut,tu.trans ug⟩ done
end RecoveryWindow
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.no_hole
