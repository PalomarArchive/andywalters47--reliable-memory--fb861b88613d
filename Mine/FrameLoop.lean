module

public import Mine.Ladder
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

/-! The wide duel read on centred ages: every age is replaced by its representative nearest 0, so a row that
straddles the final tick is an ordinary row of small integers. No pitch is required to stay off the final
tick. Ported from `Mine/Ladder`, `S17/Final*` and `S17/Gate*`. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.Chain
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
open Fifteen Gap15 Control Control.Gate RecoveryWindow
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k n l : ℕ} {a b t u : Time} {dir : Bool}

/-- The age nearest 0. -/
def mid {s : Level} (z : Cell s) : ℤ := Eight.amod (z.age.on : ZMod s.U)

theorem represents_mid {s : Level} (z : Cell s) : representsOn z (mid z) := by
  simp [representsOn,mid,Eight.amod]

theorem mid_offset {s : Level} {y z : Cell s} (big : 2000000 < s.U) (hy : |mid y| ≤ 300000)
    (hz : |mid z| ≤ 300000) : offset y.age z.age = mid z-mid y := by
  rw [abs_le] at hy hz
  exact delta_liftOn (represents_mid y) (represents_mid z) (by omega) (by omega)

/-- The centred age is the only small representative. -/
theorem mid_eq {s : Level} {z : Cell s} {c : ℤ} (big : 2000000 < s.U) (h : representsOn z c)
    (small : |c| ≤ 400000) : mid z = c := by
  have : NeZero s.U := ⟨by omega⟩
  rw [abs_le] at small
  unfold mid Eight.amod
  exact (ZMod.valMinAbs_spec _ _).mpr ⟨h.symm,by omega,by omega⟩

/-- The height read on the centred age. -/
def axisM {s : Level} (z : Cell s) := Seventeen.height z (mid z)

def resolveM (j : Stage p d) (x : ℤ) (k : ℕ) (a : Time) (r : Bool) :=
  if r then decide (axisM (plate j x a k) < axisM (plate j x a (k+1)))
  else !decide (axisM (plate j x a k) < axisM (plate j x a (k+1)))

def upM (j : Stage p d) (x : ℤ) (k : ℕ) (a : Time) (r : Bool) (t : Time) (n : ℕ) :=
  signed (resolveM j x k a r) (axisM (plate j x t (tooth k r n)))

/-- A lone open pair for 3590 dwells, 129 joined pitches on each side, all centred ages small. -/
structure Loop (j : Stage p d) (x : ℤ) (k : ℕ) (a b : Time) : Prop where
  left : 129 ≤ k
  right : k+130 < j.s.Q
  span : a+3590*j.s.high ≤ b
  range : 2000000 < j.s.U
  life : ∀ n < j.s.Q, MemberRun j.A (Seventeen.baseAt j.A x n) a b
  pos : ∀ w ∈ Set.Icc a b, ∀ n < j.s.Q, (plate j x w n).addr.val = n
  small : ∀ w ∈ Set.Icc a b, ∀ n, k ≤ n+129 → n ≤ k+130 → |mid (plate j x w n)| ≤ 300000
  paired : ∀ w ∈ Set.Icc a b, ∀ n, n+1 < j.s.Q → n ≠ k → joint j.A x w n
  ready : ∀ w ∈ Set.Icc a b, Matched (plate j x w k) (plate j x w (k+1)) true
  apart : ∀ w ∈ Set.Icc a b, ¬joint j.A x w k

/-- A marked member keeps to the signed correction even on the final tick: the cut needs a blank mark. -/
theorem marked_age {s : Level} {w : Ten.Input (Control.S s)} {z : Control.D s}
    (h : Control.Follows w z) (l : w.center.2.kind = .member) (m : z.kind = .member)
    (held : (Control.cells w).center.frozen.val ≠ 0) :
    z.repair.age = Control.rephase w := by
  have live : z.kind.live := by rw [m]; trivial
  have age := congrArg Head.age (h.head live.1)
  rcases (h.survivor (by rw [l]; trivial) live).2 with ⟨_,e⟩|⟨f,no,_⟩
  · rw [e] at age
    change z.repair.age = Control.ageOut w at age
    rw [age,Control.ageOut,ite_eq_left ⟨l,held⟩]
  exact False.elim (held (f.2.2.2.1.resolve_right (fun h => no (.inl h.2.1))))

private theorem split_updateM (P Q : Prop) [Decidable P] [Decidable Q] {α : Type} (a b : α) :
    (if P then if Q then a else b else b) = (if P ∧ Q then a else b) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp,hq]

namespace Loop
variable (q : Loop j x k a b)
include q

theorem at_tooth (r : Bool) (short : n ≤ 129) (h : t ∈ Set.Icc a b) :
    |mid (plate j x t (tooth k r n))| ≤ 300000 := by
  have := q.left
  refine q.small t h _ ?_ ?_ <;> cases r <;> simp [tooth] <;> omega

/-- No gap of absolute height less than three can persist. -/
theorem separate (date : t ∈ Set.Icc a b) :
    let f := plate j x t
    axisM (f k) + 3 ≤ axisM (f (k+1)) ∨ axisM (f (k+1)) + 3 ≤ axisM (f k) := by
  let f := plate j x t
  have h := q.ready _ date
  have neigh := neighbours h
  have unequal : ¬ (axisM (f k) = axisM (f (k+1))+1 ∨
      axisM (f (k+1)) = axisM (f k)+1) :=
    fun t => q.apart _ date (adjacentOn h (represents_mid _) (represents_mid _) t)
  dsimp only
  simp only [axisM,Seventeen.height,f] at unequal ⊢
  omega

theorem placed (n : ℕ) (on : n < j.s.Q) (date : t ∈ Set.Icc a b) :
    axisM (plate j x t n) = 2*mid (plate j x t n)+|(n:ℤ)-center j.s| := by
  rw [axisM,Seventeen.height,centerDist,q.pos _ date _ on]

/-- Time motion of one endpoint of a pair grid. The active read may
precede the grid point, and the neighbour may have changed first. -/
theorem motion {y : ℤ} (on : n < j.s.Q) (lo : k ≤ n+129) (hi : n ≤ k+130)
    (g : PairGrid j.A.h (Seventeen.baseAt j.A x n) y a b)
    (first : m < g.n) :
    |axisM (plate j x (g.date (m+1)) n) - axisM (plate j x (g.date m) n)| ≤ 2 := by
  let z := Seventeen.baseAt j.A x n
  have run := q.life _ on
  have left : g.date m ∈ Set.Icc a b :=
    ⟨(g.point first.le).1,(g.point first.le).2.1⟩
  have right : g.date (m+1) ∈ Set.Icc a b :=
    ⟨(g.point first).1,(g.point first).2.1⟩
  have paid : |offset (plate j x (g.date m) n).age
      (plate j x (g.date (m+1)) n).age| ≤ 1 := by
    change |offset (j.A.F (j.h z (g.date m))).age (j.A.F (j.h z (g.date (m+1)))).age| ≤ 1
    by_cases change : j.h z (g.date (m+1)) = j.h z (g.date m)
    · rw [change,(offset_zero _ _).mpr rfl]
      decide
    obtain ⟨w,called,eq⟩ := PairGrid.active (A:=j.A) g run first change
    have came := run.live _ left
    unfold member at came
    rw [←eq] at came
    have move := j.unit_on (j.physical (atTime j.h w) z _ called.called)
      came (run.live _ right)
    change |offset (j.A.F (j.A.h z w)).age
      (j.A.F (j.h z (g.date (m+1)))).age| ≤ 1 at move
    rw [eq] at move
    exact move
  have diff := mid_offset q.range (q.small _ left _ lo hi) (q.small _ right _ lo hi)
  rw [diff,abs_le] at paid
  rw [q.placed _ on right,q.placed _ on left,abs_le]
  omega

/-- Consecutive simultaneous updates cannot swap the two orders. -/
theorem same_sign
    (g : PairGrid j.A.h (Seventeen.baseAt j.A x k) (Seventeen.baseAt j.A x (k+1)) a b)
    (first : m ≤ g.n) :
    let low u := axisM (plate j x u k) < axisM (plate j x u (k+1))
    low (g.date m) ↔ low a := by
  dsimp only
  induction m with
  | zero => rw [g.first]
  | succ m ih =>
    have hp := Nat.le_of_succ_le first
    have r := q.right
    have L := q.motion (by omega) (by omega) (by omega) g first
    have R := q.motion (n:=k+1) (by omega) (by omega) (by omega) g.swap first
    simp only [PairGrid.swap] at R
    have l := g.point hp
    have h := g.point first
    have z := q.separate ⟨l.1,l.2.1⟩
    have y := q.separate ⟨h.1,h.2.1⟩
    rw [← ih hp]
    rw [abs_le] at L R
    omega

/-- Locate an arbitrary real observation on a commonOn grid.
Both endpoint values agree with a single named instant. -/
theorem stable (date : t ∈ Set.Icc a b) :
    let low u := axisM (plate j x u k) < axisM (plate j x u (k+1))
    low t ↔ low a := by
  let l := Seventeen.baseAt j.A x k
  let r := Seventeen.baseAt j.A x (k+1)
  have v := q.right
  have run := q.life k (by omega)
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite l r run.first
  obtain ⟨n,le,h,y⟩ := recorded (j:=j) g run date
  have left : plate j x (g.date n) k = plate j x t k := congrArg Marked.toCell h
  have right : plate j x (g.date n) (k+1) = plate j x t (k+1) := congrArg Marked.toCell y
  dsimp only
  rw [← left, ← right]
  exact q.same_sign g le

/-- The sign read at the tip is the advertised one throughout.
It is determined by the existing clock order at the beginning. -/
theorem inclined (date : t ∈ Set.Icc a b) (r : Bool) :
    let f := plate j x t
    3 ≤ jump (resolveM j x k a r) (f (tooth k r 0)) (f (tooth k (!r) 0)) := by
  have left := q.small t date k (by omega) (by omega)
  have right := q.small t date (k+1) (by omega) (by omega)
  rw [abs_le] at left right
  have range := q.range
  have gap := q.separate date
  have h := q.stable date
  dsimp only at h gap ⊢
  by_cases c : axisM (plate j x a k) < axisM (plate j x a (k+1))
  all_goals
    cases r <;> simp [tooth,resolveM,c] <;>
      rw [jump_liftOn (s:=j.s) (represents_mid _) (represents_mid _) (by omega) (by omega)] <;>
      unfold axisM at gap h c <;> simp [Seventeen.potential,signed] <;> omega

/-- All tested shoulders lie strictly inside the covered row. -/
theorem inside (r : Bool) (short : n ≤ 128) :
    0 < tooth k r n ∧ tooth k r n+1 < j.s.Q := by
  have := q.right
  have := q.left
  cases r <;> simp [tooth] <;> omega

/-- No assumed alignment at the back of a pulse.
The actual pitches are adjacent and already siblings. -/
theorem arm (r : Bool) (short : n < 128) (when₀ : t ∈ Set.Icc a b) :
    Gap15.near j.A (pointAt j x k r n) (!r) = pointAt j x k r (n+1) ∧
    siblings (plate j x t (tooth k r n)) (plate j x t (tooth k r (n+1))) (!r) := by
  have := q.left
  have := q.right
  cases r
  · simp only [pointAt,tooth,Bool.false_eq_true,ite_false,Bool.not_false]
    rw [← Nat.add_assoc]
    exact ⟨forward_site _ _ _,q.paired t when₀ _ (by omega) (by omega)⟩
  · simp only [pointAt,tooth,ite_true,Bool.not_true]
    rw [show k-n=k-(n+1)+1 by omega]
    exact ⟨prior_site _ _ _,Thirteen.swap _ _ true (q.paired t when₀ _ (by omega) (by omega))⟩

/-- The selected lattice position supplies all the marked bits
of the side, including direction, sign and physical color. -/
theorem observe {y : ℤ} (r : Bool) (le : n ≤ 127) (h : t ∈ Set.Icc a b)
    (pos : Gap15.near j.A (pointAt j x k r n) dir = y) (peer : member j.A y t)
    (hue : (j.markAt (pointAt j x k r n) t).color = (j.markAt y t).color) :
    (signal j x k r n t).adjacent dir ∧
    (signal j x k r n t).side dir = j.markAt y t := by
  have life := q.life _ (Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 128)).2)
  have m : member j.A (Gap15.near j.A (pointAt j x k r n) dir) t := pos.symm ▸ peer
  obtain ⟨adj,eq⟩ := j.contact_on (hue.trans (congrArg (fun z => (j.markAt z t).color) pos).symm) (life.live _ h) m (life.tests _ h)
  refine ⟨adj,?_⟩
  change (j.readControl (pointAt j x k r n) t).side dir = _ at eq
  change markedData ((j.readControl (pointAt j x k r n) t).side dir).2 = _
  rw [eq]
  exact congrArg (fun z => j.markAt z t) pos

/-- The rear side is a paired arm cell on every read. -/
theorem rear (r : Bool) (le : n ≤ 126) (h : t ∈ Set.Icc a b) :
    Thirteen.paired (rows (signal j x k r n t)) (!r) ∧
    (signal j x k r n t).side (!r) = j.markAt (pointAt j x k r (n+1)) t := by
  obtain ⟨pos,bond⟩ := q.arm (n:=n) r (by omega) h
  have run := q.life _ (Nat.lt_of_succ_lt (q.inside r (by omega : n+1 ≤ 128)).2)
  obtain ⟨adj,eq⟩ := q.observe r (by omega) h pos (run.live t h) bond.2.2.2.1
  refine ⟨⟨adj,?_⟩,eq⟩
  change siblings _ ((signal j x k r n t).side (!r)).toCell _
  rw [eq]
  exact bond

/-- A nontip position sees its paired predecessor on every read. -/
theorem fore (r : Bool) (le : n ≤ 126) (h : t ∈ Set.Icc a b) :
    Thirteen.paired (rows (signal j x k r (n+1) t)) r ∧
    (signal j x k r (n+1) t).side r = j.markAt (pointAt j x k r n) t := by
  obtain ⟨pos,bond⟩ := q.arm (n:=n) r (by omega) h
  have rev : Gap15.near j.A (pointAt j x k r (n+1)) r = pointAt j x k r n := by
    rw [←pos]
    simpa using j.opposite_pitch (pointAt j x k r n) (!r)
  have run := q.life _ (Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 128)).2)
  obtain ⟨adj,eq⟩ := q.observe r (by omega) h rev (run.live t h) (Eq.symm bond.2.2.2.1)
  refine ⟨⟨adj,?_⟩,eq⟩
  change siblings _ ((signal j x k r (n+1) t).side r).toCell _
  rw [eq]
  have back := Thirteen.swap _ _ _ bond
  rw [Bool.not_not] at back
  exact back

/-- In the other direction the opposed tips are also visible
at their own lattice positions. -/
theorem face (r : Bool) (when₀ : t ∈ Set.Icc a b) :
    Gap15.near j.A (pointAt j x k r 0) r = pointAt j x k (!r) 0 ∧
    Matched (plate j x t (tooth k r 0)) (plate j x t (tooth k (!r) 0)) r ∧
    ¬siblings (plate j x t (tooth k r 0)) (plate j x t (tooth k (!r) 0)) r := by
  cases r <;> simp only [tooth,pointAt,Bool.not_false,Bool.not_true,ite_true,
    Bool.false_eq_true,ite_false,Nat.add_zero,Nat.sub_zero]
  · exact ⟨prior_site _ _ _,Seventeen.reversed (q.ready _ when₀),fun e =>
      q.apart _ when₀ (Thirteen.swap _ _ false e)⟩
  · exact ⟨forward_site _ _ _,q.ready _ when₀,q.apart _ when₀⟩

/-- The opposite endpoint, at a true exposed interface, is
still visible to the local clock. -/
theorem tip (r : Bool) (h : t ∈ Set.Icc a b) :
    (signal j x k r 0 t).adjacent r ∧
    (signal j x k r 0 t).side r = j.markAt (pointAt j x k (!r) 0) t := by
  have peer := q.life _ (Nat.lt_of_succ_lt (q.inside (!r) (n:=0) (by decide)).2)
  exact q.observe r (by decide) h (q.face r h).1 (peer.live t h) (q.face r h).2.1.fit

/-- A discrepancy is a physical source with the proved
constant sign. The opposite rear face remains joined. -/
theorem seed (r : Bool) (h : t ∈ Set.Icc a b) :
    source (signal j x k r 0 t) r (resolveM j x k a r) ∧
    discrepancy (rows (signal j x k r 0 t)) r := by
  apply wants _ _ _ _ (q.rear r (by decide) h).1
  · rw [(q.tip r h).2]; exact (q.face r h).2.1
  · rw [(q.tip r h).2]; exact (q.face r h).2.2
  · rw [(q.tip r h).2]; exact lt_of_lt_of_le (by decide : (1:ℤ)<3) (q.inclined h r)

/-- A measurement always has a visible side, including right at
the join. No other site can invent a new discrepancy. -/
theorem view_sides (r : Bool) (le : n ≤ 126) (h : t ∈ Set.Icc a b) (side : Bool) :
    (signal j x k r n t).adjacent side ∧
      (n ≠ 0 → ¬discrepancy (rows (signal j x k r n t)) side) := by
  have both (p : Thirteen.paired (rows (signal j x k r n t)) side) :
      (signal j x k r n t).adjacent side ∧
        (n ≠ 0 → ¬discrepancy (rows (signal j x k r n t)) side) :=
    ⟨p.1,fun _ y => y.2 (link_facts _ _ _ p.2).1⟩
  rcases show side = (!r) ∨ side = r by cases side <;> cases r <;> decide with e|e
  · rw [e] at both ⊢
    exact both (q.rear r le h).1
  rw [e] at both ⊢
  cases n
  · exact ⟨(q.tip r h).1,fun p => False.elim (p rfl)⟩
  · exact both (q.fore r (by omega) h).1

/-- All interior sibling links satisfy the full frame needed
to observe the rear, in either direction. -/
theorem paired_back (r : Bool) (le : n ≤ 126) (h : t ∈ Set.Icc a b) :
    Matched (signal j x k r n t).center.toCell
      ((signal j x k r n t).side (!r)).toCell (!r) := by
  rw [(q.rear r le h).2]
  have first := Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 128)).2
  have second := Nat.lt_of_succ_lt (q.inside r (by omega : n+1 ≤ 128)).2
  exact j.open_match ((q.life _ first).live t h) ((q.life _ second).live t h)
    (q.arm r (by omega : n < 128) h).2

/-- Equality of the whole rear-facing port, including the tested depth. -/
theorem facing_rear (r : Bool) (le : n ≤ 126) (h : t ∈ Set.Icc a b) :
    (eye j x k r n t).side (!r) = (eye j x k r (n+1) t).center := by
  have pos := (q.arm r (by omega : n < 128) h).1
  have live := q.life _ (Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 128)).2)
  have run := q.life _ (Nat.lt_of_succ_lt (q.inside r (by omega : n+1 ≤ 128)).2)
  have peer : member j.A (Gap15.near j.A (pointAt j x k r n) (!r)) t :=
    pos.symm ▸ run.live t h
  have l : member j.A (pointAt j x k r n) t := live.live t h
  have e := (j.contact_at l peer (live.tests _ h)).2
  rw [pos] at e
  exact e

/-- Every arm member past the first is tested and braced on both sides. -/
theorem arm_braced (r : Bool) (le : n ≤ 126) (h : t ∈ Set.Icc a b) :
    member j.A (pointAt j x k r (n+1)) t ∧ guard j.A.M j.A.h (pointAt j x k r (n+1)) t true ∧
      Seventeen.braced (neighborsAt j.A (pointAt j x k r (n+1)) t) := by
  have on := (Nat.lt_of_succ_lt (q.inside r (by omega : n+1 ≤ 128)).2)
  have far := (Nat.lt_of_succ_lt (q.inside r (by omega : n+2 ≤ 128)).2)
  have near₀ := (Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 128)).2)
  have run := q.life _ on
  obtain ⟨eq,link⟩ := q.arm (n:=n) r (by omega) h
  obtain ⟨eq₁,link₁⟩ := q.arm (n:=n+1) r (by omega) h
  have back : Gap15.near j.A (pointAt j x k r (n+1)) (!(!r)) = pointAt j x k r n := by
    have z := Gap15.back_site j.A (pointAt j x k r n) (!r)
    rw [eq] at z
    exact z
  have test := run.tests t h
  refine ⟨run.live t h,test,braced_of_links j.ground test ?_⟩
  intro side
  by_cases way : side = !r
  · rw [way]
    refine .inl ⟨?_,by rw [eq₁]; exact (q.life _ far).live t h⟩
    unfold Gap15.neighborsAt
    rw [eq₁]
    exact link₁
  have way' : side = !(!r) := by cases side <;> cases r <;> simp_all
  rw [way']
  refine .inl ⟨?_,by rw [back]; exact (q.life _ near₀).live t h⟩
  unfold Gap15.neighborsAt
  rw [back]
  exact Thirteen.swap _ _ _ link

/-- From the second upper period on, no such arm member announces its own death. -/
theorem arm_awake (r : Bool) (le : n ≤ 126) (late : a+2*j.s.high ≤ t) (stop : t ≤ b) :
    (j.A.F (j.A.h (pointAt j x k r (n+1)) t)).dying.self = false :=
  awake_of_braced (actualLives j) j.ground
    (fun _ lo hi => q.arm_braced r le ⟨lo,hi.trans stop⟩) late le_rfl

/-- Each additional pair of high dwells raises the proven lower
bound on the real depth field by one along the paired arm. -/
theorem charged_depth (r : Bool) (space : n+l ≤ 42)
    (late : a+2*j.s.high+(l:Time)*(2*j.s.high) ≤ t) (stop : t ≤ b) :
    l < (((eye j x k r n t).center.2.depth (!r)).val) := by
  induction l generalizing n t with
  | zero => exact ((eye j x k r n t).center.2.depth (!r)).property.1
  | succ l ih =>
    let m := a+2*j.s.high+(l:Time)*(2*j.s.high)
    have paid : m + 2*j.s.high ≤ t := by
      simpa only [m,Nat.cast_succ,add_mul,one_mul,← add_assoc] using late
    have am : a ≤ m := le_self_add.trans le_self_add
    have on := Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 128)).2
    have run := (q.life _ on).during am (le_self_add.trans paid) stop
    obtain ⟨u,au,ut,_,out⟩ := run.latest paid
    have time : u ∈ Set.Icc a b := ⟨am.trans au,ut.le.trans stop⟩
    have w := j.physical (atTime j.h u) (pointAt j x k r n) _ out
    have live : (j.cell (j.A.h (Seventeen.baseAt j.A x (tooth k r n)) t)).2.kind = .member :=
      run.live t ⟨le_self_add.trans paid,le_rfl⟩
    change l+1 < ((j.cell (j.A.h (Seventeen.baseAt j.A x (tooth k r n)) t)).2.repair.depth (!r)).val
    refine lt_of_lt_of_le ?_ (w.atLeast (by rw [live]; decide) (!r))
    have rear := q.facing_rear r (by omega : n ≤ 126) time
    have paid' := ih (n:=n+1) (by omega) au time.2
    have calm : ((Control.read (eye j x k r n u)).side (!r)).dying.self = false := by
      change ((eye j x k r n u).side (!r)).2.death.dying = false
      rw [rear]
      exact q.arm_awake r (by omega) (le_self_add.trans au) time.2
    have cmp : lendsDepth (Control.read (eye j x k r n u)) (!r) :=
      ⟨⟨(q.rear r (by omega) time).1,not_end (q.paired_back r (by omega) time)⟩,calm⟩
    change l+1 < (Thirteen.watch (lendsDepth (Control.read (eye j x k r n u)) (!r))
      (((eye j x k r n u).side (!r)).2.depth (!r))).val
    rw [rear,Thirteen.watch,ite_eq_left cmp]
    simp only [Thirteen.count,healSpan,delta]
    omega

/-- Both disputed endpoints are truly exposed to their opposite. -/
theorem exposed_tip (r : Bool) (w : t ∈ Set.Icc a b) :
    rawEdge j (pointAt j x k r 0) t :=
  ⟨r,(q.seed r w).2.1⟩

/-- Read the actual member and its two statutory death tests.
All three answers hold with the stated end margin. -/
theorem public_tip (r : Bool) (l : a+46*j.s.high ≤ t) (z : t+266*j.s.high ≤ b) :
    let i := eye j x k r 0 t
    i.center.2.decaying = false ∧ i.center.2.death.dying = false ∧
      delta < (i.center.2.depth (!r)).val := by
  have end₀ : t ≤ b := le_self_add.trans z
  have room : a+j.s.high ≤ a+44*j.s.high := by
    exact add_le_add_right (by simpa using (mul_le_mul_of_nonneg_right (by norm_num : (1:Time) ≤ 44) (zero_le : 0 ≤ j.s.high))) _
  have late : a+44*j.s.high+2*j.s.high ≤ t := by
    rw [add_assoc,← add_mul]; norm_num; exact l
  have after : a+44*j.s.high ≤ t := le_self_add.trans late
  have life := q.life _ (Nat.lt_of_succ_lt (q.inside r (by decide : 0 ≤ 128)).2)
  have good := paid_tip life (fun _ h => q.exposed_tip r h) (room.trans after) z
  refine ⟨good,?_,q.charged_depth (l:=21) r (by decide)
    ((le_of_eq (by push_cast; ring)).trans after) end₀⟩
  have q₀ : a ≤ a+44*j.s.high := le_self_add
  have run := life.during q₀ after end₀
  obtain ⟨u,h,ut,_,out⟩ := run.latest late
  have point : u ∈ Set.Icc a b := ⟨q₀.trans h, ut.le.trans end₀⟩
  have before := paid_tip life (fun _ h => q.exposed_tip r h) (room.trans h)
    ((add_le_add_left ut.le _).trans z)
  have w := j.physical (atTime j.A.h u) (pointAt j x k r 0) _ out
  exact reset_tip w r (life.live _ point) (run.live _ ⟨after,le_rfl⟩)
    before good (q.exposed_tip r point)
    ⟨(q.rear r (by decide) point).1,fun _ => (q.paired_back r (by decide) point).that.1⟩
    (q.charged_depth (l:=21) r (by decide) ((le_of_eq (by push_cast; ring)).trans h) point.2)

/-- Both reads needed by the trigger occur on any
actual disputed pair with 44 prior and 266 following high dwells. -/
theorem supported_tip (r : Bool) (l : a+46*j.s.high ≤ t) (z : t+266*j.s.high ≤ b) :
    Control.Gate.witness (eye j x k r 0 t) r := by
  have when₀ : t ∈ Set.Icc a b := ⟨le_self_add.trans l,le_self_add.trans z⟩
  have p := q.public_tip r l z
  have far := q.public_tip (!r) l z
  have peer := q.life _ (Nat.lt_of_succ_lt (q.inside (!r) (n:=0) (by decide)).2)
  have here := q.life _ (Nat.lt_of_succ_lt (q.inside r (n:=0) (by decide)).2)
  have home : member j.A (pointAt j x k r 0) t := here.live t when₀
  have near : member j.A (Gap15.near j.A (pointAt j x k r 0) r) t :=
    (q.face r when₀).1.symm ▸ peer.live t when₀
  have port : (eye j x k r 0 t).side r = (eye j x k (!r) 0 t).center := by
    have seen := (j.contact_at home near (here.tests _ when₀)).2
    rw [(q.face r when₀).1] at seen
    exact seen
  obtain ⟨fa,fb,fc⟩ := far
  rw [Bool.not_not] at fc
  refine ⟨(q.tip r when₀).1,(q.seed r when₀).2,?_,p.1,?_,p.2.1,?_,p.2.2,?_⟩
  · change Matched (signal j x k r 0 t).center.toCell ((signal j x k r 0 t).side r).toCell r
    rw [(q.tip r when₀).2]
    exact (q.face r when₀).2.1
  · rw [port]; exact fa
  · rw [port]; exact fb
  rw [port]; exact fc

/-- Build the tested strip on the actual trace, including the
required controller commitment on every allowed output. -/
def measured (r : Bool) :
    Seventeen.Patch j.s j.M j.h r (resolveM j x k a r) a b where
  f := ⟨fun z => markedData (j.cell z).2,fun z => (j.cell z).2.thawWait⟩
  n := 126
  place := pointAt j x k r
  view := signal j x k r
  checks i on := (q.life _ (Nat.lt_of_succ_lt (q.inside r (by omega : i ≤ 128)).2)).run
  reads _ _ _ _ _ := rfl
  rule i on u au ub z out := by
    have w := j.physical (atTime j.h u) (pointAt j x k r i) z out
    have live := (q.life _ (Nat.lt_of_succ_lt (q.inside r (by omega : i ≤ 128)).2)).live u ⟨au,ub⟩
    refine ⟨_,(full_pulse w live).trans (congrArg _ (exposed_other _ _ ?_))⟩
    exact fun d p => p.2 (q.view_sides r on ⟨au,ub⟩ d).1
  onlyTip i on u l h := by
    cases i with
    | zero => exact (q.seed r ⟨l,h⟩).1
    | succ i => exact fun d test => False.elim ((q.view_sides r on ⟨l,h⟩ d).2 (by omega) test)
  donor i on u l h d hit := by
    rcases show d=(!r) ∨ d=r by cases r <;> cases d <;> decide with e|e
    · subst d
      exact ⟨i+1,le_rfl,(q.rear r on.le ⟨l,h⟩).2⟩
    subst d
    cases i with
    | zero =>
      have bad := (q.seed r ⟨l,h⟩).2
      exact False.elim (bad.2 (link_facts _ _ _ hit.1.2).1)
    | succ i => exact ⟨i,by omega,(q.fore r (by omega) ⟨l,h⟩).2⟩

/-- The discrepancy and every intervening link meet the
propagation hypotheses at all actual observation times. -/
theorem measured_front (r : Bool) :
    Seventeen.LongFront (q.measured r) 62 := by
  refine ⟨by change 62+1+62 ≤ 126; decide,by decide,
    fun u l h => (q.seed r ⟨l,h⟩).2,?_⟩
  exact fun n l u au ub =>
    ⟨(q.fore r (by omega : n ≤ 126) ⟨au,ub⟩).1,(q.fore r (by omega : n ≤ 126) ⟨au,ub⟩).2,
      fun d => (q.view_sides r (by omega : n+1 ≤ 126) ⟨au,ub⟩ d).2 (by omega)⟩

omit q in
theorem rank_after : a+46*j.s.high ≤ rankL j a n := by
  have r₀ : a+46*j.s.high ≤ sweepTime j.M a delta := by
    change a+46*j.s.high ≤ a+(↑(21:ℕ):Time)*((↑(coolTime+1:ℕ)+1:Time)*j.s.high)
    rw [←mul_assoc,show coolTime=128 by decide]
    norm_num
    gcongr
    norm_num
  exact r₀.trans (le_self_add.trans le_self_add)

omit q in
theorem rank_succ : rankL j a (n+1) = rankL j a n + 2*j.s.high := by
  unfold rankL longPin
  rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]; rfl

omit q in
theorem short_arms (h : n ≤ 62) : rankL j a n + 129*j.s.high ≤ a+3070*j.s.high := by
  have w : (n:Time) ≤ 62 := by exact_mod_cast h
  change a+(↑(21:ℕ):Time)*((↑(128+1:ℕ)+1:Time)*j.s.high)+(↑(41:ℕ):Time)*(2*j.s.high)+
    (n+1:Time)*(2*j.s.high)+129*j.s.high ≤ _
  calc
    _ ≤ a+(↑(21:ℕ):Time)*((↑(128+1:ℕ)+1:Time)*j.s.high)+(↑(41:ℕ):Time)*(2*j.s.high)+
      ((62:Time)+1)*(2*j.s.high)+129*j.s.high := by gcongr
    _ = a+3067*j.s.high := by norm_num;ring
    _ ≤ _ := by gcongr; norm_num

/-- The actual sign and rank at a reading once all transmissible
wrong signs expired. -/
theorem earlier_sign (r : Bool) (l : n ≤ 62)
    (when₀ : rankL j a n ≤ t) (z : t ≤ b) :
    let m := (signal j x k r n t).center
    (points m.frozen r ∧ m.raise = resolveM j x k a r) ∧
      Fourteen.height m.frozen = n+1 :=
  long_arrival (q.measured_front r) _ l t when₀ z

/-- In the two visible lanes there are no blind signals. -/
theorem emitter (r : Bool) (l : n ≤ 62) (z : t ∈ Set.Icc a b) :
    freezeStep (eye j x k r n t) = propped (lackSide (eye j x k r n t)) (emit (signal j x k r n t)
      (eye j x k r n t).center.2.thawWait) := by
  rw [freezeStep,pinWrite_eq]
  refine congrArg _ ?_
  exact exposed_other _ _ fun d e => e.2 (q.view_sides r (by omega : n ≤ 126) z d).1

/-- A previously authorized origin remains in the same direction
with the same sign after the actual blind-signal priority test. -/
theorem trigger (r : Bool) (v : Ten.Input Control.Gate.Timer)
    (l : rankL j a 0 ≤ t) (z : t+266*j.s.high ≤ b) :
    Control.Gate.eligible (eye j x k r 0 t) v := by
  have time : t ∈ Set.Icc a b := ⟨(le_self_add.trans rank_after).trans l,le_self_add.trans z⟩
  have now := q.earlier_sign r (by decide : 0 ≤ 62) l time.2
  have see := q.seed r time
  have life := q.life _ (Nat.lt_of_succ_lt (q.inside r (by decide : 0 ≤ 128)).2)
  have again : freezeStep (eye j x k r 0 t) = freshPulse r (resolveM j x k a r) := by
    rw [q.emitter r (by decide : 0 ≤ 62) time,Seventeen.starts _ _ see.1 see.2,propped_ne]
    cases r <;> simp [freshPulse,mark,sign]
  refine ⟨life.live t time,?_,?_,r,now.1.1,.inl ⟨now.2,?_,q.supported_tip r (rank_after.trans l) z⟩⟩
  · rw [again]
    apply pin_equal now.1.1
    · cases r <;> norm_num [freshPulse,points,mark,sign]
    · rw [now.2]
      cases r <;> norm_num [freshPulse,Fourteen.height,mark,sign]
  · rw [again]
    exact now.1.2
  exact now.1.2.trans (see.1 r see.2).2.symm

/-- Every following position can read the actual positive timer from
its completed predecessor when the other signals have settled. -/
theorem relay (r : Bool) (l : n+1 ≤ 62)
    (v : Ten.Input Control.Gate.Timer) (armed : 0 < (v.side r).val)
    (late : rankL j a (n+1) ≤ t) (z : t ≤ b) :
    Control.Gate.eligible (eye j x k r (n+1) t) v := by
  have old : rankL j a n ≤ t := by rw [rank_succ] at late; exact le_self_add.trans late
  have time : t ∈ Set.Icc a b := ⟨(le_self_add.trans rank_after).trans old,z⟩
  have now := q.earlier_sign r l late z
  have prev := q.earlier_sign r (by omega : n ≤ 62) old z
  have edge := q.fore r (by omega : n ≤ 126) time
  have from₀ : receives (rows (signal j x k r (n+1) t)) r := by
    refine ⟨edge.1,?_,?_⟩
    · change running ((signal j x k r (n+1) t).side r).frozen
      rw [edge.2]
      change running (signal j x k r n t).center.frozen
      have mag := prev.2
      unfold running
      rw [← Int.natCast_natAbs]
      unfold Fourteen.height at mag
      have : Twelve.reach = 63 := rfl
      omega
    change points ((signal j x k r (n+1) t).side r).frozen r
    rw [edge.2]
    exact prev.1.1
  have way (d) (e : receives (rows (signal j x k r (n+1) t)) d) : d = r ∨
      Fourteen.height ((signal j x k r (n+1) t).side r).frozen <
        Fourteen.height ((signal j x k r (n+1) t).side d).frozen :=
    (long_transmissible (p:=q.measured r) (i:=n+1) (by change n+1+1+62 ≤ 126; omega)
      (le_self_add.trans (show longPin j.M a n ≤ t from old)) z d e).imp_right
      fun far => lt_of_le_of_lt (by rw [edge.2]; exact prev.2.le.trans (by omega)) far
  have again := (q.emitter r l time).trans ((congrArg _ (Seventeen.forward _ _
    (fun d => (q.view_sides r (by omega : n+1 ≤ 126) time d).2 (by omega)) from₀ way)).trans
      (propped_ne _ (send_ne _ from₀.2.2)))
  have msg := directed _ _ from₀.2.1 from₀.2.2
  have mag : Fourteen.height ((signal j x k r (n+1) t).side r).frozen = n+1 := by
    rw [edge.2];exact prev.2
  have sig : ((signal j x k r (n+1) t).side r).raise = resolveM j x k a r := by
    rw [edge.2];exact prev.1.2
  have live := q.life _ (Nat.lt_of_succ_lt (q.inside r (by omega : n+1 ≤ 128)).2)
  refine ⟨live.live t time,?_,?_,r,now.1.1,.inr ⟨from₀,?_,now.1.2.trans sig.symm,armed⟩⟩
  · rw [again]
    apply pin_equal now.1.1 msg.2
    exact now.2.trans (msg.1.trans (congrArg (·+1) mag)).symm
  · rw [again]
    exact now.1.2.trans sig.symm
  exact now.2.trans (congrArg (·+1) mag).symm

variable {v : j.L.S → Control.Gate.Timer}

/-- Charging begins at the rank deadline, irrespective of the
initial meter values. A paid contact has to remain present through
the 266-dwell tail for the nondecaying test. -/
theorem begins (r : Bool) (l : n ≤ 62) (flow : followsMeter j v)
    (after : rankL j a n ≤ t) (paid : t+266*j.s.high ≤ b) :
    authorizes j x k r n t v := by
  induction n generalizing t with
  | zero => exact q.trigger r _ after paid
  | succ n ih =>
    have end₀ : t ≤ b := le_self_add.trans paid
    have early : a ≤ rankL j a n := le_self_add.trans rank_after
    rw [rank_succ] at after
    have on := Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 128)).2
    have run := (q.life _ on).during early (le_self_add.trans after) end₀
    obtain ⟨u,au,ut,_,out⟩ := run.latest after
    have prev := ih (by omega) au ((add_le_add_left ut.le _).trans paid)
    have time : u ∈ Set.Icc a b := ⟨early.trans au,ut.le.trans end₀⟩
    have eq := flow (pointAt j x k r n) u _ out
      (run.live u ⟨au,ut.le⟩) (run.live t ⟨le_self_add.trans after,le_rfl⟩)
      (fun d => (q.view_sides r (by omega : n ≤ 126) time d).1)
    have nonzero : 0 < (v (j.h (pointAt j x k r n) t)).val := by
      change 0 < (v (j.A.h (Seventeen.baseAt j.A x (tooth k r n)) t)).val
      rw [eq]
      unfold authorizes eye at prev
      simp only [Control.Gate.clock,Control.Gate.charge,prev,decide_true,ite_true]
      unfold Control.Gate.limit
      omega
    refine q.relay r l _ ?_ (rank_succ.trans_le after) end₀
    have pos := (q.arm r (by omega : n < 128) time).1
    have rev := j.opposite_pitch (pointAt j x k r n) (!r)
    rw [pos,Bool.not_not] at rev
    change 0 < (v (j.h (Gap15.near j.A (pointAt j x k r (n+1)) r) t)).val
    rwa [rev]

/-- Every successful opposite delivery gives an eligible timer that
saturates by the charged date, including an arbitrary first partial call. -/
theorem saturated (r : Bool) (l : n ≤ 62) (flow : followsMeter j v)
    (after : a+3070*j.s.high ≤ t) (paid : t+266*j.s.high ≤ b) :
    (v (j.h (pointAt j x k r n) t)).val = Control.Gate.limit := by
  have paid₀ := (short_arms (j:=j) l).trans after
  have early : a ≤ rankL j a n := le_self_add.trans rank_after
  have end₀ : t ≤ b := le_self_add.trans paid
  have on := Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 128)).2
  have run : MemberRun j.A (pointAt j x k r n) (rankL j a n) t :=
    (q.life _ on).during early (le_self_add.trans paid₀) end₀
  let debt := fun z => if (j.cell z).2.kind = .member then 128-(v z).val else 0
  have paidStep : Fourteen.acts j.M j.h (pointAt j x k r n) (rankL j a n) t debt := by
    intro u z l₀ r₀ fz
    have w := q.begins r l flow l₀ ((add_le_add_left r₀ _).trans paid)
    have start : (j.cell (j.h (pointAt j x k r n) u)).2.kind = .member :=
      run.live u ⟨l₀,r₀⟩
    by_cases live : (j.cell z).2.kind = .member
    · have shift := flow _ _ _ fz (run.live u ⟨l₀,r₀⟩) live
        (fun d => (q.view_sides r (by omega : n ≤ 126) ⟨early.trans l₀,r₀.trans end₀⟩ d).1)
      unfold authorizes eye at w
      have e : (v z).val = min 128 ((v (j.h (pointAt j x k r n) u)).val + 1) := by
        rw [shift,Control.Gate.clock,decide_eq_true w]
        rfl
      simp only [debt,start,live,ite_true,e]
      omega
    exact Or.inl (ite_eq_right live)
  have l0 := Fourteen.ready run.run (N:=128) (work:=debt)
    (fun z => by unfold debt;split <;> omega) paidStep (by rw [tau];norm_num;exact paid₀)
  have live : (j.cell (j.A.h (pointAt j x k r n) t)).2.kind = .member :=
    run.live t ⟨run.first,le_rfl⟩
  simp only [debt,live,ite_true] at l0
  change (v (j.A.h (pointAt j x k r n) t)).val = 128
  have cap : (v (j.A.h (pointAt j x k r n) t)).val < 129 :=
    (v _).isLt
  omega

/-- The actuator and the far rear are both charged. This preserves
the exact existing first minimum date. -/
theorem actuator_ready (r : Bool) (l : n < 62) (flow : followsMeter j v)
    (after : a+3075*j.s.high ≤ t) (paid : t+266*j.s.high ≤ b) :
    Control.Gate.ready (eye j x k r n t) (slot j v (pointAt j x k r n) t) := by
  have now : a+3070*j.s.high ≤ t := le_trans (by gcongr;norm_num) after
  have late : rankL j a n ≤ t := le_self_add.trans ((short_arms l.le).trans now)
  have range : t ∈ Set.Icc a b := ⟨le_self_add.trans now,le_self_add.trans paid⟩
  refine ⟨q.begins r l.le flow late paid,q.saturated r l.le flow now paid,r,
    (q.earlier_sign r l.le late range.2).1.1,?_⟩
  have e := (q.arm r (by omega : n < 128) range).1
  change (v (j.h (Gap15.near j.A (pointAt j x k r n) (!r)) t)).val = _
  rw [e]
  exact q.saturated r l flow now paid

/-- In a surviving disagreement the gate authorizes every required
minimum-height move, including at the farthest used site. -/
theorem actuator (r : Bool) (l : n < 62)
    (after : a+3075*j.s.high ≤ t) (paid : t+266*j.s.high ≤ b) :
    Control.permitted (eye j x k r n t) := by
  have range : t ∈ Set.Icc a b := ⟨le_self_add.trans after,le_self_add.trans paid⟩
  have adj : ∀ w, (eye j x k r n t).adjacent w = true :=
    fun w => (q.view_sides r (by omega : n ≤ 126) range w).1
  unfold Control.permitted eye
  rw [slot_eq (j:=j) (x:=pointAt j x k r n) (u:=t) adj]
  exact q.actuator_ready r l (meter_dense j) after paid

/-- A true marked arm has the controller's requested sign at
each of its first 63 positions once the old marks have expired. -/
theorem marked_at (r : Bool) (le : n ≤ 62) (late : a+3075*j.s.high ≤ t) (stop : t ≤ b) :
    let z := (signal j x k r n t).center
    points z.frozen r ∧ z.raise = resolveM j x k a r := by
  have due : longPin j.M a n ≤ t :=
    le_self_add.trans ((short_arms (j:=j) (a:=a) le).trans (le_trans (by gcongr; norm_num) late))
  exact (long_arrival (q.measured_front r) _ le t due stop).1

/-- Watch-depth has seen its actual neighboring member, even if
both neighboring counters started from their damaged minima. -/
theorem back_depth (r : Bool) (le : n ≤ 126)
    (late : a+4*j.s.high ≤ t) (stop : t ≤ b) :
    1 < ((j.readControl (pointAt j x k r n) t).center.2.depth (!r)).val := by
  have on := Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 128)).2
  have late' : a+2*j.s.high+2*j.s.high ≤ t := by
    rw [add_assoc,← add_mul]
    norm_num
    exact late
  have run := (q.life _ on).during le_self_add (le_self_add.trans late') stop
  obtain ⟨u,au,ut,_,out⟩ := run.latest late'
  have time : u ∈ Set.Icc a b := ⟨le_self_add.trans au,ut.le.trans stop⟩
  have w := j.physical (atTime j.h u) (pointAt j x k r n) _ out
  have live : (j.cell (j.A.h (Seventeen.baseAt j.A x (tooth k r n)) t)).2.kind = .member :=
    run.live t ⟨le_self_add.trans late',le_rfl⟩
  have awake := q.arm_awake r le au (ut.le.trans stop)
  change 1 < ((j.cell (j.A.h (Seventeen.baseAt j.A x (tooth k r n)) t)).2.repair.depth (!r)).val
  refine lt_of_lt_of_le ?_ (w.atLeast (by rw [live]; decide) (!r))
  refine depth_recovers _ _ ⟨⟨(q.rear r le time).1,not_end (q.paired_back r le time)⟩,?_⟩
  have next := Nat.lt_of_succ_lt (q.inside r (by omega : n+1 ≤ 128)).2
  have eq := (q.arm (n:=n) r (by omega) time).1
  have peer : member j.A (Gap15.near j.A (pointAt j x k r n) (!r)) u := by
    rw [eq]
    exact (q.life _ next).live u time
  obtain ⟨_,seen⟩ := j.contact_at (x:=pointAt j x k r n) (r:= !r) ((q.life _ on).live u time)
    peer ((q.life _ on).tests u time)
  change ((j.take (ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.A.h u)
    (pointAt j x k r n)))).side (!r)).2.death.dying = false
  rw [seen,eq]
  exact awake

/-- Every measured pair has a true signed height step.
The result concerns ordinary ages, so there is no hidden wrap. -/
theorem pitch (r : Bool) (le : n ≤ 125) (h : t ∈ Set.Icc a b) :
    let z := signal j x k r n t
    let v := upM j x k a r t
    (v (n+1) = v n + 1 ∨ v n = v (n+1)+1) ∧
    ∀ d, jump d z.center.toCell (z.side (!r)).toCell =
      signed d (axisM (plate j x t (tooth k r (n+1)))) -
      signed d (axisM (plate j x t (tooth k r n))) := by
  have left := Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 128)).2
  have right := Nat.lt_of_succ_lt (q.inside r (by omega : n+1 ≤ 128)).2
  have paired := (q.arm r (by omega : n < 128) h).2
  have sl := q.at_tooth r (by omega : n ≤ 129) h
  have sr := q.at_tooth r (by omega : n+1 ≤ 129) h
  rw [abs_le] at sl sr
  have m : Matched (plate j x t (tooth k r n)) (plate j x t (tooth k r (n+1))) (!r) :=
    j.open_match ((q.life _ left).live t h) ((q.life _ right).live t h) paired
  have range := q.range
  constructor
  · have dist := joined_heightOn (s:=j.s) m (represents_mid _) (represents_mid _)
      (by omega) (by omega) paired
    simp only [upM,signed,axisM]
    split <;> omega
  intro d
  rw [(q.rear r (by omega : n ≤ 126) h).2]
  change jump d (plate j x t (tooth k r n)) (plate j x t (tooth k r (n+1))) = _
  exact jump_liftOn (s:=j.s) (represents_mid _) (represents_mid _) (by omega) (by omega)

/-- Both physical arms have the unit slopes of the §17.2
local correction argument. -/
theorem incline (r : Bool) (h : t ∈ Set.Icc a b) :
    slope (upM j x k a r t) 62 :=
  fun _ le => (q.pitch r (by omega) h).1

/-- A predecessor inside the shoulder has the reverse height difference. -/
theorem forward_pitch (r : Bool) (le : n ≤ 125) (h : t ∈ Set.Icc a b) :
    let z := signal j x k r (n+1) t
    let v := upM j x k a r t
    jump (resolveM j x k a r) z.center.toCell (z.side r).toCell = v n - v (n+1) := by
  have left := Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 128)).2
  have right := Nat.lt_of_succ_lt (q.inside r (by omega : n+1 ≤ 128)).2
  have paired := (q.arm r (by omega : n < 128) h).2
  have sl := q.at_tooth r (by omega : n ≤ 129) h
  have sr := q.at_tooth r (by omega : n+1 ≤ 129) h
  rw [abs_le] at sl sr
  have range := q.range
  dsimp only
  rw [(q.fore r (by omega : n ≤ 126) h).2]
  change jump _ (plate j x t (tooth k r (n+1))) (plate j x t (tooth k r n)) = _
  exact jump_liftOn (s:=j.s) (represents_mid _) (represents_mid _) (by omega) (by omega)

/-- At any actual service read yielding a height minimum,
the forward side supplies both a positive height difference
and the remaining mark or the genuine strict discrepancy. -/
theorem fore_ready (r : Bool) (le : n < 62)
    (late : a+3075*j.s.high ≤ t) (stop : t ≤ b)
    (ready : Seventeen.fits (upM j x k a r t) n) :
    let z := signal j x k r n t
    Matched z.center.toCell (z.side r).toCell r ∧
    0 < jump z.center.raise z.center.toCell (z.side r).toCell ∧
    (1 < jump z.center.raise z.center.toCell (z.side r).toCell ∨ agreesAt z.center (z.side r)) := by
  have h : t ∈ Set.Icc a b := ⟨le_self_add.trans late,stop⟩
  dsimp only
  rw [(q.marked_at r le.le late stop).2]
  cases n with
  | zero =>
    rw [(q.tip r h).2]
    have jump := q.inclined h r
    exact ⟨(q.face r h).2.1,lt_of_lt_of_le (by decide : (0:ℤ)<3) jump,
      Or.inl (lt_of_lt_of_le (by decide : (1:ℤ)<3) jump)⟩
  | succ n =>
    rw [q.forward_pitch r (by omega : n ≤ 125) h]
    obtain ⟨_,above⟩ := ready
    have higher : upM j x k a r t (n+1) < upM j x k a r t n := by simpa using above
    refine ⟨?_,sub_pos.mpr higher,Or.inr ?_⟩
    · have pair := Seventeen.reversed (q.paired_back r (by omega : n ≤ 126) h)
      rw [Bool.not_not,(q.rear r (by omega : n ≤ 126) h).2] at pair
      rw [(q.fore r (by omega : n ≤ 126) h).2]
      exact pair
    rw [(q.fore r (by omega : n ≤ 126) h).2]
    have marked := q.marked_at r (by omega : n ≤ 62) late stop
    refine ⟨?_,marked.2.trans (q.marked_at r le.le late stop).2.symm⟩
    change ((signal j x k r n t).center.frozen.val) ≠ 0
    have p := marked.1
    unfold points at p
    split at p <;> omega

/-- No abstract fairness or precomputed clock action is needed
at a strict minimum on either surviving arm. -/
theorem minimum_acts (r : Bool) (le : n < 62)
    (late : a+3075*j.s.high ≤ t) (stop : t ≤ b)
    (ready : Seventeen.fits (upM j x k a r t) n) :
    moves (signal j x k r n t) (j.readControl (pointAt j x k r n) t).center.2.depth := by
  have h : t ∈ Set.Icc a b := ⟨le_self_add.trans late,stop⟩
  have mr := q.marked_at r le.le late stop
  have ms := q.marked_at r (n:=n+1) le late stop
  obtain ⟨front,z,l⟩ := q.fore_ready r le late stop ready
  have lag : a+4*j.s.high ≤ t :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans late
  refine ⟨r,mr.1,?_,q.back_depth r (by omega) lag stop,?_,?_,?_,z,l⟩
  · rw [(q.rear r (by omega : n ≤ 126) h).2]
    exact ms.1
  · intro w
    refine ⟨(q.view_sides r (by omega : n ≤ 126) h w).1,?_⟩
    rcases show w = r ∨ w = (!r) by cases w <;> cases r <;> decide with e|e
    · rw [e]; exact front
    · rw [e]; exact q.paired_back r (by omega) h
  · rw [(q.rear r (by omega : n ≤ 126) h).2]
    refine ⟨?_,ms.2.trans mr.2.symm⟩
    change (signal j x k r (n+1) t).center.frozen.val ≠ 0
    have p := ms.1
    unfold points at p
    split at p <;> omega
  · rw [mr.2]
    have slope := q.incline r h n le
    rw [(q.pitch r (by omega : n ≤ 125) h).2]
    change upM j x k a r t (n+1) - upM j x k a r t n = 1
    have := ready.1
    omega

/-- Exact integer-height output of one real write. There is no
remaining March term once the existing mark is visible. -/
theorem produced (r : Bool) (le : n ≤ 62) (late : a+3075*j.s.high ≤ u)
    (time : u ≤ t) (stop : t ≤ b)
    (op : producedAt j.A (pointAt j x k r n) u t) :
    let active := moves (signal j x k r n u) (j.readControl (pointAt j x k r n) u).center.2.depth ∧
      Control.permitted (j.readControl (pointAt j x k r n) u)
    (active → upM j x k a r t n = upM j x k a r u n+2) ∧
    (¬active → upM j x k a r t n = upM j x k a r u n) := by
  let y := pointAt j x k r n
  have w := j.physical (atTime j.h u) y _ op
  have l : a ≤ u := le_self_add.trans late
  have first : u ∈ Set.Icc a b := ⟨l,time.trans stop⟩
  have last : t ∈ Set.Icc a b := ⟨l.trans time,stop⟩
  have on := Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 128)).2
  have run := q.life _ on
  have exposed := q.marked_at r le late first.2
  have lock : (signal j x k r n u).center.frozen.val ≠ 0 := by
    have := exposed.1
    unfold points at this
    split at this <;> omega
  have eq : (plate j x t (tooth k r n)).age = Control.rephase (j.readControl y u) :=
    marked_age w (run.live u first) (run.live t last) lock
  rw [Control.rephase,split_updateM] at eq
  change (plate j x t (tooth k r n)).age =
    if moves (signal j x k r n u) (j.readControl y u).center.2.depth ∧ Control.permitted (j.readControl y u) then
      adjust (plate j x u (tooth k r n)).age (sign (signal j x k r n u).center.raise)
    else (plate j x u (tooth k r n)).age at eq
  dsimp only
  unfold upM
  rw [q.placed _ on last,q.placed _ on first]
  constructor
  · intro active
    rw [ite_eq_left active,exposed.2] at eq
    have cost := mid_offset q.range (q.at_tooth r (by omega : n ≤ 129) first) (q.at_tooth r (by omega : n ≤ 129) last)
    rw [eq,adjusted] at cost
    have jump : mid (plate j x t (tooth k r n)) = mid (plate j x u (tooth k r n))+(sign (resolveM j x k a r)).sign := by
      omega
    cases e : resolveM j x k a r <;> rw [e] at jump <;> simp [signed,sign] at jump ⊢ <;> omega
  intro off
  rw [ite_eq_right off] at eq
  have still : mid (plate j x t (tooth k r n)) = mid (plate j x u (tooth k r n)) := by unfold mid; rw [eq]
  rw [still]

/-- An actual observation in a correction arm cannot have
fallen, once the last stale write has cleared. -/
theorem grows (r : Bool) (le : n ≤ 62)
    (settled : a+3075*j.s.high+j.s.high ≤ u) (first : u ≤ t) (last : t ≤ b) :
    upM j x k a r u n ≤ upM j x k a r t n := by
  let y := pointAt j x k r n
  have on := Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 128)).2
  have start : a ≤ u := le_self_add.trans (le_self_add.trans settled)
  have run := (q.life _ on).during start first last
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite y y run.first
  have same (s w : Time) (eq : j.A.h y s = j.A.h y w) :
      upM j x k a r s n = upM j x k a r w n := by
    have h := congrArg (fun z => (j.A.F z).toCell) eq
    change plate j x s (tooth k r n) = plate j x w (tooth k r n) at h
    rw [upM,upM,h]
  have all (m : ℕ) (lim : m ≤ g.n) :
      upM j x k a r u n ≤ upM j x k a r (g.date m) n := by
    induction m with
    | zero => rw [g.first]
    | succ m ih =>
      refine (ih (Nat.le_of_succ_le lim)).trans ?_
      by_cases e : j.A.h y (g.date (m+1)) = j.A.h y (g.date m)
      · exact (same _ _ e).symm.le
      obtain ⟨w,hit,agree⟩ := PairGrid.active (A:=j.A) g run lim e
      have late : a+3075*j.s.high ≤ w := le_of_add_le_add_right
        (settled.trans ((g.point lim).1.trans hit.short.le))
      have p := q.produced r le late hit.before.le ((g.point lim).2.1.trans last) hit.called
      rw [←same _ _ agree]
      by_cases change : moves (signal j x k r n w)
          (j.readControl (pointAt j x k r n) w).center.2.depth ∧
          Control.permitted (j.readControl (pointAt j x k r n) w)
      · rw [p.1 change]
        omega
      · exact (p.2 change).symm.le
  have h := all g.n le_rfl
  rwa [g.last] at h

/-- Each pair of upper periods gives one unit of progress
unless the computed cap has already been reached. -/
theorem floor_at (r : Bool) (settled : a+3075*j.s.high+j.s.high ≤ u)
    (m : ℕ) (done : reachTick j u m ≤ t) (tail : t+266*j.s.high ≤ b) :
    let far := upM j x k a r u 62
    ∀ i : ℕ, i ≤ 62 → min (far - 62 + m) (far + 62 - i) ≤ upM j x k a r t i := by
  have start : a ≤ u := le_self_add.trans (le_self_add.trans settled)
  dsimp only
  induction m generalizing t with
  | zero =>
    have last : t ≤ b := le_self_add.trans tail
    have ut : u ≤ t := le_self_add.trans done
    have f := q.grows r (n:=62) le_rfl settled ut last
    intro i il
    have z := floor_height (q.incline r ⟨start.trans ut,last⟩) il
    omega
  | succ m ih =>
    have last : t ≤ b := le_self_add.trans tail
    intro i il
    have ut : u ≤ t := le_self_add.trans done
    have far := q.grows r (n:=62) le_rfl settled ut last
    by_cases top : i=62
    · subst i; omega
    have ir : i < 62 := by omega
    have advance : reachTick j u m + 2*j.s.high ≤ t := by
      simpa only [reachTick,Nat.cast_succ,add_mul,one_mul,←add_assoc] using done
    have next : u ≤ reachTick j u m := le_self_add
    have line := q.life _ (Nat.lt_of_succ_lt (q.inside r (by omega : i ≤ 128)).2)
    have run := line.during (start.trans next) (le_self_add.trans advance) last
    obtain ⟨w,go,before,_,op⟩ := run.latest advance
    have paid := (add_le_add_left before.le _).trans tail
    have low := ih go paid
    have ow := next.trans go
    have later : a+3075*j.s.high ≤ w := (le_self_add.trans settled).trans ow
    have eq := q.produced r il later before.le last op
    have law := q.grows r il (settled.trans ow) before.le last
    by_contra! breach
    have short : upM j x k a r w i < min
        (upM j x k a r u 62-62+(m:ℤ)+1) (upM j x k a r u 62+62-i) := by omega
    have fit := obligatedL (q.incline r ⟨start.trans ow,before.le.trans last⟩) ir low short
    have act := eq.1 ⟨q.minimum_acts r ir later (before.le.trans last) fit,
      q.actuator r ir later paid⟩
    have := low i il
    omega

/-- A 124-step correction budget after stabilization forces
the low signed end to its full cap from the paid anchor at
any selected date with enough subsequent opportunity. -/
theorem raised (r : Bool) (settled : a+3075*j.s.high+j.s.high ≤ u)
    (last : u+248*j.s.high+266*j.s.high ≤ b) :
    upM j x k a r u 62 + 62 ≤ upM j x k a r b 0 := by
  have fit : reachTick j u 124 ≤ u+248*j.s.high := by
    rw [reachTick]
    norm_num
    exact le_of_eq (by ring)
  have h := q.floor_at r settled 124 fit last 0 (by decide)
  have keep := q.grows r (n:=0) (by decide)
    (settled.trans (le_self_add : u ≤ u+248*j.s.high)) (le_self_add.trans last) le_rfl
  omega

/-- The two tips cannot both advance that far if the outer
clocks have compatible ages. No join in the previous dwell
or prescribed sequence of corrections is assumed. -/
theorem cannot_fit (settled : a+3075*j.s.high+j.s.high ≤ u)
    (last : u+248*j.s.high+266*j.s.high ≤ b) :
    upM j x k a true u 62 + upM j x k a false u 62 < -125 := by
  have l := q.raised true settled last
  have r := q.raised false settled last
  have full : b ∈ Set.Icc a b := ⟨le_self_add.trans q.span,le_rfl⟩
  have gap := q.separate full
  have h := q.stable full
  dsimp only at h gap
  have end₀ : upM j x k a true b 0 + upM j x k a false b 0 ≤ -3 := by
    by_cases c : axisM (plate j x a k) < axisM (plate j x a (k+1)) <;>
      simp [upM,signed,resolveM,c,tooth] <;> omega
  omega

/-- At every time left after the stale read and allowing the
last 248 H for correction plus 266 H for the two non-decay guards, the two shoulders must violate the
ordinary 125-step height bound. -/
theorem excessive (settled : a+3076*j.s.high ≤ u)
    (last : u+248*j.s.high+266*j.s.high ≤ b) :
    125 < |axisM (plate j x u (k-62))-axisM (plate j x u (k+63))| := by
  have now := q.cannot_fit (u:=u) (le_trans (le_of_eq (by ring)) settled) last
  rw [abs_eq_max_neg]
  by_cases e : axisM (plate j x a k) < axisM (plate j x a (k+1)) <;>
    simp [upM,signed,resolveM,e,tooth,add_assoc] at now <;> omega

/-- Any actual disagreement that survives the whole charged
correction interval violates interpolation at one particular
observation, with no guessed orientation or mark values. -/
theorem sample :
    let u := a+3076*j.s.high
    125 < |axisM (plate j x u (k-62))-axisM (plate j x u (k+63))| := by
  refine q.excessive le_rfl (le_trans ?_ q.span)
  exact le_of_eq (by ring)

end Loop
end
end Gacs.Paper.Frontier.Stage.Chain
