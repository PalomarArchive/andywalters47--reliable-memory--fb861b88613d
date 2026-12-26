module

public import Mine.Ladder
public import Mine.NearFull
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

/-! The ladder of `Mine/Ladder` for a seam near an end of the row. The arm on the short side stops at the end cell. No mark may enter through the end cell's outer side. Ported from
`Mine/Ladder` and the library's `Duel` files with the margins replaced by the true arm lengths. -/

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

/-- Pitches between a tip and the end cell on its side. -/
def edgeLen (j : Stage p d) (k : ℕ) (r : Bool) := if r then k else j.s.Q-2-k
/-- The ladder's arm: 62 pitches, or up to and including the end cell. -/
def armLen (j : Stage p d) (k : ℕ) (r : Bool) := min 62 (edgeLen j k r)

/-- The end pitch on side r has no sibling outside the row that shows a running mark pointing inward. -/
def quietEnd (j : Stage p d) (x : ℤ) (r : Bool) (t : Time) : Prop :=
  let y := Seventeen.baseAt j.A x (if r then 0 else j.s.Q-1)
  let z := j.markAt (Gap15.near j.A y (!r)) t
  ¬(siblings (j.markAt y t).toCell z.toCell (!r) ∧ running z.frozen ∧ points z.frozen (!r))

/-- The library's `Duel` with 21 pitches behind each tip in place of 45. -/
structure Shore (j : Stage p d) (x : ℤ) (k : ℕ) (a b : Time) : Prop where
  L : 21 ≤ k
  R : k+23 ≤ j.s.Q
  span : a+3590*j.s.high ≤ b
  range : 2000000 < j.s.U
  life : ∀ n < j.s.Q, MemberRun j.A (Seventeen.baseAt j.A x n) a b
  pos : ∀ w ∈ Set.Icc a b, ∀ n < j.s.Q, (plate j x w n).addr.val = n
  low : ∀ w ∈ Set.Icc a b, ∀ n < j.s.Q, (plate j x w n).age.on < j.s.U-1
  paired : ∀ w ∈ Set.Icc a b, ∀ n, n+1 < j.s.Q → n ≠ k → joint j.A x w n
  ready : ∀ w ∈ Set.Icc a b, Matched (plate j x w k) (plate j x w (k+1)) true
  apart : ∀ w ∈ Set.Icc a b, ¬joint j.A x w k
  near : ∀ w ∈ Set.Icc a b,
    let f := plate j x w
    (f k).age.on ≤ (f (k+1)).age.on+300100 ∧
    (f (k+1)).age.on ≤ (f k).age.on+300100
  quiet : ∀ w ∈ Set.Icc a b, ∀ r, edgeLen j k r < 127 → quietEnd j x r w

/-- The two decision gates as one. -/
private theorem split_updateS (P Q : Prop) [Decidable P] [Decidable Q] {α : Type} (a b : α) :
    (if P then if Q then a else b else b) = (if P ∧ Q then a else b) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp,hq]

theorem obligatedS {D : ℕ} {f : ℕ → ℤ} (h : slope f D) {i : ℕ} (le : i < D)
    {N M : ℤ} (floor : ∀ n : ℕ, n ≤ D → min N (M - n) ≤ f n)
    (short : f i < min (N+1) (M-i)) : Seventeen.fits f i := by
  have p := floor (i+1) le
  have g := h i le
  refine ⟨by omega,?_⟩
  by_cases z : i = 0
  · exact .inl z
  have prev := h (i-1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at prev
  have := floor (i-1) (by omega)
  exact .inr (by omega)

namespace Shore
variable (q : Shore j x k a b)
include q

theorem fit (r : Bool) : 21 ≤ edgeLen j k r ∧ armLen j k r ≤ 62 ∧ armLen j k r ≤ edgeLen j k r ∧
    20 ≤ armLen j k r ∧ (armLen j k r = 62 ∨ armLen j k r = edgeLen j k r) := by
  have := q.L
  have := q.R
  have low : 21 ≤ edgeLen j k r := by cases r <;> simp [edgeLen] <;> omega
  unfold armLen
  omega

theorem within (r : Bool) (short : n ≤ edgeLen j k r) : tooth k r n < j.s.Q := by
  have := q.L
  have := q.R
  cases r <;> simp [tooth,edgeLen] at short ⊢ <;> omega

/-- No assumed alignment at the back of a pulse.
The actual pitches are adjacent and already siblings. -/
theorem arm (r : Bool) (short : n < edgeLen j k r) (when₀ : t ∈ Set.Icc a b) :
    Gap15.near j.A (pointAt j x k r n) (!r) = pointAt j x k r (n+1) ∧
    siblings (plate j x t (tooth k r n)) (plate j x t (tooth k r (n+1))) (!r) := by
  have := q.L
  have := q.R
  unfold edgeLen at short
  cases r
  · simp only [Bool.false_eq_true,ite_false] at short
    simp only [pointAt,tooth,Bool.false_eq_true,ite_false,Bool.not_false]
    rw [← Nat.add_assoc]
    exact ⟨forward_site _ _ _,q.paired t when₀ _ (by omega) (by omega)⟩
  · simp only [ite_true] at short
    simp only [pointAt,tooth,ite_true,Bool.not_true]
    rw [show k-n=k-(n+1)+1 by omega]
    exact ⟨prior_site _ _ _,Thirteen.swap _ _ true (q.paired t when₀ _ (by omega) (by omega))⟩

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

/-- No gap of absolute height less than three can persist. -/
theorem separate (date : t ∈ Set.Icc a b) :
    let f := plate j x t
    axis (f k) + 3 ≤ axis (f (k+1)) ∨ axis (f (k+1)) + 3 ≤ axis (f k) := by
  let f := plate j x t
  have h := q.ready _ date
  have neigh := neighbours h
  have unequal : ¬ (axis (f k) = axis (f (k+1))+1 ∨
      axis (f (k+1)) = axis (f k)+1) :=
    fun t => q.apart _ date (adjacentOn h (represents_self _) (represents_self _) t)
  dsimp only
  simp only [axis,Seventeen.height,f] at unequal ⊢
  omega

/-- Age steps translate into height steps of size at most two. -/
theorem placed (n : ℕ) (on : n < j.s.Q) (date : t ∈ Set.Icc a b) :
    axis (plate j x t n) =
      2*↑(plate j x t n).age.on+|(n:ℤ)-center j.s| := by
  rw [axis,Seventeen.height,centerDist,q.pos _ date _ on]

/-- Time motion of one endpoint of a pair grid. The active read may
precede the grid point, and the neighbour may have changed first. -/
theorem motion {y : ℤ} (on : n < j.s.Q)
    (g : PairGrid j.A.h (Seventeen.baseAt j.A x n) y a b)
    (first : m < g.n) :
    |axis (plate j x (g.date (m+1)) n) - axis (plate j x (g.date m) n)| ≤ 2 := by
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
  have diff := age_span paid (q.low _ left _ on) (q.low _ right _ on)
  rw [q.placed _ on right,q.placed _ on left,abs_le]
  omega

/-- Consecutive simultaneous updates cannot swap the two orders. -/
theorem same_sign
    (g : PairGrid j.A.h (Seventeen.baseAt j.A x k) (Seventeen.baseAt j.A x (k+1)) a b)
    (first : m ≤ g.n) :
    let low u := axis (plate j x u k) < axis (plate j x u (k+1))
    low (g.date m) ↔ low a := by
  dsimp only
  induction m with
  | zero => rw [g.first]
  | succ m ih =>
    have hp := Nat.le_of_succ_le first
    have r := q.R
    have L := q.motion (by omega) g first
    have R := q.motion (n:=k+1) (by omega) g.swap first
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
    let low u := axis (plate j x u k) < axis (plate j x u (k+1))
    low t ↔ low a := by
  let l := Seventeen.baseAt j.A x k
  let r := Seventeen.baseAt j.A x (k+1)
  have v := q.R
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
    3 ≤ jump (resolve j x k a r) (f (tooth k r 0)) (f (tooth k (!r) 0)) := by
  have age := q.near t date
  have range := q.range
  have gap := q.separate date
  have h := q.stable date
  dsimp only at h age gap ⊢
  by_cases c : axis (plate j x a k) < axis (plate j x a (k+1))
  all_goals
    cases r <;> simp [tooth,resolve,c] <;>
      rw [jump_liftOn (s:=j.s) (represents_self _) (represents_self _) (by omega) (by omega)] <;>
      unfold axis at gap h c <;> simp [Seventeen.potential,signed] <;> omega

/-- The selected lattice position supplies all the marked bits
of the side, including direction, sign and physical color. -/
theorem observe {y : ℤ} (r : Bool) (le : n ≤ edgeLen j k r) (h : t ∈ Set.Icc a b)
    (pos : Gap15.near j.A (pointAt j x k r n) dir = y) (peer : member j.A y t)
    (hue : (j.markAt (pointAt j x k r n) t).color = (j.markAt y t).color) :
    (signal j x k r n t).adjacent dir ∧
    (signal j x k r n t).side dir = j.markAt y t := by
  have life := q.life _ (q.within r le)
  have m : member j.A (Gap15.near j.A (pointAt j x k r n) dir) t := pos.symm ▸ peer
  obtain ⟨adj,eq⟩ := j.contact_on (hue.trans (congrArg (fun z => (j.markAt z t).color) pos).symm) (life.live _ h) m (life.tests _ h)
  refine ⟨adj,?_⟩
  change (j.readControl (pointAt j x k r n) t).side dir = _ at eq
  change markedData ((j.readControl (pointAt j x k r n) t).side dir).2 = _
  rw [eq]
  exact congrArg (fun z => j.markAt z t) pos

/-- The rear side is a paired arm cell on every read. -/
theorem rear (r : Bool) (le : n < edgeLen j k r) (h : t ∈ Set.Icc a b) :
    Thirteen.paired (rows (signal j x k r n t)) (!r) ∧
    (signal j x k r n t).side (!r) = j.markAt (pointAt j x k r (n+1)) t := by
  have := q.fit r
  obtain ⟨pos,bond⟩ := q.arm (n:=n) r (by omega) h
  have run := q.life _ (q.within r (by omega : n+1 ≤ edgeLen j k r))
  obtain ⟨adj,eq⟩ := q.observe r (by omega) h pos (run.live t h) bond.2.2.2.1
  refine ⟨⟨adj,?_⟩,eq⟩
  change siblings _ ((signal j x k r n t).side (!r)).toCell _
  rw [eq]
  exact bond

/-- A nontip position sees its paired predecessor on every read. -/
theorem fore (r : Bool) (le : n < edgeLen j k r) (h : t ∈ Set.Icc a b) :
    Thirteen.paired (rows (signal j x k r (n+1) t)) r ∧
    (signal j x k r (n+1) t).side r = j.markAt (pointAt j x k r n) t := by
  have := q.fit r
  obtain ⟨pos,bond⟩ := q.arm (n:=n) r (by omega) h
  have rev : Gap15.near j.A (pointAt j x k r (n+1)) r = pointAt j x k r n := by
    rw [←pos]
    simpa using j.opposite_pitch (pointAt j x k r n) (!r)
  have run := q.life _ (q.within r (by omega : n ≤ edgeLen j k r))
  obtain ⟨adj,eq⟩ := q.observe r (by omega) h rev (run.live t h) (Eq.symm bond.2.2.2.1)
  refine ⟨⟨adj,?_⟩,eq⟩
  change siblings _ ((signal j x k r (n+1) t).side r).toCell _
  rw [eq]
  have back := Thirteen.swap _ _ _ bond
  rw [Bool.not_not] at back
  exact back

/-- The opposite endpoint, at a true exposed interface, is
still visible to the local clock. -/
theorem tip (r : Bool) (h : t ∈ Set.Icc a b) :
    (signal j x k r 0 t).adjacent r ∧
    (signal j x k r 0 t).side r = j.markAt (pointAt j x k (!r) 0) t := by
  have peer := q.life _ (q.within (!r) (n:=0) (Nat.zero_le _))
  exact q.observe r (Nat.zero_le _) h (q.face r h).1 (peer.live t h) (q.face r h).2.1.fit

/-- A discrepancy is a physical source with the proved
constant sign. The opposite rear face remains joined. -/
theorem seed (r : Bool) (h : t ∈ Set.Icc a b) :
    source (signal j x k r 0 t) r (resolve j x k a r) ∧
    discrepancy (rows (signal j x k r 0 t)) r := by
  have := q.fit r
  apply wants _ _ _ _ (q.rear r (by omega) h).1
  · rw [(q.tip r h).2]; exact (q.face r h).2.1
  · rw [(q.tip r h).2]; exact (q.face r h).2.2
  · rw [(q.tip r h).2]; exact lt_of_lt_of_le (by decide : (1:ℤ)<3) (q.inclined h r)

/-- A measurement always has a visible side, including right at
the join. No other site can invent a new discrepancy. -/
theorem view_sides (r : Bool) (le : n < edgeLen j k r) (h : t ∈ Set.Icc a b) (side : Bool) :
    (signal j x k r n t).adjacent side ∧
      (n ≠ 0 → ¬discrepancy (rows (signal j x k r n t)) side) := by
  have := q.fit r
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

/-- What the end cell's outer side can do: nothing is received, nothing is exposed. -/
theorem outer_side (r : Bool) (short : edgeLen j k r < 127) (h : t ∈ Set.Icc a b) :
    ¬receives (rows (signal j x k r (edgeLen j k r) t)) (!r) ∧
    ¬exposed (rows (signal j x k r (edgeLen j k r) t)) (!r) := by
  have L := q.L
  have R := q.R
  have on := q.within r (le_refl (edgeLen j k r))
  have site : tooth k r (edgeLen j k r) = if r then 0 else j.s.Q-1 := by
    cases r <;> simp [tooth,edgeLen]
    omega
  have life := (q.life _ on).live t h
  have quiet := q.quiet t h r short
  have cell : (rows (signal j x k r (edgeLen j k r) t)).center = plate j x t (tooth k r (edgeLen j k r)) := rfl
  have no : ¬receives (rows (signal j x k r (edgeLen j k r) t)) (!r) := by
    rintro ⟨⟨adj,link⟩,run,dir⟩
    apply quiet
    have adj' : (j.readControl (pointAt j x k r (edgeLen j k r)) t).adjacent (!r) = true := adj
    have eq := siteAt (j:=j) (x:=pointAt j x k r (edgeLen j k r)) adj'
    change siblings (j.markAt (pointAt j x k r (edgeLen j k r)) t).toCell
      (markedData ((j.readControl (pointAt j x k r (edgeLen j k r)) t).side (!r)).2).toCell (!r) at link
    change running (markedData ((j.readControl (pointAt j x k r (edgeLen j k r)) t).side (!r)).2).frozen at run
    change points (markedData ((j.readControl (pointAt j x k r (edgeLen j k r)) t).side (!r)).2).frozen (!r) at dir
    rw [eq] at link run dir
    unfold pointAt at link run dir
    rw [site] at link run dir
    exact ⟨link,run,dir⟩
  refine ⟨no,fun e => ?_⟩
  refine ((member_exposed _ (!r) (by rw [cell]; exact life)).mp e).2 ?_
  have name := q.pos t h _ on
  rw [cell]
  have lt : (if r then 0 else j.s.Q-1) < j.s.Q := site ▸ on
  unfold endCell endAddr
  rw [Twelve.index,name,site,Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast lt)]
  cases r
  · change ((j.s.Q-1:ℕ):ℤ) = (j.s.Q:ℤ)-1
    omega
  rfl

/-- The strip of the ladder, its places beyond the end cell being the end cell again. -/
def measured (r : Bool) :
    Seventeen.Patch j.s j.M j.h r (resolve j x k a r) a b where
  f := ⟨fun z => markedData (j.cell z).2,fun z => (j.cell z).2.thawWait⟩
  n := 126
  place i := pointAt j x k r (min i (edgeLen j k r))
  view i := signal j x k r (min i (edgeLen j k r))
  checks i _ := (q.life _ (q.within r (min_le_right _ _))).run
  reads _ _ _ _ _ := rfl
  rule i on u au ub z out := by
    have w := j.physical (atTime j.h u) (pointAt j x k r (min i (edgeLen j k r))) z out
    have live := (q.life _ (q.within r (min_le_right i _))).live u ⟨au,ub⟩
    refine ⟨_,(full_pulse w live).trans (congrArg _ (exposed_other _ _ ?_))⟩
    intro d p
    rcases lt_or_ge i (edgeLen j k r) with c|c
    · rw [min_eq_left c.le] at p
      exact p.2 (q.view_sides r c ⟨au,ub⟩ d).1
    rw [min_eq_right c] at p
    have := q.fit r
    rcases show d=(!r) ∨ d=r by cases r <;> cases d <;> decide with e|e
    · subst d
      exact (q.outer_side r (by omega) ⟨au,ub⟩).2 p.1
    subst d
    have f := (q.fore r (n:=edgeLen j k r-1) (by omega) ⟨au,ub⟩).1
    rw [Nat.sub_add_cancel (by omega)] at f
    exact p.2 f.1
  onlyTip i on u l h := by
    have := q.fit r
    rcases lt_or_ge i (edgeLen j k r) with c|c
    · rw [min_eq_left c.le]
      cases i with
      | zero => exact (q.seed r ⟨l,h⟩).1
      | succ i => exact fun d test => False.elim ((q.view_sides r c ⟨l,h⟩ d).2 (by omega) test)
    rw [min_eq_right c]
    intro d test
    rcases show d=(!r) ∨ d=r by cases r <;> cases d <;> decide with e|e
    · subst d
      exact absurd test.1 (q.outer_side r (by omega) ⟨l,h⟩).2
    subst d
    have f := (q.fore r (n:=edgeLen j k r-1) (by omega) ⟨l,h⟩).1
    rw [Nat.sub_add_cancel (by omega)] at f
    exact absurd f test.1.2.1
  donor i on u l h d hit := by
    have := q.fit r
    rcases lt_or_ge i (edgeLen j k r) with c|c
    · rw [min_eq_left c.le] at hit ⊢
      rcases show d=(!r) ∨ d=r by cases r <;> cases d <;> decide with e|e
      · subst d
        refine ⟨i+1,le_rfl,?_⟩
        rw [min_eq_left (by omega : i+1 ≤ edgeLen j k r)]
        exact (q.rear r c ⟨l,h⟩).2
      subst d
      cases i with
      | zero =>
        have bad := (q.seed r ⟨l,h⟩).2
        exact False.elim (bad.2 (link_facts _ _ _ hit.1.2).1)
      | succ i =>
        refine ⟨i,by omega,?_⟩
        rw [min_eq_left (by omega : i ≤ edgeLen j k r)]
        exact (q.fore r (by omega) ⟨l,h⟩).2
    rw [min_eq_right c] at hit ⊢
    rcases show d=(!r) ∨ d=r by cases r <;> cases d <;> decide with e|e
    · subst d
      exact absurd hit (q.outer_side r (by omega) ⟨l,h⟩).1
    subst d
    have f := (q.fore r (n:=edgeLen j k r-1) (by omega) ⟨l,h⟩).2
    rw [Nat.sub_add_cancel (by omega)] at f
    refine ⟨edgeLen j k r-1,by omega,?_⟩
    rw [min_eq_left (by omega : edgeLen j k r-1 ≤ edgeLen j k r)]
    exact f


/-- Even at the last column the inward pair is real. Its outward face
is not exposed, and it is never asked to move. -/
theorem terminal_side (r : Bool) (l : n ≤ armLen j k r) (h : t ∈ Set.Icc a b) (side : Bool) :
    ¬blindPulse (signal j x k r n t) side ∧
    (n ≠ 0 → ¬discrepancy (rows (signal j x k r n t)) side) := by
  have := q.fit r
  by_cases inner : n < edgeLen j k r
  · obtain ⟨adj,closed⟩ := q.view_sides r inner h side
    exact ⟨fun e => e.2 adj,closed⟩
  have no : ¬exposed (rows (signal j x k r n t)) side := by
    rw [show n = edgeLen j k r by omega]
    rcases show side = (!r) ∨ side = r by cases r <;> cases side <;> decide with e|e
    · rw [e]
      exact (q.outer_side r (by omega) h).2
    rw [e]
    have f := (q.fore r (n:=edgeLen j k r-1) (by omega) h).1
    rw [Nat.sub_add_cancel (by omega)] at f
    exact fun e => e.2.1 f
  exact ⟨fun e => no e.1,fun _ e => no e.1⟩

theorem measured_front (r : Bool) :
    Seventeen.LongFront (q.measured r) (armLen j k r) := by
  have := q.fit r
  refine ⟨by change armLen j k r+1+62 ≤ 126; omega,by omega,fun u l h => ?_,?_⟩
  · change discrepancy (rows (signal j x k r (min 0 (edgeLen j k r)) u)) r
    rw [Nat.zero_min]
    exact (q.seed r ⟨l,h⟩).2
  intro n l u au ub
  change Thirteen.paired (rows (signal j x k r (min (n+1) (edgeLen j k r)) u)) r ∧
    (signal j x k r (min (n+1) (edgeLen j k r)) u).side r =
      j.markAt (pointAt j x k r (min n (edgeLen j k r))) u ∧
    ∀ d, ¬discrepancy (rows (signal j x k r (min (n+1) (edgeLen j k r)) u)) d
  rw [min_eq_left (by omega : n+1 ≤ edgeLen j k r),min_eq_left (by omega : n ≤ edgeLen j k r)]
  exact ⟨(q.fore r (by omega) ⟨au,ub⟩).1,(q.fore r (by omega) ⟨au,ub⟩).2,
    fun d => (q.terminal_side r (by omega) ⟨au,ub⟩ d).2 (by omega)⟩

/-- All interior sibling links satisfy the full frame needed
to observe the rear, in either direction. -/
theorem paired_back (r : Bool) (le : n < edgeLen j k r) (h : t ∈ Set.Icc a b) :
    Matched (signal j x k r n t).center.toCell
      ((signal j x k r n t).side (!r)).toCell (!r) := by
  have := q.fit r
  rw [(q.rear r le h).2]
  have first := q.within r (by omega : n ≤ edgeLen j k r)
  have second := q.within r (by omega : n+1 ≤ edgeLen j k r)
  exact j.open_match ((q.life _ first).live t h) ((q.life _ second).live t h)
    (q.arm r (by omega : n < edgeLen j k r) h).2

/-- Equality of the whole rear-facing port, including the tested depth. -/
theorem facing_rear (r : Bool) (le : n < edgeLen j k r) (h : t ∈ Set.Icc a b) :
    (eye j x k r n t).side (!r) = (eye j x k r (n+1) t).center := by
  have := q.fit r
  have pos := (q.arm r (by omega : n < edgeLen j k r) h).1
  have live := q.life _ (q.within r (by omega : n ≤ edgeLen j k r))
  have run := q.life _ (q.within r (by omega : n+1 ≤ edgeLen j k r))
  have peer : member j.A (Gap15.near j.A (pointAt j x k r n) (!r)) t :=
    pos.symm ▸ run.live t h
  have l : member j.A (pointAt j x k r n) t := live.live t h
  have e := (j.contact_at l peer (live.tests _ h)).2
  rw [pos] at e
  exact e

/-- Every arm member past the first is tested and braced on both sides; the last one
of an arm that reaches the end of the colony is its end cell. -/
theorem arm_braced (r : Bool) (le : n < edgeLen j k r) (h : t ∈ Set.Icc a b) :
    member j.A (pointAt j x k r (n+1)) t ∧ guard j.A.M j.A.h (pointAt j x k r (n+1)) t true ∧
      Seventeen.braced (neighborsAt j.A (pointAt j x k r (n+1)) t) := by
  have on := q.within r (by omega : n+1 ≤ edgeLen j k r)
  have near₀ := q.within r (by omega : n ≤ edgeLen j k r)
  have run := q.life _ on
  obtain ⟨eq,link⟩ := q.arm (n:=n) r le h
  have back : Gap15.near j.A (pointAt j x k r (n+1)) (!(!r)) = pointAt j x k r n := by
    have z := Gap15.back_site j.A (pointAt j x k r n) (!r)
    rw [eq] at z
    exact z
  have test := run.tests t h
  refine ⟨run.live t h,test,braced_of_links j.ground test ?_⟩
  intro side
  by_cases way : side = !r
  · rw [way]
    rcases Nat.lt_or_ge (n+1) (edgeLen j k r) with more|last
    · obtain ⟨eq₁,link₁⟩ := q.arm (n:=n+1) r more h
      have far := q.within r (by omega : n+2 ≤ edgeLen j k r)
      refine .inl ⟨?_,by rw [eq₁]; exact (q.life _ far).live t h⟩
      unfold Gap15.neighborsAt
      rw [eq₁]
      exact link₁
    · right
      have id₀ := q.pos t h _ on
      have left := q.L
      have right := q.R
      change index (plate j x t (tooth k r (n+1))).toHead = endAddr j.s (!r)
      rw [index,id₀,Int.emod_eq_of_lt (by omega) (by exact_mod_cast on)]
      unfold edgeLen at last le
      cases r <;> simp only [tooth,endAddr,Bool.not_true,Bool.not_false,ite_true,
        Bool.false_eq_true,ite_false] at last le ⊢ <;> omega
  have way' : side = !(!r) := by cases side <;> cases r <;> simp_all
  rw [way']
  refine .inl ⟨?_,by rw [back]; exact (q.life _ near₀).live t h⟩
  unfold Gap15.neighborsAt
  rw [back]
  exact Thirteen.swap _ _ _ link

/-- From the second upper period on, no such arm member announces its own death. -/
theorem arm_awake (r : Bool) (le : n < edgeLen j k r) (late : a+2*j.s.high ≤ t) (stop : t ≤ b) :
    (j.A.F (j.A.h (pointAt j x k r (n+1)) t)).dying.self = false :=
  awake_of_braced (actualLives j) j.ground
    (fun _ lo hi => q.arm_braced r le ⟨lo,hi.trans stop⟩) late le_rfl

/-- Each additional pair of high dwells raises the proven lower
bound on the real depth field by one along the paired arm. -/
theorem charged_depth (r : Bool) (space : n+l ≤ edgeLen j k r) (cap : l ≤ 42)
    (late : a+2*j.s.high+(l:Time)*(2*j.s.high) ≤ t) (stop : t ≤ b) :
    l < (((eye j x k r n t).center.2.depth (!r)).val) := by
  have := q.fit r
  induction l generalizing n t with
  | zero => exact ((eye j x k r n t).center.2.depth (!r)).property.1
  | succ l ih =>
    let m := a+2*j.s.high+(l:Time)*(2*j.s.high)
    have paid : m + 2*j.s.high ≤ t := by
      simpa only [m,Nat.cast_succ,add_mul,one_mul,← add_assoc] using late
    have am : a ≤ m := le_self_add.trans le_self_add
    have on := q.within r (by omega : n ≤ edgeLen j k r)
    have run := (q.life _ on).during am (le_self_add.trans paid) stop
    obtain ⟨u,au,ut,_,out⟩ := run.latest paid
    have time : u ∈ Set.Icc a b := ⟨am.trans au,ut.le.trans stop⟩
    have w := j.physical (atTime j.h u) (pointAt j x k r n) _ out
    have live : (j.cell (j.A.h (Seventeen.baseAt j.A x (tooth k r n)) t)).2.kind = .member :=
      run.live t ⟨le_self_add.trans paid,le_rfl⟩
    change l+1 < ((j.cell (j.A.h (Seventeen.baseAt j.A x (tooth k r n)) t)).2.repair.depth (!r)).val
    refine lt_of_lt_of_le ?_ (w.atLeast (by rw [live]; decide) (!r))
    have rear := q.facing_rear r (by omega : n < edgeLen j k r) time
    have paid' := ih (n:=n+1) (by omega) (by omega) au time.2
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
  have := q.fit r
  have end₀ : t ≤ b := le_self_add.trans z
  have room : a+j.s.high ≤ a+44*j.s.high := by
    exact add_le_add_right (by simpa using (mul_le_mul_of_nonneg_right (by norm_num : (1:Time) ≤ 44) (zero_le : 0 ≤ j.s.high))) _
  have late : a+44*j.s.high+2*j.s.high ≤ t := by
    rw [add_assoc,← add_mul]; norm_num; exact l
  have after : a+44*j.s.high ≤ t := le_self_add.trans late
  have life := q.life _ (q.within r (by omega : 0 ≤ edgeLen j k r))
  have good := paid_tip life (fun _ h => q.exposed_tip r h) (room.trans after) z
  refine ⟨good,?_,q.charged_depth (n:=0) (l:=21) r (by omega) (by decide)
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
    ⟨(q.rear r (by omega) point).1,fun _ => (q.paired_back r (by omega) point).that.1⟩
    (q.charged_depth (n:=0) (l:=21) r (by omega) (by decide) ((le_of_eq (by push_cast; ring)).trans h) point.2)

/-- Both reads needed by the trigger occur on any
actual disputed pair with 44 prior and 266 following high dwells. -/
theorem supported_tip (r : Bool) (l : a+46*j.s.high ≤ t) (z : t+266*j.s.high ≤ b) :
    Control.Gate.witness (eye j x k r 0 t) r := by
  have when₀ : t ∈ Set.Icc a b := ⟨le_self_add.trans l,le_self_add.trans z⟩
  have p := q.public_tip r l z
  have far := q.public_tip (!r) l z
  have peer := q.life _ (q.within (!r) (n:=0) (Nat.zero_le _))
  have here := q.life _ (q.within r (n:=0) (Nat.zero_le _))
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

theorem earlier_sign (r : Bool) (l : n ≤ armLen j k r)
    (when₀ : rankL j a n ≤ t) (z : t ≤ b) :
    let m := (signal j x k r n t).center
    (points m.frozen r ∧ m.raise = resolve j x k a r) ∧
      Fourteen.height m.frozen = n+1 := by
  have := q.fit r
  have h := long_arrival (q.measured_front r) _ l t when₀ z
  change carries r (resolve j x k a r) n (label _ (j.h (pointAt j x k r (min n (edgeLen j k r))) t)) at h
  rw [min_eq_left (by omega : n ≤ edgeLen j k r)] at h
  exact h

/-- In the two visible lanes there are no blind signals. -/
theorem emitter (r : Bool) (l : n ≤ armLen j k r) (z : t ∈ Set.Icc a b) :
    freezeStep (eye j x k r n t) = propped (lackSide (eye j x k r n t)) (emit (signal j x k r n t)
      (eye j x k r n t).center.2.thawWait) := by
  have := q.fit r
  rw [freezeStep,pinWrite_eq]
  refine congrArg _ ?_
  exact exposed_other _ _ fun d => (q.terminal_side r l z d).1

/-- A previously authorized origin remains in the same direction
with the same sign after the actual blind-signal priority test. -/
theorem trigger (r : Bool) (v : Ten.Input Control.Gate.Timer)
    (l : rankL j a 0 ≤ t) (z : t+266*j.s.high ≤ b) :
    Control.Gate.eligible (eye j x k r 0 t) v := by
  have := q.fit r
  have time : t ∈ Set.Icc a b := ⟨(le_self_add.trans Long.rank_after).trans l,le_self_add.trans z⟩
  have now := q.earlier_sign r (Nat.zero_le _) l time.2
  have see := q.seed r time
  have life := q.life _ (q.within r (by omega : 0 ≤ edgeLen j k r))
  have again : freezeStep (eye j x k r 0 t) = freshPulse r (resolve j x k a r) := by
    rw [q.emitter r (Nat.zero_le _) time,Seventeen.starts _ _ see.1 see.2,propped_ne]
    cases r <;> simp [freshPulse,mark,sign]
  refine ⟨life.live t time,?_,?_,r,now.1.1,.inl ⟨now.2,?_,q.supported_tip r (Long.rank_after.trans l) z⟩⟩
  · rw [again]
    apply pin_equal now.1.1
    · cases r <;> norm_num [freshPulse,points,mark,sign]
    · rw [now.2]
      cases r <;> norm_num [freshPulse,Fourteen.height,mark,sign]
  · rw [again]
    exact now.1.2
  exact now.1.2.trans (see.1 r see.2).2.symm

theorem transmits (r : Bool) (l : n+1 ≤ armLen j k r) (late : longSweep j.M a 41 ≤ t) (z : t ≤ b)
    (dir : Bool) (e : receives (rows (signal j x k r (n+1) t)) dir) :
    dir = r ∨ 62 < Fourteen.height ((signal j x k r (n+1) t).side dir).frozen := by
  have := q.fit r
  have h := long_transmissible (p:=q.measured r) (i:=n+1) (by change n+1+1+62 ≤ 126; omega) late z dir
  change receives (rows (signal j x k r (min (n+1) (edgeLen j k r)) t)) dir →
    dir = r ∨ 62 < Fourteen.height ((signal j x k r (min (n+1) (edgeLen j k r)) t).side dir).frozen at h
  rw [min_eq_left (by omega : n+1 ≤ edgeLen j k r)] at h
  exact h e

/-- Every following position can read the actual positive timer from
its completed predecessor when the other signals have settled. -/
theorem relay (r : Bool) (l : n+1 ≤ armLen j k r)
    (v : Ten.Input Control.Gate.Timer) (armed : 0 < (v.side r).val)
    (late : rankL j a (n+1) ≤ t) (z : t ≤ b) :
    Control.Gate.eligible (eye j x k r (n+1) t) v := by
  have := q.fit r
  have old : rankL j a n ≤ t := by rw [Long.rank_succ] at late; exact le_self_add.trans late
  have time : t ∈ Set.Icc a b := ⟨(le_self_add.trans Long.rank_after).trans old,z⟩
  have now := q.earlier_sign r l late z
  have prev := q.earlier_sign r (by omega : n ≤ armLen j k r) old z
  have edge := q.fore r (by omega : n < edgeLen j k r) time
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
    (q.transmits r l (le_self_add.trans (show longPin j.M a n ≤ t from old)) z d e).imp_right
      fun far => lt_of_le_of_lt (by rw [edge.2]; exact prev.2.le.trans (by omega)) far
  have again := (q.emitter r l time).trans ((congrArg _ (Seventeen.forward _ _
    (fun d => (q.terminal_side r l time d).2 (by omega)) from₀ way)).trans
      (propped_ne _ (send_ne _ from₀.2.2)))
  have msg := directed _ _ from₀.2.1 from₀.2.2
  have mag : Fourteen.height ((signal j x k r (n+1) t).side r).frozen = n+1 := by
    rw [edge.2];exact prev.2
  have sig : ((signal j x k r (n+1) t).side r).raise = resolve j x k a r := by
    rw [edge.2];exact prev.1.2
  have live := q.life _ (q.within r (by omega : n+1 ≤ edgeLen j k r))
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
theorem begins (r : Bool) (l : n ≤ armLen j k r) (flow : followsMeter j v)
    (after : rankL j a n ≤ t) (paid : t+266*j.s.high ≤ b) :
    authorizes j x k r n t v := by
  have := q.fit r
  induction n generalizing t with
  | zero => exact q.trigger r _ after paid
  | succ n ih =>
    have end₀ : t ≤ b := le_self_add.trans paid
    have early : a ≤ rankL j a n := le_self_add.trans Long.rank_after
    rw [Long.rank_succ] at after
    have on := q.within r (by omega : n ≤ edgeLen j k r)
    have run := (q.life _ on).during early (le_self_add.trans after) end₀
    obtain ⟨u,au,ut,_,out⟩ := run.latest after
    have prev := ih (by omega) au ((add_le_add_left ut.le _).trans paid)
    have time : u ∈ Set.Icc a b := ⟨early.trans au,ut.le.trans end₀⟩
    have eq := flow (pointAt j x k r n) u _ out
      (run.live u ⟨au,ut.le⟩) (run.live t ⟨le_self_add.trans after,le_rfl⟩)
      (fun d => (q.view_sides r (by omega : n < edgeLen j k r) time d).1)
    have nonzero : 0 < (v (j.h (pointAt j x k r n) t)).val := by
      change 0 < (v (j.A.h (Seventeen.baseAt j.A x (tooth k r n)) t)).val
      rw [eq]
      unfold authorizes eye at prev
      simp only [Control.Gate.clock,Control.Gate.charge,prev,decide_true,ite_true]
      unfold Control.Gate.limit
      omega
    refine q.relay r l _ ?_ (Long.rank_succ.trans_le after) end₀
    have pos := (q.arm r (by omega : n < edgeLen j k r) time).1
    have rev := j.opposite_pitch (pointAt j x k r n) (!r)
    rw [pos,Bool.not_not] at rev
    change 0 < (v (j.h (Gap15.near j.A (pointAt j x k r (n+1)) r) t)).val
    rwa [rev]

omit q in
/-- The only read of a neighbouring timer in eligibility is on the receiving
port. The other port need not see a cell. -/
theorem from_slot {w : Time} {z : ℤ}
    (good : Control.Gate.eligible (j.readControl z w) (slot j (storedMeter j) z w)) :
    Control.Gate.eligible (j.readControl z w) (Control.slots (j.readControl z w)) := by
  obtain ⟨live,fixd,sgn,v,mark,why⟩ := good
  refine ⟨live,fixd,sgn,v,mark,?_⟩
  rcases why with reason|⟨got,hl,hr,paid⟩
  · exact .inl reason
  · refine .inr ⟨got,hl,hr,?_⟩
    have adj : (j.readControl z w).adjacent v = true := got.1.1
    change 0 < (Control.meter ((j.readControl z w).side v).2).val
    rw [siteAt adj]
    exact paid

/-- Every successful opposite delivery gives an eligible timer that
saturates by the charged date, including an arbitrary first partial call. -/
theorem saturated (r : Bool) (l : n ≤ armLen j k r)
    (after : a+3070*j.s.high ≤ t) (paid : t+266*j.s.high ≤ b) :
    (storedMeter j (j.h (pointAt j x k r n) t)).val = Control.Gate.limit := by
  have := q.fit r
  have paid₀ := (Long.short_arms (j:=j) (n:=n) (by omega)).trans after
  have early : a ≤ rankL j a n := le_self_add.trans Long.rank_after
  have end₀ : t ≤ b := le_self_add.trans paid
  have on := q.within r (by omega : n ≤ edgeLen j k r)
  have run : MemberRun j.A (pointAt j x k r n) (rankL j a n) t :=
    (q.life _ on).during early (le_self_add.trans paid₀) end₀
  let debt := fun z => if (j.cell z).2.kind = .member then 128-(storedMeter j z).val else 0
  have paidStep : Fourteen.acts j.M j.h (pointAt j x k r n) (rankL j a n) t debt := by
    intro u z l₀ r₀ fz
    have w := q.begins r l (meter_dense j) l₀ ((add_le_add_left r₀ _).trans paid)
    have start : (j.cell (j.h (pointAt j x k r n) u)).2.kind = .member :=
      run.live u ⟨l₀,r₀⟩
    by_cases live : (j.cell z).2.kind = .member
    · have write := Control.meter_write (j.physical (atTime j.h u) (pointAt j x k r n) z fz) live
      have shift : storedMeter j z = Control.syncClock (j.readControl (pointAt j x k r n) u) := write
      have real := from_slot w
      have e : (storedMeter j z).val = min 128 ((storedMeter j (j.h (pointAt j x k r n) u)).val + 1) := by
        rw [shift,Control.syncClock,Control.Gate.clock,decide_eq_true real]
        rfl
      simp only [debt,start,live,ite_true,e]
      omega
    exact Or.inl (ite_eq_right live)
  have l0 := Fourteen.ready run.run (N:=128) (work:=debt)
    (fun z => by unfold debt;split <;> omega) paidStep (by rw [tau];norm_num;exact paid₀)
  have live : (j.cell (j.A.h (pointAt j x k r n) t)).2.kind = .member :=
    run.live t ⟨run.first,le_rfl⟩
  simp only [debt,live,ite_true] at l0
  change (storedMeter j (j.A.h (pointAt j x k r n) t)).val = 128
  have cap : (storedMeter j (j.A.h (pointAt j x k r n) t)).val < 129 :=
    (storedMeter j _).isLt
  omega

/-- The actuator and the far rear are both charged. This preserves
the exact existing first minimum date. -/
theorem actuator_ready (r : Bool) (l : n < armLen j k r)
    (after : a+3075*j.s.high ≤ t) (paid : t+266*j.s.high ≤ b) :
    Control.Gate.ready (eye j x k r n t) (slot j (storedMeter j) (pointAt j x k r n) t) := by
  have := q.fit r
  have now : a+3070*j.s.high ≤ t := le_trans (by gcongr;norm_num) after
  have late : rankL j a n ≤ t := le_self_add.trans ((Long.short_arms (by omega : n ≤ 62)).trans now)
  have range : t ∈ Set.Icc a b := ⟨le_self_add.trans now,le_self_add.trans paid⟩
  refine ⟨q.begins r l.le (meter_dense j) late paid,q.saturated r l.le now paid,r,
    (q.earlier_sign r l.le late range.2).1.1,?_⟩
  have e := (q.arm r (by omega : n < edgeLen j k r) range).1
  change (storedMeter j (j.h (Gap15.near j.A (pointAt j x k r n) (!r)) t)).val = _
  rw [e]
  exact q.saturated r l now paid

/-- In a surviving disagreement the gate authorizes every required
minimum-height move, including at the farthest used site. -/
theorem actuator (r : Bool) (l : n < armLen j k r)
    (after : a+3075*j.s.high ≤ t) (paid : t+266*j.s.high ≤ b) :
    Control.permitted (eye j x k r n t) := by
  have := q.fit r
  have range : t ∈ Set.Icc a b := ⟨le_self_add.trans after,le_self_add.trans paid⟩
  have adj : ∀ w, (eye j x k r n t).adjacent w = true :=
    fun w => (q.view_sides r (by omega : n < edgeLen j k r) range w).1
  unfold Control.permitted eye
  rw [slot_eq (j:=j) (x:=pointAt j x k r n) (u:=t) adj]
  exact q.actuator_ready r l after paid

/-- A true marked arm has the controller's requested sign at
each of its first 63 positions once the old marks have expired. -/
theorem marked_at (r : Bool) (le : n ≤ armLen j k r) (late : a+3075*j.s.high ≤ t) (stop : t ≤ b) :
    let z := (signal j x k r n t).center
    points z.frozen r ∧ z.raise = resolve j x k a r := by
  have := q.fit r
  have due : longPin j.M a n ≤ t :=
    le_self_add.trans ((Long.short_arms (j:=j) (a:=a) (n:=n) (by omega)).trans (le_trans (by gcongr; norm_num) late))
  exact (q.earlier_sign r le due stop).1

/-- Watch-depth has seen its actual neighboring member, even if
both neighboring counters started from their damaged minima. -/
theorem back_depth (r : Bool) (le : n < edgeLen j k r)
    (late : a+4*j.s.high ≤ t) (stop : t ≤ b) :
    1 < ((j.readControl (pointAt j x k r n) t).center.2.depth (!r)).val := by
  have := q.fit r
  have on := q.within r (by omega : n ≤ edgeLen j k r)
  have late' : a+2*j.s.high+2*j.s.high ≤ t := by
    rw [add_assoc,← add_mul]
    norm_num
    exact late
  have run := (q.life _ on).during le_self_add (le_self_add.trans late') stop
  obtain ⟨u,au,ut,_,out⟩ := run.latest late'
  have time : u ∈ Set.Icc a b := ⟨le_self_add.trans au,ut.le.trans stop⟩
  have awake := q.arm_awake r le au (ut.le.trans stop)
  have w := j.physical (atTime j.h u) (pointAt j x k r n) _ out
  have live : (j.cell (j.A.h (Seventeen.baseAt j.A x (tooth k r n)) t)).2.kind = .member :=
    run.live t ⟨le_self_add.trans late',le_rfl⟩
  change 1 < ((j.cell (j.A.h (Seventeen.baseAt j.A x (tooth k r n)) t)).2.repair.depth (!r)).val
  refine lt_of_lt_of_le ?_ (w.atLeast (by rw [live]; decide) (!r))
  refine depth_recovers _ _ ⟨⟨(q.rear r le time).1,not_end (q.paired_back r le time)⟩,?_⟩
  have next := q.within r (by omega : n+1 ≤ edgeLen j k r)
  have eq := (q.arm (n:=n) r le time).1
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
theorem pitch (r : Bool) (le : n < edgeLen j k r) (h : t ∈ Set.Icc a b) :
    let z := signal j x k r n t
    let v := up j x k a r t
    (v (n+1) = v n + 1 ∨ v n = v (n+1)+1) ∧
    ∀ d, jump d z.center.toCell (z.side (!r)).toCell =
      signed d (axis (plate j x t (tooth k r (n+1)))) -
      signed d (axis (plate j x t (tooth k r n))) := by
  have := q.fit r
  have left := q.within r (by omega : n ≤ edgeLen j k r)
  have right := q.within r (by omega : n+1 ≤ edgeLen j k r)
  have paired := (q.arm r (by omega : n < edgeLen j k r) h).2
  have budget := age_span (sibling_offset paired) (q.low _ h _ left) (q.low _ h _ right)
  have m : Matched (plate j x t (tooth k r n)) (plate j x t (tooth k r (n+1))) (!r) :=
    j.open_match ((q.life _ left).live t h) ((q.life _ right).live t h) paired
  have range := q.range
  constructor
  · have dist := joined_heightOn (s:=j.s) m (represents_self _) (represents_self _)
      (by omega) (by omega) paired
    simp only [up,signed,axis]
    split <;> omega
  intro d
  rw [(q.rear r (by omega : n < edgeLen j k r) h).2]
  change jump d (plate j x t (tooth k r n)) (plate j x t (tooth k r (n+1))) = _
  exact jump_liftOn (s:=j.s) (represents_self _) (represents_self _) (by omega) (by omega)

/-- Both physical arms have the unit slopes of the §17.2
local correction argument. -/
theorem incline (r : Bool) (h : t ∈ Set.Icc a b) :
    slope (up j x k a r t) (armLen j k r) :=
  fun _ le => (q.pitch r (by have := q.fit r; omega) h).1

/-- A predecessor inside the shoulder has the reverse height difference. -/
theorem forward_pitch (r : Bool) (le : n < edgeLen j k r) (h : t ∈ Set.Icc a b) :
    let z := signal j x k r (n+1) t
    let v := up j x k a r t
    jump (resolve j x k a r) z.center.toCell (z.side r).toCell = v n - v (n+1) := by
  have := q.fit r
  have left := q.within r (by omega : n ≤ edgeLen j k r)
  have right := q.within r (by omega : n+1 ≤ edgeLen j k r)
  have paired := (q.arm r (by omega : n < edgeLen j k r) h).2
  have budget := age_span (sibling_offset paired) (q.low _ h _ left) (q.low _ h _ right)
  have range := q.range
  dsimp only
  rw [(q.fore r (by omega : n < edgeLen j k r) h).2]
  change jump _ (plate j x t (tooth k r (n+1))) (plate j x t (tooth k r n)) = _
  exact jump_liftOn (s:=j.s) (represents_self _) (represents_self _) (by omega) (by omega)

/-- At any actual service read yielding a height minimum,
the forward side supplies both a positive height difference
and the remaining mark or the genuine strict discrepancy. -/
theorem fore_ready (r : Bool) (le : n < armLen j k r)
    (late : a+3075*j.s.high ≤ t) (stop : t ≤ b)
    (ready : Seventeen.fits (up j x k a r t) n) :
    let z := signal j x k r n t
    Matched z.center.toCell (z.side r).toCell r ∧
    0 < jump z.center.raise z.center.toCell (z.side r).toCell ∧
    (1 < jump z.center.raise z.center.toCell (z.side r).toCell ∨ agreesAt z.center (z.side r)) := by
  have := q.fit r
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
    rw [q.forward_pitch r (by omega : n < edgeLen j k r) h]
    obtain ⟨_,above⟩ := ready
    have higher : up j x k a r t (n+1) < up j x k a r t n := by simpa using above
    refine ⟨?_,sub_pos.mpr higher,Or.inr ?_⟩
    · have pair := Seventeen.reversed (q.paired_back r (by omega : n < edgeLen j k r) h)
      rw [Bool.not_not,(q.rear r (by omega : n < edgeLen j k r) h).2] at pair
      rw [(q.fore r (by omega : n < edgeLen j k r) h).2]
      exact pair
    rw [(q.fore r (by omega : n < edgeLen j k r) h).2]
    have marked := q.marked_at r (by omega : n ≤ armLen j k r) late stop
    refine ⟨?_,marked.2.trans (q.marked_at r le.le late stop).2.symm⟩
    change ((signal j x k r n t).center.frozen.val) ≠ 0
    have p := marked.1
    unfold points at p
    split at p <;> omega

/-- No abstract fairness or precomputed clock action is needed
at a strict minimum on either surviving arm. -/
theorem minimum_acts (r : Bool) (le : n < armLen j k r)
    (late : a+3075*j.s.high ≤ t) (stop : t ≤ b)
    (ready : Seventeen.fits (up j x k a r t) n) :
    moves (signal j x k r n t) (j.readControl (pointAt j x k r n) t).center.2.depth := by
  have := q.fit r
  have h : t ∈ Set.Icc a b := ⟨le_self_add.trans late,stop⟩
  have mr := q.marked_at r le.le late stop
  have ms := q.marked_at r (n:=n+1) le late stop
  obtain ⟨front,z,l⟩ := q.fore_ready r le late stop ready
  have lag : a+4*j.s.high ≤ t :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans late
  refine ⟨r,mr.1,?_,q.back_depth r (by omega) lag stop,?_,?_,?_,z,l⟩
  · rw [(q.rear r (by omega : n < edgeLen j k r) h).2]
    exact ms.1
  · intro w
    refine ⟨(q.view_sides r (by omega : n < edgeLen j k r) h w).1,?_⟩
    rcases show w = r ∨ w = (!r) by cases w <;> cases r <;> decide with e|e
    · rw [e]; exact front
    · rw [e]; exact q.paired_back r (by omega) h
  · rw [(q.rear r (by omega : n < edgeLen j k r) h).2]
    refine ⟨?_,ms.2.trans mr.2.symm⟩
    change (signal j x k r (n+1) t).center.frozen.val ≠ 0
    have p := ms.1
    unfold points at p
    split at p <;> omega
  · rw [mr.2]
    have slope := q.incline r h n le
    rw [(q.pitch r (by omega : n < edgeLen j k r) h).2]
    change up j x k a r t (n+1) - up j x k a r t n = 1
    have := ready.1
    omega

/-- Exact integer-height output of one real write. There is no
remaining March term once the existing mark is visible. -/
theorem produced (r : Bool) (le : n ≤ armLen j k r) (late : a+3075*j.s.high ≤ u)
    (time : u ≤ t) (stop : t ≤ b)
    (op : producedAt j.A (pointAt j x k r n) u t) :
    let active := moves (signal j x k r n u) (j.readControl (pointAt j x k r n) u).center.2.depth ∧
      Control.permitted (j.readControl (pointAt j x k r n) u)
    (active → up j x k a r t n = up j x k a r u n+2) ∧
    (¬active → up j x k a r t n = up j x k a r u n) := by
  have := q.fit r
  let y := pointAt j x k r n
  have w := j.physical (atTime j.h u) y _ op
  have l : a ≤ u := le_self_add.trans late
  have first : u ∈ Set.Icc a b := ⟨l,time.trans stop⟩
  have last : t ∈ Set.Icc a b := ⟨l.trans time,stop⟩
  have on := q.within r (by omega : n ≤ edgeLen j k r)
  have run := q.life _ on
  have exposed := q.marked_at r le late first.2
  have lock : (signal j x k r n u).center.frozen.val ≠ 0 := by
    have := exposed.1
    unfold points at this
    split at this <;> omega
  have eq : (plate j x t (tooth k r n)).age = Control.rephase (j.readControl y u) :=
    frozen_age w (run.live u first) (run.live t last) lock
  rw [Control.rephase,split_updateS] at eq
  change (plate j x t (tooth k r n)).age =
    if moves (signal j x k r n u) (j.readControl y u).center.2.depth ∧ Control.permitted (j.readControl y u) then
      adjust (plate j x u (tooth k r n)).age (sign (signal j x k r n u).center.raise)
    else (plate j x u (tooth k r n)).age at eq
  dsimp only
  unfold up
  rw [q.placed _ on last,q.placed _ on first]
  constructor
  · intro active
    rw [ite_eq_left active,exposed.2] at eq
    have jump := age_move q.range (q.low u first _ on) (q.low t last _ on) _ eq
    cases e : resolve j x k a r <;> rw [e] at jump <;> simp [signed,sign] at jump ⊢ <;> omega
  intro off
  rw [ite_eq_right off] at eq
  rw [eq]

/-- An actual observation in a correction arm cannot have
fallen, once the last stale write has cleared. -/
theorem grows (r : Bool) (le : n ≤ armLen j k r)
    (settled : a+3075*j.s.high+j.s.high ≤ u) (first : u ≤ t) (last : t ≤ b) :
    up j x k a r u n ≤ up j x k a r t n := by
  have := q.fit r
  let y := pointAt j x k r n
  have on := q.within r (by omega : n ≤ edgeLen j k r)
  have start : a ≤ u := le_self_add.trans (le_self_add.trans settled)
  have run := (q.life _ on).during start first last
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite y y run.first
  have same (s w : Time) (eq : j.A.h y s = j.A.h y w) :
      up j x k a r s n = up j x k a r w n := by
    have h := congrArg (fun z => (j.A.F z).toCell) eq
    change plate j x s (tooth k r n) = plate j x w (tooth k r n) at h
    rw [up,up,h]
  have all (m : ℕ) (lim : m ≤ g.n) :
      up j x k a r u n ≤ up j x k a r (g.date m) n := by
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
    let far := up j x k a r u (armLen j k r)
    ∀ i : ℕ, i ≤ armLen j k r → min (far - armLen j k r + m) (far + armLen j k r - i) ≤ up j x k a r t i := by
  have := q.fit r
  have start : a ≤ u := le_self_add.trans (le_self_add.trans settled)
  dsimp only
  induction m generalizing t with
  | zero =>
    have last : t ≤ b := le_self_add.trans tail
    have ut : u ≤ t := le_self_add.trans done
    have f := q.grows r (n:=armLen j k r) le_rfl settled ut last
    intro i il
    have z := floor_height (q.incline r ⟨start.trans ut,last⟩) il
    omega
  | succ m ih =>
    have last : t ≤ b := le_self_add.trans tail
    intro i il
    have ut : u ≤ t := le_self_add.trans done
    have far := q.grows r (n:=armLen j k r) le_rfl settled ut last
    by_cases top : i=armLen j k r
    · subst i; omega
    have ir : i < armLen j k r := by omega
    have advance : reachTick j u m + 2*j.s.high ≤ t := by
      simpa only [reachTick,Nat.cast_succ,add_mul,one_mul,←add_assoc] using done
    have next : u ≤ reachTick j u m := le_self_add
    have line := q.life _ (q.within r (by omega : i ≤ edgeLen j k r))
    have run := line.during (start.trans next) (le_self_add.trans advance) last
    obtain ⟨w,go,before,_,op⟩ := run.latest advance
    have paid := (add_le_add_left before.le _).trans tail
    have low := ih go paid
    have ow := next.trans go
    have later : a+3075*j.s.high ≤ w := (le_self_add.trans settled).trans ow
    have eq := q.produced r il later before.le last op
    have law := q.grows r il (settled.trans ow) before.le last
    by_contra! breach
    have short : up j x k a r w i < min
        (up j x k a r u (armLen j k r)-armLen j k r+(m:ℤ)+1) (up j x k a r u (armLen j k r)+armLen j k r-i) := by omega
    have fit := obligatedS (q.incline r ⟨start.trans ow,before.le.trans last⟩) ir low short
    have act := eq.1 ⟨q.minimum_acts r ir later (before.le.trans last) fit,
      q.actuator r ir later paid⟩
    have := low i il
    omega

/-- A 124-step correction budget after stabilization forces
the low signed end to its full cap from the paid anchor at
any selected date with enough subsequent opportunity. -/
theorem raised (r : Bool) (settled : a+3075*j.s.high+j.s.high ≤ u)
    (last : u+248*j.s.high+266*j.s.high ≤ b) :
    up j x k a r u (armLen j k r) + armLen j k r ≤ up j x k a r b 0 := by
  have := q.fit r
  have fit : reachTick j u (2*armLen j k r) ≤ u+248*j.s.high := by
    have few : ((2*armLen j k r:ℕ):Time) ≤ 124 := by exact_mod_cast (by omega : 2*armLen j k r ≤ 124)
    rw [reachTick]
    calc
      _ ≤ u+124*(2*j.s.high) := by gcongr
      _ = _ := by ring
  have h := q.floor_at r settled (2*armLen j k r) fit last 0 (Nat.zero_le _)
  have keep := q.grows r (n:=0) (Nat.zero_le _)
    (settled.trans (le_self_add : u ≤ u+248*j.s.high)) (le_self_add.trans last) le_rfl
  omega

theorem cannot_fit (settled : a+3075*j.s.high+j.s.high ≤ u)
    (last : u+248*j.s.high+266*j.s.high ≤ b) :
    up j x k a true u (armLen j k true) + up j x k a false u (armLen j k false) <
      -((armLen j k true:ℤ)+armLen j k false+1) := by
  have l := q.raised true settled last
  have r := q.raised false settled last
  have full : b ∈ Set.Icc a b := ⟨le_self_add.trans q.span,le_rfl⟩
  have gap := q.separate full
  have h := q.stable full
  dsimp only at h gap
  have end₀ : up j x k a true b 0 + up j x k a false b 0 ≤ -3 := by
    by_cases c : axis (plate j x a k) < axis (plate j x a (k+1)) <;>
      simp [up,signed,resolve,c,tooth] <;> omega
  omega

/-- A pair that stays open has the two arm ends further apart in height than the pitches between them. -/
theorem sample :
    let u := a+3076*j.s.high
    ((armLen j k true+armLen j k false+1:ℕ):ℤ) <
      |axis (plate j x u (k-armLen j k true))-axis (plate j x u (k+1+armLen j k false))| := by
  have now := q.cannot_fit (u:=a+3076*j.s.high) (le_of_eq (by ring))
    (le_trans (le_of_eq (by ring)) q.span)
  dsimp only
  rw [abs_eq_max_neg]
  by_cases e : axis (plate j x a k) < axis (plate j x a (k+1)) <;>
    simp [up,signed,resolve,e,tooth] at now <;> omega

end Shore
end
end Gacs.Paper.Frontier.Stage.Chain
#print axioms Gacs.Paper.Frontier.Stage.Chain.Shore.sample
