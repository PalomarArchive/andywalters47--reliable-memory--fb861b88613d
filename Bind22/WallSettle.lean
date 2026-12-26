module

public import Bind22.WallPart

/-! A part [P,Q) of an end opening settles: a refill is tied through to an end of the part as long as it lives, it is not
lost before 255 dwells, and a member open on the left has a deep row on its right. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen Support
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g o s t u v w z E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s} {dir : Bool}

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (clear : e.nearClear r) (seen : e.heldFlanks r c (dusk55 j v)) (Td : T ≤ dusk55 j v)
  (clean : j.Swept e.y r (eve_w j v) T)
  (calm : ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ T → ∀ h : e.Refill v k a t w, h.unforged)
  (gd : dawn j v+j.s.high ≤ g)
  (old : ∀ k t w, r.L ≤ k → k < r.R → g < w → w ≤ T → e.original v k w →
    PhysicalRead j.A (Seventeen.baseAt j.A e.y k) t w → ¬e.centreOrder k t)
  (lends : j.Lends)
  {P Q : ℕ} {s₀ : Time} {z₁ : ℝ} {D : ℤ → ℝ → ℝ → Prop} {Ev : Finset ℝ}
  (V : Front.World (P:ℤ) (Q:ℤ) (j.s.high:ℝ) (s₀:ℝ) z₁ e.WMem_w e.WTie_w D Ev)
  (sub : ∀ {y t w}, D y t w → e.CentreLost r v T g y t w) (QB : Q ≤ j.s.Q) (thin : Q ≤ P+21) (gs₀ : g ≤ s₀)
include q f init big clear seen Td clean calm gd old lends V sub QB thin gs₀

/-- A member of the part away at o is tied through to one end of the part as long as it lives. -/
theorem Urgent.part_newborn_w (Pk : P ≤ k) (kQ : k < Q) (go : s₀+133*j.s.high ≤ o) (oy : o ≤ s) (sE : s ≤ E)
    (top : (E:ℝ) ≤ z₁) (ET : E+40*j.s.high ≤ T) (gone : ¬member j.A (Seventeen.baseAt j.A e.y k) o)
    (stay : ∀ z ∈ Set.Icc s E, member j.A (Seventeen.baseAt j.A e.y k) z) :
    (∀ z ∈ Set.Icc s E, Front.right e.WTie_w Q k (z:ℝ)) ∨ ∀ z ∈ Set.Icc s E, Front.left e.WTie_w P k (z:ℝ) := by
  have on : k < j.s.Q := by omega
  have gd₀ := gd.trans gs₀
  have ET' : E ≤ T := le_self_add.trans ET
  have Ed := ET'.trans Td
  have low : v+45560*j.s.high ≤ s₀ := (stride (by norm_num) v).trans (le_self_add.trans gd₀)
  have low' : v+45560*j.s.high ≤ o := low.trans (le_self_add.trans go)
  obtain ⟨dir,u,a,oa,as,grant,run,-,-⟩ := reborn f (q.early_tests on ((sE.trans Ed).trans (dusk_room55 j v)))
    (q.old_young55 f init big on (sE.trans Ed)) (stay s ⟨le_rfl,sE⟩) low' oy gone
  have here (z : Time) (hz : z ∈ Set.Icc a E) : member j.A (Seventeen.baseAt j.A e.y k) z := by
    rcases le_total z s with l|l
    · exact run.live z ⟨hz.1,l⟩
    exact stay z ⟨l,hz.2⟩
  have aE := as.trans sE
  have new := here a ⟨le_rfl,aE⟩
  obtain ⟨-,-,can,wish,-⟩ := grant.born.issued new (j.protocol f).heal
  have gu : s₀+132*j.s.high ≤ u := by
    refine le_of_add_le_add_right (a:=j.s.high) (le_trans (le_of_eq ?_) ((go.trans oa.le).trans grant.short.le))
    ring
  have gu' : s₀ ≤ u := le_self_add.trans gu
  have ua := grant.before.le
  have ud : u ≤ dusk55 j v := (ua.trans aE).trans Ed
  have meet := (grant.parent j.ground (j.protocol f)
    (tests_narrow (q.early_tests on ((sE.trans Ed).trans (dusk_room55 j v))) (low.trans gu') le_rfl)
    grant.before as).2
  have ga : s₀ ≤ a := gu'.trans ua
  have da : dawn j v ≤ a := le_self_add.trans (gd₀.trans ga)
  have au : a+30*j.s.high ≤ T := (add_le_add_left aE _).trans ((stride (by norm_num) E).trans ET)
  have inn := grant.inward_w j.ground (j.protocol f)
    (tests_narrow (q.early_tests on ((sE.trans Ed).trans (dusk_room55 j v))) (low.trans gu') le_rfl)
    grant.before as
  have off : onward j.s k dir := q.grant_onward_w f clear seen Td clean on ((eve_dawn_w j v).trans da) (aE.trans ET') new inn
  -- the donor lives for thirty dwells more, and read a deep row at most three dwells before the birth
  have donor {m : ℕ} (on' : m < j.s.Q) (eq : near j.A (Seventeen.baseAt j.A e.y k) dir = Seventeen.baseAt j.A e.y m) :
      (∀ z, u ≤ z → z ≤ a+30*j.s.high → member j.A (Seventeen.baseAt j.A e.y m) z) ∧
      ∃ s', s₀+130*j.s.high ≤ s' ∧ s' ≤ u ∧
        (∀ z, s' ≤ z → z ≤ u → member j.A (Seventeen.baseAt j.A e.y m) z) ∧
        21 < depthAt j.A (Seventeen.baseAt j.A e.y m) s' dir := by
    rw [eq] at can wish
    have there : member j.A (Seventeen.baseAt j.A e.y m) u := (actor_kind _).symm.trans can.1
    have act : (j.A.F (j.A.h (Seventeen.baseAt j.A e.y m) u)).kind.live := by
      rw [show (j.A.F (j.A.h (Seventeen.baseAt j.A e.y m) u)).kind = .member from there]; trivial
    refine ⟨?_,?_⟩
    · intro z uz zs
      by_cases band : r.L ≤ m ∧ m < r.R
      · refine q.wall_lives_w f init big clear seen Td clean calm gd old band.1 band.2 (gs₀.trans gu') uz (zs.trans au) ?_
          there can.2.2.2.2.2.2.1
        refine zs.trans_lt ((add_lt_add_left grant.short _).trans_le (le_trans (le_of_eq ?_)
          (stride (show (31:Time) ≤ 42 by norm_num) u)))
        change u+j.s.high+30*j.s.high = _
        ring
      exact q.held_outer seen on' (by omega) ((le_self_add.trans gd₀).trans (gu'.trans uz)) ((zs.trans au).trans Td)
    obtain ⟨s',su,us,made⟩ := recent_input j.ground
      (Support.inspect (q.early_tests on' (ud.trans (dusk_room55 j v))) (low.trans gu') le_rfl) act (by
        refine le_trans ?_ (le_add_self.trans gu)
        exact le_mul_of_one_le_left zero_le (by norm_num))
    have rule : Control.Follows (j.readControl (Seventeen.baseAt j.A e.y m) s')
      (j.cell (j.A.h (Seventeen.baseAt j.A e.y m) u)).2 := j.physical (atTime j.A.h s') _ _ made
    have ann := wish_read rule (by
      intro no
      exact Kind.noConfusion ((show Kind.member = Kind.vac from there.symm.trans no))) wish
    have gs : s₀+130*j.s.high ≤ s' := by
      refine le_of_add_le_add_right (a:=2*j.s.high) (le_trans (le_of_eq ?_) (gu.trans us.le))
      ring
    refine ⟨s',gs,su.le,fun z sz zu => ?_,?_⟩
    · by_contra no
      have := q.return_wait (k:=m) on' ((le_self_add.trans gd₀).trans (le_self_add.trans gs))
        (ud.trans (dusk_room55 j v)) ann.1.2.1 sz zu no there
      have : s'+88*j.s.high < s'+2*j.s.high := this.trans_lt us
      exact this.not_ge (stride (by norm_num) s')
    have := ann.2.1
    rw [Bool.not_not] at this
    exact this
  have ga' : (s₀:ℝ) ≤ a := by exact_mod_cast ga
  -- from the first thirty dwells to the whole life
  have grow (Side : ℝ → Prop)
      (firm : (∀ z, (a:ℝ) ≤ z → z ≤ a+3*j.s.high → Side z) → a+3*j.s.high ≤ E → ∀ z, (a:ℝ) ≤ z → z ≤ E → Side z)
      (start : ∀ z : Time, a ≤ z → z ≤ a+30*j.s.high → z ≤ E → Side z) : ∀ z ∈ Set.Icc s E, Side (z:ℝ) := by
    intro z hz
    by_cases short : a+3*j.s.high ≤ E
    · refine firm (fun y l h => ?_) short z (by exact_mod_cast as.trans hz.1) (by exact_mod_cast hz.2)
      obtain ⟨y,rfl⟩ := real_date l
      have h₃ : y ≤ a+3*j.s.high := by exact_mod_cast h
      exact start y (by exact_mod_cast l) (h₃.trans (stride (by norm_num) a)) (h₃.trans short)
    exact start z (as.trans hz.1) ((hz.2.trans (not_le.mp short).le).trans (stride (by norm_num) a)) hz.2
  have own (u : ℝ) (l : (a:ℝ) ≤ u) (h' : u ≤ E) : e.WMem_w k u := by
    obtain ⟨u,rfl⟩ := real_date l
    exact (wmem_iff_w on).mpr (here u ⟨by exact_mod_cast l,by exact_mod_cast h'⟩)
  have cap {z : Time} (zE : z ≤ E) : (z:ℝ) ≤ z₁ := le_trans (by exact_mod_cast zE) top
  cases dir
  · right
    obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by simp only [onward,Bool.false_eq_true,ite_false] at off; omega⟩
    obtain ⟨old',s',gs,su,mid,deep⟩ := donor (m:=n) (by omega) (prior_site j.A e.y n)
    refine grow (Front.left e.WTie_w P ((n+1:ℕ):ℤ)) (fun st sh => ?_) fun z az z₃ zE => ?_
    · exact V.firm_left (by omega) ga' top own st
    have tie : e.tied n z := ⟨old' z (ua.trans az) z₃,here z ⟨az,zE⟩,
      q.link_stays55 f init big (by omega) da az (zE.trans Ed) (fun o ho => old' o (ua.trans ho.1) (ho.2.trans z₃))
        (fun o ho => here o ⟨ho.1,ho.2.trans zE⟩) (joint_back.mpr meet)⟩
    intro m Pm mk
    rcases eq_or_lt_of_le mk with rfl|lt
    · exact (wtie_iff_w (by omega)).mpr tie
    exact q.part_left_w f init big clear seen Td clean gd V sub QB thin gs₀ lends (k:=n) (s:=s') (E:=z) (by omega)
      (by omega) gs (su.trans (ua.trans az)) (cap zE) (zE.trans ET') (fun y hy => by
        rcases le_total y u with l|l
        · exact mid y hy.1 l
        exact old' y l (hy.2.trans z₃)) deep z ⟨su.trans (ua.trans az),le_rfl⟩ m Pm (by omega)
  left
  simp only [onward,ite_true] at off
  obtain ⟨old',s',gs,su,mid,deep⟩ := donor (m:=k+1) off (forward_site j.A e.y k)
  refine grow (Front.right e.WTie_w Q (k:ℤ)) (fun st sh => ?_) fun z az z₃ zE => ?_
  · exact V.firm_right (by omega) ga' top own st
  have tie : e.tied k z := ⟨here z ⟨az,zE⟩,old' z (ua.trans az) z₃,
    q.link_stays55 f init big off da az (zE.trans Ed) (fun o ho => here o ⟨ho.1,ho.2.trans zE⟩)
      (fun o ho => old' o (ua.trans ho.1) (ho.2.trans z₃)) (joint_contact.mpr meet)⟩
  intro m km mQ
  rcases eq_or_lt_of_le (show (k:ℤ)+1 ≤ m by omega) with rfl|lt
  · exact (wtie_iff_w off).mpr tie
  exact q.part_right_w f init big clear seen Td clean gd V sub QB thin gs₀ lends (k:=k+1) (s:=s') (E:=z) (by omega)
    (by omega) gs (su.trans (ua.trans az)) (cap zE) (zE.trans ET') (fun y hy => by
      rcases le_total y u with l|l
      · exact mid y hy.1 l
      exact old' y l (hy.2.trans z₃)) deep z ⟨su.trans (ua.trans az),le_rfl⟩ m (by omega) mQ

omit calm old in
/-- A member of the part open on the left for 267 dwells has read a deep row on its right. -/
theorem Urgent.part_bare_w (Pk : P ≤ k) (kQ : k < Q) (gs : s₀+130*j.s.high ≤ s) (ET : s+271*j.s.high ≤ T)
    (top : ((s+271*j.s.high:Time):ℝ) ≤ z₁)
    (stay : ∀ z ∈ Set.Icc s (s+271*j.s.high), member j.A (Seventeen.baseAt j.A e.y k) z)
    (bare : ∀ z ∈ Set.Icc s (s+267*j.s.high), ¬e.WTie_w (k:ℤ) (z:ℝ)) :
    ∃ z ∈ Set.Icc s (s+267*j.s.high), ∀ y ∈ Set.Icc z (z+4*j.s.high), Front.right e.WTie_w Q k (y:ℝ) := by
  have on : k < j.s.Q := by omega
  have gd₀ := gd.trans gs₀
  have low : v+45560*j.s.high ≤ s₀ := (stride (by norm_num) v).trans (le_self_add.trans gd₀)
  have gs' : s₀ ≤ s := le_self_add.trans gs
  have Td' := Td.trans (dusk_room55 j v)
  have run : MemberRun j.A (Seventeen.baseAt j.A e.y k) s (s+266*j.s.high) := ⟨j.ground,le_self_add,
    fun z hz => stay z ⟨hz.1,hz.2.trans (stride (by norm_num) s)⟩,
    fun z hz => (q.early_tests on (((stride (by norm_num) s).trans ET).trans Td')).check (.inl rfl)
      (low.trans (gs'.trans hz.1)) hz.2⟩
  obtain ⟨z,sz,zE,no⟩ := (actualPurge j).interrupt run.run le_rfl
  have zE : z ≤ s+266*j.s.high := zE
  have z₇ : z ≤ s+267*j.s.high := zE.trans (stride (by norm_num) s)
  have zT : z+4*j.s.high ≤ s+271*j.s.high := by
    refine (add_le_add_left zE _).trans ((le_of_eq ?_).trans (stride (show (270:Time) ≤ 271 by norm_num) s))
    ring
  have zT' : z ≤ T := (le_self_add.trans zT).trans ET
  have zd := zT'.trans Td
  have m : member j.A (Seventeen.baseAt j.A e.y k) z := stay z ⟨sz,le_self_add.trans zT⟩
  have live : (atCell j.A ⟨Seventeen.baseAt j.A e.y k,z⟩).kind.live := by
    rw [show (atCell j.A ⟨Seventeen.baseAt j.A e.y k,z⟩).kind = .member from m]; trivial
  have kpos : 0 < k := by
    by_contra zero
    obtain rfl : k = 0 := by omega
    exact bare z ⟨sz,z₇⟩ (wtie_zero_w.mpr m)
  have dz : dawn j v ≤ z := (le_self_add.trans gd₀).trans (gs'.trans sz)
  have inner := (q.wall_inner_w f clear seen Td clean on ((eve_dawn_w j v).trans dz) zT' m false).mpr
    (by simpa only [onward,Bool.false_eq_true,ite_false] using kpos)
  refine ⟨z,⟨sz,z₇⟩,q.part_right_w f init big clear seen Td clean gd V sub QB thin gs₀ lends Pk kQ (gs.trans sz) le_self_add
    (le_trans (by exact_mod_cast zT) top) (zT.trans ET) (fun y hy => stay y ⟨sz.trans hy.1,hy.2.trans zT⟩) ?_⟩
  by_contra! small
  refine no ⟨false,⟨live,fun h => ?_,?_⟩,.inl small⟩
  · have sib := paired_sibling h.1
    obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
    have back := prior_site j.A e.y n
    have test₁ := q.early_tests (k:=n) (by omega) (zd.trans (dusk_room55 j v))
    have eq : near j.A (Seventeen.baseAt j.A e.y n) true = Seventeen.baseAt j.A e.y (n+1) := forward_site j.A e.y n
    have claim := actual_peer (j:=true) test₁ j.ground (j.protocol f).table (low.trans (gs'.trans sz)) le_rfl
      (q.old_young55 f init big (by omega) zd)
    rw [eq,Bool.not_true] at claim
    rw [back] at sib
    have meet : j.contact (Seventeen.baseAt j.A e.y (n+1)) false z := by
      unfold contact
      rw [back]
      exact sib
    have tie : e.tied n z := ⟨claim m inner sib,m,joint_back.mpr meet⟩
    exact bare z ⟨sz,z₇⟩ ((wtie_iff_w (by omega)).mpr tie)
  intro h
  change protectedNow (atCell j.A ⟨Seventeen.baseAt j.A e.y k,z⟩) false at h
  rcases h with ⟨_,tip⟩|⟨ext,_⟩|⟨⟨k,g⟩,_⟩|⟨g,_⟩
  · exact inner tip
  · rw [show (atCell j.A ⟨Seventeen.baseAt j.A e.y k,z⟩).kind = .member from m] at ext
    simp [Kind.extension] at ext
  · exact Kind.noConfusion (m.symm.trans g)
  exact Kind.noConfusion (m.symm.trans g)

/-- The part settles 133 dwells after the start of its world. -/
theorem Urgent.part_settled_w (gs : s₀+133*j.s.high ≤ s) (top : (E:ℝ) ≤ z₁) (ET : E+40*j.s.high ≤ T) :
    Front.Settled (P:ℤ) (Q:ℤ) (j.s.high:ℝ) (s:ℝ) (E:ℝ) e.WMem_w e.WTie_w D := by
  have hp : (0:ℝ) < j.s.high := by exact_mod_cast j.M.P.pos.trans_le j.M.P.ordered
  have ET' : E ≤ T := le_self_add.trans ET
  constructor
  · intro x o y z Px xQ so oy yz zE no stay
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, x = k := ⟨x.toNat,by omega⟩
    obtain ⟨o,rfl⟩ := real_date so
    obtain ⟨y,rfl⟩ := real_date oy
    obtain ⟨z,rfl⟩ := real_date yz
    have so' : s ≤ o := by exact_mod_cast so
    have zE' : z ≤ E := by exact_mod_cast zE
    refine (q.part_newborn_w f init big clear seen Td clean calm gd old lends V sub QB thin gs₀ (k:=k) (o:=o)
      (s:=y) (E:=z) (by omega) (by omega) (gs.trans so') (by exact_mod_cast oy) (by exact_mod_cast yz) (zE.trans top)
      ((add_le_add_left zE' _).trans ET) (fun h => no ((wmem_iff_w (by omega)).mpr h)) (fun u hu =>
        (wmem_iff_w (by omega)).mp (stay u (by exact_mod_cast hu.1) (by exact_mod_cast hu.2)))).imp ?_ ?_ <;>
    · intro h u a b
      obtain ⟨u,rfl⟩ := real_date a
      exact h u ⟨by exact_mod_cast a,by exact_mod_cast b⟩
  · intro x o t w so ow loss no
    exact (q.wall_slow_w f init big clear seen Td clean gd (s:=s) (gs₀.trans (le_self_add.trans gs))).late so ow (sub loss) no
  intro x y Px xQ sy long stay bare
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, x = k := ⟨x.toNat,by omega⟩
  obtain ⟨y,rfl⟩ := real_date sy
  have sy' : s ≤ y := by exact_mod_cast sy
  have fin : ((y+271*j.s.high:Time):ℝ) = y+271*j.s.high := by push_cast; ring
  have yE : y+271*j.s.high ≤ E := by exact_mod_cast (fin ▸ long)
  obtain ⟨z,hz,all⟩ := q.part_bare_w f init big clear seen Td clean gd lends V sub QB thin gs₀ (k:=k) (s:=y) (by omega) (by omega)
    ((stride (by norm_num) s₀).trans (gs.trans sy')) (yE.trans ET') ((show _ ≤ (E:ℝ) by exact_mod_cast yE).trans top)
    (fun u hu => (wmem_iff_w (by omega)).mp (stay u (by exact_mod_cast hu.1) (by
      have : (u:ℝ) ≤ (y+271*j.s.high:Time) := by exact_mod_cast hu.2
      linarith))) (fun u hu => bare u (by exact_mod_cast hu.1) (by
      have : (u:ℝ) ≤ (y+267*j.s.high:Time) := by exact_mod_cast hu.2
      push_cast at this
      linarith))
  refine ⟨z,by exact_mod_cast hz.1,?_,fun u a b => ?_⟩
  · have : (z:ℝ) ≤ (y+267*j.s.high:Time) := by exact_mod_cast hz.2
    push_cast at this
    linarith
  obtain ⟨u,rfl⟩ := real_date a
  refine all u ⟨by exact_mod_cast a,?_⟩
  have : (u:ℝ) ≤ (z+4*j.s.high:Time) := by push_cast; linarith
  exact_mod_cast this
end

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (clear : e.nearClear r) (seen : e.heldFlanks r c (dusk55 j v)) (Td : T ≤ dusk55 j v)
  (clean : j.Swept e.y r (eve_w j v) T)
  (calm : ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ T → ∀ h : e.Refill v k a t w, h.unforged)
  (gd : dawn j v+j.s.high ≤ g)
  (old : ∀ k t w, r.L ≤ k → k < r.R → g < w → w ≤ T → e.original v k w →
    PhysicalRead j.A (Seventeen.baseAt j.A e.y k) t w → ¬e.centreOrder k t)
  (lends : j.Lends) (gs : g+133*j.s.high ≤ s) (ET : E+71*j.s.high ≤ T)
include q f init big clear seen Td clean calm gd old lends gs ET

/-- The births of an end band. -/
theorem Urgent.wall_kids : Front.Kids (r.L:ℤ) (r.R:ℤ) (j.s.high:ℝ) (s:ℝ) (E:ℝ) e.WMem_w e.WTie_w := by
  constructor
  intro x o z Lx xR so oz zE no live
  obtain ⟨F,hF⟩ : ∃ F, F = E+31*j.s.high := ⟨_,rfl⟩
  have FT : F+40*j.s.high ≤ T := by
    rw [hF]; exact le_trans (le_of_eq (by ring)) ET
  have EF : (E:ℝ)+31*j.s.high = F := by rw [hF]; push_cast; ring
  have hp : (0:ℝ) < j.s.high := by exact_mod_cast j.M.P.pos.trans_le j.M.P.ordered
  obtain ⟨b',ob,bz,run,new,side⟩ := q.wall_born_at_w f init big Td gd gs FT Lx xR so oz
    (by linarith) no live
  refine ⟨b',ob,bz,run,new,side.imp (fun h => ?_) (fun h => ?_)⟩
  · obtain ⟨tie,u,ub,all⟩ := q.wall_firm_w f init big clear seen Td clean calm gd old lends gs FT Lx xR (by linarith)
      (by linarith) h
    simp only [tieOf,kinOf,Bool.false_eq_true,ite_false] at tie all
    exact ⟨tie,fun _ => ⟨u,ub,fun v a b _ => all v a b⟩⟩
  obtain ⟨tie,u,ub,all⟩ := q.wall_firm_w f init big clear seen Td clean calm gd old lends gs FT Lx xR (by linarith)
    (by linarith) h
  simp only [tieOf,kinOf,ite_true] at tie all
  exact ⟨tie,fun _ => ⟨u,ub,fun v a b _ => all v a b⟩⟩
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
