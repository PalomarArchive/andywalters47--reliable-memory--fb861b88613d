module

public import Chan.Base

/-! **The race under the candidate law.** A blocker which was in sight and fell asleep at e at most two periods before its exit v
leaves the base to the arm: each rival across the strip with a weaker wish still holds its lock. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Chan
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Control
open Ten (Input Rob)
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {M : Rob S D} {z : Law s M} {h : History ℤ S} {x y : ℤ} {a e o v t : Time} {k : Bool}

def issuedBy (z : Law s M) (h : History ℤ S) (y : ℤ) (b : Time) (k : Bool) :=
  Ten.creatorAt M.L M.Tr M.B h y M.P.lower b k ∧
    ∃ v, leftValue h (Ten.shift y k M.B) b v ∧ M.L.present v ∧ ((z.cell v).2.req (!k)).on = true ∧
      (z.cell v).2.core.val.color = (z.cell (h y b)).2.core.val.color

/-- The last write, its read, and a date shortly before the write at which the cell still shows what the read saw. -/
theorem read_before {x : ℤ} {t : Time} (p : passed M h) (r : rightConstant h) (f : finiteSwitches h) (a : up M h x t) (b : observed M h x t)
    (enough : M.P.upper ≤ t) : ∃ u m, u ≤ m ∧ m ≤ t ∧ t < m+M.P.upper ∧ t < u+2*M.P.upper ∧ h x m = h x u ∧
      Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B (atTime h u) x) (h x t) := by
  obtain ⟨y,l,k,o⟩ := last_switch p a b enough
  obtain ⟨v,d,m,z,latest'⟩ := latest r f x t
  have tv := k.trans_le (add_le_add_left (latest' y l o) _)
  have pos : 0 < v := by
    by_contra! e
    exact tv.not_ge ((add_le_add_left e _).trans (by simpa))
  obtain ⟨w,c,i,_⟩ := prior f pos m
  have vlo := (tsub_lt_iff_right enough).mpr tv
  have same {w₀ u : Time} (l₀ : w ≤ w₀) (wu : w₀ ≤ u) (e : u < v) : h x w₀ = h x u := by
    by_contra ne
    obtain ⟨w',ch,cu,sc⟩ := change_between r wu (Ne.symm ne)
    exact (cu.trans_lt e).not_ge (i.2.2 _ (l₀.trans_lt ch) sc)
  have occ : M.L.present (h x w) := by
    obtain ⟨u,j,e⟩ := exists_between (max_lt i.1 vlo)
    rw [same le_rfl ((le_max_left _ _).trans_lt j).le e]
    exact a _ (e.le.trans d) (tsub_le_iff_right.mp ((le_max_right _ _).trans j.le))
  obtain ⟨u,wu,e,y',_,pr⟩ := observation p r f c i occ (b v d tv)
  have lp := M.P.pos
  have uv : u < v := lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) e
  obtain ⟨n,j,nv⟩ := exists_between (max_lt uv vlo)
  have un := ((le_max_left _ _).trans_lt j).le
  refine ⟨u,n,un,nv.le.trans d,?_,?_,(same wu.le un nv).symm,z.symm ▸ pr⟩
  · exact (tsub_lt_iff_right enough).mp ((le_max_right _ _).trans_lt j)
  · rw [two_mul,← add_assoc]
    exact tv.trans (add_lt_add_left y' _)

/-- A steady sender beside an empty base, and a calm far side. -/
structure Stand (z : Law s M) (h : History ℤ S) (x : ℤ) (k : Bool) (a t : Time) : Prop where
  pass : passed M h
  legal : Regular M.L.vacancy M.B h
  ratio : 2*M.P.upper ≤ 3*M.P.lower
  vacancy : ∀ v, ¬M.L.present v → v ∉ M.L.bad → M.L.vacancy.vac ∉ M.L.bad
  rule : vacantRule (fun v => Control.raw (z.cell v)) M
  donor : ∀ q, a ≤ q → q ≤ t → seenLetter M.L (h (giver M x k) q)
  clear : ∀ q, a ≤ q → q ≤ t → guard M h (giver M x k) q true
  wish : ∀ q, a ≤ q → q ≤ t → ∀ v, M.L.present v →
    Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B (atTime h q) (giver M x k)) v →
      loud ((z.look h (giver M x k) q).side k).2 k ((z.cell v).2.wish k) ∧ firm ((z.cell v).2.wish k)
  /-- The inspected region of a birth. -/
  region : ∀ y, |y-x| ≤ 2*(M.B:ℤ) → ∀ q, a ≤ q → q ≤ t → guard M h y q true
  hatch : ∀ q, a < q → q ≤ t → Ten.birth M.L h x q → (z.at' h x q).kind = .latent
  arms : ∀ y, Seventeen.site x M.B k y → ∀ q, a < q → q ≤ t → Ten.birth M.L h y q →
    (∃ i, issuedBy z h y q i) ∨ Ten.isolatedBefore M.L M.B h y q
  across : ∀ y, Seventeen.site x M.B k y → ∀ q, a ≤ q → q ≤ t → guard M h (Ten.shift y k M.B) q true
  unloaded : ∀ y, Seventeen.site x M.B k y → ∀ q, a < q → q ≤ t → Ten.birth M.L h (Ten.shift y k M.B) q →
    (z.at' h (Ten.shift y k M.B) q).req (!k) = unloaded
  weak : ∀ y, Seventeen.site x M.B k y → ∀ q, a ≤ q → q ≤ t → M.L.present (h (Ten.shift y k M.B) q) →
    mild k ((z.at' h (Ten.shift y k M.B) q).wish (!k))

namespace Stand
variable (w : Stand z h x k a t)
include w

theorem upto {t' : Time} (l : t' ≤ t) : Stand z h x k a t' :=
  ⟨w.pass,w.legal,w.ratio,w.vacancy,w.rule,fun q p r => w.donor q p (r.trans l),fun q p r => w.clear q p (r.trans l),
    fun q p r => w.wish q p (r.trans l),fun y g q p r => w.region y g q p (r.trans l),fun q p r => w.hatch q p (r.trans l),fun y g q p r => w.arms y g q p (r.trans l),
    fun y g q p r => w.across y g q p (r.trans l),fun y g q p r => w.unloaded y g q p (r.trans l),
    fun y g q p r => w.weak y g q p (r.trans l)⟩

theorem attempt {b : Time} (n : barren M h x k a t) (l : a+612*M.P.upper ≤ b) (r : b+5*M.P.upper ≤ t) :
    ∃ v, b ≤ v ∧ v ≤ b+5*M.P.upper ∧ ∃ y, Seventeen.site x M.B k y ∧ M.L.present (h y v) := by
  have ab : a ≤ b := le_self_add.trans l
  have y : Ten.shift (giver M x k) k M.B = x := by cases k <;> simp [giver,Ten.shift]
  have c : Ten.clear M.L M.B M.P.upper h x b true := w.region x (by simp) _ ab (le_self_add.trans r) b le_rfl le_self_add
  by_contra! fail
  apply w.pass _ _ .noBirth (by simp) c
  refine ⟨((mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans le_add_self).trans l,
    fun v f g => fail v f g x (.inl rfl),?_,?_,fun y hy u bu ub =>
    w.region y hy u (ab.trans bu) (ub.trans ((add_le_add_right
      (mul_le_mul_of_nonneg_right (show (3:Time) ≤ 5 by norm_num) zero_le) _).trans r)) u le_rfl le_self_add⟩
  · refine ⟨!k,?_⟩
    intro v bv d
    have vt := d.trans r
    have run : IntervalChecks M h (giver M x k) a v :=
      ⟨w.pass,w.legal.right,w.legal.finite,fun _ p₀ p₁ => (w.donor _ p₀ (p₁.trans vt)).1,
        fun _ p₀ p₁ => w.clear _ p₀ (p₁.trans vt)⟩
    have g := z.announced (j := k) run (fun q f g => z.apart (by rw [y]; exact n q f (g.trans vt)))
      (fun q p₀ p₁ => w.wish q p₀ (p₁.trans vt)) (l.trans bv)
    have pos := M.P.pos.trans_le M.P.ordered
    have clean := c.good (Ten.center_in M.width x true)
      (show Ten.active M.P.upper b b from ⟨lt_add_of_pos_right _ (by positivity),le_self_add⟩)
    have vac := w.vacancy _ (fail b le_rfl le_self_add x (.inl rfl)) clean
    exact potential (fun v => Control.raw (z.cell v)) k vac z.present w.rule (w.donor v (ab.trans bv) vt) g.1
  intro v i d u d₀ d₁ e
  exact fail v i d u (.inr (opposite w.legal (w.donor v (ab.trans i) (d.trans r)).1 e d₀ d₁)) e

theorem issue_far (g : Seventeen.site x M.B k y) {b : Time} (n : barren M h x k a t) (ab : a < b) (bt : b ≤ t) (born : Ten.birth M.L h y b) : issuedBy z h y b k := by
  have there : ∀ u, a ≤ u → u ≤ b → M.L.present (h (Ten.shift x (!k) M.B) u) := fun u l r => (w.donor u l (r.trans bt)).1
  obtain ⟨i,u⟩ := (w.arms y g b ab bt born).resolve_right (close_site g ab fun _ l f => there _ l f.le)
  by_cases q : i = k
  · exact q ▸ u
  have c : M.L.present (h (Ten.shift y i M.B) b) := by
    exact u.1.2
  have l := w.legal.legal b _ _ (there b ab.le le_rfl) c
  have h₀ := w.legal.legal b _ _ c (there b ab.le le_rfl)
  exfalso
  rcases g with e|g
  · have opp : i = !k := by cases i <;> cases k <;> simp_all
    subst opp
    subst e
    refine n b ab.le bt born.1 ((z.fits _ _ born.1 (there b ab.le le_rfl)).mpr ?_)
    by_cases up : s.n = 0
    · exact .inl ⟨up,.inl (w.hatch b ab bt born)⟩
    right
    obtain ⟨_,v,⟨s₀,d₀,left⟩,_,_,dye⟩ := u
    obtain ⟨m,m₀,m₁⟩ := exists_between (max_lt d₀ ab)
    have eq := left m ((le_max_left _ _).trans_lt m₀) m₁
    have am := (le_max_right _ _).trans m₀.le
    have run := z.hue_run up (x := giver M _ k) ⟨w.pass,w.legal.right,w.legal.finite,
      fun _ p₀ p₁ => (w.donor _ (am.trans p₀) (p₁.trans bt)).1,fun _ p₀ p₁ => w.clear _ (am.trans p₀) (p₁.trans bt)⟩ m₁.le
    exact dye.symm.trans ((congrArg (fun v => (z.cell v).2.core.val.color) eq).symm.trans run.symm)
  · cases i <;> cases k <;> simp [Ten.shift,Seventeen.strip] at q g l h₀ <;> omega

/-- One call of a rival with a weaker wish which sees the claimed blocker. -/
theorem rival_writes {o' : ℤ} {m : Time} (u : Seventeen.site x M.B k y) (g : Seventeen.site x M.B k o') (ao : a ≤ o) (me : m < e) (et : e ≤ t)
    (two : o+2*M.P.upper ≤ m) (sight : ∀ q, o ≤ q → q < e → seenLetter M.L (h y q)) (hot : ∀ q, o ≤ q → q < e → pressed' (z.at' h y q) (!k))
    (stood : ∀ q, o ≤ q → q ≤ m → M.L.present (h (Ten.shift o' k M.B) q)) :
    ∃ q n, o ≤ q ∧ q ≤ m ∧ m < q+M.P.upper ∧
      (z.at' h (Ten.shift o' k M.B) m).req (!k) = shut n ((z.at' h (Ten.shift o' k M.B) q).req (!k)) := by
  have one : o+M.P.upper ≤ m := (add_le_add_right (by rw [two_mul]; exact le_self_add) _).trans two
  have run : IntervalChecks M h (Ten.shift o' k M.B) o m := ⟨w.pass,w.legal.right,w.legal.finite,
    stood,fun q l r => w.across _ g q (ao.trans l) (r.trans (me.le.trans et))⟩
  have a₀ : up M h (Ten.shift o' k M.B) m := fun _ i f => run.occupied _ (le_of_add_le_add_right (one.trans f)) i
  have a₁ : observed M h (Ten.shift o' k M.B) m := fun _ i f => run.checks _ (le_of_add_le_add_right (one.trans f.le)) i
  obtain ⟨q,n,qn,nm,l,l₂,eq,made⟩ := read_before run.passed run.regular run.finite a₀ a₁ (le_add_self.trans one)
  have qm := qn.trans nm
  have oq : o ≤ q := (lt_of_add_lt_add_right (two.trans_lt l₂)).le
  have qe := qm.trans_lt me
  have on := run.occupied q oq qm
  have onm := run.occupied m (le_self_add.trans one) le_rfl
  have obey := z.writes on made
  have seen := z.rival_sees w.legal u g (run.checks q oq qm) on (sight q oq qe)
  have lame : ¬loud ((z.look h (Ten.shift o' k M.B) q).side (!k)).2 (!k) (wishStep (z.look h (Ten.shift o' k M.B) q) (!k)) := by
    refine fun all => ?_
    replace all : loud ((z.look h (Ten.shift o' k M.B) q).side (!k)).2 (!k) (wishStep (z.look h (Ten.shift o' k M.B) q) (!k)) := all
    rw [seen] at all
    refine absurd (show ¬mild (!!k) (wishStep (z.look h (Ten.shift o' k M.B) q) (!k)) ∨ ¬pressed' (z.at' h y q) (!k) from all.arm) ?_
    refine not_or.mpr ⟨not_not.mpr ?_,not_not.mpr (hot q oq qe)⟩
    rw [←obey.wish ((z.present _).mp onm),Bool.not_not]
    exact w.weak _ g m (ao.trans (le_self_add.trans one)) (me.le.trans et) onm
  refine ⟨n,(z.look h (Ten.shift o' k M.B) q).adjacent (!k),oq.trans qn,nm,l,?_⟩
  unfold Law.at'
  rw [eq,obey.req ((z.present _).mp onm),request',decide_eq_true (show ((z.look h (Ten.shift o' k M.B) q).side (!k)).2.kind ≠ .vac by
    rw [seen]; exact (z.present _).mp (sight q oq qe).1),decide_eq_false (fun all => lame all.1)]
  exact idle_shut _ _

/-- **A rival with a weaker wish is locked** at the exit of a blocker which was in sight until it fell asleep. -/
theorem rival_locked {o' : ℤ} (u : Seventeen.site x M.B k y) (g : Seventeen.site x M.B k o') (ao : a ≤ o) (oe : o+3*M.P.upper < e) (ev : e ≤ v) (vt : v ≤ t)
    (sight : ∀ q, o ≤ q → q < e → seenLetter M.L (h y q)) (hot : ∀ q, o ≤ q → q < e → pressed' (z.at' h y q) (!k))
    (stood : ∀ q, o ≤ q → q ≤ v → M.L.present (h (Ten.shift o' k M.B) q)) :
    ∃ b, o ≤ b ∧ b < e ∧ e ≤ b+2*M.P.upper ∧ switch h (Ten.shift o' k M.B) b ∧
      hard ((z.at' h (Ten.shift o' k M.B) b).req (!k)) = 603 := by
  have pos : 0 < M.P.upper := M.P.pos.trans_le M.P.ordered
  have et := ev.trans vt
  have run : IntervalChecks M h (Ten.shift o' k M.B) o e := ⟨w.pass,w.legal.right,w.legal.finite,
    fun q l r => stood q l (r.trans ev),fun q l r => w.across _ g q (ao.trans l) (r.trans et)⟩
  obtain ⟨m,m₀,mv⟩ := exists_between (max_lt oe (tsub_lt_self (zero_le.trans_lt oe) pos))
  have om := ((le_max_left _ _).trans_lt m₀).le
  have near' : e ≤ m+M.P.upper := tsub_le_iff_right.mp ((le_max_right _ _).trans_lt m₀).le
  have two : o+2*M.P.upper ≤ m := (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans om
  have one : o+M.P.upper ≤ m := (add_le_add_right (by rw [two_mul]; exact le_self_add) _).trans two
  have a₀ : up M h (Ten.shift o' k M.B) m := fun _ i f => run.occupied _ (le_of_add_le_add_right (one.trans f)) (i.trans mv.le)
  have a₁ : observed M h (Ten.shift o' k M.B) m := fun _ i f => run.checks _ (le_of_add_le_add_right (one.trans f.le)) (i.trans mv.le)
  obtain ⟨q,n,_,qm,l,w₁⟩ := w.rival_writes u g ao mv et two sight hot (fun q l r => stood q l (r.trans (mv.le.trans ev)))
  have oq : o+2*M.P.upper ≤ q := by
    have : o+2*M.P.upper+M.P.upper < q+M.P.upper := lt_of_le_of_lt (le_of_eq_of_le (by ring) om) l
    exact (lt_of_add_lt_add_right this).le
  obtain ⟨_,n',_,_,_,w₂⟩ := w.rival_writes u g ao (qm.trans_lt mv) et oq sight hot
    (fun r l' r' => stood r l' (r'.trans (qm.trans (mv.le.trans ev))))
  obtain ⟨b,bv,bt,eq,hi⟩ := latest run.regular run.finite (Ten.shift o' k M.B) m
  obtain ⟨b₀,b₁,b₂,b₃⟩ := last_switch run.passed a₀ a₁ (le_add_self.trans one)
  have near₂ : m ≤ b+M.P.upper := b₂.le.trans (add_le_add_left (hi _ b₁ b₃) _)
  refine ⟨b,le_of_add_le_add_right (one.trans near₂),bv.trans_lt mv,?_,bt,?_⟩
  · calc
      e ≤ b+M.P.upper+M.P.upper := near'.trans (add_le_add_left near₂ _)
      _ = _ := by ring
  · unfold Law.at'
    rw [←eq]
    change hard ((z.at' h (Ten.shift o' k M.B) m).req (!k)) = 603
    rw [w₁,w₂,shut_twice]
    decide

/-- **The arm wins the base** within five periods after the exit of the blocker. -/
theorem won (n : barren M h x k a (v+5*M.P.upper)) (u : Seventeen.site x M.B k y) (old : a+612*M.P.upper ≤ v) (room : v+5*M.P.upper ≤ t) (ao : a ≤ o)
    (oe : o+3*M.P.upper < e) (ev : e ≤ v) (nap : v ≤ e+2*M.P.upper) (sight : ∀ q, o ≤ q → q < e → seenLetter M.L (h y q))
    (hot : ∀ q, o ≤ q → q < e → pressed' (z.at' h y q) (!k))
    (stood : ∀ q, o ≤ q → q < v → M.L.present (h y q)) (gone : ¬M.L.present (h y v)) : False := by
  have pos : 0 < M.P.upper := M.P.pos.trans_le M.P.ordered
  have ov : o < v := (le_self_add.trans_lt oe).trans_le ev
  obtain ⟨q,vq,qe,y',g,on⟩ := (w.upto room).attempt n old le_rfl
  obtain ⟨b,vb,bq,birth⟩ := next_site w.legal u g ov vq stood gone on
  have be := bq.trans qe
  have bt := be.trans room
  have av : a < v := lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) old
  have issue := (w.upto room).issue_far g n (av.trans_le vb) be birth
  have there : M.L.present (h (Ten.shift y' k M.B) b) := by
    exact issue.1.2
  obtain ⟨_,letter,⟨s₀,d₀,left⟩,oc,f,_⟩ := issue
  -- every life of the rival which starts at a switch b₁ before b is too short for a request
  have early {b₁ : Time} (ob : o ≤ b₁) (bb : b₁ < b) (life : ∀ u, b₁ ≤ u → u ≤ b → M.L.present (h (Ten.shift y' k M.B) u)) :
      ∃ i, b₁ ≤ i ∧ i < b ∧ IntervalChecks M h (Ten.shift y' k M.B) b₁ i ∧ ((z.at' h (Ten.shift y' k M.B) i).req (!k)).on = true := by
    obtain ⟨i,i₀,i₁⟩ := exists_between (max_lt d₀ bb)
    have eq := left i ((le_max_left _ _).trans_lt i₀) i₁
    have ei := (le_max_right _ _).trans i₀.le
    refine ⟨i,ei,i₁,⟨w.pass,w.legal.right,w.legal.finite,fun _ l r => life _ l (r.trans i₁.le),
      fun _ l r => w.across _ g _ (ao.trans (ob.trans l)) (r.trans (i₁.le.trans bt))⟩,?_⟩
    unfold Law.at'
    rw [eq]
    exact f
  have late : b ≤ e+7*M.P.upper := by
    calc
      b ≤ v+5*M.P.upper := be
      _ ≤ e+2*M.P.upper+5*M.P.upper := add_le_add_left nap _
      _ = _ := by ring
  have short : 10*M.P.upper ≤ 15*M.P.lower := by
    calc
      _ = 5*(2*M.P.upper) := by ring
      _ ≤ 5*(3*M.P.lower) := mul_le_mul_of_nonneg_left w.ratio zero_le
      _ = _ := by ring
  have locked {o₁ : Time} (oo : o ≤ o₁) (o₁e : o₁+3*M.P.upper < e)
      (life : ∀ u, o₁ ≤ u → u ≤ b → M.L.present (h (Ten.shift y' k M.B) u)) : False := by
    obtain ⟨b₁,l,r,near,sw,lock⟩ := w.rival_locked u g (ao.trans oo) o₁e ev (le_self_add.trans room)
      (fun q l r => sight q (oo.trans l) r) (fun q l r => hot q (oo.trans l) r) (fun q l r => life q l (r.trans vb))
    obtain ⟨i,bi,ib,run,up⟩ := early (oo.trans l) (r.trans_le (ev.trans vb)) (fun q l' r' => life q (l.trans l') r')
    refine z.lock_pays run bi sw up ?_ lock
    calc
      i < b := ib
      _ ≤ e+7*M.P.upper := late
      _ ≤ b₁+2*M.P.upper+7*M.P.upper := add_le_add_left near _
      _ = b₁+9*M.P.upper := by ring
      _ ≤ b₁+603*M.P.lower := add_le_add_right (((mul_le_mul_of_nonneg_right (by norm_num) zero_le : 9*M.P.upper ≤ 10*M.P.upper).trans short).trans (mul_le_mul_of_nonneg_right (by norm_num) zero_le)) _
  by_cases all : ∀ r, o ≤ r → r ≤ b → M.L.present (h (Ten.shift y' k M.B) r)
  · exact locked le_rfl oe all
  push Not at all
  obtain ⟨r,l,rb,off⟩ := all
  obtain ⟨e₁,re,eb,new,sw,life⟩ := last_birth w.legal rb off there
  have oe₁ := l.trans re.le
  rcases lt_or_ge (e₁+3*M.P.upper) e with before|after
  · exact locked oe₁ before life
  have eb' : e₁ < b := by
    refine lt_of_le_of_ne eb fun E => ?_
    subst E
    obtain ⟨_,q,⟨s₂,d₂,left₂⟩,nq⟩ := new
    obtain ⟨i,i₀,i₁⟩ := exists_between (max_lt d₀ d₂)
    have e₁ := left i ((le_max_left _ _).trans_lt i₀) i₁
    have e₂ := left₂ i ((le_max_right _ _).trans_lt i₀) i₁
    exact nq ((e₁.symm.trans e₂) ▸ oc)
  obtain ⟨i,bi,ib,run,up⟩ := early oe₁ eb' life
  have pay := z.birth_pays run bi sw up (w.unloaded _ g e₁ ((ao.trans l).trans_lt re) (eb.trans bt) new)
  refine (pay.trans_lt ib).not_ge ?_
  calc
    b ≤ e+7*M.P.upper := late
    _ ≤ e₁+3*M.P.upper+7*M.P.upper := add_le_add_left after _
    _ = e₁+10*M.P.upper := by ring
    _ ≤ _ := add_le_add_right (short.trans (mul_le_mul_of_nonneg_right (by norm_num) zero_le)) _

end Stand
end
end Gacs.Paper.SteadyBirth.Chan
