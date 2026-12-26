module

public import Zero22.Timer
public import Mine.TracesAwake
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

/-! A member with a nearly spent mark timer has lived in its pitch, and has been read open, for the last
1,549,000 dwells: a birth and a covered read both load the timer in full. In a stretch with constant
membership there are at most two such members, one open on each side. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {r : Rims j.s} {a b c i s t u v w z : Time}
  {k l m n : ℕ}

/-- A newborn member starts with a full mark timer. -/
theorem born_timer {dir : Bool} (f : funded j.s) (h : Restored j.A x dir u t v) :
    j.fields.delay (j.h x t) = loaded markDelay := by
  have m : (atCell j.A ⟨x,t⟩).kind = .member := h.held _ ⟨le_rfl,h.ordered⟩
  obtain ⟨latent,_⟩ := h.born.issued m (j.protocol f).heal
  have act : Control.Follows (j.readControl x u) (j.cell (j.A.h x t)).2 :=
    j.physical (atTime j.A.h u) x _ h.born.1
  have k₁ : (j.cell (j.A.h x t)).2.kind = .member := m
  obtain ⟨w,eq⟩ := act.on (by simp [k₁])
  have no : ¬Control.continuing (j.readControl x u) (Control.change (j.readControl x u)) :=
    fun g => g.1.2 latent
  change (j.cell (j.A.h x t)).2.markWait = _
  rw [eq,Control.put_markWait]
  simp only [Control.assembled,ite_eq_right no]

/-- A nearly spent timer: the member has been there since s. -/
theorem spent_resident (f : funded j.s) (test : FrontTests j.A x s t)
    (age : Seventeen.young j.A x s t) (st : s ≤ t)
    (short : t ≤ s+((1549000:ℕ):Time)*j.s.high) (live : member j.A x t)
    (spent : (j.fields.delay (j.h x t)).val < 100000) : MemberRun j.A x s t := by
  refine ⟨j.ground,st,?_,fun z h => test.check (.inl rfl) h.1 h.2⟩
  by_contra! gone
  obtain ⟨z,hz,no⟩ := gone
  obtain ⟨u,b,dir,sb,born⟩ := restoration j.ground (j.protocol f).table test age le_rfl live
    ⟨z,hz,no⟩
  have run : MemberRun j.A x b t :=
    ⟨j.ground,born.ordered,born.held,fun z h => test.check (.inl rfl) (sb.le.trans h.1) h.2⟩
  have := delay_left run (short.trans (add_le_add_left sb.le _)) (born_timer f born)
  omega

/-- A nearly spent timer: the calls since s read the member open or beside a dying higher load. -/
theorem spent_open (run : MemberRun j.A x s t) (short : t ≤ s+((1549000:ℕ):Time)*j.s.high)
    (spent : (j.fields.delay (j.h x t)).val < 100000) (lo : s+2*j.s.high ≤ z) (hi : z ≤ t) :
    ∃ i, s ≤ i ∧ i < z ∧ z < i+2*j.s.high ∧ unsettled (readAt j.fields x i) := by
  have sz : s ≤ z := le_self_add.trans lo
  obtain ⟨i,si,iz,near₀,auth⟩ := (run.until sz hi).latest lo
  refine ⟨i,si,iz,near₀,?_⟩
  obtain ⟨_,_,real,q⟩ := j.clearClock.update _ _ auth
    (by rw [j.fields.actor]; exact run.active ⟨si,iz.le.trans hi⟩)
    (by rw [j.fields.actor]; exact run.active ⟨sz,hi⟩)
  rw [real ⟨atTime j.h i,x,rfl⟩] at q
  have write := congrArg (fun z => z.2.2.1) q
  change (repairControl (readAt j.fields x i) (j.fields.delay (j.h x i))).2.2 =
    j.fields.delay (j.h x z) at write
  refine low_geometric _ (j.fields.delay (j.h x i)) ?_
  rw [write]
  exact spent_cutoff run le_rfl short spent sz hi

/-- A band member read open late in a constant stretch was open on that side all along. -/
theorem Support.Fixed.side (h : Support.Fixed j x r a b) (f : funded j.s) (left : 45 ≤ r.L)
    (right : r.R+45 ≤ j.s.Q) (lk : r.L ≤ k) (kr : k < r.R)
    (run : MemberRun j.A (Seventeen.baseAt j.A x k) a b) (date : i ∈ Set.Icc a b)
    (ex : anyExposed (readAt j.fields (Seventeen.baseAt j.A x k) i)) :
    ∃ side, ∀ v ∈ Set.Icc (a+41*j.s.high) i, ¬j.contact (Seventeen.baseAt j.A x k) side v := by
  obtain ⟨side,ex⟩ := ex
  have m : (j.A.F (j.A.h (Seventeen.baseAt j.A x k) i)).kind = .member := run.live i date
  have bare := ((member_exposed _ _ m).mp ex).1
  refine ⟨side,fun v hv meet => ?_⟩
  have dv : v ∈ Set.Icc a b := ⟨le_self_add.trans hv.1,hv.2.trans date.2⟩
  have inner := h.inner side (by omega) dv (run.live v dv) (by cases side <;> simp <;> omega)
  have peer : ∃ m < j.s.Q, near j.A (Seventeen.baseAt j.A x k) side = Seventeen.baseAt j.A x m := by
    cases side
    · exact ⟨k-1,by omega,by
        obtain ⟨i,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
        rw [prior_site]; rfl⟩
    exact ⟨k+1,by omega,forward_site j.A x k⟩
  obtain ⟨n,on,site⟩ := peer
  have now := (h.lasts f on site run inner hv.1 hv.2 date.2 meet).2
  have adj₀ := observesSide (j:=side) j.issuer (j.ground.regular.legal i) (run.tests i date)
    (j.ground.letters _ now.1).1 (j.ground.letters _ now.2.1) (p.fits_ink j.n now.2.2.2.1)
  have addr : (Gap15.Fields.nearby (A:=j.A) (Seventeen.baseAt j.A x k) i).adjacent side = true := by
    change (ports j.M.L (Gap15.Fields.nearby (A:=j.A) (Seventeen.baseAt j.A x k) i)).adjacent side =
      true at adj₀
    simp only [ports] at adj₀
    split at adj₀
    · exact adj₀
    contradiction
  refine bare ⟨addr,?_⟩
  change siblings (j.fields.repair (j.A.h (Seventeen.baseAt j.A x k) i)).toActor.toCell
    (j.fields.repair ((Gap15.Fields.nearby (A:=j.A) (Seventeen.baseAt j.A x k) i).side side)).toActor.toCell
      side
  rw [j.fields.actor,j.fields.actor,Gap15.contactSite (A:=j.A) addr]
  exact now

namespace RecoveryWindow
variable {e : j.RecoveryWindow} {q₀ : ℕ}

/-- Three different pitches of the band cannot all have been read open near the end of one constant
stretch. -/
theorem Urgent.no_three (q : e.Urgent q₀ v a b) (f : funded j.s) (lane : e.Lane r)
    (h : Support.Fixed j e.y r c t) (long : c+351*j.s.high ≤ t)
    (start : v+51190*j.s.high ≤ c) (last : t ≤ v+60000000*j.s.high) (seen : e.planted r a t)
    (P : Fin 3 → ℕ) (inj : Function.Injective P) (lo : ∀ n, r.L ≤ P n) (hi : ∀ n, P n < r.R)
    (run : ∀ n, MemberRun j.A (Seventeen.baseAt j.A e.y (P n)) c t)
    (ex : ∀ n, ∃ i, i < t ∧ t < i+2*j.s.high ∧
      anyExposed (readAt j.fields (Seventeen.baseAt j.A e.y (P n)) i)) : False := by
  have big {s t : Time} (st : s ≤ t) : c+s*j.s.high ≤ c+t*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _
  have way (n) : ∃ side, ∀ v ∈ Set.Icc (c+41*j.s.high) (c+41*j.s.high+308*j.s.high),
      ¬j.contact (Seventeen.baseAt j.A e.y (P n)) side v := by
    obtain ⟨i,it,ti,open'⟩ := ex n
    have late : c+349*j.s.high ≤ i := by
      refine (lt_of_add_lt_add_right (a:=2*j.s.high) ?_).le
      rw [add_assoc,←add_mul]
      exact (le_of_eq (by norm_num)).trans_lt (long.trans_lt ti)
    obtain ⟨side,cut⟩ := h.side f lane.l lane.h (lo n) (hi n) (run n)
      ⟨le_self_add.trans late,it.le⟩ open'
    refine ⟨side,fun v hv => cut v ⟨hv.1,hv.2.trans (le_trans (le_of_eq ?_) late)⟩⟩
    ring
  choose S cut using way
  have top : c+41*j.s.high+308*j.s.high ≤ t := by
    rw [add_assoc,←add_mul]
    exact (le_of_eq (by norm_num)).trans ((big (by norm_num : (349:Time) ≤ 351)).trans long)
  have pair (m n : Fin 3) (ne : P m < P n) (same : S m = S n) : False := by
    refine q.one_open f lane (side:=S m) (lo m) ne (hi n) (s:=c+41*j.s.high)
      (start.trans le_self_add) (top.trans last)
      (fun k o z y => seen k o z ⟨y.1,y.2.trans top⟩)
      (fun z hz => ⟨(run m).live z ⟨le_self_add.trans hz.1,hz.2.trans top⟩,cut m z hz⟩)
      (fun z hz => ⟨(run n).live z ⟨le_self_add.trans hz.1,hz.2.trans top⟩,?_⟩)
    rw [same]; exact cut n z hz
  obtain ⟨m,n,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt S (by simp)
  rcases lt_trichotomy (P m) (P n) with lt|eq|gt
  · exact pair m n lt same
  · exact ne (inj eq)
  exact pair n m gt same.symm
end RecoveryWindow
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.spent_resident
#print axioms Gacs.Paper.Frontier.Stage.spent_open
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.no_three
