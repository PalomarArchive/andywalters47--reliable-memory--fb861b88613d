module

public import Middle22.MarkRun
public import Gacs.Paper.Gap15.ClockCohortWrite
public import Finish.Sweep
public import Gacs.Paper.S17.LossChoice
public import Gacs.Paper.S17.Relight.GuardAlign

/-! CLAUDE_1, 23 December 2026. §§16.4, 17.2. A whole colony whose marks lie in at most 42 columns stays whole at
every age, the turnover of the period included. To leave, an exit site needs 43 marked members in a row beside it,
and such a run is stored only if the members were there. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {e : ℝ} {j : Stage p e} {o : ℤ} {a b c t u v w : Time} {n L R : ℕ} {dir : Bool}

/-- Outside the columns from L to R no site of the row is marked past its decision. -/
def bare (j : Stage p e) (o : ℤ) (L R : ℕ) (w : Time) :=
  ∀ k < j.s.Q, k < L ∨ R ≤ k → j.s.process < (stateRow j.r j.h o w k).age.val →
    (stateRow j.r j.h o w k).doomed = false

/-- Clean reads over two dwells give the view of a site. -/
theorem guard_view (on : n < j.s.Q) (safe : j.pitchGuard o c t) (late : c+2*j.s.high ≤ u) (ut : u ≤ t) :
    viewed j.A (Nineteen.place j.s o n) u := by
  intro v vu near₀
  have deep : c+j.s.high < v := by
    change u < v+j.s.high at near₀
    rw [two_mul,← add_assoc] at late
    exact lt_of_add_lt_add_right (late.trans_lt near₀)
  have ok := safe n on v ⟨le_self_add.trans deep.le,vu.trans ut⟩
  exact ⟨⟨fun _ h => False.elim ((le_add_self.trans_lt deep).not_ge h),fun _ => ok⟩,ok⟩

/-- With marks in at most 42 columns no marked site near its last age has a full run of marks beside it. -/
theorem thin_depth (safe : j.pitchGuard o c t) (cap : R ≤ L+42) (room : 42 ≤ n ∧ n+42 < j.s.Q)
    (thin : ∀ w ∈ Set.Icc c t, j.bare o L R w) (long : c+100*j.s.high ≤ t)
    (mem : member j.A (Nineteen.place j.s o n) t)
    (flag : (j.data (Nineteen.place j.s o n) t).core.val.doomed = true)
    (site : (j.data (Nineteen.place j.s o n) t).core.val.addr.val = (n:ℤ))
    (late : j.s.U ≤ (j.data (Nineteen.place j.s o n) t).core.val.age.val+5)
    (out : if dir then center j.s ≤ (n:ℤ) else (n:ℤ) ≤ center j.s) :
    ((j.data (Nineteen.place j.s o n) t).doomDepth dir).val ≠ healSpan := by
  intro full
  have pos : (0:Time) ≤ j.s.high := zero_le
  have more {x y : Time} (h : x ≤ y) : x*j.s.high ≤ y*j.s.high := mul_le_mul_of_nonneg_right h pos
  have pitch (l : ℕ) (hl : l ≤ 42) : ∃ k < j.s.Q, k = (if dir then n+l else n-l) ∧
      Nineteen.place j.s o n+(l:ℤ)*(sign dir*j.A.M.B) = Nineteen.place j.s o k := by
    cases dir
    · refine ⟨n-l,by omega,by simp,?_⟩
      change o+(n:ℤ)*j.s.B+(l:ℤ)*((-1:ℤ)*j.s.B) = o+((n-l:ℕ):ℤ)*j.s.B
      rw [Nat.cast_sub (by omega)]; ring
    refine ⟨n+l,by omega,by simp,?_⟩
    change o+(n:ℤ)*j.s.B+(l:ℤ)*((1:ℤ)*j.s.B) = o+((n+l:ℕ):ℤ)*j.s.B
    push_cast; ring
  have span {l : ℕ} (hl : l ≤ 42) : (l:Time)*(2*j.A.M.P.upper) ≤ 84*j.s.high := by
    have : (l:Time) ≤ 42 := by exact_mod_cast hl
    calc (l:Time)*(2*j.A.M.P.upper) ≤ 42*(2*j.A.M.P.upper) := mul_le_mul_of_nonneg_right this zero_le
      _ = 84*j.s.high := by change 42*(2*j.s.high) = _; ring
  have back {u : Time} (h : t ≤ u+84*j.s.high) : c+2*j.s.high ≤ u := by
    refine le_of_add_le_add_right (a:=84*j.s.high) (le_trans ?_ (long.trans h))
    rw [add_assoc,←add_mul]
    exact add_le_add_right (more (by norm_num)) c
  obtain ⟨u,ut,tu,-,aged,-,hot⟩ := run_far (j:=j) (dir:=dir) 42 le_rfl (x:=Nineteen.place j.s o n) (t:=t)
    (fun l hl u hu ut => by
      obtain ⟨k,kQ,-,eq⟩ := pitch l hl.le
      rw [eq]
      exact guard_view kQ safe (back (hu.trans (add_le_add_right (span hl.le) _))) ut)
    (by
      have : ((42:ℕ):Time)+1 = 43 := by norm_num
      rw [this]
      refine le_trans (le_of_eq (?_ : _ = 86*j.s.high)) ((more (by norm_num)).trans (le_add_self.trans long))
      change 43*(2*j.s.high) = _
      ring)
    mem flag (by omega) (by rw [site]; exact out) (by rw [full]; unfold healSpan delta; omega)
  obtain ⟨k,kQ,far,eq⟩ := pitch 42 le_rfl
  rw [eq] at hot aged
  have dates := decision_room j.s
  have here : L ≤ n ∧ n < R := by
    by_contra off
    exact Bool.false_ne_true ((thin t ⟨le_self_add.trans long,le_rfl⟩ n (by omega) (by omega) (by
      change _ < (j.data (Nineteen.place j.s o n) t).core.val.age.val
      omega)).symm.trans flag)
  refine Bool.false_ne_true ((thin u ⟨le_self_add.trans (back (tu.trans (add_le_add_right (span le_rfl) _))),ut⟩
    k kQ ?_ (by
      change _ < (j.data (Nineteen.place j.s o k) u).core.val.age.val
      omega)).symm.trans hot)
  cases dir <;> simp only [Bool.false_eq_true,ite_true,ite_false] at far <;> omega

/-- So no site of such a row leaves at the end of its period. -/
theorem thin_end (safe : j.pitchGuard o c t) (cap : R ≤ L+42) (on : n < j.s.Q)
    (thin : ∀ w ∈ Set.Icc c t, j.bare o L R w) (long : c+110*j.s.high ≤ t)
    (row : Nineteen.cohort j.r j.h o t) :
    ¬(Control.ending (j.readControl (Nineteen.place j.s o n) t) ∧
      (j.data (Nineteen.place j.s o n) t).core.val.doomed = true) := by
  rintro ⟨fin,flag⟩
  have pos : (0:Time) ≤ j.s.high := zero_le
  have more {x y : Time} (h : x ≤ y) : x*j.s.high ≤ y*j.s.high := mul_le_mul_of_nonneg_right h pos
  have mem : member j.A (Nineteen.place j.s o n) t := (row.2 n on).2
  have site : (j.data (Nineteen.place j.s o n) t).core.val.addr.val = (n:ℤ) :=
    memberAddresses row.1.1 (fun k h => j.registered (row.2 k h).2) n on
  have size := (stages j.s).1
  have big : j.s.stop+4*j.s.Q = j.s.U := rfl
  have last₀ : (j.data (Nineteen.place j.s o n) t).core.val.age.val = j.s.U-1 := fin.1
  have spot : Control.midway j.s (j.data (Nineteen.place j.s o n) t).core.val.addr.val := fin.near mem flag
  rw [site] at spot
  have room : 42 ≤ n ∧ n+42 < j.s.Q := by
    unfold Control.midway center at spot
    omega
  rcases fin.2.2.2.2.2.2 mem flag with mid|⟨_,_,_,side,⟨_,link,_⟩,closer,run⟩
  · change (j.data (Nineteen.place j.s o n) t).core.val.addr.val = center j.s at mid
    rw [site] at mid
    have view₀ := guard_view on safe ((add_le_add_right (more (by norm_num : (2:Time) ≤ 110)) c).trans long) le_rfl
    have live : (atCell j.A ⟨Nineteen.place j.s o n,t⟩).kind.live := by
      change (j.A.F (j.A.h (Nineteen.place j.s o n) t)).kind.live
      rw [show (j.A.F (j.A.h (Nineteen.place j.s o n) t)).kind = .member from mem]; trivial
    have warm : j.A.M.P.upper ≤ t := by
      refine le_trans ?_ (le_add_self.trans long)
      change j.s.high ≤ _
      simpa only [one_mul] using more (show (1:Time) ≤ 110 by norm_num)
    obtain ⟨u,ut,tu,made,_⟩ := reads_back j.ground view₀ live warm
    have f : Control.Follows (j.readControl (Nineteen.place j.s o n) u) (j.data (Nineteen.place j.s o n) t) :=
      j.physical (atTime j.h u) _ _ made
    obtain ⟨here,old,mark,age⟩ := mark_kept f mem flag (by omega)
    change (j.data (Nineteen.place j.s o n) t).core.val.age.val ≤
      (j.data (Nineteen.place j.s o n) u).core.val.age.val+1 at age
    have site' : (j.data (Nineteen.place j.s o n) u).core.val.addr.val = (n:ℤ) := by
      rw [← site]; exact congrArg (fun a => a.val) old
    have dates := Seventeen.decision_room j.s
    have keep := (mark_out f here mem (by
      change j.s.U < (j.data (Nineteen.place j.s o n) u).core.val.age.val+7*j.s.Q
      omega) (by
      change (j.data (Nineteen.place j.s o n) u).core.val.age.val ≠ j.s.process
      omega) flag).2
    refine keep (.inr ⟨here,?_,?_,fun k => ?_⟩)
    · change j.s.U ≤ (j.data (Nineteen.place j.s o n) u).core.val.age.val+2
      omega
    · change (j.data (Nineteen.place j.s o n) u).core.val.addr.val = center j.s
      rw [site',mid]
    refine thin_depth (L:=L) (R:=R) (fun k h w z => safe k h w ⟨z.1,z.2.trans ut.le⟩) cap room
      (fun w h => thin w ⟨h.1,h.2.trans ut.le⟩) ?_ here mark site' (by omega) ?_
    · refine le_of_add_le_add_right (a:=2*j.s.high) (le_trans ?_ (long.trans tu.le))
      rw [add_assoc,←add_mul]
      exact add_le_add_right (more (by norm_num)) c
    cases k <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> omega
  have next : ((Control.cells (j.readControl (Nineteen.place j.s o n) t)).side side).addr.val =
      (j.data (Nineteen.place j.s o n) t).core.val.addr.val+sign side := link.next
  refine thin_depth (L:=L) (R:=R) (dir:=!side) safe cap room thin
    ((add_le_add_right (more (by norm_num)) c).trans long) mem flag site (by omega) ?_ run
  unfold Thirteen.ahead centerDist at closer
  rw [next] at closer
  change |(j.data (Nineteen.place j.s o n) t).core.val.addr.val+sign side-center j.s| <
    |(j.data (Nineteen.place j.s o n) t).core.val.addr.val-center j.s| at closer
  rw [site] at closer
  generalize (n:ℤ) = A at closer ⊢
  cases side <;> simp only [sign,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,ite_false] at closer ⊢
  · by_contra! far
    rw [abs_of_nonpos (by omega),abs_of_neg (by omega)] at closer
    omega
  by_contra! far
  rw [abs_of_nonneg (by omega),abs_of_pos (by omega)] at closer
  omega

/-- One step: every site of such a row is still a member. -/
theorem thin_keep (on : n < j.s.Q) (warm : a+2*j.M.P.upper ≤ v) (cap : R ≤ L+42)
    (long : c+110*j.s.high ≤ a) (safe : j.pitchGuard o c v)
    (held : ∀ w ∈ Set.Ico a v, Nineteen.cohort j.r j.h o w)
    (thin : ∀ w ∈ Set.Ico c v, j.bare o L R w) : member j.A (Nineteen.place j.s o n) v := by
  let y := Nineteen.place j.s o n
  have pos := j.M.P.pos
  have big := pos.trans_le j.M.P.ordered
  have ca : c ≤ a := le_self_add.trans long
  have one : a+j.M.P.upper ≤ v :=
    (add_le_add le_rfl (by rw [two_mul];exact le_self_add)).trans warm
  have date : a < v := (lt_add_of_pos_right a big).trans_le one
  let P := fun z => (j.A.F z).kind = .member
  have priorGood (w : Time) (h : w ∈ Set.Ico a v) : P (j.h y w) := ((held w h).2 n on).2
  by_cases prev : switch j.h y v
  case neg =>
    by_contra present
    obtain ⟨t,bt,tv,sw,absent,_⟩ := firstExit (x:=y) (P:=P)
      j.ground.regular.right j.ground.regular.finite date.le (priorGood a ⟨le_rfl,date⟩) present
    have eq := le_antisymm tv (le_of_not_gt fun f => absent (priorGood t ⟨bt.le,f⟩))
    exact prev (eq ▸ sw)
  obtain ⟨u,sw,step,_⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt date) prev
  have was : P (j.h y u) := by
    rcases le_total a u with h|h
    · exact priorGood _ ⟨h,step.1⟩
    change P (j.A.h y u)
    rw [←throughout j.ground.regular.right step h date]
    exact priorGood a ⟨le_rfl,date⟩
  have active : (j.A.F (j.h y u)).kind.live := by rw [show (j.A.F (j.h y u)).kind = .member from was]; trivial
  have occ := (j.ground.letters _ active).1
  obtain ⟨t,ut,lag,time,_,read⟩ := Fourteen.observation j.ground.tests j.ground.regular.right
    j.ground.regular.finite sw step occ (safe n on v ⟨ca.trans date.le,le_rfl⟩)
  have weak : t ∈ Set.Ico a v :=
    ⟨(lt_of_add_lt_add_right (one.trans_lt time)).le,
      (lt_add_of_pos_right _ (by positivity : 0 < j.M.P.lower/4)).trans_le lag⟩
  have row := held t weak
  have clean := safe n on t ⟨ca.trans weak.1,weak.2.le⟩
  have f : Control.Follows (j.readControl y t) (j.data y v) := j.physical (atTime j.h t) y _ read
  by_contra lost
  rcases departure f (row.2 n on).2 lost with go|⟨_,_,cause⟩
  · exact thin_end (L:=L) (R:=R) (fun k h w z => safe k h w ⟨z.1,z.2.trans weak.2.le⟩) cap on
      (fun w h => thin w ⟨h.1,h.2.trans_lt weak.2⟩) (long.trans weak.1) row go
  refine covered_cut (i:=j.readControl y t) (row.2 n on).2 (j.cohort_read on row clean) ?_
  rcases cause with h|h
  · exact .inr (.inr (.inl h))
  exact .inr (.inr (.inr (.inl h)))

theorem thin_next (f : funded j.s) (warm : a+2*j.M.P.upper ≤ v) (cap : R ≤ L+42)
    (long : c+110*j.s.high ≤ a) (safe : j.pitchGuard o c v)
    (held : ∀ w ∈ Set.Ico a v, Nineteen.cohort j.r j.h o w)
    (thin : ∀ w ∈ Set.Ico c v, j.bare o L R w) : Nineteen.cohort j.r j.h o v := by
  have big := j.M.P.pos.trans_le j.M.P.ordered
  have date : a < v := (lt_add_of_pos_right a (by positivity)).trans_le warm
  have sur (i : ℕ) (g : i < j.s.Q) := thin_keep g warm cap long safe held thin
  have run (i : ℕ) (g : i < j.s.Q) : MemberRun j.A (Nineteen.place j.s o i) a v := by
    refine ⟨j.ground,date.le,?_,fun w h => safe i g w ⟨(le_self_add.trans long).trans h.1,h.2⟩⟩
    rintro w ⟨l,r⟩
    rcases r.eq_or_lt with rfl|d
    · exact sur _ g
    exact ((held w ⟨l,d⟩).2 i g).2
  have lives (i : ℕ) (g : i < j.s.Q) : (stateRow j.r j.h o v i).kind.live := by
    have m : (stateRow j.r j.h o v i).kind = .member := sur i g
    rw [m]; trivial
  have bond (i : ℕ) (g : i+1 < j.s.Q) :
      siblings (stateRow j.r j.h o v i) (stateRow j.r j.h o v (i+1)) true := by
    have link := j.glue_at (r:=true) f (run i (Nat.lt_of_succ_lt g))
      (by rw [(j.pitch_next o i).1]; exact run _ g) warm
      (fun t y => by rw [(j.pitch_next o i).1]; exact (held _ y).1.1.2 i g)
    rw [(j.pitch_next o i).1] at link
    exact link
  refine ⟨⟨⟨lives,bond⟩,?_⟩,fun i g => ⟨(j.ground.letters _ (lives i g)).1,sur _ g⟩⟩
  intro i g
  exact ((run i g).fixed (j.table f)).trans ((held _ ⟨le_rfl,date⟩).1.2 i g)

/-- **A whole row with few marks lasts.** Two dwells of a whole row carry it as far as the reads are clean and the
marks stay in the same 42 columns. -/
theorem thin_until (f : funded j.s) (cap : R ≤ L+42) (long : c+110*j.s.high ≤ a) (safe : j.pitchGuard o c b)
    (start : ∀ t ∈ Set.Icc a b, t < a+2*j.M.P.upper → Nineteen.cohort j.r j.h o t)
    (thin : ∀ t ∈ Set.Icc c b, (∀ w ∈ Set.Icc a t, Nineteen.cohort j.r j.h o w) → j.bare o L R t)
    (date : t ∈ Set.Icc a b) : Nineteen.cohort j.r j.h o t := by
  let P := fun c : Config ℤ j.L.S => Nineteen.cohort j.r (fun z _ => c z) o 0
  refine row_induction (g:=j.h) j.gridline P ?_ date
  intro u h old
  rcases lt_or_ge u (a+2*j.M.P.upper) with before|after
  · exact start u h before
  exact thin_next (L:=L) (R:=R) f after cap long (fun k r w z => safe _ r w ⟨z.1,z.2.trans h.2⟩)
    (fun w z => old w z) (fun w z => thin w ⟨z.1,z.2.le.trans h.2⟩ fun x y => old x ⟨y.1,y.2.trans_lt z.2⟩)

end
end Gacs.Paper.Frontier.Stage

#print axioms Gacs.Paper.Frontier.Stage.thin_until
