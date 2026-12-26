module

public import Mine.ShoreReach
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

/-! A colony that covers one of our end pitches with its centre well inside our row. Beyond that end a birth of it can
only come from the next pitch further in. So the first member of it there would need one in our own end pitch, which
stands for 140 dwells after the strike and is barred afterwards. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {a b c t u v w T : Time} {i k n m : ℕ} {x O : ℤ}
namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- No member of another colony overlaps an unstruck pitch of ours from the stamp to 140 dwells after the strike. -/
theorem rim_own (f : funded j.s) (on : k < j.s.Q) (clear : ¬e.scar k) (diff : e.y ≠ O) (on' : n < j.s.Q)
    (near : |Nineteen.place j.s e.y k-Nineteen.place j.s O n| < (j.s.B:ℤ)) (lo : b ≤ t) (hi : t ≤ v+140*j.s.high) :
    ¬belonging j.A O (Nineteen.place j.s O n) t := by
  intro mem
  have stop : t ≤ e.v := hi.trans (le_trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) q.room.le)
  have first : a ≤ b := le_self_add.trans q.land.near.le
  have held : MemberRun j.A (Nineteen.place j.s e.y k) a t :=
    ⟨j.ground,first.trans lo,fun w h => (le_total w b).elim (fun g => (q.live on clear).live w ⟨h.1,g⟩)
      (fun g => q.no_loss on clear g (h.2.trans hi)),
      fun w h => q.tested on clear h.1 (h.2.trans stop)⟩
  have name := q.still_at f on held
  have ours : belonging j.A e.y (Nineteen.place j.s e.y k) t := by
    refine ⟨?_,held.live t ⟨first.trans lo,le_rfl⟩⟩
    change e.y+(k:ℤ)*j.s.B-(j.markAt (Nineteen.place j.s e.y k) t).addr.val*j.s.B = e.y
    rw [name]; ring
  exact clash j.ok.1.1 diff near (present_member (c:=j.c) (M:=j.M) rfl ours j.ground on)
    (present_member (c:=j.c) (M:=j.M) rfl mem j.ground on')

/-- Ten dwells before the stamp and up to it none does either, if its centre is well inside our row. -/
theorem rim_past (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) {c : Bool} (diff : e.y ≠ O)
    (on : n < j.s.Q) (near : |Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ))
    (edge : if c then (n:ℤ)+200 ≤ center j.s else center j.s+200 ≤ (n:ℤ)) (lo : b ≤ t+10*j.s.high) (hi : t ≤ b) :
    ¬belonging j.A O (Nineteen.place j.s O n) t := by
  intro mem
  have size := q.core.size
  have oni : (if c then 0 else j.s.Q-1) < j.s.Q := by split <;> omega
  rcases q.land.choice with same|gone
  · have row := q.first.row t (hi.trans same.le) (by
      rw [←same]
      refine lo.trans (add_le_add_right ?_ _)
      unfold settleSpan settleDwells
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      exact_mod_cast (show 10 ≤ min 900000000000 j.s.Q by omega))
    exact clash j.ok.1.1 diff near ⟨(row.2.2 _ oni).1.1,row.1.2 _ oni⟩
      (present_member (c:=j.c) (M:=j.M) rfl mem j.ground on)
  refine q.near_no_foreign_inner f init big (c:=c) (m:=0) diff on near edge (by decide) (t:=t)
    (by simpa [Nineteen.place] using mem) (lo.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)) (hi.trans (q.land.drySide.le.trans le_self_add))
    (.inr (.inl ((add_le_add_left hi _).trans gone.le)))

/-- A member of such a colony beyond our end was born, after the stamp less ten dwells, from the next pitch further in. -/
theorem rim_step (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) {c : Bool} (diff : e.y ≠ O)
    (on : n < j.s.Q) (near : |Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ))
    (edge : if c then (n:ℤ)+200 ≤ center j.s else center j.s+200 ≤ (n:ℤ)) (small : m ≤ 100)
    (safe : ∀ z s, hitAt j.s j.L j.h e.y e.a false z s →
      6*(j.s.B:ℤ) < (z-(O+((n:ℤ)-((m+1:ℕ):ℤ)*sign c)*j.s.B))*sign c)
    (mem : belonging j.A O (O+((n:ℤ)-((m+1:ℕ):ℤ)*sign c)*j.s.B) t)
    (lo : b ≤ t+10*j.s.high) (hi : t ≤ v+60000000*j.s.high) :
    ∃ u, b ≤ u+10*j.s.high ∧ u+j.s.low/4 ≤ t ∧ belonging j.A O (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) u := by
  have size := q.core.size
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have scale : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have center₀ : center j.s = (j.s.Q:ℤ)/2 := rfl
  obtain ⟨w,u₀,eq,warm,past,wait,prior⟩ := q.near_absent f init big diff near
  obtain ⟨A,hA⟩ : ∃ A, A = w+299999999990*j.s.high := ⟨_,rfl⟩
  have Ab : A+10*j.s.high = b := by rw [hA,eq]; ring
  have wA : w ≤ A := by rw [hA]; exact le_self_add
  have ready : 2*j.s.high ≤ A := warm.trans wA
  have At : A ≤ t := le_of_add_le_add_right (Ab.le.trans lo)
  have calm := q.near_lee_quiet f near (by omega : m+1 ≤ 300) eq hi safe
  obtain ⟨x,hx⟩ : ∃ x, x = O+((n:ℤ)-((m+1:ℕ):ℤ)*sign c)*j.s.B := ⟨_,rfl⟩
  have none' (z : Time) (l : b ≤ z+10*j.s.high) (h : z+3*j.s.high ≤ b)
      (own : belonging j.A O (O+((n:ℤ)-((m+1:ℕ):ℤ)*sign c)*j.s.B) z) : False := by
    refine q.near_no_foreign_inner f init big (c:=c) (m:=m+1) diff on near edge (by omega) own
      (l.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _))
      ((le_self_add.trans h).trans (q.land.drySide.le.trans le_self_add)) ?_
    rcases q.land.choice with same|gone
    · exact .inl (h.trans same.le)
    exact .inr (.inl ((add_le_add_left (le_self_add.trans h) _).trans gone.le))
  rw [←hx] at mem calm none'
  have next : Gap15.near j.A x c = O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B := by
    unfold Gap15.near
    change Ten.shift x c j.s.B = _
    rw [hx]
    push_cast
    cases c <;> simp [Ten.shift,sign] <;> ring
  rw [←next]
  obtain ⟨g,hg⟩ : ∃ g, g = A+7*j.s.high := ⟨_,rfl⟩
  have gb : g+3*j.s.high = b := by rw [hg,←Ab]; ring
  have Ag : A+j.s.high < g := by
    rw [hg]
    exact add_lt_add_right (lt_of_eq_of_lt (one_mul _).symm (mul_lt_mul_of_pos_right (by norm_num) pos)) _
  have wg : w ≤ g := wA.trans (le_self_add.trans Ag.le)
  rcases le_or_gt t g with early|gt
  · exact (none' t lo ((add_le_add_left early _).trans gb.le) mem).elim
  have col : Locus.Column j.A x A t := j.quiet_column (calm.inside wA le_rfl) ready
  have see (z : Time) (h : z ∈ Set.Icc A t) : viewed j.A x z := j.quiet_see (calm.inside wA le_rfl) ready h.1 h.2
  have reach := q.near_lee_dates eq hi
  have short : t ≤ A+reachSpan j.s := reach.trans (add_le_add_left wA _)
  have work := j.protocol f
  by_cases whole : Column.unbroken j.A x A t
  · exfalso
    have h := initial_segment col work.table whole mem Ag gt.le
    have before : A+j.A.M.P.upper < g := Ag
    have seen := see g ⟨le_self_add.trans Ag.le,gt.le⟩
    have seen' := see t ⟨At,le_rfl⟩
    by_cases now : (atCell j.A ⟨x,g⟩).kind = .member
    · exact none' g (by rw [hg,←Ab,add_assoc]; exact add_le_add_right le_add_self _) gb.le
        (h.current col work.table before le_rfl seen' seen now).1
    obtain ⟨hold⟩ := h.history col before le_rfl seen short
    have old := hold.old work.table now mem.2
    refine j.quiet_old f (calm.inside le_rfl gt.le) warm (gt.le.trans reach) (c:=w+299999999997*j.s.high) ?_
      (q.near_lee_past f near eq) on ?_ past ?_ prior (h.colony col work.table before le_rfl seen')
      ⟨h.2.2 _ ⟨le_rfl,gt.le⟩,now,old.trans (Nat.add_le_add_left hold.charges _)⟩
    · unfold Locus.reachSpan
      refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ zero_le) _
      exact_mod_cast (show 299999999997 ≤ 10000000*j.s.Q by omega)
    · rw [hx]
      unfold Nineteen.place
      rw [show O+((n:ℤ)-((m+1:ℕ):ℤ)*sign c)*(j.s.B:ℤ)-(O+(n:ℤ)*j.s.B) = -(((m+1:ℕ):ℤ)*sign c*j.s.B) by ring,abs_neg,
        abs_mul,abs_mul,show |sign c| = 1 by cases c <;> simp [sign],mul_one,Nat.abs_cast,Nat.abs_cast]
      exact mul_le_mul_of_nonneg_right (by omega) (by simp)
    refine wait.trans (le_min ?_ (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _))
    refine le_trans ?_ (le_self_add.trans Ag.le)
    rw [hA]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  obtain ⟨u,v',k,birth⟩ := col.broken work.table j.orders (Gap15.within_J
    (short.trans (add_le_add_right (le_self_add.trans (inside_full j.s)) _))) (by
      have h := work.table.budget.cover
      unfold Gap15.lossJ at h
      omega) mem whole
  have parent := birth.parent work.table col
  have z := (birth.grant.issued (birth.kept v' ⟨le_rfl,birth.latest⟩).2 work.heal).2.2.1.2.2.1
  change directionOK k (j.fields.repair _).toActor.toCell at z
  rw [j.fields.actor] at z
  have spot : addrAt j.A ⟨x,t⟩ = (n:ℤ)-((m+1:ℕ):ℤ)*sign c :=
    (matchPitch (c:=atCell j.A ⟨x,t⟩) (y:=x) (o:=O) hx mem.1 0 (by ring)).trans (add_zero _)
  have q' : (j.A.F (j.A.h (Gap15.near j.A x k) u)).addr.val = (n:ℤ)-((m+1:ℕ):ℤ)*sign c+sign k :=
    matchPitch (c:=atCell j.A ⟨Gap15.near j.A x k,u⟩) hx parent.1 (sign k) (by
      unfold Gap15.near
      change Ten.shift x k j.s.B = _
      cases k <;> simp [Ten.shift,sign,sub_eq_add_neg])
  have way : if c then (n:ℤ)-((m+1:ℕ):ℤ)*sign c+22 ≤ center j.s else center j.s+22 ≤ (n:ℤ)-((m+1:ℕ):ℤ)*sign c := by
    cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at edge ⊢ <;> omega
  have center₁ : center (atLevel p.base j.n) = center j.s := rfl
  have same : k = c := by
    unfold directionOK towards at z
    rw [q'] at z
    generalize (n:ℤ)-((m+1:ℕ):ℤ)*sign c = G at z way
    cases c <;> cases k <;> simp [sign,delta,abs_le] at z way ⊢ <;> omega
  subst k
  exact ⟨u,Ab.ge.trans (add_le_add_left birth.first.le _),birth.read.trans birth.latest,parent⟩

/-- No member of such a colony stands beyond our end at any date up to T, if the end pitch lets none in as long as none
stands next to it. -/
theorem rim_none (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) {c : Bool} (diff : e.y ≠ O)
    (on : n < j.s.Q) (near : |Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ))
    (edge : if c then (n:ℤ)+200 ≤ center j.s else center j.s+200 ≤ (n:ℤ))
    (clear : ¬e.scar (if c then 0 else j.s.Q-1))
    (safe : ∀ z s, hitAt j.s j.L j.h e.y e.a false z s →
      6*(j.s.B:ℤ) < (z-(O+((n:ℤ)-((1:ℕ):ℤ)*sign c)*j.s.B))*sign c)
    (last : T ≤ v+60000000*j.s.high)
    (close : ∀ u ∈ Set.Icc (v+140*j.s.high) T,
      (∀ w ∈ Set.Icc (v+22*j.s.high) u, ¬belonging j.A O (O+((n:ℤ)-((1:ℕ):ℤ)*sign c)*j.s.B) w) →
      ¬belonging j.A O (Nineteen.place j.s O n) u)
    (lo : b ≤ t+10*j.s.high) (hi : t ≤ T) (one : 1 ≤ m) (small : m ≤ 100) :
    ¬belonging j.A O (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) t := by
  have size := q.core.size
  have scale : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have low : 0 < j.s.low/4 := div_pos (limits j.s).2.2.1 (by norm_num)
  have oni : (if c then 0 else j.s.Q-1) < j.s.Q := by split <;> omega
  suffices all : ∀ N : ℕ, ∀ t, b ≤ t+10*j.s.high → t ≤ T → t < (N:Time)*(j.s.low/4) → ∀ m : ℕ, 1 ≤ m → m ≤ 100 →
      ¬belonging j.A O (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) t by
    obtain ⟨N,hN⟩ := Archimedean.arch (t+j.s.low/4) low
    rw [nsmul_eq_mul] at hN
    exact all N t lo hi ((lt_add_of_pos_right _ low).trans_le hN) m one small
  intro N
  induction N with
  | zero => intro t _ _ h; simp at h
  | succ N ih =>
    intro t lo hi stamp m one small mem
    obtain ⟨m,rfl⟩ : ∃ m', m = m'+1 := ⟨m-1,by omega⟩
    obtain ⟨u,ul,ut,par⟩ := q.rim_step f init big diff on near edge (by omega) (by
      intro z s h
      have away := safe z s h
      have more : 0 ≤ (m:ℤ)*j.s.B := by positivity
      rw [show O+((n:ℤ)-((1:ℕ):ℤ)*sign c)*(j.s.B:ℤ) = O+(n:ℤ)*j.s.B-j.s.B*sign c by push_cast; ring] at away
      rw [show O+((n:ℤ)-((m+1:ℕ):ℤ)*sign c)*(j.s.B:ℤ) = O+(n:ℤ)*j.s.B-j.s.B*sign c-(m:ℤ)*j.s.B*sign c by
        push_cast; ring]
      cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at away ⊢ <;> omega) mem lo (hi.trans last)
    have uT : u ≤ T := (le_self_add.trans ut).trans hi
    have before (w : Time) (wu : w ≤ u) : w < (N:Time)*(j.s.low/4) := by
      have h := ((add_le_add_left wu _).trans ut).trans_lt stamp
      rw [Nat.cast_succ,add_mul,one_mul] at h
      exact lt_of_add_lt_add_right h
    rcases Nat.eq_zero_or_pos m with zero|some'
    swap
    · exact ih u ul uT (before u le_rfl) m some' (by omega) par
    subst m
    have base : belonging j.A O (Nineteen.place j.s O n) u := by simpa [Nineteen.place] using par
    rcases le_total u b with ub|bu
    · exact q.rim_past f init big diff on near edge ul ub base
    rcases le_total u (v+140*j.s.high) with soon|late
    · exact q.rim_own f oni clear diff on near bu soon base
    refine close u ⟨late,uT⟩ (fun w hw => ih w ?_ (hw.2.trans uT) (before w hw.2) 1 le_rfl (by decide)) base
    exact (q.land.drySide.le.trans le_self_add).trans (hw.1.trans le_self_add)
end Urgent
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.rim_none
