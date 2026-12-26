module

public import Tide23.Slab
public import Tide23.Guard

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15 Seventeen.Locus
open Stage WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}
  {a c t : Time} {o y : ℤ} {k i : ℕ} {d : Bool}


namespace Tide
variable {x z m : ℤ} {s : Level} {u : Time}

/-- The three integer translates of an upper colony on one side. -/
def offset (d : Bool) (m : ℤ) := if d then 0 ≤ m ∧ m ≤ 2 else -2 ≤ m ∧ m ≤ 0
def base (s : Level) (x m : ℤ) := x+m*(s.next.B:ℤ)
def pocket (s : Level) (o y : ℤ) (d : Bool) :=
  if d then o ≤ y ∧ y < o+(s.next.B:ℤ) else o-(s.next.B:ℤ) < y ∧ y ≤ o

theorem choose_offset (diff : y ≠ x) (near : |y-x| < 3*(s.next.B:ℤ)) :
    ∃ d m, offset d m ∧ pocket s (base s x m) y d := by
  rw [abs_lt] at near
  rcases diff.lt_or_gt with lt|gt
  · by_cases h : x-(s.next.B:ℤ) < y
    · exact ⟨false,0,by norm_num [offset],by simp [pocket,base];omega⟩
    by_cases u : x-2*(s.next.B:ℤ) < y
    · refine ⟨false,-1,by norm_num [offset],?_⟩
      simp [pocket,base];omega
    refine ⟨false,-2,by norm_num [offset],?_⟩
    simp [pocket,base];omega
  by_cases h : y < x+(s.next.B:ℤ)
  · exact ⟨true,0,by norm_num [offset],by simp [pocket,base];omega⟩
  by_cases u : y < x+2*(s.next.B:ℤ)
  · refine ⟨true,1,by norm_num [offset],?_⟩
    simp [pocket,base];omega
  refine ⟨true,2,by norm_num [offset],?_⟩
  simp [pocket,base];omega

theorem offset.limits (marg : offset d m) (s : Level) (x : ℤ) :
    leftEdge s x d ≤ base s x m ∧ base s x m ≤ leftEdge s x d+2*(s.next.B:ℤ) := by
  have nn : 0 ≤ (s.next.B:ℤ) := by omega
  unfold offset at marg
  unfold leftEdge base
  split at marg <;> rename_i k <;> simp only [k,Bool.false_eq_true,ite_true,ite_false]
  all_goals
    have lo := mul_le_mul_of_nonneg_right marg.1 nn
    have hi := mul_le_mul_of_nonneg_right marg.2 nn
    omega

/-- Recover the true signed address before folding modulo Q. -/
theorem Row.cell (row : Row j e a c d) (part : offset d m)
    (site : k < j.s.Q) (date : u ∈ Set.Icc a c) :
    let l := atCell j.A ⟨Nineteen.place j.s (base j.s e.x m) k,u⟩
    l.kind = .germ ∧ l.addr.val = (k:ℤ)+m*j.s.Q := by
  have ok : lane j.s d ((k:ℤ)+m*j.s.Q) := by
    have nn : 0 ≤ (j.s.Q:ℤ) := by omega
    cases d <;> simp only [offset,lane,Bool.false_eq_true,ite_true,ite_false] at part ⊢
    all_goals
      have lo := mul_le_mul_of_nonneg_right part.1 nn
      have hi := mul_le_mul_of_nonneg_right part.2 nn
      omega
  have eq : Nineteen.place j.s (base j.s e.x m) k =
      across j.s e.x ((k:ℤ)+m*j.s.Q) := by
    rw [Nineteen.place,base,across,(limits j.s).1,Nat.cast_mul]; ring
  rw [eq]
  exact row _ ok u date

theorem Row.present (row : Row j e a c d) (part : offset d m)
    (site : k < j.s.Q) (date : u ∈ Set.Icc a c) :
    atIndex j.r j.h (base j.s e.x m) k u := by
  have prior := row.cell part site date
  have live : (atCell j.A ⟨Nineteen.place j.s (base j.s e.x m) k,u⟩).kind.live := by
    rw [prior.1];trivial
  refine ⟨(j.ground.letters _ live).1,?_⟩
  change (atCell j.A ⟨Nineteen.place j.s (base j.s e.x m) k,u⟩).addr.val % (j.s.Q:ℤ) = (k:ℤ)
  rw [prior.2,Int.add_mul_emod_self_right,Int.emod_eq_of_lt (by omega) (by omega)]

theorem Row.outside (row : Row j e a c d) (part : offset d m) (away : m ≠ 0)
    (site : k < j.s.Q) (date : u ∈ Set.Icc a c) :
    let l := atCell j.A ⟨Nineteen.place j.s (base j.s e.x m) k,u⟩
    l.kind = .germ ∧ ¬innerAddr j.s l.addr.val := by
  have prior := row.cell part site date
  refine ⟨prior.1,?_⟩
  rw [prior.2,innerAddr]
  have nn : 0 ≤ (j.s.Q:ℤ) := by omega
  rcases away.lt_or_gt with l|l
  · have h := mul_le_mul_of_nonneg_right (show m ≤ -1 by omega) nn
    omega
  have h := mul_le_mul_of_nonneg_right (show 1 ≤ m by omega) nn
  omega

/-- The extra lower pitch is for a nonaligned leftmost observation. -/
theorem collar (part : offset d m)
    (range : base s x m-(s.B:ℤ) ≤ z ∧ z ≤ base s x m+(s.next.B:ℤ))
    (close : 25*|y-z| ≤ (s.next.B:ℤ)) : band s x d y := by
  have bound := part.limits s x
  have lo := neg_le_abs (y-z)
  have hi := le_abs_self (y-z)
  have size := width s
  have pos := (limits s).2.1
  unfold band
  omega

def endPitch (s : Level) (d : Bool) := if d then 0 else s.Q-1

theorem outer_edge (s : Level) (d : Bool) (y : ℤ) :
    endPitch s d < s.Q ∧ Outer s y (Nineteen.place s y (endPitch s d)) d := by
  have size := reach_modulus s
  constructor
  · unfold endPitch;split <;> omega
  intro n h
  cases d
  · refine ⟨((s.Q-1:ℕ):ℤ)-n,?_,?_,?_⟩
    · simp only [Locus.ray,Nineteen.place,endPitch,sign,Bool.false_eq_true,ite_false]
      ring
    · unfold innerAddr;omega
    · simp only [Bool.false_eq_true,ite_false,center];omega
  refine ⟨(n:ℤ),?_,?_,?_⟩
  · simp [Locus.ray,Nineteen.place,endPitch,sign]
  · unfold innerAddr;omega
  · simp only [ite_true,center];omega

theorem edge_range (side : pocket s o y d) :
    o-(s.B:ℤ) < Nineteen.place s y (endPitch s d) ∧
    Nineteen.place s y (endPitch s d) < o+(s.next.B:ℤ) := by
  have size := reach_modulus s
  have pos := (limits s).2.1
  cases d <;> simp only [pocket,endPitch,Bool.false_eq_true,ite_true,ite_false] at side ⊢
  · have eq : Nineteen.place s y (s.Q-1) = y+(s.next.B:ℤ)-s.B := by
      rw [Nineteen.place,Nat.cast_sub (by omega),Nat.cast_one,(limits s).1,Nat.cast_mul];ring
    rw [eq]
    omega
  simp only [Nineteen.place,Nat.cast_zero,zero_mul,add_zero]
  omega

theorem edge_near (l : o-(s.B:ℤ) < z) (r : z < o+(s.next.B:ℤ)) :
    ∃ k < s.Q, |Nineteen.place s o k-z| < (s.B:ℤ) := by
  by_cases h : o ≤ z
  · rw [(limits s).1,Nat.cast_mul] at r
    obtain ⟨i,on,a,b⟩ := SelfOrg.locate (X:=s.Q) (limits s).2.1 h r
    refine ⟨i,on,?_⟩
    rw [abs_lt,Nineteen.place]
    omega
  refine ⟨0,by have := reach_modulus s;omega,?_⟩
  simp only [Nineteen.place,Nat.cast_zero,zero_mul,add_zero]
  rw [abs_lt]
  have pos := (limits s).2.1
  omega

variable {P w r : Time}

theorem pitch_in (site : k < s.Q) :
    o-(s.B:ℤ) ≤ Nineteen.place s o k ∧ Nineteen.place s o k ≤ o+(s.next.B:ℤ) := by
  have B : 0 < (s.B:ℤ) := by exact_mod_cast (limits s).2.1
  have hi := mul_lt_mul_of_pos_right (show (k:ℤ) < (s.Q:ℤ) by omega) B
  have lo := mul_nonneg (show 0 ≤ (k:ℤ) by omega) B.le
  rw [Nineteen.place,(limits s).1,Nat.cast_mul]
  omega

/-- At least one of the two quarter positions has its entire four
percent neighborhood protected through the actual birth. -/
theorem quarter (one : Joint j e P d) (pa : P ≤ a) (part : offset d m) :
    ∃ i < j.s.Q, ∀ z, 25*|z-Nineteen.place j.s (base j.s e.x m) i| ≤ (j.s.next.B:ℤ) →
      Quiet j.s j.L j.h z a e.v := by
  let q := j.s.Q/4
  have size := reach_modulus j.s
  have left : q < j.s.Q := by unfold q;omega
  have right : 3*q < j.s.Q := by unfold q;omega
  by_contra! fail
  obtain ⟨x,xNear,hx⟩ := fail q left
  obtain ⟨y,yNear,hy⟩ := fail (3*q) right
  have hit := (one x y (collar part (pitch_in left) xNear)
    (collar part (pitch_in right) yNear) _ _ _ _ pa le_rfl pa le_rfl hx hy).1
  have B : 0 < (j.s.B:ℤ) := by exact_mod_cast (limits j.s).2.1
  have sep := mul_le_mul_of_nonneg_right
    (show (j.s.Q:ℤ) ≤ 4*(q:ℤ)+3 by unfold q;omega) B.le
  have w := width j.s
  rw [← (show (j.s.next.B:ℤ) = (j.s.Q:ℤ)*j.s.B by rw [(limits j.s).1,Nat.cast_mul]),
      add_mul,mul_assoc] at sep
  rw [abs_le] at hit
  rw [Nineteen.place] at xNear yNear
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc] at yNear
  have lo := (mul_le_mul_of_nonneg_left (neg_le_abs _) (by decide : (0:ℤ) ≤ 25)).trans yNear
  have hi := (mul_le_mul_of_nonneg_left (le_abs_self _) (by decide : (0:ℤ) ≤ 25)).trans xNear
  omega

/-- The aligned competitors see only outer germs. Every other site
would force a conflicting lower residue on the same earlier dates. -/
theorem Epoch.exclude (h : Epoch j e P w k)
    (late : e.v ≤ t+halfRead j.s) (tv : t < e.v)
    (diff : y ≠ e.x) (near : |y-e.x| < 3*(j.s.next.B:ℤ)) :
    ¬standing j.r j.h y t := by
  obtain ⟨d,m,part,side⟩ := choose_offset diff near
  have one := h.joint d
  obtain ⟨r,sl⟩ := h.slab one
  have row := h.row sl
  let a := r+100*halfRead j.s
  let c := r+101*halfRead j.s
  have pa : P ≤ a := sl.after.trans le_self_add
  have H := high_pos j
  have L := large_half j
  have ready : 2*j.s.high ≤ a :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 10) zero_le).trans (h.early.trans pa)
  have room : a+100000000000*j.s.high ≤ c := by
    unfold a c
    rify at L ⊢;linarith only [L]
  have before : c+3*halfRead j.s ≤ e.v := by
    have limit := sl.latest
    apply le_trans _ h.before
    rw [h.wait]
    unfold c
    rify at H L limit ⊢;linarith only [H,L,limit]
  have span : e.v ≤ a+reachSpan j.s := h.span.trans (add_le_add_left pa _)
  by_cases same : base j.s e.x m = y
  · subst y
    have away : m ≠ 0 := by rintro rfl;simp [base] at diff
    obtain ⟨i,site,pre⟩ := quarter one pa part
    have short : a+2*j.s.high ≤ c :=
      (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans room
    refine outer_stamp ready ((add_le_add_left short _).trans before) span site pre
      (fun k site u date => ?_) late tv
    exact row.outside part away site ⟨date.1,date.2.trans short⟩
  have edges := outer_edge j.s d y
  have inside := edge_range side
  obtain ⟨i,site,close⟩ := edge_near inside.1 inside.2
  have fit (p) := collar (s:=j.s) (x:=e.x) (y:=p)
    (z:=Nineteen.place j.s y (endPitch j.s d)) part ⟨inside.1.le,inside.2.le⟩
  have finish : c ≤ r+2000*halfRead j.s := by
    unfold c
    rify at H L ⊢;linarith only [H,L]
  exact last_pitch ready room before span edges.1 edges.2
    (fun p l => (sl.quiet p (fit p l)).inside le_self_add finish)
    (fun p q lp lq fp fq =>
      (one p q (fit p lp) (fit q lq) _ _ _ _ pa le_rfl pa le_rfl fp fq).1)
    same close (fun _ date => row.present part site date) late tv

theorem Epoch.clear (h : Epoch j e P w k) :
    ∃ a < e.v, ∀ t, a < t → t < e.v → ∀ y, standing j.r j.h y t →
      3*(j.s.next.B:ℤ) ≤ |y-e.x| := by
  obtain ⟨l,lv,vac⟩ := e.old
  have pos : 0 < halfRead j.s := lt_of_lt_of_le
    (mul_pos (by norm_num) (high_pos j)) (large_half j)
  refine ⟨max l (e.v-halfRead j.s),max_lt lv (tsub_lt_self (zero_le.trans_lt lv) pos),?_⟩
  intro t after before y on
  by_cases same : y = e.x
  · subst y
    have grid := Nineteen.grid (Assembly.receiver.design g).qread j.w j.n
    have live := (Twenty.covered j.r j.h grid).mp on
    have old := vac t ((le_max_left _ _).trans_lt after) before
    exact False.elim ((congrArg j.U.L.present old).mp live j.U.L.vacancy.empty)
  have late := tsub_le_iff_right.mp ((le_max_right _ _).trans after.le)
  exact le_of_not_gt fun near => h.exclude late before same near on

end Tide

/-- The recent physical condition alone supplies a common left
endpoint. No source projection or previous capture is used. -/
theorem RecentGerm.clear (h : RecentGerm j e) :
    ∃ a < e.v, ∀ t, a < t → t < e.v → ∀ y, standing j.r j.h y t →
      3*(j.s.next.B:ℤ) ≤ |y-e.x| := by
  obtain ⟨P,w,k,early,wait,before,span,inside,quiet,stock,germ,addr⟩ := h
  exact Tide.Epoch.clear (j:=j) (e:=e) (P:=P) (w:=w) (k:=k)
    ⟨early,wait,before,span,inside,quiet,stock,germ,addr⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
