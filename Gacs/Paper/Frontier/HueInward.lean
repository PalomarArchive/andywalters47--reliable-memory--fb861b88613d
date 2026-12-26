module

public import Gacs.Paper.Frontier.HueOwnTrace
public import Gacs.Paper.Gap15.ClockInwardBody
public import Gacs.Paper.Gap15.ClockPriorRun

/-! §§16.4, 21.12. An arm which may still send leads back to a member of its body. The way goes through cells of one color which stand side by side
at the read. This is `inward_body` with the trace. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1200000
open WorkBand.Cycle.Shelter.Duet.FirstInk (Strand Rope)
open Cradle.Splice (Tinted)
variable {p : Design} {e : ℝ} (j : Stage p e) {o x y : ℤ} {a b u v m : Time} {n k : ℕ} {d : Bool}

/-- Every place which ever belongs to o is clean up to b. -/
def cleanFor (o : ℤ) (b : Time) := ∀ x t, resident j.r j.h o ⟨x,t⟩ → ∀ q ≤ b, guard j.M j.h x q true

/-- From x at v a trace of color d leads to a member of the body of o, not before a. -/
def rooted (d : Bool) (o x : ℤ) (a v : Time) : Prop :=
  ∃ y q, a ≤ q ∧ q ≤ v ∧ Trace (Rope j d o) j.s.B x v y q ∧ resident j.r j.h o ⟨y,q⟩ ∧ (headAt j.r j.h ⟨y,q⟩).kind = .member

variable {j}

theorem livesOn (h : resident j.r j.h o ⟨x,v⟩) : j.present x v := (p.present _ _).mpr h.1.1

theorem onGrid (h : resident j.r j.h o ⟨x,v⟩) : (j.s.B:ℤ) ∣ x-o ∧ |x-o| ≤ 4*((j.s.Q:ℤ)*j.s.B) := by
  have e : x = o+(headAt j.r j.h ⟨x,v⟩).addr.val*(j.s.B:ℤ) := h.2.2
  have near := (headAt j.r j.h ⟨x,v⟩).addr.property
  generalize (headAt j.r j.h ⟨x,v⟩).addr.val = i at e near
  refine ⟨⟨i,by linarith⟩,?_⟩
  change i ∈ Set.Ico (-(2*(j.s.Q:ℤ))) (3*(j.s.Q:ℤ)) at near
  rw [Set.mem_Ico] at near
  have b0 : 0 < (j.s.B:ℤ) := by exact_mod_cast (limits j.s).2.1
  rw [e,add_sub_cancel_left,abs_mul,abs_of_pos b0,←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ b0.le
  rw [abs_le]
  omega

/-- A cell which stands from m to v on the grid of o is one strand. -/
theorem strandOn (up : j.s.n ≠ 0) (clean : ∀ q ≤ v, guard j.M j.h x q true) (on : ∀ q ∈ Set.Icc m v, j.present x q)
    (ink : j.hue (j.h x v) = d) (grid : (j.s.B:ℤ) ∣ x-o ∧ |x-o| ≤ 4*((j.s.Q:ℤ)*j.s.B)) : ∀ q ∈ Set.Icc m v, Rope j d o x q := fun q h =>
  ⟨⟨⟨on q h,by
    rw [←ink]
    exact (j.keep_hue up h.2 (fun u _ uv => clean u uv) fun u l r => on u ⟨h.1.trans l,r⟩).symm⟩,grid.1⟩,grid.2⟩

theorem rooted.stay (R : j.rooted d o x a m) (mv : m ≤ v) (held : ∀ q ∈ Set.Icc m v, Rope j d o x q) :
    j.rooted d o x a v := by
  obtain ⟨y,q,aq,qm,tr,res,mem⟩ := R
  exact ⟨y,q,aq,qm.trans mv,(Trace.stay mv held).append tr,res,mem⟩

theorem rooted.hop {c : Bool} (R : j.rooted d o (Ten.shift x c j.M.B) a m) (mv : m ≤ v) (held : ∀ q ∈ Set.Icc m v, Rope j d o x q) :
    j.rooted d o x a v := by
  obtain ⟨y,q,aq,qm,tr,res,mem⟩ := R
  refine ⟨y,q,aq,qm.trans mv,.step mv held ?_ tr,res,mem⟩
  change Ten.shift x c j.s.B = _ ∨ Ten.shift x c j.s.B = _
  cases c <;> simp [Ten.shift]

theorem rooted.here (av : a ≤ v) (res : resident j.r j.h o ⟨x,v⟩) (mem : (headAt j.r j.h ⟨x,v⟩).kind = .member)
    (ink : j.hue (j.h x v) = d) : j.rooted d o x a v :=
  ⟨x,v,av,le_rfl,.stay le_rfl fun q h => by rw [le_antisymm h.2 h.1]; exact ⟨⟨⟨livesOn res,ink⟩,(onGrid res).1⟩,(onGrid res).2⟩,res,mem⟩

/-- Between two switches the state stands still. -/
theorem still_since {c : Time} (last : ∀ t, t ≤ v → switch j.h x t → t ≤ c) {q : Time} (cq : c ≤ q) (qv : q ≤ v) :
    j.h x q = j.h x v := by
  by_contra diff
  obtain ⟨w,sw',wv,ch⟩ := Thirteen.change_between j.ground.regular.right qv (fun e => diff e.symm)
  exact (cq.trans_lt sw').not_ge (last w wv ch)

/-- `arm_issuer` with the contact at the read. -/
theorem arm_issuer_near (act : Control.Follows (j.inputAt x u) (j.data x v)) (silent : (j.data x u).kind = .latent)
    (now : resident j.r j.h o ⟨x,v⟩) (out : (headAt j.r j.h ⟨x,v⟩).kind ≠ .member) :
    ∃ c, (j.inputAt x u).adjacent c = true ∧ resident j.r j.h o ⟨Ten.shift x c j.M.B,u⟩ ∧
      |Ten.shift x c j.M.B-x| = (j.s.B:ℤ) ∧
      (headAt j.r j.h ⟨Ten.shift x c j.M.B,u⟩).age = (headAt j.r j.h ⟨x,v⟩).age ∧
      radius j.r j.h ⟨Ten.shift x c j.M.B,u⟩+1 = radius j.r j.h ⟨x,v⟩ := by
  obtain ⟨b,c,i,rule,_,ad,eq,fit,child⟩ := act.nongerm silent now.1 now.2.1
  have zz : (j.data x v).kind = c := congrArg (fun y : Cell j.s => y.kind) child
  obtain ⟨g,kind,_⟩ := rule.2.2.resolve_left (fun h => out (zz.trans h.1))
  let y := Ten.shift x b j.M.B
  have see := (animate_iff _ _).mp ad
  have adj : (j.inputAt x u).adjacent b = true := see.2.2
  have read : ((Control.front (j.inputAt x u)).side b).toCell = headAt j.r j.h ⟨y,u⟩ :=
    congrArg (fun z => z.repair.toCell) (nearby adj).2
  have sib := animation (Control.front (j.inputAt x u)).center.toCell _ b eq fit
  rw [← child,read] at sib
  let z := headAt j.r j.h ⟨y,u⟩
  let k := headAt j.r j.h ⟨x,v⟩
  have link : z.addr.val = k.addr.val + sign b := by
    change (headAt j.r j.h ⟨y,u⟩).addr.val = (j.data x v).repair.toCell.addr.val + sign b
    rw [← read,child];exact eq
  have loc : y = x+sign b*j.s.B := by
    change Ten.shift x b j.s.B = _
    cases b <;> simp [Ten.shift,sign,sub_eq_add_neg]
  have rad := parent_radius (c:=k) (z:=z) (zz.trans kind) (j.legal_read x v) link
  refine ⟨b,adj,⟨sib.1.2.1,?_,?_⟩,?_,sib.2.1.symm,rad⟩
  · intro bad
    apply now.2.1
    apply zz.trans
    exact fit.2.2.1.mpr (by rwa [read])
  · change y = o+z.addr.val*j.s.B
    rw [link,add_mul,← add_assoc,← show x = o + k.addr.val * j.s.B from now.2.2,loc]
  change |y-x| = _
  rw [loc,add_sub_cancel_left,abs_mul,show |sign b| = 1 by cases b <;> decide,one_mul,
    abs_of_nonneg (by positivity)]

/-- `inward_read` with the contact at the read. -/
theorem inward_read_near (f : Gap15.funded j.s) (now : j.thin o x v n)
    (cap : n ≤ Gap15.stopAt j.s) (pos : j.armStart o v)
    (off : ¬purgeAt (neighborsAt j.A x v) (j.A.F (j.A.h x v)).depth) :
    ∃ c, (j.inputAt x v).adjacent c = true ∧ resident j.r j.h o ⟨Ten.shift x c j.M.B,v⟩ ∧
      radius j.r j.h ⟨Ten.shift x c j.M.B,v⟩+1 = radius j.r j.h ⟨x,v⟩ ∧
      (headAt j.r j.h ⟨Ten.shift x c j.M.B,v⟩).age.val ≤ n+1 := by
  obtain ⟨b,g,kind,no⟩ := j.thin_parent now cap
  have touch : supportsAt (neighborsAt j.A x v) b := by
    by_contra h
    exact off ⟨b,⟨now.1.1,h,no⟩,.inr (.inl now.2.1)⟩
  let y := Gap15.near j.A x b
  have kin : siblings (headAt j.r j.h ⟨x,v⟩) (headAt j.r j.h ⟨y,v⟩) b :=
    (Locus.contact touch).1
  have early := now.2.2.trans cap
  have h := f.cover
  have young : (headAt j.r j.h ⟨x,v⟩).age.val < j.s.U-1 := by omega
  have positive : 0 < (headAt j.r j.h ⟨x,v⟩).age.val :=
    pos _ now.1.1 now.1.2.1 now.1.2.2 now.2.1
  have sib := kin.2.2.1.resolve_right (fun c => by
    rcases c.crossing with h|h
    · exact positive.ne' h.2.1
    exact young.ne h.2.2)
  refine ⟨b,touch.1.1,⟨kin.2.1,mt sib.2.2.1.mpr now.1.2.1,?_⟩,
    parent_radius kind (j.legal_read x v) sib.2.1,?_⟩
  · change Ten.shift x b j.s.B = _
    change _ = o+(headAt j.r j.h ⟨y,v⟩).addr.val*(j.s.B:ℤ)
    rw [sib.2.1,add_mul,← add_assoc,← show x = _ from now.1.2.2]
    cases b <;> simp [Ten.shift,sign,sub_eq_add_neg]
  have z := now.2.2
  change (headAt j.r j.h ⟨y,v⟩).age.val ≤ n+1
  rcases sib.1 with ⟨_,p⟩|⟨_,p⟩ <;> unfold Thirteen.layer at p <;> omega

/-- Back from v an arm was an arm of the same place all along, or it was woken by a cell beside it which is closer to the center. -/
theorem thin_back (dry : j.clearBand o a b) (now : j.thin o x v n)
    (old : a+2*j.s.high ≤ u) (uv : u+j.s.high ≤ v) (hi : v ≤ b) :
    (∀ t ∈ Set.Icc (u+j.s.high) v, j.thin o x t n) ∨
    ∃ m ∈ Set.Icc u v, (∀ q ∈ Set.Icc m v, j.present x q) ∧ ∃ c, (j.inputAt x m).adjacent c = true ∧
      resident j.r j.h o ⟨Ten.shift x c j.M.B,m⟩ ∧
      radius j.r j.h ⟨Ten.shift x c j.M.B,m⟩+1 = radius j.r j.h ⟨x,v⟩ ∧
      (headAt j.r j.h ⟨Ten.shift x c j.M.B,m⟩).age.val ≤ n := by
  suffices ∀ N : ℕ, ∀ v, ⌊v⌋₊ < N → j.thin o x v n → u+j.s.high ≤ v → v ≤ b →
    (∀ t ∈ Set.Icc (u+j.s.high) v, j.thin o x t n) ∨
    ∃ m ∈ Set.Icc u v, (∀ q ∈ Set.Icc m v, j.present x q) ∧ ∃ c, (j.inputAt x m).adjacent c = true ∧
      resident j.r j.h o ⟨Ten.shift x c j.M.B,m⟩ ∧
      radius j.r j.h ⟨Ten.shift x c j.M.B,m⟩+1 = radius j.r j.h ⟨x,v⟩ ∧
      (headAt j.r j.h ⟨Ten.shift x c j.M.B,m⟩).age.val ≤ n from this _ v (Nat.lt_succ_self _) now uv hi
  have reg := j.ground.regular
  intro N
  induction N with
  | zero => intro v h; omega
  | succ N ih =>
    intro v small now uv hi
    obtain ⟨c,cv,sw,eq,last⟩ := Thirteen.latest reg.right reg.finite x v
    have flat (q : Time) (cq : c ≤ q) (qv : q ≤ v) : j.h x q = j.h x v := still_since last cq qv
    have thinly {q w : Time} (h : j.h x q = j.h x w) (g : j.thin o x w n) : j.thin o x q n := by
      have := (j.data_eq h 0).1
      unfold thin resident at g ⊢
      rw [this]
      exact g
    have late (q : Time) (cq : c ≤ q) (qv : q ≤ v) : j.thin o x q n := thinly (flat q cq qv) now
    rcases le_or_gt c (u+j.s.high) with e|l
    · exact .inl fun t h => late t (e.trans h.1) h.2
    have cnow := late c le_rfl cv
    have cb := cv.trans hi
    obtain ⟨w,stamp,next,_⟩ := Thirteen.prior reg.finite (zero_le.trans_lt l) sw
    have deep : ¬j.fresh a c := ((old.trans le_self_add).trans_lt l).not_ge
    have here := (j.late_prior dry deep cb cnow.1 next).1
    have mid (q : Time) (wq : w ≤ q) (qc : q < c) : j.h x q = j.h x w := throughout reg.right next wq qc
    rcases (j.arm_back dry deep cb cnow.1 cnow.2.1 stamp next).2 with was|⟨off,_⟩
    · have wnow : j.thin o x w n := ⟨was.1,was.2.1,was.2.2.trans cnow.2.2⟩
      rcases lt_or_ge w (u+j.s.high) with lw|gw
      · refine .inl fun t h => ?_
        rcases lt_or_ge t c with r|r
        · exact thinly (mid t (lw.le.trans h.1) r) wnow
        exact late t r h.2
      have less : ⌊w⌋₊ < N := by
        obtain ⟨k,rfl⟩ := switches_integer j.gridline stamp
        obtain ⟨i,rfl⟩ := switches_integer j.gridline sw
        have a₁ : k < i := by exact_mod_cast next.1
        have a₂ : i ≤ ⌊v⌋₊ := Nat.le_floor cv
        rw [Nat.floor_natCast]
        omega
      rcases ih w less wnow gw (next.1.le.trans cb) with all|⟨m,hm,on,z,ad,res,rad,ag⟩
      · refine .inl fun t h => ?_
        rcases le_total t w with r|r
        · exact all t ⟨h.1,r⟩
        rcases lt_or_ge t c with q|q
        · exact thinly (mid t r q) wnow
        exact late t q h.2
      refine .inr ⟨m,⟨hm.1,hm.2.trans (next.1.le.trans cv)⟩,fun q h => ?_,z,ad,res,?_,ag⟩
      · rcases le_total q w with r|r
        · exact on q ⟨h.1,r⟩
        rcases lt_or_ge q c with s|s
        · exact livesOn (thinly (mid q r s) wnow).1
        exact livesOn (late q s h.2).1
      rw [rad]
      unfold radius
      rw [j.same_address wnow.1 now.1]
    have g := (j.clear_view dry _ c deep cb cnow.1 c le_rfl (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))).2
    obtain ⟨m,wm,mc,lim,same,hit⟩ := observation j.ground.tests reg.right reg.finite stamp next here g
    have mlt : m < c := (lt_add_of_pos_right _ (by have := j.M.P.pos; positivity : 0 < j.M.P.lower/4)).trans_le mc
    have silent : (j.data x m).kind = .latent := by
      change (j.cell (j.h x m)).2.kind = _
      rw [show j.h x m = j.h x w from same]
      exact by_contradiction fun h => off ⟨(p.present j.n _).mp here,h⟩
    obtain ⟨z,ad,res,_,ag,rad⟩ := arm_issuer_near (j.physical _ _ _ hit) silent cnow.1 cnow.2.1
    refine .inr ⟨m,⟨?_,mlt.le.trans cv⟩,fun q h => ?_,z,ad,res,?_,ag ▸ cnow.2.2⟩
    · exact le_of_add_le_add_right (l.le.trans lim.le)
    · rcases lt_or_ge q c with r|r
      · change j.M.L.present (j.h x q)
        rw [mid q (wm.le.trans h.1) r]
        exact here
      exact livesOn (late q r h.2).1
    rw [rad]
    unfold radius
    rw [j.same_address cnow.1 now.1]

/-- `inward_step` with the trace. -/
theorem inward_near (f : Gap15.funded j.s) (dry : j.clearBand o a b) (now : j.thin o x v n) (cap : n ≤ Gap15.stopAt j.s)
    (lo : paidPitch j.s (a+2*j.s.high) j.s.Q ≤ u) (hi : v ≤ b) (time : u+267*j.s.high ≤ v) :
    ∃ m ∈ Set.Icc u v, (∀ q ∈ Set.Icc m v, j.present x q) ∧ ∃ c, (j.inputAt x m).adjacent c = true ∧
      resident j.r j.h o ⟨Ten.shift x c j.M.B,m⟩ ∧
      radius j.r j.h ⟨Ten.shift x c j.M.B,m⟩+1 = radius j.r j.h ⟨x,v⟩ ∧
      (headAt j.r j.h ⟨Ten.shift x c j.M.B,m⟩).age.val ≤ n+1 := by
  have old : a+2*j.s.high ≤ u := le_self_add.trans lo
  have one : u+j.s.high ≤ v := (add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num)) _).trans time
  rcases thin_back dry now old one hi with live|⟨m,hm,on,c,ad,res,rad,ag⟩
  swap
  · exact ⟨m,hm,on,c,ad,res,rad,ag.trans (Nat.le_succ _)⟩
  have c : IntervalChecks j.M j.h x (u+j.s.high) v := by
    refine ⟨j.ground.tests,j.ground.regular.right,j.ground.regular.finite,
      fun t l r => (j.ground.letters _ (live t ⟨l,r⟩).1.1).1,fun t l r => ?_⟩
    have h : a+2*j.s.high < t := old.trans_lt
      ((lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered)).trans_le l)
    exact (j.clear_view dry _ t h.not_ge (r.trans hi) (live t ⟨l,r⟩).1 t le_rfl
      (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))).2
  obtain ⟨t,l,r,off⟩ := (actualPurge j).interrupt c (by
    change u+j.s.high+266*j.s.high ≤ v
    rwa [show u+j.s.high+266*j.s.high = u+267*j.s.high by ring])
  have run := live t ⟨l,r⟩
  have t₀ : u ≤ t := le_self_add.trans l
  obtain ⟨c,ad,res,rad,age'⟩ := inward_read_near f run cap (j.zero_clear f dry (lo.trans t₀) (r.trans hi)) off
  refine ⟨t,⟨t₀,r⟩,fun q h => livesOn (live q ⟨l.trans h.1,h.2⟩).1,c,ad,res,?_,age'⟩
  unfold radius at rad ⊢
  rw [← j.same_address run.1 now.1]
  exact rad

/-- `inward_body` with the trace. -/
theorem rooted_young (up : j.s.n ≠ 0) (f : Gap15.funded j.s) (dry : j.clearBand o a b) (clean : j.cleanFor o b)
    (now : resident j.r j.h o ⟨x,v⟩) (young : (headAt j.r j.h ⟨x,v⟩).age.val ≤ n)
    (span : radius j.r j.h ⟨x,v⟩ < k) (cap : n+k ≤ Gap15.stopAt j.s)
    (lo : depthTime j.s a k ≤ v) (hi : v ≤ b) (ink : j.hue (j.h x v) = d) : j.rooted d o x a v := by
  induction k generalizing n x v with
  | zero => omega
  | succ k ih =>
    rw [depth_succ] at lo
    have av : a ≤ v := (le_self_add.trans le_self_add).trans (le_self_add.trans (le_self_add.trans lo))
    by_cases mem : (headAt j.r j.h ⟨x,v⟩).kind = .member
    · exact .here av now mem ink
    obtain ⟨m,⟨l,r⟩,on,c,ad,res,rad,ag⟩ := inward_near f dry ⟨now,mem,young⟩ (by omega) le_self_add hi lo
    have held := strandOn up (fun q h => clean x v now q (h.trans hi)) on ink (onGrid now)
    have ink' : j.hue (j.h (Ten.shift x c j.M.B) m) = d := (nearby_hue up ad).symm.trans (held m ⟨le_rfl,r⟩).1.1.2
    exact (ih res ag (by omega) (by omega) l (r.trans hi) ink').hop r held

#print axioms rooted_young
end
end Gacs.Paper.Frontier.Stage
