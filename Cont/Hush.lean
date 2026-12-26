module

public import Cont.Limbside
public import Cont.Calmly

/-! **No order to extend is due at a full arm to the left** in the growth window, if nothing beyond its far end offers growth to the right.
The cells of the arm point to the left, so none of them has written a growth wish to the right. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

section call
variable {s : Level} {i : Ten.Input (Control.S s)} {d : Control.D s} {dir : Bool}

theorem wish_grows (f : Follows i d) (lv : d.kind.live) (w : d.repair.wish dir = .growth dir) : growingTo i dir := by
  by_contra no
  have ne : wishStep i dir ≠ .growth dir := fun e => no (growth_wish e)
  obtain ⟨x,rfl⟩ := f.on lv.1
  rw [put_repair] at w
  change (if _ then Kind.latent else wishStep i dir) = Kind.growth dir at w
  split at w
  · exact Kind.noConfusion w
  · exact ne w

/-- **A growth cell to the left has written no growth wish to the right.** -/
theorem left_wish (f : Follows i d) (g : d.kind = .growth false) : d.repair.wish true ≠ .growth true := by
  intro w
  have lv : d.kind.live := by rw [g]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
  have h := wish_grows f lv w
  rcases h.2.2.2.2.1 with x|x
  · have l : i.center.2.kind.live := by
      rcases x.1 with e|e <;> rw [show i.center.2.kind = _ from e] <;> exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
    have k := (arm_motion f l lv (by rw [g]; exact fun h => Kind.noConfusion h)).2.1
    rw [g] at k
    have k' : i.center.2.kind = .growth false := k
    rcases x.1 with e|e <;> · have := k'.symm.trans (show i.center.2.kind = _ from e); simp at this
  · have := (f.keeps x.2 lv).1
    rw [g] at this
    exact Kind.noConfusion this

end call

variable {p : Design} {d : ℝ} {j : Stage p d} {z x y : ℤ} {a N m q : ℕ} {t : Time} {dir : Bool}

/-- A stored wish was written at a read less than two upper dwells before. -/
theorem wish_read (o : viewed j.A y t) (warm : j.A.M.P.upper ≤ t) (lv : (j.data y t).kind.live) :
    ∃ u, u < t ∧ t < u+2*j.A.M.P.upper ∧ Follows (j.readControl y u) (j.data y t) := by
  obtain ⟨u,u1,u2,pr⟩ := recent_input j.ground o lv warm
  exact ⟨u,u1,u2,j.physical (atTime j.A.h u) y _ pr⟩

/-- A side which shows an age is a present cell. -/
theorem side_old {u : Time} (h : 0 < ((j.readControl x u).side dir).2.repair.age.val) : 
    ((j.readControl x u).side dir).2.kind.live := by
  let r := Ten.neighborhood j.A.M.L j.A.M.B (atTime j.A.h u) x
  have e0 : ((j.readControl x u).side dir).2 = (j.cell ((ports j.A.M.L r).side dir)).2 := rfl
  rw [e0] at h ⊢
  by_cases seen : seenLetter j.A.M.L (r.side dir)
  · have e1 : (ports j.A.M.L r).side dir = r.side dir := by simp only [ports]; exact ite_eq_left seen
    rw [e1]
    exact ⟨(p.present j.n _).mp seen.1,fun e => seen.2 ((p.latent_iff j.n _).mpr e)⟩
  · have e1 : (ports j.A.M.L r).side dir = j.A.M.L.vacancy.vac := by simp only [ports]; exact ite_eq_right seen
    rw [e1] at h
    have v : j.cell j.A.M.L.vacancy.vac = vac j.s := p.peeks j.n
    rw [v] at h
    exact absurd h (lt_irrefl _)

namespace Clean
variable (C : Clean j z a N)
include C

theorem limb_hush (nN : q ≤ N) (F : limbFull j z a false q) (R : limbRoot j z a false q) (m1 : 1 ≤ m) (mQ : m ≤ j.s.Q)
    (young : limbAge j z a false m q ≤ linkAt j.s)
    (west : ∀ y, z-2*(j.s.B:ℤ) < y → y ≤ z-j.s.B → (j.data y (date a q)).kind.live → (j.data y (date a q)).repair.wish true ≠ .growth true)
    (dir g : Bool) : ¬dueExt (j.readControl (pt j z (pit j false m)) (date a q)) dir g := by
  intro due
  have arm := F.arms m m1 mQ
  have good (m : ℕ) (m1 : 1 ≤ m) (mQ : m ≤ j.s.Q) : limbGood j z a false m q := .inr ⟨m1,F.arms m m1 mQ⟩
  have hc : (front (j.readControl (pt j z (pit j false m)) (date a q))).center.kind = .growth false := arm.1
  have less := due.1.2.2.1.1
  have wi := due.1.2.2.2.1
  change stronger dir (((front (j.readControl (pt j z (pit j false m)) (date a q))).side dir).wish (!dir)) _ at less
  rw [wi,hc] at less
  have gt : g = true := by
    cases dir <;> cases g <;> revert less <;> simp [stronger,Fourteen.ext,Kind.strength]
  subst gt
  cases dir with
  | true =>
    refine due.1.2.2.2.2.2 (.inl ⟨arm.1,?_⟩)
    rcases Nat.eq_or_lt_of_le m1 with h|h
    · subst h
      have link := limb_link (m := 0) (.inl ⟨rfl,R⟩) (good 1 le_rfl mQ) (F.root young)
      obtain ⟨adj,sd⟩ := C.limb_in (D := false) (m := 0) mQ nN link
      refine ⟨adj,?_⟩
      change siblings _ ((cells (j.readControl (pt j z (pit j false (0+1))) (date a q))).side (!false)) true
      rw [sd]
      exact Thirteen.swap _ _ false link
    · obtain ⟨i,rfl⟩ : ∃ i, m = i+1 := ⟨m-1,by omega⟩
      have link := limb_link (good i (by omega) (by omega)) (good (i+1) m1 mQ) (F.links i (by omega) mQ)
      obtain ⟨adj,sd⟩ := C.limb_in (D := false) (m := i) mQ nN link
      refine ⟨adj,?_⟩
      change siblings _ ((cells (j.readControl (pt j z (pit j false (i+1))) (date a q))).side (!false)) true
      rw [sd]
      exact Thirteen.swap _ _ false link
  | false =>
    have wi' : ((j.readControl (pt j z (pit j false m)) (date a q)).side false).2.repair.wish true = .growth true := wi
    have old : 0 < ((j.readControl (pt j z (pit j false m)) (date a q)).side false).2.repair.age.val := (Nat.zero_le _).trans_lt due.1.2.1.1
    have seen := side_old old
    rcases Nat.lt_or_ge m j.s.Q with h|h
    · have link := limb_link (good m m1 mQ) (good (m+1) (by omega) h) (F.links m m1 h)
      obtain ⟨adj,_⟩ := C.limb_out (D := false) h nN link
      have sd : ((j.readControl (pt j z (pit j false m)) (date a q)).side false).2 = j.data (Gap15.near j.A (pt j z (pit j false m)) false) (date a q) :=
        (Stage.nearby (j := j) (x := pt j z (pit j false m)) (t := date a q) (i := false) adj).2
      rw [near_mate,pit_mate] at sd
      rw [sd] at wi'
      obtain ⟨k0,kQ⟩ := pit_body (j := j) (D := false) (m := m+1) (by omega) h
      have H := highN_pos j
      have w := C.warm
      obtain ⟨u,_,_,f⟩ := wish_read (j := j) (y := pt j z (pit j false (m+1))) (t := date a q) (fun v v1 v2 => by
          refine C.tests _ (by omega) (by omega) v ((date_le.mpr (Nat.zero_le q)).trans (v2.le.trans ?_)) (v1.trans (date_le.mpr nN))
          exact add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num)) _)
        (by
          change j.s.high ≤ _
          rw [← high_cast]
          unfold date
          exact_mod_cast (by omega : highN j.s ≤ a+q)) (by
          have := (F.arms (m+1) (by omega) h).1
          change (limb j z a false (m+1) q).kind.live
          rw [this]
          exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩)
      exact left_wish f (F.arms (m+1) (by omega) h).1 wi'
    · obtain rfl : m = j.s.Q := by omega
      obtain ⟨y,ny,sd⟩ := side_seen (j := j) seen.1
      have p0 : pt j z (pit j false j.s.Q) = z := by
        rw [pit_end]; unfold pt endAddr; simp
      rw [p0] at ny
      rw [sd] at wi' seen
      have ly : (j.data y (date a q)).kind.live := seen
      have lz : (j.data z (date a q)).kind.live := by
        have := arm.1
        unfold limb at this
        rw [p0] at this
        change (atCell j.A ⟨z,date a q⟩).kind.live
        rw [this]
        exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
      simp only [Ten.nearSide,Bool.false_eq_true,ite_false] at ny
      refine west y ny.1 ?_ ly wi'
      by_contra! c
      have : y = z := live_apart ly lz (by rw [abs_lt]; constructor <;> linarith [ny.2])
      linarith [ny.2]

end Clean
end
end Gacs.Paper.SteadyBirth
