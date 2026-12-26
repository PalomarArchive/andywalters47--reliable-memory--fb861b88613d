module

public import Centre22.Result
public import Gacs.Paper.Gap15.ClockReset
public import Gacs.Paper.Control.Tables

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.QuietFlag
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Control
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 2500000
variable {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s} {k : ℕ}

/-- Distance from the period cut, measured on the circular age register. -/
def close (x : Age s) (k : ℕ) : Prop := x.val ≤ k ∨ s.U ≤ x.val+k

def dark (x : Control.D s) (k : ℕ) : Prop :=
  close x.core.val.age k ∧ ∀ r, x.core.val.growing r = false

def premise (i : Ten.Input (Control.S s)) (z : Control.D s) (k : ℕ) : Prop :=
  (i.center.2.kind = .member → i.center.2.core.val.addr = z.core.val.addr → dark i.center.2 k) ∧
    ∀ r, i.adjacent r → (i.side r).2.kind = .member →
      (i.side r).2.core.val.addr.val = z.core.val.addr.val + sign r → dark (i.side r).2 k

def Goal (s : Level) := ∀ (i : Ten.Input (Control.S s)) (z : Control.D s) (k : ℕ),
  Follows i z → z.kind = .member → k < s.process → s.process+k < s.U →
    premise i z k → dark z (k+1)

theorem tight (x : Age s) (b : Bool) (h : close x k) :
    close (adjust x (sign b)) (k+1) := by
  have bound := x.isLt
  have : NeZero s.U := ⟨by omega⟩
  unfold close at *
  cases b with
  | false =>
    by_cases left : 0 < x.val
    · have eq : (x.val:ZMod s.U) + ((-1:ℤ).sign:ZMod s.U) = ((x.val-1:ℕ):ZMod s.U) := by
        rw [Nat.cast_sub left,Nat.cast_one,show (-1:ℤ).sign = -1 by decide]
        simp [sub_eq_add_neg]
      simp only [adjust,sign,Bool.false_eq_true,ite_false,eq,ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega : x.val-1 < s.U)]
      omega
    have eq : (x.val:ZMod s.U) + ((-1:ℤ).sign:ZMod s.U) = ((s.U-1:ℕ):ZMod s.U) := by
      rw [Nat.cast_sub (by omega),Nat.cast_one,show (-1:ℤ).sign = -1 by decide,
        show x.val = 0 by omega,Nat.cast_zero,ZMod.natCast_self]
      simp
    simp only [adjust,sign,Bool.false_eq_true,ite_false,eq,ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega : s.U-1 < s.U)]
    omega
  | true =>
    have eq : (x.val:ZMod s.U) + ((1:ℤ).sign:ZMod s.U) = ((x.val+1:ℕ):ZMod s.U) := by
      rw [Nat.cast_add,Nat.cast_one,show (1:ℤ).sign = 1 by decide]
      simp
    simp only [adjust,sign,ite_true,eq,ZMod.val_natCast]
    by_cases room : x.val+1 < s.U
    · rw [Nat.mod_eq_of_lt room];omega
    rw [show x.val+1 = s.U by omega,Nat.mod_self]
    omega

theorem age (h : close (cells i).center.age k) : close (ageOut i) (k+1) := by
  have stay : close (cells i).center.age (k+1) := by unfold close at *;omega
  unfold ageOut
  split
  · unfold rephase
    split_ifs <;> first | exact stay | exact tight _ _ h
  unfold movement marchStep
  dsimp only
  split
  · rename_i a
    unfold close at *
    rw [(plus_age a.2.2.1).1]
    omega
  exact stay

theorem index_member (x : Control.D s) (m : x.kind = .member) :
    index x.core.val.toHead = x.core.val.addr.val := by
  have l := x.core.property
  change x.core.val.toHead.kind = .member at m
  unfold Twelve.legal at l
  rw [m] at l
  exact Int.emod_eq_of_lt l.1 l.2

theorem local_bit (old : i.center.2.kind = .member)
    (matchAt : i.center.2.core.val.addr = z.core.val.addr)
    (h : premise i z k) (r : Bool) : keepGrow i r = false := by
  have off := (h.1 old matchAt).2 r
  have from_side (d : Bool) (grant : Lantern.admits i (some r) d) :
      (i.side d).2.core.val.growing r = false := by
    have both := grant.1
    have side := both.2.2
    have eq : (i.side d).2.core.val.addr.val = z.core.val.addr.val + sign d := by
      rw [←matchAt]
      have pair : siblings i.center.2.core.val (i.side d).2.core.val d := both.1.1.2
      rcases pair.2.2.1 with f|f
      · exact f.2.1
      have raw := f.address
      rw [index_member _ side,index_member _ old] at raw
      exact raw
    exact (h.2 d both.1.1.1 side eq).2 r
  unfold keepGrow Lantern.physical
  split_ifs <;> first | exact off | exact from_side _ (by assumption)

theorem preserve : Goal s := by
  intro i z k f m low high h
  have live : z.kind.live := by rw [m]; trivial
  have vac : i.center.2.kind ≠ .vac := fun c => f.vacant c live
  by_cases latent : i.center.2.kind = .latent
  · obtain ⟨d,c,y,request,_,anim,addr,_,out⟩ := f.nongerm latent live (by simp [m])
    have val : z.kind = c := congrArg (fun x : Cell s => x.kind) out
    rw [m] at val
    subst c
    have mem := (memberCall _ _ request).1
    have same : z.core.val.addr = y := congrArg (fun c : Cell s => c.addr) out
    rw [←same] at addr
    have paid := h.2 d (animate_iff _ _ |>.mp anim).2.2 mem addr
    have sameAge : z.core.val.age = (i.side d).2.core.val.age :=
      by have hEq := congrArg (fun c : Cell s => c.age) out; exact hEq
    have sameBit : z.core.val.growing = (i.side d).2.core.val.growing :=
      by have hEq := congrArg (fun c : Cell s => c.growing) out; exact hEq
    unfold dark
    rw [sameAge,sameBit]
    exact ⟨by have ha := paid.1;unfold close at *;omega,paid.2⟩
  have active : i.center.2.kind.live := ⟨vac,latent⟩
  have head := f.head live.1
  have color : z.core.val.growing = (Control.change i).core.val.growing := by
    obtain ⟨y,rfl⟩ := f.on live.1
    rw [put_core]
    rfl
  rcases (f.survivor active live).2 with ⟨_,liveEq⟩|⟨_,_,finEq⟩
  · rw [liveEq] at head color
    have old : i.center.2.kind = .member := (congrArg Head.kind head).symm.trans m
    have pos : i.center.2.core.val.addr = z.core.val.addr := (congrArg Head.addr head).symm
    have prior := (h.1 old pos).1
    have no : ¬Control.decision i := by
      intro dec
      have cut : i.center.2.core.val.age.val = s.process := dec.1
      unfold close at prior
      omega
    have drift : z.core.val.age = ageOut i := congrArg Head.age head
    refine ⟨drift.symm ▸ age prior,?_⟩
    intro r
    rw [color]
    change (liveCore i).val.growing r = false
    simp [liveCore,no,old,local_bit old pos h r]
  · rw [finEq] at head color
    have zero : z.core.val.age.val = 0 := congrArg (fun y => y.age.val) head
    exact ⟨Or.inl (zero.trans_le (Nat.zero_le _)),fun r => by rw [color];rfl⟩

end
end Gacs.Paper.Frontier.Stage.QuietFlag
namespace Gacs.Paper.Frontier.Cradle.Glass.FlagOwner
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.QuietFlag
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {o X x : ℤ} {d b T v u : Time} {N : ℕ}

/-- At the unlinked sender, even a transient permission forces an old owner. -/
def Old (j : MachineStage g) : Prop :=
  ∀ {o X x : ℤ} {d b T : Time} {D : Bool},
    j.clearBand o d T → d+10*j.s.high+12000000000*halfRead j.s ≤ T →
    LastOwner (g:=g) j o X b T → belonging j.A o x T →
    (j.data x T).core.val.growing D = true → b+12000000000*halfRead j.s < T

theorem episode (dry : j.clearBand o d T) (gap : AfterGap (g:=g) j o X b)
    (warm : d+10*j.s.high ≤ b) (left : N < j.s.process) (right : j.s.process+N < j.s.U) :
    ∀ n, n ≤ N → ∀ t x, t ≤ T → b ≤ t+2*j.s.high →
      t < b+n*(j.s.low/4) → belonging j.A o x t → dark (j.data x t) n := by
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have back (t : Time) (z : ℤ) (small : b ≤ t+2*j.s.high) (h : belonging j.A o z t) : b ≤ t := by
    by_contra! e
    apply gap.2 z t e _ h
    have q := (stages j.s).1
    exact small.trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show 2 ≤ 600*j.s.Q by omega)) zero_le) _)
  intro n
  induction n with
  | zero =>
    intro _ t x _ recent prior here
    rw [Nat.cast_zero,zero_mul,add_zero] at prior
    exact (prior.not_ge (back _ _ recent here)).elim
  | succ n ih =>
    intro cap t x stop recent cost here
    have bt := back t x recent here
    have cold : d+2*j.s.high < t := by
      refine lt_of_lt_of_le ?_ (warm.trans bt)
      exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) pos) _
    have resident_now : resident j.r j.h o ⟨x,t⟩ := by
      have own : x-(j.data x t).core.val.addr.val*j.s.B = o := here.1
      have kind : (headAt j.r j.h ⟨x,t⟩).kind = .member := here.2
      refine ⟨by rw [kind];trivial,by simp [kind],?_⟩
      change x = o + (j.data x t).core.val.addr.val*j.s.B
      omega
    have high : j.s.high ≤ t :=
      (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 2)).trans
        (le_add_self.trans cold.le)
    obtain ⟨q,qt,since,atQ⟩ := Gap15.recent_live j.ground
      (j.clear_view dry x t cold.not_ge stop resident_now) resident_now.1 high
    obtain ⟨v,vt,sw,eq,last⟩ := Thirteen.latest j.ground.regular.right j.ground.regular.finite x t
    have lag : t < v+j.s.high := since.trans_le (add_le_add_left (last q qt atQ) _)
    have late : d+2*j.s.high < v := by
      rify at pos warm bt lag ⊢
      linarith only [warm,bt,lag,pos]
    have same : j.data x t = j.data x v := congrArg (fun h => (j.cell h).2) eq
    have place : belonging j.A o x v := by
      have e₀ : x-(j.data x t).core.val.addr.val*j.s.B = o := here.1
      have e₁ : (j.data x t).kind = .member := here.2
      rw [same] at e₀ e₁
      exact ⟨e₀,e₁⟩
    have stamp : resident j.r j.h o ⟨x,v⟩ := by
      have e₀ : x-(j.data x v).core.val.addr.val*j.s.B = o := place.1
      have kind : (headAt j.r j.h ⟨x,v⟩).kind = .member := place.2
      refine ⟨by rw [kind];trivial,by simp [kind],?_⟩
      change x = o + (j.data x v).core.val.addr.val*j.s.B
      omega
    have nonzero := zero_le.trans_lt late
    obtain ⟨w,stampW,step,_⟩ := Thirteen.prior j.ground.regular.finite nonzero sw
    have guard := j.clear_view dry _ v late.not_ge (vt.trans stop) stamp v le_rfl
      (lt_add_of_pos_right _ pos)
    have old := (j.late_prior dry late.not_ge (vt.trans stop) stamp step).1
    obtain ⟨u,_,early,near,_,hit⟩ := observation j.ground.tests j.ground.regular.right
      j.ground.regular.finite stampW step old guard.2
    change u+j.s.low/4 ≤ v at early
    change v < u+j.s.high at near
    have before : u < b+n*(j.s.low/4) := by
      rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at cost
      exact lt_of_add_lt_add_right (early.trans_lt (vt.trans_lt cost))
    have paid : b ≤ u+2*j.s.high := by
      rw [two_mul,←add_assoc]
      exact bt.trans (lag.le.trans (add_le_add_left near.le _))
    have inside : u ≤ T := (le_self_add.trans early).trans (vt.trans stop)
    have recAt := ih (Nat.le_of_succ_le cap) u
    have prev (y : ℤ) (was : belonging j.A o y u) : dark (j.data y u) n :=
      recAt y inside paid before was
    have f : Control.Follows (j.inputAt x u) (j.data x v) := j.physical _ _ _ hit
    rw [same]
    have origin : x-(j.data x v).core.val.addr.val*j.s.B = o := place.1
    refine QuietFlag.preserve (s:=j.s) (j.inputAt x u) (j.data x v) n f place.2 (by omega) (by omega) ⟨?_,?_⟩
    · intro mem sameA
      apply prev x
      refine ⟨?_,mem⟩
      change x-(j.inputAt x u).center.2.core.val.addr.val*j.s.B = o
      rw [sameA]
      exact origin
    intro r adj mem sameA
    have port := (j.nearby adj).2
    rw [port] at mem sameA ⊢
    apply prev
    refine ⟨?_,mem⟩
    change Ten.shift x r j.s.B - (j.data (Ten.shift x r j.M.B) u).core.val.addr.val*j.s.B = o
    rw [sameA,add_mul]
    cases r <;> simp [Ten.shift,sign] <;> omega

theorem old_owner (j : MachineStage g) : Old (g:=g) j := by
  intro o X x d b T D dry room owner here flag
  by_contra! stay
  have warm := le_of_add_le_add_right (room.trans stay)
  let N := 100000000000*j.s.Q
  have hi : 100000000001 ≤ j.s.plan.R :=
    (by decide : 100000000001 ≤ Lift21.wideEnough).trans (Assembly.receiver.room g)
  have p : 0 < j.s.next.P := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
  have h := Nat.mul_le_mul_right j.s.Q (hi.trans (Nat.le_mul_of_pos_right _ p))
  have k : 0 < j.s.plan.K := by exact j.s.plan.positive
  have r := Nat.mul_le_mul_right (j.s.next.P*j.s.Q) (Nat.le_mul_of_pos_left j.s.plan.R k)
  have q := (stages j.s).1
  have left : N < j.s.process := by unfold N Level.process Level.compute;rw [←mul_assoc,←mul_assoc] at r;omega
  have right : j.s.process+N < j.s.U := by unfold N Level.U Level.stop Level.growing;omega
  have cost : T < b+N*(j.s.low/4) := by
    apply lt_of_le_of_lt stay
    apply add_lt_add_right
    have rat := (limits j.s).2.2.2.2
    have l := (limits j.s).2.2.1
    have size : (0:Time) < j.s.Q := by exact_mod_cast (show 0 < j.s.Q by omega)
    unfold halfRead N
    rw [Nat.cast_mul,Nat.cast_ofNat]
    rify at rat l size ⊢
    nlinarith
  have test := episode dry owner.1 warm left right N le_rfl T x le_rfl
    (owner.2.1.trans le_self_add) cost here
  exact Bool.false_ne_true ((test.2 D).symm.trans flag)

end
end Gacs.Paper.Frontier.Cradle.Glass.FlagOwner
