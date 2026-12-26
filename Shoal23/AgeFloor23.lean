module

public import Estuary23.Result
public import Shoal23.Pin

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Turn
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.SingleFlag Control
open scoped Classical Control
noncomputable section
set_option exponentiation.threshold 6000
set_option maxRecDepth 4200
set_option maxHeartbeats 1600000
variable {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s} {l k : ℕ}


/-- At a downward adjustment the outward neighbor has strictly smaller
lifted age. A band close to age zero cannot undercut its own floor. -/
theorem noFall (u : Ten.Input (Marked s)) (m : Bool → Depth) (go : moves u m)
    (small : 2*(l+k) < s.U) (y : u.center.raise = false)
    (min : s.U = u.center.age.val+k)
    (side : ∀ r, u.adjacent r → Matched u.center.toCell (u.side r).toCell r →
      splitAt l k (u.side r).age) : False := by
  obtain ⟨p,_,_,_,near,_,back,front,_⟩ := go
  have out : ∃ r, centerDist u.center.toCell ≤ centerDist (u.side r).toCell := by
    have b := (near true).2.next
    have a := (near false).2.next
    by_cases h : center s ≤ u.center.addr.val
    · refine ⟨true,?_⟩
      unfold centerDist
      simp only [sign,ite_true] at b
      rw [b,abs_eq_max_neg,abs_eq_max_neg];omega
    · refine ⟨false,?_⟩
      unfold centerDist
      simp only [sign,Bool.false_eq_true,ite_false] at a
      rw [a,abs_eq_max_neg,abs_eq_max_neg];omega
  obtain ⟨d,out⟩ := out
  have jump₀ : 0 < jump false u.center.toCell (u.side d).toCell := by
    rw [y] at back front
    rcases (show d=p ∨ d=(!p) by cases d <;> cases p <;> decide) with rfl | eq
    · exact front
    rw [eq,back]; decide
  let c := u.center.toCell
  let t := (u.side d).toCell
  have lo : represents c ((c.age.val:ℤ)-s.U) := by
    unfold represents
    simp
  obtain ⟨b,rep,range⟩ : ∃ b, represents t b ∧ -(k:ℤ) ≤ b ∧ b ≤ (l:ℤ) := by
    have bound := t.age.isLt
    have val : splitAt l k t.age := side d (near d).1 (near d).2
    rcases val with h|h
    · exact ⟨t.age.val, by simp [represents], by omega, by omega⟩
    exact ⟨(t.age.val:ℤ)-s.U,by simp [represents],by omega,by omega⟩
  change s.U = c.age.val+k at min
  have eq := delta_lift lo rep (by omega) (by omega)
  change 0 < jump false c t at jump₀
  change centerDist c ≤ centerDist t at out
  simp only [jump,Seventeen.signed,Bool.false_eq_true,ite_false,eq] at jump₀
  omega

theorem turn (x : Age s) (b : Bool) (h : splitAt l k x) (off : b = false → s.U ≠ x.val+k) (pos : 0 < k) :
    splitAt (l+1) k (adjust x (sign b)) := by
  have bound := x.isLt
  have : NeZero s.U := ⟨by omega⟩
  unfold splitAt at *
  cases b with
  | false =>
    have floor := off rfl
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

theorem keepAge (small : 2*(l+k) < s.U) (pos : 0 < k)
    (h : splitAt l k (cells i).center.age)
    (side : ∀ r, i.adjacent r → Matched (cells i).center ((cells i).side r) r →
      splitAt l k ((cells i).side r).age) :
    splitAt (l+1) k (ageOut i) := by
  have stay : splitAt (l+1) k (cells i).center.age := by unfold splitAt at *;omega
  unfold ageOut
  split
  · unfold rephase
    split
    · rename_i go
      split
      · exact turn _ _ h (fun y m => noFall (pulseRead i) _ go small y m side) pos
      exact stay
    exact stay
  unfold movement marchStep
  dsimp only
  split
  · rename_i a
    unfold splitAt at *
    rw [(plus_age a.2.2.1).1]
    omega
  exact stay

theorem one (f : Follows i z) (m : z.kind = .member)
    (small : 2*(l+k) < s.U) (pos : 0 < k)
    (home : i.center.2.kind = .member → i.center.2.core.val.addr = z.core.val.addr →
      splitAt l k i.center.2.core.val.age)
    (side : ∀ r, i.adjacent r → (i.side r).2.kind = .member →
       (i.side r).2.core.val.addr.val = z.core.val.addr.val+sign r →
       splitAt l k (i.side r).2.core.val.age) :
    splitAt (l+1) k z.core.val.age := by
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
    have paid := side d (animate_iff _ _ |>.mp anim).2.2 mem addr
    have sameAge : z.core.val.age = (i.side d).2.core.val.age :=
      by have hEq := congrArg (fun c : Cell s => c.age) out; exact hEq
    rw [sameAge]
    unfold splitAt at *
    omega
  have active : i.center.2.kind.live := ⟨vac,latent⟩
  have head := f.head live.1
  rcases (f.survivor active live).2 with ⟨_,liveEq⟩|⟨_,_,finEq⟩
  · rw [liveEq] at head
    have old : i.center.2.kind = .member := (congrArg Head.kind head).symm.trans m
    have same : i.center.2.core.val.addr = z.core.val.addr := (congrArg Head.addr head).symm
    have drift : z.core.val.age = ageOut i := congrArg Head.age head
    rw [drift]
    refine keepAge small pos (home old same) ?_
    intro r adj t
    exact side _ adj t.that.1 (by rw [←same];exact t.next)
  · rw [finEq] at head
    have zero : z.core.val.age.val = 0 := congrArg (fun y => y.age.val) head
    exact Or.inl (zero.trans_le (Nat.zero_le _))

variable {g : Goal} {j : MachineStage g} {o X x : ℤ} {d b T v u : Time} {N : ℕ}

theorem stays (dry : j.clearBand o d T) (warm : d+10*j.s.high ≤ b)
    (small : 2*(l+N+k) < j.s.U) (positive : 0 < k)
    (seed : ∀ t x, b ≤ t+2*j.s.high → t ≤ b → belonging j.A o x t →
      splitAt l k (j.data x t).core.val.age) :
    ∀ n, n ≤ N → ∀ t x, t ≤ T → b ≤ t+2*j.s.high →
      t < b+n*(j.s.low/4) → belonging j.A o x t → splitAt (l+n) k (j.data x t).core.val.age := by
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  intro n
  induction n with
  | zero =>
    intro _ t x _ recent prior here
    rw [Nat.cast_zero,zero_mul,add_zero] at prior
    exact seed t x recent prior.le here
  | succ n ih =>
    intro cap t x stop recent cost here
    rcases le_total t b with past|bt
    · have age := seed t x recent past here
      unfold splitAt at *
      omega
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
    have prev (y : ℤ) (was : belonging j.A o y u) : splitAt (l+n) k (j.data y u).core.val.age :=
      recAt y inside paid before was
    have f : Control.Follows (j.inputAt x u) (j.data x v) := j.physical _ _ _ hit
    rw [same]
    have origin : x-(j.data x v).core.val.addr.val*j.s.B = o := place.1
    refine one (s:=j.s) (l:=l+n) f place.2 (by omega) positive ?_ ?_
    · intro mem sameA
      apply prev x
      refine ⟨?_,mem⟩
      change x-(j.inputAt x u).center.2.core.val.addr.val*j.s.B = o
      rw [sameA]
      exact origin
    · intro r adj mem sameA
      have port := (j.nearby adj).2
      rw [port] at mem sameA ⊢
      apply prev
      refine ⟨?_,mem⟩
      change Ten.shift x r j.s.B - (j.data (Ten.shift x r j.M.B) u).core.val.addr.val*j.s.B = o
      rw [sameA,add_mul]
      cases r <;> simp [Ten.shift,sign] <;> omega

/-- No actual signal inside the extension ages can come from such a strip. -/
theorem noSignal (dry : j.clearBand o d T) (warm : d+10*j.s.high ≤ b)
    (before : b ≤ T) (duration : T ≤ b+1000000000000000000000000000*halfRead j.s)
    (here : belonging j.A o x T)
    (late : j.s.process+4*j.s.Q < (j.data x T).core.val.age.val)
    (early : (j.data x T).core.val.age.val ≤ Gap15.stopAt j.s)
    (seed : ∀ t y, b ≤ t+2*j.s.high → t ≤ b → belonging j.A o y t →
      splitAt (10000000000000000000000000000*j.s.Q) (10199999999*j.s.Q)
        (j.data y t).core.val.age) : False := by
  have R : 1000000000000000000000000000000 ≤ j.s.plan.R :=
    (show 1000000000000000000000000000000 ≤ Lift21.wideEnough by decide).trans (Assembly.receiver.room g)
  have p : 0 < j.s.next.P := by
    change 0 < Eleven.P j.s.plan.R (j.s.n+1)
    rw [(Eleven.pack_eq j.s.plan _).1]
    exact pow_pos (lt_of_lt_of_le (by decide) j.s.plan.wide) _
  have w : 1000000000000000000000000000000*j.s.Q ≤ Residual.allot j.s :=
    Nat.mul_le_mul_right _ (R.trans (Nat.le_mul_of_pos_right _ p))
  have k : Residual.allot j.s ≤ j.s.compute := by
    unfold Level.compute Residual.allot
    rw [mul_assoc j.s.plan.K,mul_assoc j.s.plan.K]
    exact Nat.le_mul_of_pos_left _ j.s.plan.positive
  have Q := (stages j.s).1
  let N := 10000000000000000000000000000*j.s.Q
  have u : j.s.process ≤ j.s.U := by
    unfold Level.U Level.stop Level.growing
    omega
  have room : 4*N+10199999999*j.s.Q*2 < j.s.process := by
    unfold N Level.process
    omega
  have fee : 1000000000000000000000000000*halfRead j.s < (N:Time)*(j.s.low/4) := by
    have pos : 0 < (j.s.Q:Time) := by exact_mod_cast (show 0 < j.s.Q by omega)
    have hi := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
    have fast := (limits j.s).2.2.2.2
    unfold halfRead N
    push_cast
    rify at fast hi pos ⊢
    nlinarith only [mul_pos pos hi,mul_le_mul_of_nonneg_left fast pos.le]
  have ans := stays (N:=N) dry warm (by unfold N at *; omega) (by omega) seed N le_rfl T x le_rfl
    (before.trans le_self_add) (duration.trans_lt (add_lt_add_right fee _)) here
  change splitAt (s:=j.s) _ _ (j.data x T).core.val.age at ans
  unfold splitAt at ans
  unfold Gap15.stopAt Gap15.shrinkAges at early
  unfold N at ans room
  omega
end
end Gacs.Paper.Frontier.Cradle.Glass.Turn
