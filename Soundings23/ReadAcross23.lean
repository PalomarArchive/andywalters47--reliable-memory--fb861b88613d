module

public import Estuary23.Result

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.SingleFlag
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Control
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 2500000
variable {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s} {k : ℕ}


/-- Pointwise tests for the two consequences of the same authorized board. -/
def safeValue (P : Control.D s → Prop) :=
  ∀ (i : Ten.Input (Control.S s)) (z : Control.D s) (k : ℕ),
    Follows i z → z.kind = .member → k < s.process → s.process+k < s.U →
    (i.center.2.kind = .member → i.center.2.core.val.addr = z.core.val.addr →
      close i.center.2.core.val.age k ∧ P i.center.2) →
    (∀ r, i.adjacent r → (i.side r).2.kind = .member →
        (i.side r).2.core.val.addr.val = z.core.val.addr.val + sign r →
        close (i.side r).2.core.val.age k ∧ P (i.side r).2) →
    (i.center.2.kind.live → i.center.2.kind ≠ .member →
      index i.center.2.core.val.toHead = z.core.val.addr.val →
      i.center.2.core.val.age.val ≠ s.U-1) →
    close z.core.val.age (k+1) ∧ P z

theorem darkPort (bit : Bool) :
    safeValue (s:=s) (fun q => q.core.val.growing bit = false) :=
  fun _ _ _ f m l h a b _ => preserve bit _ _ _ f m l h ⟨a,b⟩

theorem tonePort (bit : Bool) :
    safeValue (s:=s) (fun q => q.core.val.color = bit) := by
  intro i z k f m low high active sides no
  have live : z.kind.live := by rw [m];trivial
  have vac : i.center.2.kind ≠ .vac := fun c => f.vacant c live
  by_cases latent : i.center.2.kind = .latent
  · obtain ⟨d,c,y,request,_,anim,addr,_,out⟩ := f.nongerm latent live (by simp [m])
    have val : z.kind = c := congrArg (fun x : Cell s => x.kind) out
    rw [m] at val
    subst c
    have mem := (memberCall _ _ request).1
    have same : z.core.val.addr = y := congrArg (fun c : Cell s => c.addr) out
    rw [←same] at addr
    have paid := sides d (animate_iff _ _ |>.mp anim).2.2 mem addr
    have sameAge : z.core.val.age = (i.side d).2.core.val.age :=
      by have hEq := congrArg (fun c : Cell s => c.age) out; exact hEq
    have sameBit : z.core.val.color = (i.side d).2.core.val.color :=
      by have hEq := congrArg (fun c : Cell s => c.color) out; exact hEq
    change close z.core.val.age (k+1) ∧ z.core.val.color = bit
    rw [sameAge,sameBit]
    exact ⟨by have ha := paid.1;unfold close at *;omega,paid.2⟩
  have old : i.center.2.kind.live := ⟨vac,latent⟩
  have head := f.head live.1
  have same : i.center.2.kind = .member ∧ i.center.2.core.val.addr = z.core.val.addr := by
    rcases (f.survivor old live).2 with ⟨_,go⟩ | ⟨endAt,_,cut⟩
    · rw [go] at head
      exact ⟨(congrArg Head.kind head).symm.trans m,(congrArg Head.addr head).symm⟩
    rw [cut] at head
    have addr : index i.center.2.core.val.toHead = z.core.val.addr.val :=
      congrArg (fun x : Head s => x.addr.val) head.symm
    have prior : i.center.2.kind = .member := by
      by_contra n
      exact no old n addr endAt.1
    exact ⟨prior,Subtype.ext ((index_member _ prior).symm.trans addr)⟩
  refine preserveChroma (localEcho s) bit f same.1 m low high (active same.1 same.2) ?_
  intro d grant
  apply sides d grant.1.1.1 grant.2.2
  rw [←same.2]
  have pair : siblings i.center.2.core.val (i.side d).2.core.val d := grant.1.1.2
  rcases pair.2.2.1 with h|h
  · exact h.2.1
  have raw := h.address
  rw [index_member _ grant.2.2,index_member _ same.1] at raw
  exact raw
end
end Gacs.Paper.Frontier.Stage.SingleFlag

namespace Gacs.Paper.Frontier.Cradle.Glass.Wings
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.SingleFlag
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {o X x : ℤ} {d b T v u : Time} {N : ℕ}


theorem crossEnd (P : Control.D j.s → Prop) (ok : safeValue P)
    (spent : ∀ t, b ≤ t+2*j.s.high → t ≤ T → ∀ y,
      Twelve.colony y (atCell j.A ⟨y,t⟩).toHead = o →
      ¬Mature (atCell j.A ⟨y,t⟩) (15000000*j.s.Q)) (dry : j.clearBand o d T) (warm : d+10*j.s.high ≤ b)
    (left : 8*j.s.Q+N < j.s.process) (right : j.s.process+8*j.s.Q+N < j.s.U)
    (seed : ∀ t x, b ≤ t+2*j.s.high → t ≤ b → belonging j.A o x t →
      close (j.data x t).core.val.age (8*j.s.Q) ∧ P (j.data x t)) :
    ∀ n, n ≤ N → ∀ t x, t ≤ T → b ≤ t+2*j.s.high →
      t < b+n*(j.s.low/4) → belonging j.A o x t → close (j.data x t).core.val.age (8*j.s.Q+n) ∧ P (j.data x t) := by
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
    · obtain ⟨age,off⟩ := seed t x recent past here
      refine ⟨?_,off⟩
      unfold SingleFlag.close at *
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
    have prev (y : ℤ) (was : belonging j.A o y u) : close (j.data y u).core.val.age (8*j.s.Q+n) ∧ P (j.data y u) :=
      recAt y inside paid before was
    have f : Control.Follows (j.inputAt x u) (j.data x v) := j.physical _ _ _ hit
    rw [same]
    have origin : x-(j.data x v).core.val.addr.val*j.s.B = o := place.1
    refine ok (j.inputAt x u) (j.data x v) (8*j.s.Q+n) f place.2 (by omega) (by omega) ?_ ?_ ?_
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
    intro live former whereAt terminal
    have atHome : Twelve.colony x (atCell j.A ⟨x,u⟩).toHead = o := by
      change x-index (j.inputAt x u).center.2.core.val.toHead*j.s.B = o
      rw [whereAt];exact origin
    exact spent u paid inside x atHome ⟨live,former,terminal.ge.trans le_self_add⟩
end
end Gacs.Paper.Frontier.Cradle.Glass.Wings
