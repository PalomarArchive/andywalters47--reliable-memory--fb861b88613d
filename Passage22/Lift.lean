module

public import Passage22.Pin

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4300
theorem shift_paid {o : ℤ} (k : ℕ) (row : Nineteen.cohort j.r j.h o u)
    (act : Control.Follows (j.inputAt x u) (j.data x v))
    (cold : (headAt j.r j.h ⟨x,u⟩).frozen.val = 0)
    (mem : (headAt j.r j.h ⟨x,u⟩).kind = .member)
    (zero : (headAt j.r j.h ⟨x,u⟩).age.val = 0)
    (now : resident j.r j.h o ⟨x,v⟩) :
    let q : Event := ⟨x,u⟩
    let z : Event := ⟨x,v⟩
    resident j.r j.h o q ∧ radius j.r j.h z = radius j.r j.h q ∧
    ((age j.r j.h z (k+1) = age j.r j.h q (k+1) ∧ j.calls x v + 1 ≤ j.calls x u) ∨
     (age j.r j.h q (k+1)+1 = age j.r j.h z (k+1) ∧ j.calls x v ≤ p₁) ∨
     (age j.r j.h z (k+1) = age j.r j.h q (k+1) ∧ j.calls x v ≤ Seventeen.pause ∧
       ∃ y, resident j.r j.h o ⟨y,u⟩ ∧ (DelayLink j.r j.h ⟨y,u⟩ q (k+1) (k+1) ∨ (headAt j.r j.h ⟨y,u⟩).kind = .member ∧ DelayLink j.r j.h ⟨y,u⟩ q k (k+1)))) := by
  dsimp only
  let w := j.inputAt x u
  have alive : (j.data x v).kind.live := now.1
  have high : (Control.cells w).center.age.val < j.s.U-1 := by
    change (headAt j.r j.h ⟨x,u⟩).age.val < j.s.U-1
    have := (stages j.s).1
    have : 4*j.s.Q ≤ j.s.U := le_add_self
    omega
  have live : (Control.cells w).center.kind.live := by
    change (headAt j.r j.h ⟨x,u⟩).kind.live
    rw [mem]; trivial
  obtain ⟨kind,addr,a,n⟩ := open_motion act live alive cold high
  have was : resident j.r j.h o ⟨x,u⟩ := by
    refine ⟨live,fun e => now.2.1 (kind.symm.trans e),?_⟩
    change x = o + (Control.cells w).center.addr.val * (j.s.B:ℤ)
    rw [addr]
    exact now.2.2
  refine ⟨was,congrArg (fun a : Address j.s => (a.val-center j.s).natAbs) addr.symm,?_⟩
  let q := shoulderMarch (Control.cells w) w.center.2.marchWait
  have a' : q.1.age = (j.data x v).repair.age := a
  have n' : q.2 = (j.data x v).marchWait := n now.2.1 (.inr mem)
  have level (c : q.1.age = (Control.cells w).center.age) :
      age j.r j.h ⟨x,v⟩ (k+1) = age j.r j.h ⟨x,u⟩ (k+1) :=
    congrArg (fun t : Age j.s => t.val + (k+1)*j.s.U) (a'.symm.trans c)
  rcases march_cases (Control.cells w) w.center.2.marchWait cold high with
    ⟨s,c⟩|⟨s,c⟩|⟨s,c,b,on,pair,stop⟩
  · exact .inl ⟨level s,by unfold calls;rw [← n'];exact c⟩
  · refine .inr (.inl ⟨?_,by unfold calls;rw [← n'];exact c⟩)
    change (Control.cells w).center.age.val + (k+1)*j.s.U+1 = (j.data x v).repair.age.val + (k+1)*j.s.U
    rw [← a',show q.1.age.val = _ from s,add_right_comm]
  refine .inr (.inr ⟨level s,by unfold calls;rw [← n'];exact c,Ten.shift x b j.M.B,?_⟩)
  have adj : (j.inputAt x u).adjacent b = true := on
  have seen : ((j.inputAt x u).side b).2 = j.data (Ten.shift x b j.M.B) u := (nearby adj).2
  have read : (Control.cells w).side b = headAt j.r j.h ⟨Ten.shift x b j.M.B,u⟩ :=
    congrArg (fun z => z.repair.toCell) seen
  rw [read] at pair stop
  have link : Ten.shift x b j.M.B = x+sign b*j.s.B := by
    change Ten.shift x b j.s.B = _
    cases b <;> simp [Ten.shift,sign,sub_eq_add_neg]
  rcases pair.2.2.1 with work|split
  · exact ⟨same_base (u:=b) was work link pair,.inl (wait_link (dir:=b) was.2.1 work high link pair stop (k+1))⟩
  have both : (headAt j.r j.h ⟨Ten.shift x b j.M.B,u⟩).kind = .member ∧ resident j.r j.h o ⟨Ten.shift x b j.M.B,u⟩ := by
    obtain ⟨i,good,e⟩ := j.in_pitch was mem
    have port := j.cohort_port good row b
    rw [←e] at port
    have h := port.resolve_left (fun bd => end_no_split bd split)
    exact ⟨h.1,h.2.2⟩
  have res := both.2
  refine ⟨res,.inr ⟨both.1,?_,.inr ⟨?_,?_⟩⟩⟩
  · dsimp only
    rw [link,add_sub_cancel_left]
    cases b <;> simp [sign,abs_of_nonneg]
  · have n : (Control.cells w).center.age.val = 0 := zero
    have big : 4*j.s.Q ≤ j.s.U := le_add_self
    have := (stages j.s).1
    have yold : (headAt j.r j.h ⟨Ten.shift x b j.M.B,u⟩).age.val = j.s.U-1 := by
      rcases split.crossing with ⟨_,h⟩|⟨_,h⟩
      · exact h.2
      have cold₀ : (Control.cells w).center.age.val = j.s.U-1 := h.2
      omega
    change (headAt j.r j.h ⟨Ten.shift x b j.M.B,u⟩).age.val + k*j.s.U + 1 =
      (headAt j.r j.h ⟨x,u⟩).age.val + (k+1)*j.s.U
    rw [zero,yold,Nat.add_mul,one_mul];omega
  · have eq := res.2.2
    have e1 : x = o + (headAt j.r j.h ⟨x,u⟩).addr.val * (j.s.B:ℤ) := was.2.2
    have e2 : o + ((headAt j.r j.h ⟨x,u⟩).addr.val + sign b) * (j.s.B:ℤ) =
        o + (headAt j.r j.h ⟨Ten.shift x b j.M.B,u⟩).addr.val * (j.s.B:ℤ) := by
      rw [add_mul,←add_assoc,←e1,←link]
      exact eq
    have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
    have addr := mul_right_cancel₀ pos.ne' (add_left_cancel e2)
    have ahead : Thirteen.ahead (headAt j.r j.h ⟨x,u⟩) (headAt j.r j.h ⟨Ten.shift x b j.M.B,u⟩) := by
      rcases split.crossing with ⟨l,_⟩|⟨_,h⟩
      · exact l
      have n : (Control.cells w).center.age.val = 0 := zero
      have big : 4*j.s.Q ≤ j.s.U := le_add_self
      have := (stages j.s).1
      have old : (Control.cells w).center.age.val = j.s.U-1 := h.2
      omega
    unfold Thirteen.ahead centerDist at ahead
    unfold radius
    cases b <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true,abs_eq_max_neg] at addr ahead ⊢ <;> omega
/-- A post-cut clock being traced with an unwrapped age. -/
def liftOK (o : ℤ) (a : Time) (q : Event) (k : ℕ) :=
  resident j.r j.h o q ∧
    calm (headAt j.r j.h q) ∧
    priorPhase j.s a q.t (age j.r j.h q k)

def liftPrice (t : Time) (q : Event) (k n : ℕ) :=
  q.t + ((134*j.s.U+cutCalls (headAt j.r j.h q) n:ℕ):Time)*j.s.high ≤ t +
    ((134*age j.r j.h q k+67*radius j.r j.h q:ℕ):Time)*j.s.high

theorem lift_change {i z : Event} (paid : j.liftPrice t i l n)
    (late : z.t ≤ i.t+j.s.high)
    (cost : 134*age j.r j.h i l+67*radius j.r j.h i + cutCalls (headAt j.r j.h z) m+1 ≤
      134*age j.r j.h z k+67*radius j.r j.h z + cutCalls (headAt j.r j.h i) n) :
    j.liftPrice t z k m := by
  have f := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=Time) |>.mpr cost)
    (zero_le : (0:Time) ≤ j.s.high)
  unfold liftPrice at paid ⊢
  push_cast at f paid ⊢
  rify at paid f late ⊢
  linarith only [paid,f,late]

theorem lift_zero {o : ℤ} {w : Time}
    (row : Nineteen.cohort j.r j.h o u)
    (act : Control.Follows (j.inputAt x u) (j.data x v))
    (cold : (headAt j.r j.h ⟨x,u⟩).frozen.val = 0)
    (mem : (headAt j.r j.h ⟨x,u⟩).kind = .member)
    (zero : (headAt j.r j.h ⟨x,u⟩).age.val = 0)
    (now : j.liftOK o a ⟨x,v⟩ (k+1))
    (same : j.h x u = j.h x w) (wu : w ≤ u)
    (lag : u+j.s.low/4 ≤ v) (near : v ≤ w+j.s.high)
    (old : j.liftOK o a ⟨x,w⟩ (k+1) →
       j.liftPrice t ⟨x,w⟩ (k+1) (j.calls x w))
    (fromRead : ∀ y l, j.liftOK o a ⟨y,u⟩ l → j.liftPrice t ⟨y,u⟩ l 0) :
    j.liftPrice t ⟨x,v⟩ (k+1) (j.calls x v) := by
  obtain ⟨was,dist,move⟩ := j.shift_paid k row act cold mem zero now.1
  obtain ⟨hd,count,ag,rad⟩ := j.data_eq same (k+1)
  have diff : age j.r j.h ⟨x,v⟩ (k+1) ≤ age j.r j.h ⟨x,w⟩ (k+1)+1 := by
    rcases move with h|h|h <;> rw [←ag] <;> have := h.1 <;> omega
  have paid := old ⟨by simpa only [resident,hd] using was,.inr (by rw [←hd]; exact mem),
    now.2.2.move ((add_le_add_left wu _).trans lag) diff⟩
  rcases move with ⟨eq,less⟩|⟨eq,limit⟩|⟨eq,limit,y,res,link⟩
  · have young : (headAt j.r j.h ⟨x,v⟩).age.val < j.s.U-1 := by
      have full : 4*j.s.Q ≤ j.s.U := le_add_self
      have := (stages j.s).1
      unfold age at eq
      omega
    have := cutCalls_floor (headAt j.r j.h ⟨x,w⟩) (j.calls x w)
    apply j.lift_change paid near
    rw [cutCalls_young _ young]
    omega
  · have live : 1 ≤ j.calls x w := (march_range _).1
    change j.calls x v ≤ 132 at limit
    have := cutCalls_cap (headAt j.r j.h ⟨x,v⟩) limit (by decide)
    apply j.lift_change paid near
    omega
  change j.calls x v ≤ 65 at limit
  have cost := cutCalls_cap (headAt j.r j.h ⟨x,v⟩) limit le_rfl
  have price (l : ℕ)
      (eligibleKind : (headAt j.r j.h ⟨y,u⟩).age.val < j.s.U-2 ∨
        (headAt j.r j.h ⟨y,u⟩).kind = .member)
      (link : DelayLink j.r j.h ⟨y,u⟩ ⟨x,u⟩ l (k+1)) :
      j.liftPrice t ⟨x,v⟩ (k+1) (j.calls x v) := by
    have ht : age j.r j.h ⟨x,v⟩ (k+1) ≤ age j.r j.h ⟨y,u⟩ l + 1 := by
      rcases link.2 with ⟨he,_⟩|⟨he,_⟩ <;> omega
    apply j.lift_change (fromRead y l ⟨res,eligibleKind,now.2.2.move lag ht⟩)
      (near.trans (add_le_add_left wu _))
    rcases link.2 with ⟨he,hr⟩|⟨he,hr⟩ <;> omega
  rcases link with sameSide|⟨member,back⟩
  · apply price (k+1) _ sameSide
    left
    have n : 4*j.s.Q ≤ j.s.U := le_add_self
    have := (stages j.s).1
    rcases sameSide.2 with ⟨ha,_⟩|⟨ha,_⟩ <;> unfold age at ha <;> omega
  exact price k (.inr member) back
end Stage
end
end Gacs.Paper.Frontier
