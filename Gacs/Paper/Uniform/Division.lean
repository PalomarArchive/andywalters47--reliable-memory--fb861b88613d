module

public import Gacs.Paper.Uniform.Digit

/-! I → §9.6. Divide old-state fields by the usual long-division
scan from most to least significant. Reverse once into a tagged
stack and consume that stack once. Two bits per input bit fit
inside the three-word input bound. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Process
open Nine

variable {p : Bits} {m : ℕ}

def reverseBits : Process (ℕ × ℕ) (ℕ × ℕ) :=
  (positive.retain ℕ).branch (takeSecond true) (keep _)

def divideBit : Process (ℕ × TripleReg) (ℕ × TripleReg) :=
  let b := pop.retain TripleReg
  b.branch (b.branch ((bring true).second ℕ) ((bring false).second ℕ)) (keep _)

def tagged (a : ℕ) (b : Bool) := 2*(2*a+b.toNat)+1

theorem tag_run (a : ℕ) (b : Bool) :
    (prepend true b).Run m p a 5 (tagged a b) true :=
  ((push_run a b).seq (push_run _ true)).seq (keeps _ true)

private theorem forwardBit (a x : ℕ) (b : Bool) (fit : 2*x+b.toNat < 2^m)
    (e : 0 < 2*x+b.toNat) :
    reverseBits.Run m p (2*x+b.toNat,a) 9 (x,tagged a b) true := by
  have z := positive_run (p := p) _ fit
  rw [decide_eq_true e] at z
  have r := pop_run (p := p) _ fit
  rw [show (2*x+b.toNat)/2 = x by have := Bool.toNat_le b; omega,
    show (2*x+b.toNat).testBit 0 = b by rw [Nat.testBit_zero]; cases b <;> simp] at r
  have l := (tag_run (p := p) (m := m) a b).second x
  have u : (takeSecond true).Run m p (2*x+b.toNat,a) 7 (x,tagged a b) true := by
    cases b
    · exact (r.retain a).no l _
    exact (r.retain a).yes l _
  exact (z.retain a).yes u _

private theorem reverseBit (a x y : ℕ) (b : Bool) (fit : tagged a b < 2^m)
    (hy : 0 < y) (e : 2*y ≤ 2^m) :
    divideBit.Run m p (tagged a b,x%y,y,x/y) 13
      (a,(2*x+b.toNat)%y,y,(2*x+b.toNat)/y) true := by
  have u := pop_run (p := p) _ fit
  have z : tagged a b / 2 = 2*a+b.toNat := by unfold tagged; omega
  have t : (tagged a b).testBit 0 = true := by rw [Nat.testBit_zero]; unfold tagged; simp
  rw [z,t] at u
  have h := pop_run (p := p) (m := m) (2*a+b.toNat) (by omega)
  rw [show (2*a+b.toNat)/2 = a by have := Bool.toNat_le b; omega,
    show (2*a+b.toNat).testBit 0 = b by rw [Nat.testBit_zero]; cases b <;> simp] at h
  have l := (bring_run (p := p) b x y hy e).second a
  apply (u.retain (x%y,y,x/y)).yes (k := 11) _ (keep _)
  cases b
  · exact (h.retain _).no l _
  exact (h.retain _).yes l _

/-- The stack fitted at the end of the reversal is the stack
actually used by the next fragment. The continuation processes
the older saved bits only after the current dividend is done. -/
private theorem stacked (x y a w d : ℕ) (ha : a < 2^w) (hx : x < 2^d)
    (e : w+2*d ≤ m) (hy : 0 < y) (f : 2*y ≤ 2^m) :
    ∃ s, reverseBits.loop.Run m p (x,a) (10*d+4) (0,s) false ∧
      ∀ n v, divideBit.loop.Run m p (a,x%y,y,x/y) n v false →
        divideBit.loop.Run m p (s,0,y,0) (14*d+n) v false := by
  induction d generalizing x a w with
  | zero =>
    rw [pow_zero] at hx
    have h₀ : x=0 := by omega
    subst x
    have r := positive_run (m := m) (p := p) 0 (by positivity)
    rw [decide_eq_false (by decide : ¬0 < (0:ℕ))] at r
    exact ⟨a,((r.retain a).no (keeps _ false) (takeSecond true)).last,
      fun n v h => by simpa using h⟩
  | succ d ih =>
    by_cases z : x=0
    · subst x
      obtain ⟨s,t,r⟩ := ih 0 a w ha (by positivity) (by omega)
      exact ⟨s,t.bound (by omega),fun n v l => (r n v l).bound (by omega)⟩
    let b := x.testBit 0
    have bit : 2*(x/2)+b.toNat = x := by
      unfold b
      rw [Nat.testBit_zero]
      by_cases l : x%2 = 1
      · rw [decide_eq_true l,Bool.toNat_true]; omega
      rw [decide_eq_false l,Bool.toNat_false]; omega
    have fit : x < 2^m := hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have tag : tagged a b < 2^(w+2) := by
      have l := Bool.toNat_le b
      rw [pow_add,show (2:ℕ)^2 = 4 by decide]
      unfold tagged; omega
    have bound : tagged a b < 2^m := tag.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
    have g := forwardBit (p := p) (m := m) a (x/2) b (by omega) (by omega)
    have l := reverseBit (p := p) a (x/2) y b bound hy f
    rw [bit] at g l
    rw [pow_succ] at hx
    obtain ⟨s,t,r⟩ := ih (x/2) (tagged a b) (w+2) tag (by omega) (by omega)
    refine ⟨s,(g.more t).bound (by omega),fun n v h => ?_⟩
    exact (r _ v (l.more h)).bound (by omega)

def divide : Process (ℕ × ℕ) (ℕ × ℕ) :=
  let put : Process (ℕ × ℕ) (ℕ × ℕ) :=
    reverseBits.loop.fromPort (fun v => (v.1,false))
  let split : Process (ℕ × ℕ) (ℕ × TripleReg) :=
    put.save.port (fun v => (v.1.2,false,v.2.2,false))
  let go := (split.seq divideBit.loop).port (C := ℕ × ℕ) (fun v => (v.2.2.2,v.2.1))
  (positive.second ℕ).branch go (wire (fun v => (false,v.1)))

/-- The zero divisor branch also follows Nat.div and Nat.mod. -/
theorem divide_run {q : ℕ} (x y : ℕ) (hx : x < 2^q) (hy : y < 2^q) (e : 2*q+1 ≤ m) :
    divide.Run m p (x,y) (24*q+11) (x/y,x%y) false := by
  have fit : 2*y ≤ 2^m := le_trans
    (show 2*y ≤ 2^(q+1) by rw [pow_succ']; omega)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have t := (positive_run (p := p) (m := m) y (hy.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).second x
  by_cases h : 0 < y
  · rw [decide_eq_true h] at t
    obtain ⟨s,l,r⟩ := stacked (p := p) x y 0 0 q (by decide) hx (by omega) h fit
    have z := pop_run (p := p) (m := m) 0 (by positivity)
    rw [Nat.zero_testBit] at z
    have end₀ : divideBit.loop.Run m p (0,x%y,y,x/y) 4 (0,x%y,y,x/y) false :=
      ((z.retain _).no (keeps _ false) _).last
    have a := l.fromPort (A := ℕ × ℕ) (fun z : Bool × Bool => (z.1,false)) (x := (x,y))
      (by intro i; change (_,false) = (_,Nat.testBit 0 i); rw [Nat.zero_testBit]; rfl)
    have k := a.save.port (C := ℕ × TripleReg) (fun v => (v.1.2,false,v.2.2,false))
      (z := (s,0,y,0)) (by
        intro i
        change (_,false,_,false) = (_,Nat.testBit 0 i,_,Nat.testBit 0 i)
        rw [Nat.zero_testBit]; rfl)
    have out := (k.seq (r _ _ end₀)).port (C := ℕ × ℕ) (fun v => (v.2.2.2,v.2.1))
      (z := (x/y,x%y)) (fun _ => rfl)
    exact (t.yes out _).bound (by omega)
  rw [decide_eq_false h] at t
  have eq : y = 0 := by omega
  subst y
  rw [Nat.div_zero,Nat.mod_zero]
  have zeroCase : (wire (A := ℕ × ℕ) (B := ℕ × ℕ) (fun v : Bool × Bool => (false,v.1))).Run m p
      (x,0) 1 (0,x) false := by
    apply wires
    intro i; change (false,_) = (Nat.testBit 0 i,_); rw [Nat.zero_testBit]; rfl
  exact (t.no zeroCase _).bound (by omega)

end Gacs.Paper.Uniform.Process
