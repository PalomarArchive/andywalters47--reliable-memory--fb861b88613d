module

public import Gacs.Paper.Uniform.Locations

/-! I → §9.6. Binary coefficient multiplication for a linear
test. Only the first factor is popped. The doubling register
and partial sums need only their low m bits. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Process
open Nine
variable {m : ℕ} {p : Bits}

def accumulate : Process (ℕ × ℕ) (ℕ × ℕ) :=
  ((push false).fromPort Prod.fst).zip plus

theorem accumulate_run (x y : ℕ) :
    accumulate.Run m p (x,y) 3 (2*x,x+y) (carry x y m) := by
  have z := (push_run (p := p) (m := m) x false).fromPort
    (A := ℕ × ℕ) Prod.fst (x := (x,y)) (fun _ => rfl)
  simp only [Bool.toNat_false,add_zero] at z
  exact z.zip (plus_run x y)

abbrev TripleReg := ℕ × ℕ × ℕ

def weighted : Process TripleReg TripleReg :=
  (pop.retain (ℕ × ℕ)).branch
    ((accumulate.second ℕ).seq (keep _ true))
    (((push false).retain ℕ |>.second ℕ).seq (keep _ true))

def productStep : Process TripleReg TripleReg :=
  (positive.retain (ℕ × ℕ)).branch weighted (keep _)

private theorem product_zero (x y : ℕ) :
    productStep.loop.Run m p (0,x,y) 4 (0,x,y) false := by
  have z := positive_run (p := p) (m := m) 0 (by positivity)
  rw [decide_eq_false (by decide : ¬0 < (0:ℕ))] at z
  exact ((z.retain (x,y)).no (keeps _ false) weighted).last

private theorem product_pass (d a : ℕ) (fit : a < 2^m) (ha : a < 2^d) (x y : ℕ) :
    ∃ t, productStep.loop.Run m p (a,x,y) (10*d+4) (0,t,a*x+y) false := by
  induction d generalizing a x y with
  | zero =>
    have e : a = 0 := by rw [pow_zero] at ha; omega
    simpa only [e,zero_mul,zero_add] using
      (show ∃ t, productStep.loop.Run m p (0,x,y) 4 (0,t,y) false from ⟨_,product_zero x y⟩)
  | succ d ih =>
    by_cases z : a = 0
    · subst a
      rw [zero_mul,zero_add]
      exact ⟨_,(product_zero x y).bound (by omega)⟩
    have g := positive_run (p := p) a fit
    rw [decide_eq_true (show 0 < a by omega)] at g
    have o := (pop_run (p := p) a fit).retain (x,y)
    rw [pow_succ] at ha
    have k : a/2 < 2^d := by omega
    have u : a.testBit 0 = decide (a%2=1) := by simp [Nat.testBit_eq_decide_div_mod_eq]
    rw [u] at o
    by_cases bit : a%2 = 1
    · rw [decide_eq_true bit] at o
      have c := o.yes (((accumulate_run (m := m) (p := p) x y).second (a/2)).seq
        (keeps _ true)) (((push false).retain ℕ |>.second ℕ).seq (keep _ true))
      have j := (g.retain (x,y)).yes c (keep _)
      obtain ⟨t,s⟩ := ih (a/2) (by omega) k (2*x) (x+y)
      have eq : a*x+y = a/2*(2*x)+(x+y) := by
        conv => lhs; lhs; lhs; rw [show a = a/2*2+1 by omega]
        ring
      rw [eq]
      exact ⟨t,(j.more s).bound (by omega)⟩
    rw [decide_eq_false bit] at o
    have a₀ := push_run (m := m) (p := p) x false
    simp only [Bool.toNat_false,add_zero] at a₀
    have c := o.no (((a₀.retain y).second (a/2)).seq (keeps _ true))
      ((accumulate.second ℕ).seq (keep _ true))
    have j := (g.retain (x,y)).yes c (keep _)
    obtain ⟨t,s⟩ := ih (a/2) (by omega) k (2*x) y
    rw [show a*x = a/2*(2*x) by rw [← mul_assoc,show a/2*2=a by omega]]
    exact ⟨t,(j.more s).bound (by omega)⟩

def times : Process (ℕ × ℕ) ℕ :=
  (productStep.loop.fromPort (A := ℕ × ℕ) (fun z : Bool × Bool => (z.1,z.2,false)))
    |>.port (fun t => t.2.2)

/-- Cost depends on the bit width, not the value of the coefficient. -/
theorem times_run (a x : ℕ) (fit : a < 2^m) :
    times.Run m p (a,x) (10*m+4) (a*x) false := by
  obtain ⟨t,s⟩ := product_pass (p := p) m a fit fit x 0
  rw [add_zero] at s
  have l := s.fromPort (A := ℕ × ℕ) (fun z : Bool × Bool => (z.1,z.2,false))
    (x := (a,x)) (by intro i; change (_,_,false) = (_,_,Nat.testBit 0 i); rw [Nat.zero_testBit]; rfl)
  exact l.port _ (fun _ => rfl)

end Gacs.Paper.Uniform.Process
