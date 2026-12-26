module

public import Cont.Younger
public import Harbor23.WingRoot23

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

open Stage.WingLine
variable {x : ℤ} {u w : Time} {hue : Bool}

open Stage.PaidWing

theorem rawArm {s : Level} {z : ℤ} {q : Head s} (f : Twelve.legal q)
    (kind : q.kind = .growth d) :
    z = Ten.shift (Twelve.colony z q) (!d) s.next.B + q.addr.val*s.B := by
  unfold Twelve.legal at f
  rw [kind] at f
  unfold Twelve.colony Twelve.index Ten.shift
  rw [(limits s).1,Nat.cast_mul]
  cases d
  · simp only [usual,arm,Bool.false_eq_true,ite_false] at f
    have eq := Int.emod_eq_of_lt (show 0 ≤ q.addr.val+s.Q by omega)
      (show q.addr.val+s.Q < s.Q by omega)
    rw [Int.add_emod,Int.emod_self,add_zero,Int.emod_emod] at eq
    simp only [Bool.not_false,ite_true,eq]
    ring
  · simp only [usual,arm,ite_true] at f
    have eq := Int.emod_eq_of_lt (show 0 ≤ q.addr.val-s.Q by omega)
      (show q.addr.val-s.Q < s.Q by omega)
    rw [Int.sub_emod,Int.emod_self,sub_zero,Int.emod_emod] at eq
    simp only [Bool.not_true,Bool.false_eq_true,ite_false,eq]
    ring

/-- At the actual birth a displaced old root, even if on the final tick,
pays the phase at a preceding physical switch. -/
theorem exitRoot (tie : Tie j) (x : ℤ)
    (ready : 10*j.s.high ≤ a) (date : w = a+4200*halfRead j.s)
    (last : w < e.v) (early : e.v ≤ a+reachSpan j.s)
    (qt : Quiet j.s j.L j.h x a e.v)
    (stock : Mature (atCell j.A ⟨x,w⟩) (15000000*j.s.Q))
    (home : Twelve.colony x (atCell j.A ⟨x,w⟩).toHead = e.x)
    (growth : (atCell j.A ⟨x,w⟩).kind = .growth d)
    (dry : j.clearBand (Ten.shift e.x (!d) j.s.next.B) e.a w) :
    let o := Ten.shift e.x (!d) j.s.next.B
    ∃ T y, T < e.v ∧ e.v ≤ T+4000000000000*halfRead j.s ∧
      belonging j.A o y T ∧ j.s.process < (j.data y T).core.val.age.val ∧
      (j.data y T).core.val.growing d = true ∧
      (j.data y T).core.val.color = (atCell j.A ⟨x,w⟩).color := by
  let o := Ten.shift e.x (!d) j.s.next.B
  have room := Assembly.receiver.room g
  have p := Damage.positive j.s
  have H := Span.wide j
  have bill := passage_room j.s room
  have early₀ : e.a+j.s.next.high < e.v := e.late
  have warm : 2*j.s.high ≤ a := by rify at ready p ⊢; linarith only [ready,p]
  have short : e.v ≤ w+10000000*halfRead j.s := by
    rw [show reachSpan j.s = 10000000*halfRead j.s by unfold reachSpan halfRead;ring] at early
    exact early.trans (add_le_add_left (le_self_add.trans date.ge) _)
  obtain ⟨r,eq⟩ := exists_add_of_le (show 267*j.s.high ≤ w by
    rify at date H p ready ⊢;linarith only [date,H,p,ready])
  rw [add_comm] at eq
  have seen : a+j.s.high < r := by
    rify at date H p eq ⊢;linarith only [date,H,p,eq]
  have q : Quiet j.s j.L j.h x a w := fun z dist t l h =>
    qt z dist t l (h.trans (add_le_add_left last.le _))
  obtain ⟨past,_,k,raw,color⟩ := prePay (j:=j) (g:=g) q warm seen eq.symm
    (last.le.trans early) stock growth
  obtain ⟨l,paid,after,lead⟩ := highEntry (s:=j.s) (k:=j.s.U-1-(15000000*j.s.Q+801)) room (le_add_self.trans early₀.le) short eq.symm (by omega)
  have now : resident j.r j.h o ⟨x,r⟩ := by
    refine ⟨past.live,?_,?_⟩
    · change (atCell j.A ⟨x,r⟩).kind ≠ .germ; simp [k]
    · change x = o + (atCell j.A ⟨x,r⟩).addr.val*j.s.B
      have law := j.legal_read x w
      have loc := rawArm (s:=j.s) (q:=(atCell j.A ⟨x,w⟩).toHead) (d:=d) (z:=x) law growth
      change x = Ten.shift (Twelve.colony x (atCell j.A ⟨x,w⟩).toHead) (!d) j.s.next.B +
        (atCell j.A ⟨x,w⟩).addr.val*j.s.B at loc
      rw [raw];rw [home] at loc; exact loc
  have low₀ : j.s.U-1-(15000000*j.s.Q+801)+3 ≤ j.s.U := by
    have := vastEnd j.s room
    have := (stages j.s).1
    omega
  have old₀ : j.s.U-1-(15000000*j.s.Q+801) ≤ (headAt j.r j.h ⟨x,r⟩).age.val := Nat.sub_le_iff_le_add.mpr past.age
  obtain ⟨a₀,A⟩ := exists_add_of_le (show 4000000000000*halfRead j.s ≤ w from le_add_self.trans lead)
  rw [add_comm] at A
  obtain ⟨u,U⟩ := exists_add_of_le (show 3000000000000*halfRead j.s ≤ w from le_add_self.trans after)
  rw [add_comm] at U
  have begin : e.a ≤ a₀ := by
    rify at A bill short early₀ H p ⊢;linarith only [A,bill,short,early₀,H,p]
  have dry' : j.clearBand o a₀ w :=
    fun z pos v h y => dry z pos v (begin.trans_lt h) y
  obtain ⟨y₀,t₀,near₀,tr₀,pre,tag₀⟩ := SteadyBirth.eased (Ridge.Sprout.funds j) dry' now (D:=d)
    (dye:=(atCell j.A ⟨x,w⟩).color) ⟨color,.inl k⟩ paid low₀ old₀
    (by rify at eq A p H ⊢;linarith only [eq,A,p,H]) (le_self_add.trans eq.ge)
  have ready₀ : a₀+4*j.s.high ≤ u := by
    rify at A U p H ⊢;linarith only [A,U,p,H]
  have long : WingLine.due j (u+534*halfRead j.s) < t₀ := by
    unfold WingLine.due EarlyStrip.margin
    rw [show (splitSpan j.s:Time)*j.s.high = 2000000000000*halfRead j.s by
      unfold splitSpan halfRead;push_cast;ring]
    rify at eq U p H near₀ ⊢;linarith only [eq,U,p,H,near₀]
  obtain ⟨T,⟨lo,up⟩,y,h⟩ := toHome tie (Ridge.Sprout.funds j) dry'
    (le_of_add_le_add_right (lead.trans A.le)) long (tr₀.trans (le_self_add.trans eq.ge))
    (D:=d) (dye:=(atCell j.A ⟨x,w⟩).color) (x:=y₀) tag₀ pre ready₀ (le_of_add_le_add_right (after.trans U.le))
  refine ⟨T,y,up.trans_lt last,?_,h⟩
  rify at U lo short H p ⊢;linarith only [U,lo,short,H,p]

end
end Gacs.Paper.Frontier.Cradle.Glass
