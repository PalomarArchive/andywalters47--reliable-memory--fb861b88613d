module

public import Race.Foes

/-! §21.11. Each foe close to a boundary of its stage stands for a box: a long time during which a good part of its size stood. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
noncomputable section

namespace Pressure
open Control Trio
open Ten (Input)
variable {g : Goal} {e : Round g} {c : ℤ} {i k l m : Address e.j.s} {r D : Bool} {a b s t u T : Time} {L : Life e} {S v w : ℕ}

/-- The recorded size is at most the number of the standing cells, which form one block. -/
theorem Life.block (seed : Seeded) (lo : (↑(L.b+1):Time) ≤ s) (cap : s ≤ e.stop) (ok : L.sound s) :
    ∃ x y : Address e.j.s, x.val ≤ center e.j.s ∧ center e.j.s ≤ y.val ∧ ((L.tag s).width:ℤ) ≤ y.val - x.val + 1 ∧
      ∀ i : Address e.j.s, x.val ≤ i.val → i.val ≤ y.val → stands L.round L.c i s := by
  obtain ⟨O,now,f,_,book,_⟩ := L.view seed lo cap ok
  have size := centerSize (e:=L.round) seed cap ok book now L.born.mid
  have e1 : sizeAt L.round L.c L.m s = (L.tag s).width := (stampWidth _).symm
  rw [e1] at size
  obtain ⟨x,sx,ex⟩ := endpointAt (e:=L.round) seed cap ok now false
  obtain ⟨y,sy,ey⟩ := endpointAt (e:=L.round) seed cap ok now true
  have good := strictStage seed g e _ (L.home.roomy L.m) s cap now.1
  have low := good.2.2.2.1
  have high := good.2.2.2.2
  have label : (col e.j L.c L.m.val s).core.val.addr.val = L.m.val := now.2.1
  change (col e.j L.c L.m.val s).core.val.addr.val ≤ ((col e.j L.c L.m.val s).ends true).val at high
  change ((col e.j L.c L.m.val s).ends false).val ≤ (col e.j L.c L.m.val s).core.val.addr.val at low
  rw [label] at low high
  have count := (complete.mp (now.ready (e:=L.round) seed ok cap le_rfl)).2.count
  change x.val = ((col e.j L.c L.m.val s).ends false).val at ex
  change y.val = ((col e.j L.c L.m.val s).ends true).val at ey
  rw [←ex] at low
  rw [←ey] at high
  have mid := L.born.mid
  rw [mid] at low high
  refine ⟨x,y,low,high,?_,fun i h1 h2 => ?_⟩
  · have : (reading L.round L.c L.m s : ℤ) = y.val - x.val + 1 := by
      unfold reading
      rw [ex,ey]
      exact count
    rw [←this]; exact_mod_cast size
  · rcases le_total i.val (center e.j.s) with h|h
    · exact filled (e:=L.round) (r:=false) seed cap ok sx (by unfold onArm; rw [ite_eq_right Bool.false_ne_true]; exact low) (by unfold onArm; rw [ite_eq_right Bool.false_ne_true]; exact h)
        (by change dist e.j i ≤ dist e.j x; unfold dist; omega)
    · exact filled (e:=L.round) (r:=true) seed cap ok sy (by unfold onArm; rw [ite_eq_left rfl]; exact high) (by unfold onArm; rw [ite_eq_left rfl]; exact h)
        (by change dist e.j i ≤ dist e.j y; unfold dist; omega)

/-- §21.11. A little before a boundary of a stage the home had already a third of its size, and it kept these cells. -/
theorem Life.box (seed : Seeded) (lo : (↑(L.b+1):Time) ≤ a) (cap : a ≤ e.stop) (ok : L.sound a)
    (p : Phase e.j.s.plan.R (L.age a) (L.tag a) v) (aged : 10000000*(L.tag a).width ≤ L.age a) (edge : L.edge a) :
    ∃ (N : ℕ) (x y : Address e.j.s), L.b+1 ≤ N ∧ (N:Time) + (e.j.s.plan.R*(L.tag a).width/1000:ℕ)*e.j.s.high ≤ a ∧
      L.age N + e.j.s.plan.R*(L.tag a).width/1000 = L.age a ∧
      x.val ≤ center e.j.s ∧ center e.j.s ≤ y.val ∧ ((L.tag a).width:ℤ) ≤ 3*(y.val - x.val + 1) ∧
      ∀ i : Address e.j.s, x.val ≤ i.val → i.val ≤ y.val → ∀ s : Time, (N:Time) ≤ s → s ≤ a → stands L.round L.c i s := by
  have big : 10^30 ≤ e.j.s.plan.R := vast' g
  obtain ⟨pos,span,p1,p2,past,early,after,before⟩ := p
  have h1 : 10^30*v ≤ e.j.s.plan.R*v := Nat.mul_le_mul_right v big
  have h2 : e.j.s.plan.R*(L.tag a).width ≤ 3*(e.j.s.plan.R*v) := by
    calc _ ≤ e.j.s.plan.R*(3*v) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have h3 : 10^30*(L.tag a).width ≤ e.j.s.plan.R*(L.tag a).width := Nat.mul_le_mul_right _ big
  have gate : (L.tag a).gate = (L.tag a).start + e.j.s.plan.R*v/10 := by unfold Stamp.gate; rw [span,Nat.add_sub_cancel_left]
  generalize hμ : e.j.s.plan.R*(L.tag a).width/1000 = μ
  have enough : μ ≤ L.age a := by
    unfold Life.edge at edge
    rw [gate] at edge
    omega
  obtain ⟨N,bN,Na,ageN,_⟩ := L.firstDate seed lo cap ok (A:=L.age a-μ) (by omega)
  have loN : (↑(L.b+1):Time) ≤ N := by exact_mod_cast bN
  have okN := ok.earlier Na
  obtain ⟨_,_,f,v',book,tag,_,ph⟩ := L.view seed lo cap ok
  have tagN : L.tag N = Stamp.series e.j.s.plan.R f (L.age N) := book N Na L.m (L.core seed loN (Na.trans cap) okN)
  have third : (L.tag a).width ≤ 3*(L.tag N).width := by
    rw [tagN,ageN]
    rcases Nat.lt_or_ge (L.tag a).start (L.age a - μ) with inn|out
    · obtain ⟨x,y⟩ := Stamp.back (R:=e.j.s.plan.R) (f:=f) (Nat.sub_le (L.age a) μ) (by rw [←tag]; exact inn)
      obtain ⟨u,q⟩ := ph _ (Nat.sub_le (L.age a) μ)
      have s1 := q.span
      rw [x,y,←tag] at s1
      have same : u = v := Nat.eq_of_mul_eq_mul_left (by omega : 0 < e.j.s.plan.R) (by omega)
      have := q.lo
      omega
    · have start : 0 < (L.tag a).start := by
        unfold Life.edge at edge
        rw [gate] at edge
        omega
      obtain ⟨x,y,z,s,l⟩ := Stamp.turned (R:=e.j.s.plan.R) (f:=f) (L.age a) (by rw [←tag]; exact start)
      rw [←tag] at x y z s l
      obtain ⟨u,q⟩ := ph ((L.tag a).start-1) (by omega)
      obtain ⟨u',q'⟩ := ph (L.tag a).start y
      have again : u' = v := by
        have s1 := q'.span
        rw [s,l] at s1
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < e.j.s.plan.R) (by omega)
      rcases Nat.eq_or_lt_of_le out with same|out
      · rw [same]
        have := q'.lo
        omega
      -- the size with which the stage starts
      have width : (Stamp.series e.j.s.plan.R f ((L.tag a).start-1)).width = v := by
        have s1 := q'.span
        rw [s,l] at s1
        have s2 := q.span
        have u0 := q.pos
        have u1 : 10^30*u ≤ e.j.s.plan.R*u := Nat.mul_le_mul_right u big
        have g2 : (Stamp.series e.j.s.plan.R f ((L.tag a).start-1)).gate =
            (Stamp.series e.j.s.plan.R f ((L.tag a).start-1)).start + e.j.s.plan.R*u/10 := by
          unfold Stamp.gate; rw [s2,Nat.add_sub_cancel_left]
        have l1 := l
        rw [z,Stamp.later,ite_eq_right (by rw [g2]; omega),Stamp.roll,ite_eq_left (by rw [x]; omega)] at l1
        change (L.tag a).start-1+1 + e.j.s.plan.R*_ = _ at l1
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < e.j.s.plan.R) (by omega)
      have s2 := q.span
      have u2 := q.hi
      have u0 := q.pos
      have u1 : 10^30*u ≤ e.j.s.plan.R*u := Nat.mul_le_mul_right u big
      have w1 : e.j.s.plan.R*(L.tag a).width ≤ 7*(e.j.s.plan.R*u) := by
        calc _ ≤ e.j.s.plan.R*(7*u) := Nat.mul_le_mul_left _ (by omega)
          _ = _ := by ring
      rw [q.same (d:=L.age a-μ) (by omega) (by omega) (by omega),width]
      omega
  obtain ⟨x,y,x1,y1,size,all⟩ := L.block seed loN (Na.trans cap) okN
  refine ⟨N,x,y,bN,?_,by omega,x1,y1,by omega,fun i i1 i2 s s1 s2 => ?_⟩
  · by_contra! late
    have := spanMarch (e:=L.round) seed cap ok (L.core seed loN (Na.trans cap) okN) Na (μ-1) (late.le.trans (add_le_add_right (by
      have H := zero_lt_one.trans_le (high_one e)
      have : ((μ:ℕ):Time) ≤ ((μ-1:ℕ):Time)*25 := by exact_mod_cast (by omega : μ ≤ (μ-1)*25)
      calc (μ:Time)*e.j.s.high ≤ ((μ-1:ℕ):Time)*25*e.j.s.high := mul_le_mul_of_nonneg_right this zero_le
        _ = ((μ-1:ℕ):Time)*(25*L.round.j.s.high) := by rw [mul_assoc]; rfl) _))
    change L.age a ≤ L.age N + _ at this
    omega
  · exact ok.stay (e:=L.round) seed cap (all i i1 i2) s1 s2

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Life.box
