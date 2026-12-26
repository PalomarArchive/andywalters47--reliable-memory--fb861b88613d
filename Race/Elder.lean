module

public import Race.Cutoff
public import Race.Pace

/-! §13.1, 13.3, 14.12. The support of a cell is a cell of its own work: it is not younger. So a standing cell at
distance d had, within d timers, a center which was not younger by more than a few ages for each step. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g} {c : ℤ} {i k l : Address e.j.s} {r q : Bool} {a b t u v w : Time}

def ageAt (e : Round g) (c : ℤ) (i : Address e.j.s) (t : Time) : ℕ := (col e.j c i.val t).core.val.age.val

/-- Within the time of one timer and two calls a standing cell takes at most five ages. -/
theorem hereSlow (home : inner (installed g).plan e.j.n e.x (body e.j c i.val)) (cap : t ≤ e.stop) (early : a ≤ t)
    (stay : ∀ s ∈ Set.Icc a t, here e c i s) (span : t ≤ a + slack e.j.s) :
    ageAt e c i t ≤ ageAt e c i a + 5 := by
  obtain ⟨n,spent,bill⟩ := paced e.waiting.1 home early ((cap.trans e.time).trans le_self_add) fun s h => (stay s h).1
  have ratio : 2*e.j.M.P.upper ≤ 3*e.j.M.P.lower := (limits e.j.s).2.2.2.2
  have pos : 0 < e.j.M.P.lower := (limits e.j.s).2.2.1
  have calls : n ≤ 406 := by
    rw [←Nat.cast_le (α:=Time)]
    refine le_of_mul_le_mul_right ?_ pos
    have all : slack e.j.s = 269*e.j.M.P.upper := by
      unfold slack drain
      change _*e.j.M.P.upper + 2*e.j.M.P.upper = _
      norm_num [p₁,p₀]; ring
    rw [all] at span
    rify at spent span ratio pos ⊢
    linarith
  simp only [show p₁ = 132 by rfl] at bill
  change (e.j.data (body e.j c i.val) t).core.val.age.val ≤ (e.j.data (body e.j c i.val) a).core.val.age.val + 5
  omega

theorem elder (seed : Seeded) (home : housed e c) (cap : t ≤ e.stop) (on : here e c i t) (inw : inward i k r) :
    ∃ w ≤ t, t ≤ w + slack e.j.s ∧ here e c k w ∧ ageAt e c i t ≤ ageAt e c k w + 5 := by
  by_contra! none
  have total : slack e.j.s = drain e.j.s + e.j.s.high + e.j.s.high := by unfold slack; ring
  let a : Time := t - (drain e.j.s + e.j.s.high)
  have at' : t ≤ a + (drain e.j.s + e.j.s.high) := le_tsub_add
  have at'' : t ≤ a + slack e.j.s := at'.trans (add_le_add_right (total ▸ le_self_add) _)
  have early : a ≤ t := tsub_le_self
  have fit := (cap.trans e.time).trans (le_self_add (b:=3*e.j.s.high))
  rcases stretch (seed g e.j) (home i).inside cap on early with all|⟨u,v,av,vt,_,uv,up,was,step,tail⟩
  · by_cases small : t < drain e.j.s + e.j.s.high
    · have zero : a = 0 := tsub_eq_zero_of_le small.le
      exact never0 (seed g e.j) (home i).inside (zero ▸ all a ⟨le_rfl,early⟩)
    have exact' : a + (drain e.j.s + e.j.s.high) = t := tsub_add_cancel_of_le (not_lt.mp small)
    obtain ⟨z,hz,no⟩ := drained (a:=a) (b:=t) e.waiting.1 (home i).inside fit
      ((add_le_add_right le_self_add _).trans exact'.le) (fun u au ut _ => by
        have st : here e c i u := all u ⟨au.le,ut.le⟩
        have capU := ut.le.trans cap
        have young := hereYoung seed (home i) capU st
        have late := hereLate seed home.roomy capU st inw.off
        have ages := stages e.j.s
        have label : (col e.j c i.val u).core.val.addr.val = i.val := st.2
        have near' : t ≤ u + slack e.j.s := at''.trans (add_le_add_left au.le _)
        have eq : center ((installed g).lev e.j.n) = center e.j.s := rfl
        refine ⟨.inr (.inr (.inl ⟨r,fun good => ?_,.inl fun cov => ?_,.inr (.inl ?_)⟩)),fun k => ?_⟩
        · obtain ⟨⟨seen,_,_,same|split,_⟩,_⟩ := good
          · have al : alignedGerm (atCol e.j c i.val u) r := ⟨seen,same.2.2.1.mp st.1,same.2.1⟩
            obtain ⟨l,pos,there,side⟩ := seenBeside st al
            obtain rfl : l = k := Subtype.ext (pos.trans inw.1.symm)
            have older : ageAt e c i u ≤ ageAt e c l u := by
              have pick : ((atCol e.j c i.val u).side r).2 = col e.j c l.val u := side
              have sib := same.1
              change Thirteen.common (col e.j c i.val u).core.val ((atCol e.j c i.val u).side r).2.core.val at sib
              rw [pick] at sib
              rcases sib with ⟨nearer,_⟩|⟨_,lay⟩
              · unfold Thirteen.ahead Thirteen.centerDist at nearer
                have there' : (col e.j c l.val u).core.val.addr.val = l.val := there.2
                rw [label,there'] at nearer
                have m := inw.2
                unfold dist at m
                rw [eq,Int.abs_eq_natAbs,Int.abs_eq_natAbs] at nearer
                omega
              · exact lay.1
            have slow := hereSlow (home i).inside cap ut.le
              (fun s h => all s ⟨au.le.trans h.1,h.2⟩) near'
            have := none u ut.le near' there
            omega
          · rcases split.crossing with k|k
            · exact late.ne' k.2.1
            · have top : (col e.j c i.val u).core.val.age.val = e.j.s.U-1 := k.2.2
              omega
        · rcases cov with h|h|h|h
          · exact Kind.noConfusion (st.1.symm.trans h.1)
          · have := h.1
            change (e.j.data (body e.j c i.val) u).kind.extension r at this
            rw [st.1] at this
            simp [Kind.extension] at this
          · obtain ⟨⟨D,k⟩,_⟩ := h
            exact Kind.noConfusion (st.1.symm.trans k)
          · have out := h.2.1
            change outward (col e.j c i.val u).core.val r ∨ (col e.j c i.val u).core.val.addr.val = _ at out
            unfold outward at out
            rw [label] at out
            obtain ⟨p,m⟩ := inw
            unfold dist at m
            cases r <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at p out <;> omega
        · change (e.j.data (body e.j c i.val) u).kind ≠ .member
          rw [st.1]; decide
        · have top : (col e.j c i.val u).core.val.age.val = e.j.s.U-1 := k
          omega)
    exact no (all z hz).1
  · have born : here e c i v := tail v ⟨le_rfl,vt⟩
    rcases madeBy seed home.roomy (vt.trans cap) born uv.le step was with ⟨mid,_⟩|⟨l,q,h,there,_,age⟩
    · exact inw.off (by unfold dist; omega)
    obtain ⟨rfl,rfl⟩ := inw.unique h
    have near' : t ≤ u + slack e.j.s := by
      rw [total]
      refine at'.trans ?_
      calc a + (drain e.j.s + e.j.s.high) ≤ (u + e.j.s.high) + (drain e.j.s + e.j.s.high) :=
            add_le_add_left (av.trans up).le _
        _ = _ := by ring
    have slow := hereSlow (home i).inside cap vt tail (at''.trans (add_le_add_left av.le _))
    have same : ageAt e c i v = ageAt e c l u := congrArg Fin.val age
    have := none u (uv.le.trans vt) near' there
    omega

/-- §21.9. When a cell at distance d stands, a center which is not much younger stood at most d timers before. -/
theorem rootedElder (seed : Seeded) (home : housed e c) (cap : t ≤ e.stop) (on : here e c i t) :
    ∃ w ≤ t, t ≤ w + (dist e.j i:Time)*slack e.j.s ∧ ∃ k : Address e.j.s, k.val = center e.j.s ∧ here e c k w ∧
      ageAt e c i t ≤ ageAt e c k w + 5*dist e.j i := by
  suffices ∀ n, ∀ (i : Address e.j.s) (t : Time), dist e.j i = n → t ≤ e.stop → here e c i t →
      ∃ w ≤ t, t ≤ w + (n:Time)*slack e.j.s ∧ ∃ k : Address e.j.s, k.val = center e.j.s ∧ here e c k w ∧
        ageAt e c i t ≤ ageAt e c k w + 5*n from
    this _ i t rfl cap on
  intro n
  induction n with
  | zero =>
    intro i t d _ on
    exact ⟨t,le_rfl,le_self_add,i,by unfold dist at d; omega,on,le_self_add⟩
  | succ n ih =>
    intro i t d cap on
    obtain ⟨k,r,inw⟩ := inwardOf (i:=i) (e:=e) (by omega)
    obtain ⟨w,wt,late,there,old⟩ := elder seed home cap on inw
    obtain ⟨v,vw,later,m,mid,core,older⟩ := ih k w (by have := inw.2; omega) (wt.trans cap) there
    refine ⟨v,vw.trans wt,late.trans ?_,m,mid,core,by omega⟩
    calc w + slack e.j.s ≤ v + (n:Time)*slack e.j.s + slack e.j.s := add_le_add_left later _
      _ = _ := by push_cast; ring

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.rootedElder
