module

public import Race.Settled

/-! §§14.3, 14.4. The stages of a whole home: each lasts R times the size at its start, the count at its first tenth gives a
size which is not less, and at most twice as much and one more. -/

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
variable {g : Goal} {e : Round g} {c : ℤ} {i k : Address e.j.s} {b t u : Time} {R a v : ℕ} {z : Stamp}

/-- The record z at age a: the stage began with the size v. -/
structure Phase (R a : ℕ) (z : Stamp) (v : ℕ) : Prop where
  pos : 1 ≤ v
  span : z.limit = z.start + R*v
  lo : v ≤ z.width
  hi : z.width ≤ 2*v+1
  past : z.start = 0 ∨ R*v ≤ 3*z.start
  early : a+1 < z.gate → z.width = v
  after : z.start ≤ a
  before : a < z.limit

theorem phases (seed : Seeded) (ok : Ordered e c b) (st : stands e c k b) (mid : k.val = center e.j.s) :
    ∃ f, records e c b f ∧ ∀ a ≤ datedAge e c k b, ∃ v, Phase e.j.s.plan.R a (Stamp.series e.j.s.plan.R f a) v := by
  obtain ⟨f,h⟩ := common_proof seed g e c b ok.cap ok.clear
  have book := uniformRecord seed g e c b ok.cap ok.clear f h
  refine ⟨f,book,fun a => ?_⟩
  have large : 400000000 ≤ e.j.s.plan.R := huge g
  generalize hR : e.j.s.plan.R = R at large
  induction a with
  | zero => exact fun _ => ⟨1,le_rfl,by simp [Stamp.series],le_rfl,by simp [Stamp.series],.inl rfl,fun _ => rfl,le_rfl,by
      change 0 < R; omega⟩
  | succ a ih =>
    intro prior
    obtain ⟨v,p⟩ := ih (Nat.le_of_succ_le prior)
    have wide : 400000000*v ≤ R*v := Nat.mul_le_mul_right v large
    have pos := p.pos
    have span := p.span
    have after := p.after
    have before := p.before
    have gate : (Stamp.series R f a).gate = (Stamp.series R f a).start + R*v/10 := by
      unfold Stamp.gate; rw [span,Nat.add_sub_cancel_left]
    by_cases due : a+2 = (Stamp.series R f a).gate
    · have first := p.early (by omega)
      have far : a+1 ≠ (Stamp.series R f a).limit := by omega
      have next : Stamp.series R f (a+1) = (Stamp.series R f a).changed (f a) := by
        rw [Stamp.series,Stamp.later,ite_eq_left due]
        exact ite_eq_right far
      obtain ⟨q,qb,hold,age⟩ := witnessed seed ok.cap ok.clear st mid a (Nat.le_of_succ_le prior)
      obtain ⟨q',qb',hold',age'⟩ := witnessed seed ok.cap ok.clear st mid (a+1) prior
      have identity := book q qb k hold
      rw [age,hR] at identity
      have counted : censusAt e c k q := by
        refine ⟨hold,?_⟩
        have valid := hold.valid seed (qb.trans ok.cap) (ok.clear.earlier qb)
        have pos := (hold.ready seed ok.clear ok.cap qb).2.2.1
        apply (stampValid valid pos (huge g)).2.mp
        change datedAge e c k q + 2 = _
        rw [identity,age,←due]
      have upper := reportBound seed (qb.trans ok.cap) (ok.clear.earlier qb) (book.before qb)
        (fun _ h₁ => ok.paired _ (h₁.trans qb)) hold mid
      have value : reading e c k q = f a := by rw [←age]; exact (h q qb k counted).symm
      have was : sizeAt e c k q = v := by rw [sizeAt,book.width qb hold,age,hR,first]
      have now : sizeAt e c k q' = f a := by rw [sizeAt,book.width qb' hold',age',hR,next]; rfl
      have order : q ≤ q' := by
        by_contra! late
        have := agesForward seed (qb.trans ok.cap) (ok.clear.earlier qb) hold' late.le
        omega
      have grown := centerMonotone seed (qb'.trans ok.cap) (ok.clear.earlier qb') (book.before qb') mid hold order
      rw [was,now] at grown
      rw [value,was] at upper
      rw [next]
      refine ⟨v,pos,span,grown,upper,p.past,fun h => ?_,after.trans (Nat.le_succ _),?_⟩
      · change a+1+1 < (Stamp.series R f a).gate at h; omega
      · change a+1 < (Stamp.series R f a).limit; omega
    · by_cases turn : a+1 = (Stamp.series R f a).limit
      · have next : Stamp.series R f (a+1) = ⟨a+1,a+1+R*(Stamp.series R f a).width,(Stamp.series R f a).width⟩ := by
          rw [Stamp.series,Stamp.later,ite_eq_right due]
          exact ite_eq_left turn
        have lo := p.lo
        have hi := p.hi
        have more : R*(Stamp.series R f a).width ≤ 3*(R*v) := by
          calc R*(Stamp.series R f a).width ≤ R*(3*v) := Nat.mul_le_mul_left R (by omega)
            _ = _ := by ring
        have some := Nat.mul_le_mul large (pos.trans lo)
        rw [next]
        exact ⟨(Stamp.series R f a).width,pos.trans lo,rfl,le_rfl,by change (Stamp.series R f a).width ≤ _; omega,
          .inr (by change R*(Stamp.series R f a).width ≤ 3*(a+1); omega),fun _ => rfl,le_rfl,by
            change a+1 < a+1+R*(Stamp.series R f a).width; omega⟩
      · have next : Stamp.series R f (a+1) = Stamp.series R f a := by
          rw [Stamp.series,Stamp.later,ite_eq_right due]
          exact ite_eq_right turn
        rw [next]
        exact ⟨v,pos,span,p.lo,p.hi,p.past,fun h => p.early (by omega),after.trans (Nat.le_succ _),by omega⟩

/-- Within a stage and past the count the record does not change. -/
theorem Phase.same {f : ℕ → ℕ} {d : ℕ} (p : Phase R a (Stamp.series R f a) v) (d_le : d ≤ a)
    (past : (Stamp.series R f a).start + R*v/10 ≤ d+1) (opened : (Stamp.series R f a).start < d) :
    Stamp.series R f d = Stamp.series R f a := by
  obtain ⟨x,y⟩ := Stamp.back d_le opened
  have span := p.span
  refine (Stamp.persist d_le ?_ ?_).symm
  · rw [y]; exact p.before
  · unfold Stamp.gate
    rw [x,y,span,Nat.add_sub_cancel_left]; exact past

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.phases
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Phase.same
