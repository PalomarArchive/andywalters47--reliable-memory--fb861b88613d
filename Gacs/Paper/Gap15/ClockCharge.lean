module

public import Gacs.Paper.Gap15.ClockReadout
public import Gacs.Paper.Gap15.FreshRead

/-! G · §16.4 → §20.2. A complete lower switch uses the time of a real observation. A stall by a sibling and an ordinary tick cannot both charge the same call. The predecessor and the read need not coincide. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

/-- The colony index of a resident decides whether it is a member. -/
theorem member_of_index {x : Cell s} (law : Twelve.legal x.toHead) (g : x.kind.live) (d : x.kind ≠ .germ)
    (lo : 0 ≤ x.addr.val) (hi : x.addr.val < s.Q) : x.kind = .member := by
  cases k : x.kind with
  | member => rfl
  | growth i =>
    simp only [Twelve.legal,k] at law
    have side := law.2
    cases i <;> simp [arm] at side <;> omega
  | channel i =>
    simp only [Twelve.legal,k] at law
    have side := law.2.1
    cases i <;> simp [arm] at side <;> omega
  | _ => simp [k,Kind.live] at g d

/-- A cell which delays a calm cell is calm itself. -/
theorem DelayLink.calm {o : ℤ} (edge : DelayLink r h i q k k) (other : resident r h o i)
    (soft : (headAt r h q).age.val < s.U-1 ∧ calm (headAt r h q)) (here : Twelve.legal (headAt r h i).toHead)
    (law : Twelve.legal (headAt r h q).toHead) : calm (headAt r h i) := by
  have top := soft.1
  have wide : 4*s.Q ≤ s.U := le_add_self
  have big : 2 < s.U := by have := (stages s).1; omega
  rcases edge.2 with ⟨same,near⟩|⟨before,_⟩
  · unfold age at same
    rcases soft.2 with young|body
    · exact .inl (by omega)
    have fit : innerAddr s (headAt r h q).addr := by simpa only [Twelve.legal,body] using law
    have a := fit.1
    have b := fit.2
    unfold radius center at near
    exact .inr (member_of_index here other.1 other.2.1 (by omega) (by omega))
  unfold age at before
  exact .inl (by omega)

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)

theorem calm_link {o : ℤ} {i q : Event} (other : resident j.r j.h o i)
    (soft : (headAt j.r j.h q).age.val < j.s.U-1 ∧ calm (headAt j.r j.h q)) (edge : DelayLink j.r j.h i q k k) :
    calm (headAt j.r j.h i) :=
  edge.calm other soft (Control.legal_actor (j.cell (j.h i.x i.t))) (Control.legal_actor (j.cell (j.h q.x q.t)))

def bank (a : Time) (k d : ℕ) (x : ℤ) (v : Time) :=
  Reserved j.r j.h a ⟨x,v⟩ k d (j.calls x v)

theorem gridline : discrete j.h := Nineteen.grid p.qread j.w j.n

theorem data_eq {w : Time} (same : j.h x u = j.h x w) (k : ℕ) :
    headAt j.r j.h ⟨x,u⟩ = headAt j.r j.h ⟨x,w⟩ ∧
    j.calls x u = j.calls x w ∧
    age j.r j.h ⟨x,u⟩ k = age j.r j.h ⟨x,w⟩ k ∧
    radius j.r j.h ⟨x,u⟩ = radius j.r j.h ⟨x,w⟩ := by
  have he : headAt j.r j.h ⟨x,u⟩ = headAt j.r j.h ⟨x,w⟩ := congrArg j.r.state same
  exact ⟨he,by unfold calls data; rw [same],by simp only [age,he],by simp only [radius,he]⟩

theorem charge_one {o : ℤ} {w : Time}
    (st : Seven.nextSwitch j.h x w v) (lag : v ≤ w+j.s.high)
    (early : w ≤ u) (prior : u < v) (date : v < u+j.s.high)
    (act : Control.Follows (j.inputAt x u) (j.data x v))
    (old : j.openWait x w v)
    (now : resident j.r j.h o ⟨x,v⟩)
    (own : resident j.r j.h o ⟨x,w⟩ → j.bank a k d x w)
    (near : ∀ y, resident j.r j.h o ⟨y,u⟩ → calm (headAt j.r j.h ⟨y,u⟩) → Timed j.r j.h a ⟨y,u⟩ k d) :
    j.bank a k d x v := by
  have eq := throughout j.ground.regular.right st early prior
  obtain ⟨head,count,ag,rad⟩ := j.data_eq eq k
  have valid : eligible (headAt j.r j.h ⟨x,u⟩)
      (noSplitWait (Control.cells (j.inputAt x u))) := by
    rw [head]
    exact ⟨old.1,old.2.1,old.2.2.1.imp_right (fun p => p u early prior),old.2.2.2⟩
  obtain ⟨home,stay,kind⟩ := j.running_step k act valid now
  have paid := own (by simpa only [resident,head] using home)
  have dist := stay.trans rad
  rcases kind with ⟨same,c⟩|⟨next,c⟩|⟨same,c,y,place,line⟩
  · exact Reserved.count paid rfl (same.trans ag) dist st.1.le lag (c.trans_eq count)
  · rw [ag] at next
    exact Reserved.tick paid rfl next dist st.1 lag (march_range _).1 c
      (fun _ => throughout j.ground.regular.right st)
  have path := near _ place (j.calm_link place valid.2.2.2 line)
  apply Timed.blocked path _ prior.le date c
  unfold DelayLink at line ⊢
  rw [same,stay]
  exact line

end Stage

end
end Gacs.Paper.Frontier
