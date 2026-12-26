module

public import Gacs.Paper.Gap15.ClockBody
public import Gacs.Paper.S17.RearPin

/-! G · §16.4 → §20.2. Frozen pulses on a complete row have no spontaneous source, even at a legitimate edge. Only actual paired inputs can relay a shorter pulse. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}


theorem quiet_pulse {b : Bool} (u : Ten.Input (Marked s)) (w : Counter coolTime)
    (quiet : ¬exposed (rows u) b)
    (source : Thirteen.paired (rows u) b → ¬shortPin b n (u.side b).frozen) :
    pinDebt b (n+1) (exposedPulse u w) = 0 ∨
      pinDebt b (n+1) (exposedPulse u w) < pinDebt b (n+1) (frost u.center w) := by
  have fresh (r : Bool) (h : exposed (rows u) r) : r ≠ b := by
    rintro rfl
    exact quiet h
  have receive (r : Bool) (h : receives (rows u) r) :=
    pin_copy (z:=frost (u.side r) (loaded coolTime)) h.2.1 h.2.2
      (n:=n) (j:=b) (by rintro rfl; exact source h.1)
  unfold exposedPulse emit
  split
  · rename_i g; exact Or.inl (pin_fresh (fresh _ g.1))
  split
  · rename_i g; exact Or.inl (pin_fresh (fresh _ g.1))
  split
  · rename_i g; exact Or.inl (pin_fresh (fresh _ g.1))
  split
  · rename_i g; exact Or.inl (pin_fresh (fresh _ g.1))
  split
  · rename_i g; exact Or.inl (receive _ g.1)
  split
  · rename_i g; exact Or.inl (receive _ g)
  exact pin_pays

/-- After any second consecutive live call outside the body,
a stale inactive pin is gone. The preceding kind cannot have
been a member, since a living cut produces a member. -/
theorem extension_cold {i : Ten.Input (Control.S s)} {z : Control.D s}
    (call : Control.Follows i z) (prior : i.center.2.kind.live)
    (live : z.kind.live) (out : z.kind ≠ .member) :
    z.repair.frozen.val = 0 := by
  have outside : i.center.2.kind ≠ .member := by
    intro h
    apply out
    rcases call.switch prior live with a|a
    · exact a.1.symm.trans h
    have g := congrArg Prod.fst a.2
    have b : (Control.cells i).center.kind = .member := h
    unfold finishPiece at g
    split at g
    · exact (live.2 g.symm).elim
    change z.repair.kind = .member
    simpa only [b,ite_self] using g.symm
  obtain ⟨v,rfl⟩ := call.on live.1
  rw [Control.put_repair]
  change (Control.writeCore i _).val.frozen.val = _
  simp only [Control.writeCore,ite_eq_right outside,ite_eq_left prior]
  rfl

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)
variable {o : ℤ}

theorem cohort_resident (row : Nineteen.cohort j.r j.h o t) (l : k < j.s.Q) :
    resident j.r j.h o ⟨Nineteen.place j.s o k,t⟩ := by
  let x := Nineteen.place j.s o k
  let h := headAt j.r j.h ⟨x,t⟩
  have m : h.kind = .member := (row.2 k l).2
  have law : Twelve.legal h.toHead := j.legal_read x t
  have a : innerAddr j.s h.addr := by simpa only [Twelve.legal,m] using law
  have eq : h.addr.val = (k:ℤ) :=
    (Int.emod_eq_of_lt a.1 a.2).symm.trans (row.1.2 k l)
  refine ⟨by change h.kind.live; rw [m];trivial,by change h.kind ≠ .germ;rw [m];decide,?_⟩
  change x = o + h.addr.val*j.s.B
  rw [eq];rfl

theorem row_resident (row : members j.r j.h o t) (l : k < j.s.Q) :
    resident j.r j.h o ⟨Nineteen.place j.s o k,t⟩ :=
  j.cohort_resident row.cohort l

end Stage

end
end Gacs.Paper.Frontier
