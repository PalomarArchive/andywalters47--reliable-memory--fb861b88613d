module

public import Gacs.Paper.Uniform.Invisible

/-! I → Upper.correct. The emitted word computes the actual
control bit for bit. The §19 dispatcher receives the clear tag
and a zero utility word whenever the occupied edit disappears. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Frontier
open scoped Classical Control
noncomputable section

theorem put_again {s : Level} (d : Control.D s) (v : Control.Decision) :
    Control.put d (Control.put d v).result = Control.put d v := by
  by_cases h : d.kind = .vac
  · simp only [Control.put,h,↓reduceIte]
  rw [Control.put_result _ _ h]

namespace Writer
variable (v : Writer) (r : Calls)

theorem control (x : Sample) :
    (x.slots.bus x.bottom).controlOf (Boot.out (v.rows r) x) = Binary.code (v.updated x) :=
  (Boot.body_control (v.rows r) x).trans ((v.rows r).control x (v.updated x) (v.data_eq r x))

theorem emit (s : Level) (a : Upper.Sizes) :
    Upper.emit s a (v.rules r) (settings s a) := by
  intro i _
  let x : Sample := ⟨s,a,i⟩
  let c := (x.slots.bus x.bottom).controlOf (Boot.out (v.rows r) x)
  change c = Binary.code (Control.put (next x) (Upper.latch x.s c))
  have h : c = Binary.code (v.updated x) := v.control r x
  rw [h,read_latch,updated,put_again]

theorem erase (s : Level) (a : Upper.Sizes) :
    Upper.erase s a (v.rules r) (settings s a) := by
  intro i _ h
  let x : Sample := ⟨s,a,i⟩
  have hv : (next x).kind = .vac := h
  have z : (v.rows r).aux x = 0 := ite_eq_left (show resetAt x from Or.inl hv)
  have y : (v.rows r).order x = 1 := ite_eq_left (show resetAt x from Or.inl hv)
  let b := x.slots.bus x.bottom
  let c := Boot.out (v.rows r) x
  change b.utilityOf c = (fun _ => false) ∧ b.tag c true = false ∧ b.tag c false = true
  rw [show c = (v.rows r).out x from Boot.dormant _ x hv]
  refine ⟨?_,?_,?_⟩
  · funext j
    exact ((v.rows r).utility x j).trans (by rw [z,Nat.zero_testBit])
  · exact ((v.rows r).tag x true).trans (by rw [y]; rfl)
  exact ((v.rows r).tag x false).trans (by rw [y]; rfl)

theorem correct (s : Level) (a : Upper.Sizes) (i : Ten.Input (Upper.Raw s a))
    (h : Ten.clean (Upper.alphabet s.next (Upper.aux s a)) i) :
    Upper.project s a (Upper.tr s a (v.rules r) (settings s a) i) =
      Upper.send s a (v.rules r) (settings s a) i :=
  Upper.correct s a _ _ (v.invisible r s a) (v.emit r s a) (v.erase r s a) i h

end Writer
end
end Gacs.Paper.Uniform.Template
