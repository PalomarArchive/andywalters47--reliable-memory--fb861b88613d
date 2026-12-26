module

public import Gacs.Paper.Uniform.LiveLayout

/-! I → §19.5. Complete Initialize on a served lower
address. This includes both walls, Interpr, My-rules,
the parameter strings, the three masked arguments as
supplied by the decoded pins, and all the stars. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk
open Nine Template Access
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} (v : Literal p m) (z x : Sample)

abbrev History := Boot.Sequence (α := Access.Local) (preparation (m := m)) v.spare x

structure Setting : Prop where
  level : x.s = z.bottom
  shape : Shape m x
  past : Nonempty (History v x)
  incoming : needs v z x

variable {v z x}

namespace Setting
variable (s : Setting v z x) (j : Job v z)
include s j

theorem size : 1 + Boot.P (machine v) + Boot.N (machine v) < x.s.Q := by
  rw [s.level]
  exact j.room

theorem head (h : 1 ≤ Boot.ordinal x)
    (b : Boot.ordinal x ≤ Boot.P (machine v) + Boot.N (machine v)) :
    (feeder (m := m)).symbol x.blur =
      ((Boot.front (machine v))[Boot.ordinal x-1]?).map binaryLetter :=
  Boot.supplied_letter (Classical.choice s.past) (suffix m) (s.size j) ⟨h,b⟩

theorem load (A : ℕ) :
    (feeder (m := m)).symbol x.blur =
      Eval.symbolAt (Nine.letters (Eval.input (machine v) z A))
        (Eval.price (machine v) z A).space (Boot.ordinal x) := by
  by_cases h : Boot.ordinal x = 0
  · change Boot.letter Access.Local (suffix m) x.blur = _
    have a : Boot.ordinal x.blur = 0 := h
    rw [Boot.letter,ite_eq_left a,Eval.symbolAt,ite_eq_right (by omega)]
  by_cases b : Boot.ordinal x ≤ Boot.P (machine v) + Boot.N (machine v)
  · have t := Nat.pos_of_ne_zero h
    exact (s.head j t b).trans (before _ z A _ t b)
  obtain ⟨r⟩ := s.past
  have d := r.final (s.size j)
  exact post A j s.level s.shape d.1 d.2 (by omega) s.incoming

end Setting

end
end Gacs.Paper.Uniform.Live.Desk

