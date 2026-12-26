module

public import Gacs.Paper.Frontier.WorkBandInput

/-! §19.5. For asynchronous reads it suffices to know the single
argument bit on the held pin of each destination at reset. Earlier
metadata follows from the actual local history rather than from the
phase schedule used in the common-clock sufficient condition. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}


open Nine
variable {z x : Sample}

def pinRead (v : Literal p m) (z x : Sample) :=
  (layout (machine v) z).base ≤ Boot.ordinal x →
    Boot.ordinal x < (layout (machine v) z).reach →
      (pins x.blur).held =
        bitAt (inputsOf z.triple) (Boot.ordinal x - (layout (machine v) z).base)

theorem feederReady (A : ℕ) (j : Job v z) (level : x.s = z.bottom) (shape : Shape m x)
    (past : Desk.History v x) (read : pinRead v z x) :
    (feeder (m:=m)).symbol x.blur =
      Eval.symbolAt (Nine.letters (Eval.input (machine v) z A))
        (Eval.price (machine v) z A).space (Boot.ordinal x) := by
  let w := machine v
  have room : 1 + Boot.P w + Boot.N w < x.s.Q := by rw [level]; exact j.room
  by_cases b : Boot.ordinal x ≤ Boot.P w + Boot.N w
  · by_cases zero : Boot.ordinal x = 0
    · change Boot.letter Access.Local (suffix m) x.blur = _
      have zero' : Boot.ordinal x.blur = 0 := zero
      rw [Boot.letter,ite_eq_left zero',Eval.symbolAt,ite_eq_right (by omega)]
    exact (Boot.supplied_letter past (suffix m) room ⟨by omega,b⟩).trans
      (Desk.before w z A _ (by omega) b)
  obtain ⟨n,h⟩ := past.final room
  have pn : Boot.stated x.blur = Boot.N w := (Boot.centered x).trans n
  have ph : Boot.prefixed x.blur = Boot.P w := (Boot.prefix_center x).trans h
  have t : Boot.ordinal x.blur = Boot.ordinal x := rfl
  have card : Desk.symbol Access.fixed pins x.blur =
      afterText (Process.directory z.F) (1+(Boot.P w+Boot.N w)) (layout w z).base
        (layout w z).reach (Eval.price w z A).space (Boot.ordinal x.blur) (pins x.blur).held := by
    have pos := Desk.actual w Access.fixed x.blur z level j.sizes pn ph
    have l : limit Access.fixed x.blur = (layout w z).reach := congrArg Geometry.reach pos
    have f : arguments Access.fixed x.blur = (layout w z).base := congrArg Geometry.base pos
    have e : names Access.fixed x.blur.s = z.F := by
      change names Access.fixed x.s = _
      unfold names Sample.F; rw [level,j.sizes]
    unfold Desk.symbol
    rw [wallAt w A Access.fixed x.blur z level j.sizes pn ph,l,f,e,Desk.start,pn,ph]
    rfl
  change Boot.letter Access.Local (suffix m) x.blur = _
  rw [Boot.letter,pn,ph,t,ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),offered m x.blur shape,card,t]
  exact beyond w z A _ _ (by omega) read

end
end Gacs.Paper.Frontier.WorkBand
