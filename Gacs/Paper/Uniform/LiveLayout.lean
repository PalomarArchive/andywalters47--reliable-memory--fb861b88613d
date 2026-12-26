module

public import Gacs.Paper.Uniform.LiveTail
public import Gacs.Paper.Uniform.LivePreserve

/-! I → §19.5. On the part following the self text the
literal expression writes precisely the corresponding tape
symbol of this writer, on this upper input, with the wall
at the price actually used by the evaluator. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk
open Nine Template Access
open scoped Classical Template.Eval
noncomputable section

private theorem chart (w : Writer) (A f : ℕ) (x z : Sample)
    (s : x.s = z.bottom) (q : z.slots = slots f z.bottom)
    (n : Boot.stated x = Boot.N w) (p : Boot.prefixed x = Boot.P w) :
    symbol f pins x =
      afterText (Process.directory z.F) (1+(Boot.P w+Boot.N w)) (layout w z).base
        (layout w z).reach (Eval.price w z A).space (Boot.ordinal x) (pins x).held := by
  have h := actual w f x z s q n p
  have l : limit f x = (layout w z).reach := congrArg Geometry.reach h
  have b : arguments f x = (layout w z).base := congrArg Geometry.base h
  have e : names f x.s = z.F := by unfold names Sample.F; rw [s,q]
  unfold symbol
  rw [wallAt w A f x z s q n p,l,b,e,start,n,p]
  rfl

variable {p : Plan} {m : ℕ} {v : Literal p m} {z x : Sample}

def needs (v : Literal p m) (z x : Sample) :=
  (layout (machine v) z).base ≤ Boot.ordinal x →
    Boot.ordinal x < (layout (machine v) z).reach →
      Arrived v z (Boot.ordinal x - (layout (machine v) z).base) x

theorem post (A : ℕ) (j : Job v z) (s : x.s = z.bottom) (h : Shape m x)
    (n : Boot.stated x = Boot.N (machine v)) (b : Boot.prefixed x = Boot.P (machine v))
    (u : 1+(Boot.P (machine v)+Boot.N (machine v)) ≤ Boot.ordinal x)
    (r : needs v z x) :
    (feeder (m := m)).symbol x.blur =
      Eval.symbolAt (Nine.letters (Eval.input (machine v) z A))
        (Eval.price (machine v) z A).space (Boot.ordinal x) := by
  have pn := (Boot.centered x).trans n
  have pb := (Boot.prefix_center x).trans b
  have t : Boot.ordinal x.blur = Boot.ordinal x := rfl
  change Boot.letter Access.Local (suffix m) x.blur = _
  rw [Boot.letter,pn,pb,t,ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),offered m x.blur h,
    chart (machine v) A Access.fixed x.blur z s j.sizes pn pb,t]
  apply beyond
  · exact u
  intro a e
  exact (r a e).bit j

end
end Gacs.Paper.Uniform.Live.Desk

