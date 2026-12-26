module

public import Gacs.Paper.Uniform.LiveWaveWindow

/-! §19.5. At each staggered date of a real .result call
the exact source terminal for bit j is the old address 1+j.
What the codec does with that terminal is still owed. The
second conclusion is the decoded symbolic instruction on
the old packet banks, before implementing the wide moves. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.Trace
open Nine Twelve Template Frontier Access
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {z : Sample}
  (w : Trace v z) (r : Fin 3) (b : Funded v z)
  {t k : ℕ} (e : k < (p.setup+42)*z.bottom.Q)

include b e in
private theorem fits : 2+k+z.bottom.Q ≤ Eval.unit z.bottom := by
  have f := b.quarter.2
  omega

include b e in
theorem requested {i : ℤ} (a : inside z.bottom i) (h : window z.bottom r i k t) :
    (p.call (w.row t i).blur).effect.pending =
      some ⟨z.bottom,i,k,.result,false,.cpt,whole (Slot.vote r.val)⟩ := by
  have y := (during _ _ _ _ _ a h (fits b e)).2.trans_le (horizon _ _)
  let x := Access.current (w.row t i).blur
  have atAddr : x.head.addr = i := w.address _ y _ a
  have atAge : x.head.age = due z.bottom r k := (w.age y a (warm (s:=z.bottom) (i:=i) (by unfold window due origin at h;omega))).trans h
  have member : x.head.member = true := decide_eq_true (w.member _ y _ a)
  change ((⟨(w.row t i).s,x.head.addr,p.setup⟩ : Visit).issue
    (utility (w.row t i).s.next) x.head x.old.votes.order).pending = _
  rw [w.level _ _ a,atAddr]
  exact issued _ _ _ _ _ _ _ x.head member atAge (fits b e) e

private theorem cpt (x : View) : lines x Ribbon.cpt = x.bit := by
  unfold lines feed
  rw [ite_eq_right (by decide),ite_eq_left (by decide)]

variable (u : Inputs w r) (c : Table.clean z)
include b u c

theorem complete (l : paidAt z.bottom r ≤ t) (h : t ≤ nextRound z.bottom r) :
    header z (display z (w.row t)) =
      narrow (s := z.bottom) (a := z.slots) (false,Table.output (machine v) z) ∧
    execute z (display z (w.row t)) =
      Upper.project z.bottom z.slots (Table.output (machine v) z) := by
  rw [w.output r b u t l h]
  exact ⟨information z _ c,((machine v).correct calls z.bottom z.slots z.data c).symm⟩

include e in
theorem terminal (j : Fin (z.trailer+1)) (h : window z.bottom r (1+(j.val:ℤ)) k t) :
    lines (Access.current (w.row t (1+(j.val:ℤ))).blur) Ribbon.cpt =
      narrow (s := z.bottom) (a := z.slots) (false,Table.output (machine v) z) j := by
  have n := b.narrow
  have q := narrow_room z
  have a : inside z.bottom (1+(j.val:ℤ)) := by unfold inside; omega
  have y := during _ _ _ _ _ a h (fits b e)
  rw [cpt,← (w.complete r b u c y.1 y.2.le).1]
  rfl

end
end Gacs.Paper.Uniform.Live.Desk.Wave.Trace

