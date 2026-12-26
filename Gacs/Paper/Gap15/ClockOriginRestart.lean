module

public import Gacs.Paper.Gap15.ClockOriginThrough

/-! G · §19.5 → §20.2. On the restarted side the same retained word rules out a fresh capture. A paid prefix ends near the observation limit or the first high row actually disagrees. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m : ℕ} {i j : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


variable {w : Time}


def splitVote (a t : Time) (k : ℕ) :=
  t ≤ e.v ∧ e.interval a t k ∧ a+(lead j.s:Time)*j.s.high ≤ t ∧
    ¬j.belowAt e.y k t ∧ Doom.dissent j e.y t

def paysFrom (a : Time) (k : ℕ) :=
  ∃ t, t ≤ e.v ∧ Doom.pricedEnd j e.y t e.v ∧ e.interval a t k ∧
    (t = e.v ∨ (a+(lead j.s:Time)*j.s.high ≤ t ∧ ¬j.belowAt e.y k t))

namespace Record
variable {e} (d : e.Record e.v w v)
include d

theorem second (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (before : w ≤ a) (lo : u+j.s.high ≤ a) (dry : j.clearBand e.y u e.v)
    (seed : e.twoWarm a e.v k) : e.paysFrom a k ∨ ∃ t, e.splitVote a t k := by
  by_cases no : j.warmBefore e.y a e.v k
  · exact .inl ⟨e.v,le_rfl,.inl le_self_add,⟨⟨u,lo,dry⟩,seed.date,no⟩,.inl rfl⟩
  obtain ⟨t,after,cut,ok,bad⟩ := e.strong_start seed no
  have dry' : j.clearBand e.y u t :=
    fun z m v l h => dry z m v l (h.trans (add_le_add_left cut _))
  have fit : e.interval a t k := ⟨⟨u,lo,dry'⟩,after.le,ok⟩
  have long := (e.body f fit).reached after.le (seed.2.2.2.2 _ ⟨le_self_add,le_rfl⟩) bad
  have band : j.clearBand e.y a e.v :=
    fun z m p l r => dry z m p ((le_self_add.trans lo).trans_lt l) r
  rcases d.price_at f room le_rfl band fit ((add_le_add_left before _).trans after.le)
    long bad with h|h
  · exact .inl ⟨t,cut,h,fit,.inr ⟨long,bad⟩⟩
  exact .inr ⟨t,cut,fit,long,bad,h⟩

end Record

end Stage.Pending

end
end Gacs.Paper.Frontier
