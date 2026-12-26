module

public import Gacs.Paper.Gap15.ClockDoomDecision

/-! G · §16.4 → §20.2. Separate clean ongoing histories by a physical condition over two initial dwells. There is no need to assume a fully warm history or a price on all subsequent arm activations. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


def twoWarm (a b : Time) (k : ℕ) :=
  0 < k ∧ k+1 < j.s.Q ∧ a+2*j.s.high ≤ b ∧ j.warmRow e.y a b ∧
    ∀ t ∈ Set.Icc a (a+j.s.high), j.openAge e.y k t

theorem twoWarm.date (h : e.twoWarm a b k) : a+j.s.high ≤ b :=
  (add_le_add le_rfl (by rw [two_mul];exact le_self_add)).trans h.2.2.1

theorem strong_start (d : e.twoWarm a b k)
    (last : ¬j.warmBefore e.y a b k) :
    ∃ t, a+j.s.high < t ∧ t ≤ b ∧ j.warmBefore e.y a t k ∧ ¬j.belowAt e.y k t := by
  have h : ∃ t ∈ Set.Icc a b, ¬j.belowAt e.y k t := by
    by_contra! no
    exact last ⟨d.1,d.2.1,d.2.2.2.1,fun t g => no t ⟨g.1,g.2.le⟩⟩
  obtain ⟨t,l,u,high,low⟩ := j.find_high (d.2.2.2.2 a ⟨le_rfl,le_self_add⟩) h
  have after : a+j.s.high < t := lt_of_not_ge fun earlier =>
    high (d.2.2.2.2 t ⟨l.le,earlier⟩).early
  exact ⟨t,after,u,⟨d.1,d.2.1,fun v g => d.2.2.2.1 v ⟨g.1,g.2.trans u⟩,low⟩,high⟩

/-- Either adjacent members disagree about retiring, or the accepted read
is repeated across an actual fresh capture. A unanimously retiring row
only adds the price of the last decoder window to the prefix. -/
def lateObstruction (a b : Time) (k : ℕ) :=
  ∃ t, a + (lead j.s:Time)*j.s.high ≤ t ∧ splitEnd j.s t < b ∧
    j.warmBefore e.y a t k ∧ ¬j.belowAt e.y k t ∧
    (Doom.dissent j e.y t ∨
    ∃ u z v, t < z+j.s.high ∧ v ≤ splitEnd j.s t ∧ e.Duplicate u z v)


/-- Stop at the first high reading. If the available clear observation
ends before the cut budget expires, keep the whole paid prefix. -/
theorem warm_piece (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (dry : j.clearBand e.y u b) (start : e.u ≤ u) (finish : b ≤ e.v)
    (lo : u+j.s.high ≤ a) (d : e.twoWarm a b k) :
    (∃ t, t ≤ b ∧ Doom.pricedEnd j e.y t b ∧ e.interval a t k ∧
      (t = b ∨ (a + (lead j.s:Time)*j.s.high ≤ t ∧ ¬j.belowAt e.y k t))) ∨
    e.lateObstruction a b k := by
  by_cases no : j.warmBefore e.y a b k
  · exact .inl ⟨b,le_rfl,.inl le_self_add,⟨⟨u,lo,dry⟩,d.date,no⟩,.inl rfl⟩
  obtain ⟨t,after,cut,ok,bad⟩ := e.strong_start d no
  have dry' : j.clearBand e.y u t :=
    fun z m v l h => dry z m v l (h.trans (add_le_add_left cut _))
  have fit : e.interval a t k := ⟨⟨u,lo,dry'⟩,after.le,ok⟩
  have strip := e.body f fit
  have long := strip.reached after.le (d.2.2.2.2 _ ⟨le_self_add,le_rfl⟩) bad
  rcases le_or_gt b (splitEnd j.s t) with pay|pay
  · exact .inl ⟨t,cut,.inl pay,fit,.inr ⟨long,bad⟩⟩
  by_cases all : Doom.agreed j e.y t
  · have due := Doom.expires e strip room (start.trans (le_self_add.trans lo)) long
      (fun z g w h r => dry z g w ((le_self_add.trans lo).trans_lt h) r) finish bad all
    exact .inl ⟨t,cut,.inr ⟨all,due⟩,fit,.inr ⟨long,bad⟩⟩
  right
  refine ⟨t,long,pay,ok,bad,?_⟩
  by_cases dead : ∃ i < j.s.Q, (stateRow j.r j.h e.y t i).doomed = true
  · exact .inl (Doom.divide dead all)
  have alive : j.undoomed e.y t := fun i l =>
    Bool.eq_false_iff.mpr (fun m => dead ⟨i,l,m⟩)
  have band : j.clearBand e.y a (splitEnd j.s t) :=
    fun z m v l h => dry z m v ((le_self_add.trans lo).trans_lt l)
      (h.trans (add_le_add_left pay.le _))
  obtain ⟨z,v,tz,zv,vt,g,h,c⟩ := strip.physical_capture room long band bad alive
  have early : a < z := lt_of_add_lt_add_right (after.trans tz)
  obtain ⟨u,dup⟩ := e.duplicate (start.trans ((le_self_add.trans lo).trans early.le)) zv
    (vt.trans (pay.le.trans finish)) g h c
  exact .inr ⟨u,z,v,tz,vt,dup⟩

theorem clear_obstruction (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (unpaid : ¬e.single) (dry : j.clearBand e.y e.u e.v)
    (lo : e.u+j.s.high ≤ a) (hi : a ≤ e.u+(bridgeLimit j.s:Time)*j.s.high)
    (d : e.twoWarm a e.v k) : e.lateObstruction a e.v k := by
  refine (e.warm_piece f room dry le_rfl le_rfl lo d).resolve_left ?_
  rintro ⟨t,_,pay,fit,_⟩
  exact unpaid ⟨a,t,k,hi,pay.limit,fit⟩


end Stage.Pending

end
end Gacs.Paper.Frontier
