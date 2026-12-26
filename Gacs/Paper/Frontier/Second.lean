module

public import Gacs.Paper.Frontier.Signal
public import Gacs.Paper.Frontier.Count
public import Gacs.Paper.S17.ClearPort

/-! G → §21.3. The original attacker rules out any erasure from behind. A forward neighbor of an occupied first landing already touches the tile, so the guarded short clock runs without interruption. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

namespace Stage
variable {p : Design} {d : ℝ} {j : Stage p d}

namespace Raid
variable {f : Drop j} (c : Raid f)

/-- In the far case separation forces every possible forward
neighbor wholly into the set of bases that would touch the tile. -/
theorem forward_free (far : c.r.head + (j.M.B:ℤ) ≤ -(j.M.B:ℤ))
    {a : Time} (l : f.v ≤ a) (h : a ≤ f.t) (m : j.present c.front a) :
    ¬∃ y, Ten.neighbor j.M.L j.M.B (atTime j.h a) c.front c.r.aim y := by
  rintro ⟨y,_,z,k,_⟩
  have legal : separated j.M.L.vacancy j.M.B (atTime j.h a) := j.ground.regular.legal a
  have back := legal _ _ z m
  have up := legal _ _ m z
  have p₀ := c.r.reach
  have q := c.front_pos
  apply f.gap.2.2 a l h
  refine ⟨y,_,?_,j.display.mpr ⟨z,rfl⟩⟩
  change |y-f.x| < (j.M.B:ℤ)
  rw [abs_lt]
  cases e : c.r.aim <;> simp [e,SelfOrg.offset,Ten.nearSide] at q k <;> omega

theorem front_in : |c.front-f.x| ≤ 4*(j.M.B:ℤ) := by
  have i := abs_lt.mp (c.crowded (.inl rfl))
  have e := abs_lt.mp c.loss.near
  rw [abs_le]; omega

/-- In the far case the first arrival has the color of the sender. Its other neighbor site is in the tile, and an
isolated birth is excluded by the sender, or by the victim at the date of the loss. -/
theorem newborn_hue (far : c.r.head + (j.M.B:ℤ) ≤ -(j.M.B:ℤ)) (late : j.M.P.upper < f.v)
    (keep : c.r.survives f.t) {b : Time} (born : Ten.birth j.M.L j.h c.front b)
    (l : f.v ≤ b) (h : b ≤ f.t) (w : b ≤ f.v+look p.base.plan j.n) :
    ∃ r < b, ∀ u, r < u → u < b → j.present c.r.source u ∧
      (j.data c.r.source u).core.val.color = (j.data c.front b).core.val.color := by
  have pos : (0:ℤ) < j.M.B := by exact_mod_cast j.M.width
  have reach := c.r.reach
  have at₀ := c.front_pos
  have at₁ := c.next_pos
  have crowd := abs_lt.mp (c.crowded (Or.inl rfl))
  -- a date just before the birth with the victim or the sender on the site
  have pick (r : Time) (rb : r < b) : ∃ u, r < u ∧ u < b ∧
      ((f.v ≤ u ∧ j.present c.r.source u) ∨ j.present c.loss.y u) := by
    rcases l.eq_or_lt with e|e
    · obtain ⟨u,lo,hi⟩ := exists_between (max_lt rb (c.loss.event.1.trans_eq e))
      refine ⟨u,(le_max_left _ _).trans_lt lo,hi,.inr ?_⟩
      exact Eq.mpr (congrArg j.M.L.present (throughout j.ground.regular.right c.loss.event
        ((le_max_right _ _).trans lo.le) (hi.trans_eq e.symm))) c.loss.old
    obtain ⟨u,lo,hi⟩ := exists_between (max_lt rb e)
    have v₀ := (le_max_right _ _).trans lo.le
    exact ⟨u,(le_max_left _ _).trans_lt lo,hi,.inl ⟨v₀,keep u v₀ (hi.le.trans h) (hi.le.trans w)⟩⟩
  rcases j.creation_source (late.trans_le l) (safe_guard f.recent l h f.intact c.front_in) born with ⟨i,arm⟩|⟨r,rb,clear⟩
  · obtain ⟨⟨z,⟨r,rb,eq⟩,bid⟩,_⟩ := arm
    by_cases side : i = c.r.aim
    · exfalso
      subst side
      obtain ⟨u,lo,hi,now⟩ := pick r rb
      have there : j.present c.nextBase u := by
        unfold Stage.present
        rw [show j.h c.nextBase u = z from eq u lo hi]
        exact bid.1.1
      rcases now with ⟨vu,_⟩|old
      · refine f.gap.2.2 u vu (hi.le.trans h) ⟨c.nextBase,_,?_,j.display.mpr ⟨there,rfl⟩⟩
        change |c.nextBase-f.x| < (j.M.B:ℤ)
        rw [←SelfOrg.offset_abs c.r.aim,at₁,abs_lt]
        omega
      have legal : separated j.M.L.vacancy j.M.B (atTime j.h u) := j.ground.regular.legal u
      have o := legal _ _ there old
      have o' := legal _ _ old there
      have near := abs_lt.mp c.loss.near
      unfold nextBase at o o' at₁
      cases e : c.r.aim <;> simp [e,SelfOrg.offset,Ten.shift] at o o' at₀ at₁ <;> omega
    have back : Ten.shift c.front i j.M.B = c.r.source := by
      rw [show i = !c.r.aim by cases i <;> cases e : c.r.aim <;> simp_all]
      unfold front
      cases c.r.aim <;> simp [Ten.shift]
    refine ⟨r,rb,fun u lo hi => ?_⟩
    have now : j.h c.r.source u = z := by rw [←back]; exact eq u lo hi
    unfold Stage.present data
    rw [now]
    exact ⟨bid.1.1,(j.bidRequest bid).2⟩
  exfalso
  obtain ⟨u,lo,hi,now⟩ := pick r rb
  have miss (y : ℤ) (on : j.present y u) (near : c.front-2*(j.M.B:ℤ) ≤ y ∧ y < c.front+3*(j.M.B:ℤ)) : False :=
    Set.disjoint_left.mp (clear u lo hi y on) (Set.mem_Ico.mpr near)
      (Set.mem_Ico.mpr ⟨le_rfl,lt_add_of_pos_right _ pos⟩)
  rcases now with ⟨_,on⟩|on
  · refine miss _ on ?_
    unfold front
    cases c.r.aim <;> simp [Ten.shift] <;> omega
  exact miss _ on (by omega)

/-- The first arrival cannot itself be erased during the
contact window, even if it changes its internal state. The
only possible rear attacker would coincide with the aligned
source. The front is clear by the gap assumption. -/
theorem hold_front (far : c.r.head + (j.M.B:ℤ) ≤ -(j.M.B:ℤ)) (late : j.M.P.upper < f.v)
    (keep : c.r.survives f.t)
    {b a : Time} (born : Ten.birth j.M.L j.h c.front b)
    (l : f.v ≤ b) (ba : b ≤ a) (h : a ≤ f.t) (w : a ≤ f.v+look p.base.plan j.n) :
    j.present c.front a := by
  have reg : Regular j.M.L.vacancy j.M.B j.h := j.ground.regular
  by_contra empty
  obtain ⟨v,bv,va,sw,g,e⟩ := firstExit reg.right reg.finite
    (P := j.M.L.present) ba born.1 empty
  obtain ⟨u,t,q,latest'⟩ := prior reg.finite (zero_le.trans_lt bv) sw
  have birth : switch j.h c.front b := by
    obtain ⟨old,k,i⟩ := born.2
    exact .inr ⟨old,k,fun z => i (z ▸ born.1)⟩
  have bu := latest' _ bv birth
  let loss : j.Loss c.front v := ⟨c.front,u,by simpa using j.M.width,t,q,e u bu q.1,g⟩
  obtain ⟨r⟩ := loss.removal (loss.observation
    (safe_guard f.recent (l.trans bv.le) (va.trans h) f.intact c.front_in))
  have bw : b ≤ r.when := bu.trans r.time.1.le
  have rw₀ : r.when ≤ a := le_self_add.trans (r.time.2.1.trans va)
  have live := keep r.when (l.trans bw) (rw₀.trans h) (rw₀.trans w)
  have side : Ten.neighbor j.M.L j.M.B (atTime j.h r.when) c.front r.dir r.source :=
    r.fromSide
  by_cases d : r.dir = c.r.aim
  · rw [d] at side
    exact c.forward_free far (l.trans bw) (rw₀.trans h) side.1 ⟨r.source,side⟩
  have miss : r.source ≠ Ten.shift c.front r.dir j.M.B := by
    intro spot
    refine r.missed ⟨spot,?_⟩
    by_cases up : j.s.n = 0
    · exact .inl up
    right
    have home : r.source = c.r.source := by
      rw [spot,show r.dir = !c.r.aim by cases e : r.dir <;> cases e' : c.r.aim <;> simp_all]
      unfold front
      cases c.r.aim <;> simp [Ten.shift]
    obtain ⟨r₀,low,eq⟩ := c.newborn_hue far late keep born l (ba.trans h) (ba.trans w)
    have pos := j.M.P.pos.trans_le j.M.P.ordered
    obtain ⟨m,lo,hi⟩ := exists_between (max_lt low (tsub_lt_self (zero_le.trans_lt (late.trans_le l)) pos))
    have r₁ := (le_max_left _ _).trans_lt lo
    have m₀ : b ≤ m+j.M.P.upper := tsub_le_iff_right.mp ((le_max_right _ _).trans lo.le)
    have run := keep_hue up (hi.le.trans bw) (x := c.r.source) (fun u mu ur => pre_guard f.recent
        (l.trans (m₀.trans (add_le_add mu.le (by rw [two_mul]; exact le_self_add)))) (ur.trans (rw₀.trans h)) f.intact (by
          rw [←SelfOrg.offset_abs c.r.aim]
          change |c.r.head| ≤ _
          have e := c.r.reach
          rw [abs_le]; omega))
      (fun u mu ur => by
        rcases lt_or_ge u b with k|k
        · exact (eq u (r₁.trans_le mu) k).1
        exact keep u (l.trans k) (ur.trans (rw₀.trans h)) (ur.trans (rw₀.trans w)))
    have stay := keep_hue up bw (x := c.front) (fun u bu ur => safe_guard f.recent (l.trans bu.le)
        (ur.trans (rw₀.trans h)) f.intact c.front_in)
      (fun u bu ur => e u bu (ur.trans_lt ((lt_add_of_pos_right _ (by have := j.M.P.pos; positivity :
        0 < j.M.P.lower/4)).trans_le r.time.2.1)))
    rw [home]
    exact run.trans ((eq m r₁ hi).2.trans stay.symm)
  have m := reg.legal _ _ _ live side.2.1
  have n := reg.legal _ _ _ side.2.1 live
  have k := side.2.2.1
  have u₀ := reg.legal r.when _ _ side.1 side.2.1
  have v₀ := reg.legal r.when _ _ side.2.1 side.1
  unfold front at k miss u₀ v₀
  cases e₁ : c.r.aim <;> cases e₂ : r.dir <;>
    simp [e₁,e₂,Ten.shift,Ten.nearSide] at d k miss u₀ v₀ <;> omega

/-- The legal-birth test supplies the complete initial request
and passive timer on any stationary physical channel. -/
theorem landing {b : Time} (born : Ten.birth j.M.L j.h c.front b)
    (test : Ten.validStep j.M.L j.M.Tr j.h c.front b) :
    Seventeen.unused j.portal (j.h c.front b) ∧
      (j.portal.station (j.h c.front b)).passive.val ≠ 1 ∧
      ∀ i, cooldown j.issuer (j.h c.front b) i = creatingDelay := by
  obtain ⟨u,e,q⟩ := test
  obtain ⟨v,d,o⟩ := born.2
  exact j.fills.start u _ (by rwa [left_unique e d]) born.1 q

/-- A valid aligned birth behind the lost tile, plus the
survival of the original attacker, forces the second raw bit.
No visibility assumption on the newborn is used in this result. -/
theorem on_by (far : c.r.head + (j.M.B:ℤ) ≤ -(j.M.B:ℤ)) (late : j.M.P.upper < f.v)
    (keep : c.r.survives f.t)
    {b a : Time} (born : Ten.birth j.M.L j.h c.front b)
    (test : Ten.validStep j.M.L j.M.Tr j.h c.front b)
    (l : f.v ≤ b) (ba : b+17*j.M.P.upper ≤ a)
    (h : a ≤ f.t) (w : a ≤ f.v+look p.base.plan j.n) :
    (j.issuer.fields (j.h c.front a)).creating c.r.aim = true := by
  have birth : switch j.h c.front b := by
    obtain ⟨old,k,i⟩ := born.2
    exact .inr ⟨old,k,fun z => i (z ▸ born.1)⟩
  have run : IntervalChecks j.M j.h c.front b a :=
    ⟨j.ok.2,j.ground.regular.right,j.ground.regular.finite,
      fun _ t s => c.hold_front far late keep born l t (s.trans h) (s.trans w),
      fun _ t s => safe_guard f.recent (l.trans t) (s.trans h) f.intact c.front_in⟩
  exact short_call j.issuer c.r.aim run birth ((c.landing born test).2.2 _)
    (fun _ t s => c.forward_free far (l.trans t) (s.trans h) (run.occupied _ t s)) ba

/-- The current clock pays one partial dwell and both
five-dwell births with one upper period to spare. -/
theorem time_left {b : Time} (k : b ≤ f.v+5*j.M.P.upper) :
    b+17*j.M.P.upper+5*j.M.P.upper+j.M.P.upper ≤ f.v+look p.base.plan j.n := by
  have w : look p.base.plan j.n = 28*j.M.P.upper := by
    unfold look
    change (↑(26:ℕ)+2:Time)*j.M.P.upper = _
    norm_num
  rw [w]
  exact (add_le_add_left (add_le_add_left (add_le_add_left k _) _) _).trans_eq (by ring)

/-- Thus the remaining physical observations for this race are
the first legal birth and the visibility of the arm when paid. -/
theorem second_clock (late : j.M.P.upper < f.v) (keep : c.r.survives f.t) (t : f.v+look p.base.plan j.n ≤ f.t)
    (ok : c.r.head + (j.M.B:ℤ) ≤ -(j.M.B:ℤ) →
      ∀ b, f.v ≤ b → b ≤ f.v+5*j.M.P.upper → Ten.birth j.M.L j.h c.front b →
        Ten.validStep j.M.L j.M.Tr j.h c.front b ∧
          ∀ a, b+17*j.M.P.upper ≤ a → a ≤ b+17*j.M.P.upper+5*j.M.P.upper →
            seenLetter j.M.L (j.h c.front a)) :
    c.repeatBid := by
  intro far b l k born
  obtain ⟨q,v⟩ := ok far b l k born
  have cap : b+17*j.M.P.upper+5*j.M.P.upper ≤ f.v+look p.base.plan j.n :=
    le_self_add.trans (time_left k)
  refine ⟨b+17*j.M.P.upper,le_self_add,cap,c.r.aim,?_⟩
  intro a lo hi
  have aw := hi.trans cap
  have eq : Ten.shift c.nextBase (!c.r.aim) j.M.B = c.front := by
    unfold nextBase; cases c.r.aim <;> simp [Ten.shift]
  rw [eq]
  exact ⟨v _ lo hi,c.on_by far late keep born q l lo (aw.trans t) aw⟩

end Raid
end Stage
end
end Gacs.Paper.Frontier
