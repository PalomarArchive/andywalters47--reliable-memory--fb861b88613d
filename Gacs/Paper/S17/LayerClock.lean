module

public import Gacs.Paper.Gap15.Observed
public import Gacs.Paper.S17.RimLayer

/-! G → F. Apply the actual 14.22 and 15.1 clocks to one live member over a measured interval, including switches on either side. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

/-- Observations through an interval including changes in
the neighbors. No assumption is made on the mark at entry. -/
structure ServiceArc (p : Gap15.Fields A) (x : ℤ) (u v : Time) : Prop where
  ground : Ground A
  high : A.M.P.upper = s.high
  law : p.writes
  rule : p.activeWrites
  member : ∀ t ∈ Set.Icc u v, (atCell A ⟨x,t⟩).kind = .member
  tested : ∀ t ∈ Set.Icc u v, viewed A x t

namespace ServiceArc
variable (c : ServiceArc p x u v)
include c

/-- A late sample identifies a physical switch within one
upper dwell and the letter at the date of that switch. -/
theorem recent (h : u+s.high ≤ t) (l : t ≤ v) :
    ∃ z, u ≤ z ∧ z ≤ t ∧ t < z+s.high ∧ switch A.h x z ∧
      A.h x t = A.h x z ∧ ∀ w, w ≤ t → switch A.h x w → w ≤ z := by
  have time : t ∈ Set.Icc u v := ⟨le_self_add.trans h,l⟩
  have mem : (atCell A ⟨x,t⟩).kind.live := by rw [c.member _ time]; trivial
  obtain ⟨b,bt,d,e⟩ := recent_live c.ground (c.tested _ time) mem
    (c.high.le.trans (le_add_self.trans h))
  obtain ⟨z,m,n,p,g⟩ := Thirteen.latest c.ground.regular.right c.ground.regular.finite x t
  rw [c.high] at d
  have age := d.trans_le (add_le_add_left (g b bt e) _)
  exact ⟨z,le_of_add_le_add_right (h.trans age.le),m,age,n,p,g⟩

/-- The measured column is a physical candidate for both
the exposure and the higher-load clock. -/
theorem bright (h : t ∈ Set.Icc u v) :
    A.M.L.present (A.h x t) ∧ (p.repair (A.h x t)).kind.live := by
  have live : (atCell A ⟨x,t⟩).kind.live := by rw [c.member _ h]; trivial
  exact ⟨(c.ground.letters _ live).1,by rw [p.actor]; exact live⟩

/-- All probe dates stay in the tested interval. -/
theorem safe (h : t ∈ Set.Icc u v) : Fourteen.guard A.M A.h x t true :=
  (c.tested _ h t le_rfl (lt_add_of_pos_right t
    (A.M.P.pos.trans_le A.M.P.ordered))).2

/-- A continuously surviving member is marked after 3,200,007
upper dwells of either exposed or higher-load observations,
including arbitrary alternations of the two conditions. -/
theorem marked (seen : ∀ t ∈ Set.Icc u v, anyExposed (p.input
      (Fields.nearby (A:=A) x t)) ∨ Fourteen.higher (p.input (Fields.nearby (A:=A) x t)))
    (length : u+3200007*s.high ≤ v) : (p.repair (A.h x v)).decaying = true := by
  have pos := (limits s).2.2.1.trans_le (limits s).2.2.2.1
  have r : u+s.high ≤ v := (add_le_add_right
    (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 3200007)) _).trans length
  obtain ⟨a,l,first,_,sw,_,_⟩ := c.recent le_rfl r
  obtain ⟨b,_,last,lag,stamp,eq,recent⟩ := c.recent r le_rfl
  have z := recent a (first.trans r) sw
  have sub := Set.Icc_subset_Icc l last
  have watch : p.Watch x a b := ⟨c.ground.regular.right,c.ground.regular.finite,c.high,
    c.ground.tests,c.law,c.rule,fun _ d => c.bright (sub d),fun _ d => c.safe (sub d),
    fun w d => seen w (sub ⟨d.1.le,d.2.le⟩)⟩
  obtain ⟨s₀⟩ := watch.sample z sw stamp
  by_contra! no
  have endVal : (s₀.read s₀.n).u.center.decaying = false := by
    rw [(s₀.state _).1,s₀.last,←eq]
    exact Bool.eq_false_iff.mpr no
  have far : s.high ≤ 3*s.high := le_mul_of_one_le_left zero_le (by norm_num)
  let run := s₀.collapse watch (s₀.unmarked endVal) (fun i inside => by
    rw [(s₀.state i).1,p.actor]
    exact c.member _ (sub (s₀.member _ inside.le)))
    (first.trans (add_le_add_right far _)) (lag.le.trans (add_le_add_right far _))
    (le_self_add.trans r) 0 0 (Nat.zero_le _)
  have e := (run.outward endVal).2
  rw [show outCost=3200006 by decide] at e
  norm_num at e
  exact (add_lt_add_right (mul_lt_mul_of_pos_right
    (show (3200006:Time) < 3200007 by norm_num) pos) u).not_ge (length.trans e)

/-- With the mark already present, only the Die counter
remains. This is an elapsed-time bound, including the initial
and final incomplete dwells. -/
theorem dies (pinned : ∀ t ∈ Set.Icc u v, (p.repair (A.h x t)).decaying = true)
    (seen : ∀ t ∈ Set.Icc u v, anyExposed (p.input (Fields.nearby (A:=A) x t)))
    (length : u+6000*s.high ≤ v) : False := by
  have open' : p.Open x u v := ⟨c.ground.regular.right,c.ground.regular.finite,c.high,
    c.ground.tests,c.law,fun _ h => c.bright h,fun _ h => c.safe h,
    fun _ h => by rw [p.actor]; exact c.member _ h,fun w d => seen w ⟨d.1.le,d.2.le⟩⟩
  have l : u ≤ v := le_self_add.trans length
  obtain ⟨tip,_,_,run,_,read,_⟩ :=
    open'.stay_at l l le_self_add le_self_add 0 0 (Nat.zero_le _)
  have mark : flag tip = true := by
    rw [flag,read.1]
    exact pinned _ ⟨le_min le_self_add l,min_le_right _ _⟩
  have e := run.retreat
  rw [retreatCost,ite_eq_left mark] at e
  have cost : (returnCost:Time) < 6000 := by exact_mod_cast (show returnCost < 6000 by decide)
  exact (add_lt_add_right (mul_lt_mul_of_pos_right cost
    ((limits s).2.2.1.trans_le (limits s).2.2.2.1)) u).not_ge (length.trans e)

end ServiceArc

end
end Gacs.Paper.Seventeen.Locus
