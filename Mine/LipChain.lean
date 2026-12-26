module

public import Mine.LipCall
public import Mine.LipDeep
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! §17.2. The recent calls of one column. Over less than one upper dwell a column switches at most twice,
and a member seen at both ends was a member throughout, since a retired cell waits 132 calls. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {t u b α β : Time}

/-- One call: the read at u, its write at b, and no change in between. -/
structure Call (j : Stage p d) (x : ℤ) (u b : Time) : Prop where
  lt : u < b
  near : b < u+j.M.P.upper
  act : Control.Follows (j.inputAt x u) (j.data x b)
  still : ∀ w, u ≤ w → w < b → j.h x w = j.h x u
  sw : switch j.h x b

theorem call_of {r : Time} (rb : Seven.nextSwitch j.h x r b) (stamp : switch j.h x r)
    (occ : (j.data x r).kind ≠ .vac) (ck : guard j.M j.h x b true) :
    ∃ u, r ≤ u ∧ j.h x u = j.h x r ∧ Call j x u b := by
  have reg : Regular j.M.L.vacancy j.M.B j.h := j.ground.regular
  obtain ⟨u,ru,lag,age,eq,act⟩ := observation j.ok.2 reg.right reg.finite stamp rb
    ((p.present j.n _).mpr occ) ck
  have pos : 0 < j.M.P.lower/4 := by have := j.M.P.pos; positivity
  have ub : u < b := (lt_add_of_pos_right _ pos).trans_le lag
  refine ⟨u,ru.le,eq,ub,age,j.physical _ _ _ act,?_,rb.2.1⟩
  intro w uw wb
  exact (throughout reg.right rb (ru.le.trans uw) wb).trans eq.symm

/-- A member's next state is a member or a freshly retired cell. -/
theorem after_member {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s}
    (step : Control.Follows i z) (here : i.center.2.kind = .member) :
    z.kind = .member ∨ (z.kind = .latent ∧ z.passive.val = 132) := by
  have old : i.center.2.kind.live := by rw [here]; trivial
  by_cases live : z.kind.live
  · left
    rcases step.switch old live with h|h
    · exact h.1.symm.trans here
    have e := h.2
    unfold finishPiece at e
    split_ifs at e with a b
    · exact absurd (congrArg Prod.fst e).symm (fun k => live.2 k)
    · exact (congrArg Prod.fst e).symm
    exact (congrArg Prod.fst e).symm.trans here
  have k : z.kind = .latent := by
    have nv := step.remains old
    by_contra no
    exact live ⟨nv,no⟩
  exact .inr ⟨k,by rw [step.retired old k]; rfl⟩

/-- A cell whose wait is not spent does not become a member. -/
theorem not_yet {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s}
    (step : Control.Follows i z) (k : i.center.2.kind = .latent) (w : i.center.2.passive.val = 132) :
    z.kind ≠ .member := by
  intro m
  obtain ⟨_,_,_,one,_⟩ := (Control.change_latent i step.clean k).member_read k (step.kind.symm.trans m)
  omega

inductive Recent (j : Stage p d) (x : ℤ) (α β : Time) : Prop
  | same (h : j.h x β = j.h x α) : Recent j x α β
  | one (u b : Time) (c : Call j x u b) (l : α < b) (r : b ≤ β) (s : j.h x u = j.h x α)
      (e : j.h x β = j.h x b) : Recent j x α β
  | two (u b u' b' : Time) (c : Call j x u b) (c' : Call j x u' b') (l : α < b) (m : b ≤ u') (r : b' ≤ β)
      (s : j.h x u = j.h x α) (e : j.h x u' = j.h x b) (e' : j.h x β = j.h x b')
      (mid : (j.data x b).kind = .member) : Recent j x α β

theorem recent (warm : j.M.P.upper < α) (l : α ≤ β) (short : β < α+j.M.P.upper)
    (tests : ∀ w ∈ Set.Icc α β, guard j.M j.h x w true)
    (first : (j.data x α).kind = .member) (last : (j.data x β).kind = .member) : Recent j x α β := by
  have reg : Regular j.M.L.vacancy j.M.B j.h := j.ground.regular
  obtain ⟨b',bβ,sw',e',top⟩ := latest reg.right reg.finite x β
  rcases le_or_gt b' α with early|late
  · refine .same ?_
    by_contra no
    obtain ⟨z,az,zβ,sz⟩ := change_between reg.right l no
    exact (az.trans_le (top z zβ sz)).not_ge early
  obtain ⟨r',sr',rb',_⟩ := prior reg.finite (zero_le.trans_lt late) sw'
  have ck' := tests b' ⟨late.le,bβ⟩
  rcases le_or_gt r' α with old|mid
  · have same : j.h x α = j.h x r' := throughout reg.right rb' old late
    obtain ⟨u,_,eq,c⟩ := call_of rb' sr' (by unfold data at *; rw [←same,first]; decide) ck'
    exact .one u b' c late bβ (eq.trans same.symm) e'
  obtain ⟨r,sr,rb,_⟩ := prior reg.finite (zero_le.trans_lt mid) sr'
  have r'b' := rb'.1
  have ck := tests r' ⟨mid.le,r'b'.le.trans bβ⟩
  have kind (z : Time) (h : (j.data x z).kind = .member ∨ (j.data x z).kind = .latent) :
      (j.data x z).kind ≠ .vac := by rcases h with h|h <;> rw [h] <;> decide
  by_cases ra : r ≤ α
  · have same : j.h x α = j.h x r := throughout reg.right rb ra mid
    have memr : (j.data x r).kind = .member := by unfold data at *; rw [←same,first]
    obtain ⟨u,_,eq,c⟩ := call_of rb sr (kind r (.inl memr)) ck
    have here : (j.inputAt x u).center.2.kind = .member := by
      change (j.data x u).kind = _; unfold data at *; rw [eq,memr]
    have out := after_member c.act here
    obtain ⟨u',ru',eq',c'⟩ := call_of rb' sr' (kind r' (out.imp id And.left)) ck'
    rcases out with m|⟨m,w⟩
    · exact .two u r' u' b' c c' mid ru' bβ (eq.trans same.symm) eq' e' m
    refine (not_yet c'.act ?_ ?_ ?_).elim
    · change (j.data x u').kind = _; unfold data at *; rw [eq',m]
    · change (j.data x u').passive.val = _; unfold data at *; rw [eq',w]
    · unfold data at *; rw [←e',last]
  exfalso
  have ra : α < r := lt_of_not_ge ra
  have occ' : j.M.L.present (j.h x r') := by
    have live : (Fifteen.atCell j.A ⟨x,b'⟩).kind.live := by
      change (j.data x b').kind.live
      unfold data at *; rw [←e',last]; trivial
    rcases Fifteen.prior_live (p:=⟨x,b'⟩) j.A j.ground
        ⟨fun _ h _ => (h.not_gt (warm.trans late)).elim,fun _ => ck'⟩ live with ⟨d,_⟩|⟨y,l,yp⟩
    · exact ((zero_le.trans_lt late).ne' d).elim
    have pre : leftValue j.h x b' (j.h x r') :=
      ⟨r',rb'.1,fun _ i d => throughout reg.right rb' i.le d⟩
    rwa [left_unique pre l]
  have two := Fourteen.lower j.ok.2 sr' rb' occ' (own_guard _ ck')
  have ratio : 2*j.M.P.upper ≤ 3*j.M.P.lower := (limits j.s).2.2.2.2
  have pos := j.M.P.pos
  suffices one : α+j.M.P.lower ≤ r' by
    have end' := bβ.trans_lt short
    rw [←NNReal.coe_lt_coe] at pos end'
    rw [←NNReal.coe_le_coe] at one two ratio
    push_cast at pos end' one two ratio
    linarith
  by_cases vac : (j.data x r).kind = .vac
  · let F := {t | t ≤ r ∧ switch j.h x t}
    have fin : (F ∩ Set.Ioi α).Finite := (reg.finite x r).subset Set.inter_subset_left
    obtain ⟨s₁,⟨⟨s₁r,sw₁⟩,as₁⟩,least⟩ := Set.exists_min_image _ id fin ⟨r,⟨le_rfl,sr⟩,ra⟩
    obtain ⟨r₀,sr₀,rb₀,_⟩ := prior reg.finite (zero_le.trans_lt as₁) sw₁
    have r₀α : r₀ ≤ α := by
      by_contra no
      exact (least r₀ ⟨⟨rb₀.1.le.trans s₁r,sr₀⟩,lt_of_not_ge no⟩).not_gt rb₀.1
    have same : j.h x α = j.h x r₀ := throughout reg.right rb₀ r₀α as₁
    have mem₀ : (j.data x r₀).kind = .member := by unfold data at *; rw [←same,first]
    have top₁ : s₁ ≤ β := s₁r.trans (rb.1.le.trans (r'b'.le.trans bβ))
    obtain ⟨u,_,eq,c⟩ := call_of rb₀ sr₀ (kind r₀ (.inl mem₀)) (tests s₁ ⟨le_of_lt as₁,top₁⟩)
    have here : (j.inputAt x u).center.2.kind = .member := by
      change (j.data x u).kind = _; unfold data at *; rw [eq,mem₀]
    have full := kind s₁ ((after_member c.act here).imp id And.left)
    have s₁lt : s₁ < r := lt_of_le_of_ne s₁r (fun h => full (h ▸ vac))
    have fin₂ : (F ∩ Set.Ioi s₁).Finite := (reg.finite x r).subset Set.inter_subset_left
    obtain ⟨s₂,⟨⟨s₂r,sw₂⟩,s₁₂⟩,least₂⟩ := Set.exists_min_image _ id fin₂ ⟨r,⟨le_rfl,sr⟩,s₁lt⟩
    have next : Seven.nextSwitch j.h x s₁ s₂ := ⟨s₁₂,sw₂,fun t lt sw => by
      by_contra no
      have no := lt_of_not_ge no
      exact (least₂ t ⟨⟨no.le.trans s₂r,sw⟩,lt⟩).not_gt no⟩
    have cost := Fourteen.lower j.ok.2 sw₁ next ((p.present j.n _).mpr full)
      (own_guard _ (tests s₂ ⟨((show α < s₁ from as₁).trans s₁₂).le,s₂r.trans (rb.1.le.trans (r'b'.le.trans bβ))⟩))
    exact ((add_le_add_left (le_of_lt as₁) _).trans cost).trans (s₂r.trans rb.1.le)
  have cost := Fourteen.lower j.ok.2 sr rb ((p.present j.n _).mpr vac) (own_guard _ ck)
  exact (add_le_add_left ra.le _).trans cost
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.recent
