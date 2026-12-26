module

public import Gacs.Paper.Frontier.Upper
public import Gacs.Paper.Frontier.Toned

/-! Instantiate the upper layers, including all five structural local-rule obligations. No free transition at any level. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

open Strong (Word Triple)
open Seven (MarkedRule Det Rand attach)
open Control (D S)
variable {s : Level} {k : ℕ}

namespace Upper
variable (P : Nine.Rules) (F : Nine.Params) (s : Level) (a : Sizes)

set_option maxHeartbeats 800000 in
/-- The five §10 table requirements hold also in the presence
of the arbitrary working track and command text. In particular,
neither a latent side tape nor an invalid adjacency bit can
influence the deterministic computation. -/
theorem legal :
    Ten.Rules (alphabet s.next (aux s a)) (rule a P F) where
  adjacency u v l r x y e := by
    by_cases q : u.center.2.1.kind = .vac
    · unfold rule
      rw [tone_vac q,tone_vac (x ▸ q)]
      exact Fourteen.adjacency _ (write s a P F) _ _ x y e
    have q' : v.center.2.1.kind ≠ .vac := x ▸ q
    refine Fourteen.adjacency _ (write s a P F) (tone u) (tone v) ?_ ?_ ?_
    · rw [tone_center,tone_center,x]
    · rw [tone_live q,tone_live q']
      funext j
      change stain _ (u.side j) = stain _ (v.side j)
      rw [y]
      by_cases k : (v.side j).2.1.kind = .vac
      · rw [stain_vac k,stain_vac k]
      · rw [e j q (by rw [y]; exact k)]
    · intro j o n
      rw [tone_adjacent,tone_adjacent]
      refine e j q ?_
      change (u.side j).2.1.kind ≠ .vac
      rw [← tone_kind]
      exact n
  latentNeighbor u v j l r x u₁ b lt m := by
    by_cases q : u.center.2.1.kind = .vac
    · unfold rule
      rw [tone_vac q,tone_vac (x ▸ q)]
      exact Fourteen.ignore_latent _ (write s a P F) _ _ _ x u₁ b lt m
    have q' : v.center.2.1.kind ≠ .vac := x ▸ q
    refine Fourteen.ignore_latent _ (write s a P F) (tone u) (tone v) j ?_ ?_ ?_ ?_ ?_
    · rw [tone_center,tone_center,x]
    · rw [tone_live q,tone_live q']
      change stain _ (u.side (!j)) = stain _ (v.side (!j))
      rw [u₁,b]
    · rw [tone_adjacent,tone_adjacent,b]
    · change ((tone u).side j).2.1.kind = .latent
      rw [tone_kind]
      exact lt
    · intro n
      refine m ?_
      change (v.side j).2.1.kind ≠ .vac
      rw [← tone_kind]
      exact n
  marked i _ p := by
    intro e
    have ha : (rule a P F i).1 = (select i).center.2 := congrArg Prod.fst e
    have f : (Control.step s.next (select i)).kind ≠ .vac := by
      rw [← rule_kind a P F i,ha]
      exact p
    have t := Control.toggle _ f
    have y := congrArg (fun d : Control.D s.next => d.tick) ha
    rw [rule_head,Control.put_tick,t] at y
    exact (Bool.not_eq_self _).mp y
  latentBirth i z h g b := by
    have d : z.2 = rule a P F i := h.2
    have e : z.2.1.kind = (Control.step s.next (select i)).kind :=
      (congrArg (fun x : Output s a => x.1.kind) d).trans (rule_kind a P F i)
    have y : (select i).center.2.kind = .vac := by_contradiction g
    exact e.trans (Control.born_kind _ y (fun l => b (e.trans l)))
  cling i z h g b := by
    have d : z.2 = rule a P F i := h.2
    have ha : (select i).center.2.kind ≠ .vac := g
    have f : (Control.step s.next (select i)).kind = .vac := by
      rw [← rule_kind a P F i,←d,b]
      rfl
    obtain ⟨j,l,v⟩ := Control.erased _ ha f
    refine ⟨j,?_,v⟩
    intro eq
    exact l.1 (by change (i.side j).2.1.kind = .vac; rw [eq]; rfl)

def layer : Layer where
  S := Raw s a
  D := Output s a
  finite := inferInstance
  L := alphabet s.next (aux s a)
  Tr := rule a P F
  valid := legal P F s a
  display z := ⟨fun _ => z.2.1.core.val.color,decide (z.2.1.kind = .member)⟩

end Upper

end
end Gacs.Paper.Frontier
