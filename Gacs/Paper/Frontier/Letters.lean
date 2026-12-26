module

public import Gacs.Paper.Frontier.Landing

/-! Discharge the letter table, switch and death rules and the dormant counter from the typed program visible on a reached layer. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

open Fifteen
namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)

/-- The §15 live switch rules concern some allowed input with
this old center, regardless of its actual side letters. -/
theorem side {x y : j.L.S} (a : Ten.allowed j.M.L j.M.Tr x y) :
    ∃ z adj, Control.Follows ⟨j.cell x,z,adj⟩ (j.cell y).2 := by
  obtain ⟨⟨u,z,b⟩,f,k⟩ := j.allowed a
  change u = _ at f
  subst u
  exact ⟨z,b,k⟩

theorem letters : LetterRules j.A where
  fromVac i v q := by
    obtain ⟨_,_,k⟩ := j.side (x := i.center) (y := v) ⟨_,rfl,q⟩
    exact k.vacant
  writes w x v q := (j.physical w x v q).nongerm
  eligible _ _ _ _ g := g.1

theorem table (g : Gap15.funded j.s) : Gap15.Table j.A where
  budget := g
  letter := j.letters
  germ w x v q := (j.physical w x v q).germ
  switch := by
    rintro v w ⟨a,l,m⟩
    obtain ⟨_,_,k⟩ := j.side a
    exact k.switch l m
  slow := by
    rintro v w ⟨a,l,m⟩ b
    obtain ⟨_,_,k⟩ := j.side a
    exact k.slow l m b
  place _ z _ _ := Control.legal_actor (j.cell z)
  offer := Control.extensionCall
  heal u i a := (Control.memberCall u i a).1
  direction u i a := (Control.memberCall u i a).2

def mortality : Gap15.DieTable j.A where
  duration _ := p₁
  length _ := by decide
  clock _ v := (j.cell v).2.death.wait
  kill := by
    intro v w f l k
    obtain ⟨_,_,a⟩ := j.side f
    exact (a.loss l k).imp id (fun b => ⟨0,b⟩)
  reset := by
    intro v w f l m _ _ _
    obtain ⟨_,_,a⟩ := j.side f
    left
    unfold Fourteen.status
    rw [ite_eq_left m]
    exact a.served l m
  stable := by
    intro v w f c m k b
    obtain ⟨_,_,a⟩ := j.side f
    exact a.stable c m k b

def sleeper : Gap15.Dormant j.A p₁ where
  wait v := (j.cell v).2.passive
  hidden v l := ⟨(p.present j.n v).mpr (fun k =>
    Kind.noConfusion ((show (j.cell v).2.kind = .latent from l).symm.trans k)),
    (p.latent_iff j.n v).mpr l⟩
  update := by
    intro v w f k
    obtain ⟨_,_,a⟩ := j.side f
    exact a.pays k

end Stage

end
end Gacs.Paper.Frontier
