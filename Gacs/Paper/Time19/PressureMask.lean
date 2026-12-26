module

public import Gacs.Paper.Time19.PressureRestricted

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section


namespace Pressure
open Control
open Ten (Input)

variable {p : Design} {δ : ℝ} {j : Stage p δ} {x c y : ℤ} {a b t u v q : Time}
  {r : Bool} {i : Address j.s}

theorem actualSide (j : Stage p δ) (y : ℤ) (t : Time) (r : Bool) :
    ((sight j y t).side r).2 = blankData j.s ∨
      ∃ z, Ten.nearSide j.M.B y r z ∧ (j.data z t).kind.live ∧
        ((sight j y t).side r).2 = j.data z t := by
  let w := atTime j.h t
  let i := Ten.neighborhood j.M.L j.M.B w y
  have vac : (j.cell j.M.L.vacancy.vac).2 = blankData j.s := congrArg Prod.snd (p.peeks j.n)
  change (j.cell ((Fourteen.ports j.M.L i).side r)).2 = _ ∨
    ∃ z, Ten.nearSide j.M.B y r z ∧ (j.data z t).kind.live ∧
      (j.cell ((Fourteen.ports j.M.L i).side r)).2 = j.data z t
  by_cases seen : Fourteen.seenLetter j.M.L (i.side r)
  · have same : (Fourteen.ports j.M.L i).side r = i.side r := ite_eq_left seen
    rw [same]
    by_cases found : ∃ z, Ten.neighbor j.M.L j.M.B w y r z
    · have eq : i.side r = j.h found.choose t := by
        change (Ten.port _ _ _ _ _).1 = _
        rw [Ten.port,dite_eq_left found];rfl
      have live : (j.cell (i.side r)).2.kind.live :=
        ⟨(p.present _ _).mp seen.1,fun h => seen.2 ((p.latent_iff _ _).mpr h)⟩
      rw [eq] at live ⊢
      exact .inr ⟨found.choose,found.choose_spec.2.2.1,live,rfl⟩
    have eq : i.side r = j.M.L.vacancy.vac := by
      change (Ten.port _ _ _ _ _).1 = _
      rw [Ten.port_of_absent _ found]
    exact .inl (by rw [eq];exact vac)
  have same : (Fourteen.ports j.M.L i).side r = j.M.L.vacancy.vac := ite_eq_right seen
  exact .inl (by rw [same];exact vac)

theorem nextInside (j : Stage p δ) (space : near p.plan j.n x y)
    {z : ℤ} (a : Ten.nearSide j.M.B y r z) : coreGuard p.plan j.n x z := by
  have h : 23*(j.M.B:ℤ) ≤ big p.plan j.n := by
    exact_mod_cast (Eleven.step p.plan.large j.n).bigW
  unfold near at space
  rw [coreGuard,abs_le]
  cases r <;> simp [Ten.nearSide] at a <;> omega

theorem visibleGerms : VisibleGerms := by
  intro seed g e y space t dt r
  dsimp only
  rcases actualSide e.j y t r with vacancy|⟨z,close,live,eq⟩
  · rw [vacancy]
    intro h
    exact (h.1 rfl).elim
  rw [eq]
  exact fun _ => noMembers seed g e z (nextInside _ space close) t dt live
end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
