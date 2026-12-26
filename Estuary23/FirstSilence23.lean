module

public import Estuary23.AgedIssuer23
public import Gacs.Paper.Frontier.DuetSafeIssuer

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.WingLine
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal Control
noncomputable section
set_option maxRecDepth 3000
set_option maxHeartbeats 1000000
variable {p : Design} {e : ℝ} {j : Stage p e}
  {x y : ℤ} {a b w t z u : Time} {r : Bool} {s : Level}

theorem requestedAt (clean : Fourteen.guard j.M j.h x t true)
    (loc : y = Ten.shift x r j.M.B) (vis : j.present y t)
    (req : Control.extRequest (j.inputAt x t) r true) :
    (j.data y t).kind.live ∧ (j.data y t).wish (!r) = .growth (!r) := by
  have on : j.present x t := (p.present j.n _).mpr req.1
  let v := Ten.neighborhood j.M.L j.M.B (atTime j.h t) x
  have edge : Ten.neighbor j.M.L j.M.B (atTime j.h t) x r y := by
    refine ⟨on,vis,?_,?_⟩
    · have := j.M.width
      cases r <;> simp [loc,Ten.shift,Ten.nearSide] <;> omega
    intro h near bad
    have pos := j.M.P.pos.trans_le j.M.P.ordered
    have active : Ten.active j.M.P.upper t t :=
      ⟨lt_add_of_pos_right _ (by positivity),le_self_add⟩
    apply clean t le_rfl le_self_add t active
    refine ⟨h,(Ten.in_I (B:=j.M.B)).mpr ?_,bad⟩
    rw [loc] at near
    simp only [ite_true]
    cases r <;> simp only [Ten.straddles,Ten.shift,Bool.false_eq_true,ite_false,ite_true]
      at near <;> omega
  have adj := Ten.port_of_neighbor j.M.L (j.ground.regular.legal t) edge
  have same : v.side r = j.h y t := by
    change (Ten.port j.M.L j.M.B (atTime j.h t) x r).1 = _
    exact congrArg Prod.fst adj
  have ask := req.2.2.2.1
  change ((j.cell ((ports j.M.L v).side r)).2.actor).wish (!r) = .growth (!r) at ask
  have seen : seenLetter j.M.L (v.side r) := by
    by_contra bad
    simp only [ports,ite_eq_right bad] at ask
    rw [show j.cell j.M.L.vacancy.vac = Control.vac j.s from p.peeks j.n] at ask
    simp [Control.vac,Control.blankData,Control.D.actor] at ask
  rw [(unchanged _ _ _ on seen).1,same] at ask
  rw [same] at seen
  refine ⟨⟨(p.present j.n _).mp vis,fun h => seen.2 ((p.latent_iff j.n _).mpr h)⟩,?_⟩
  change (j.data y t).actor.wish (!r) = .growth (!r) at ask
  simp only [Control.D.actor] at ask
  split at ask
  · contradiction
  exact ask

theorem firstHold (q : Quiet j.s j.L j.h x a b)
    (ready : 2*j.s.high ≤ a) (close : |y-x| ≤ (j.s.B:ℤ))
    (sw : switch j.h y w) (on : j.present y w) (start : a ≤ w)
    (lo : w ≤ t) (hi : t < w+j.s.low) (end₀ : t ≤ b) :
    j.h y t = j.h y w := by
  by_contra ne
  obtain ⟨z,early,late,f⟩ := change_between j.ground.regular.right lo ne
  have fin : {d | w < d ∧ d ≤ t ∧ switch j.h y d}.Finite :=
    (j.ground.regular.finite y t).subset (fun _ h => ⟨h.2.1,h.2.2⟩)
  have nz : fin.toFinset.Nonempty := ⟨z,fin.mem_toFinset.mpr ⟨early,late,f⟩⟩
  obtain ⟨d,h,min₀⟩ := Finset.exists_min_image _ id nz
  obtain ⟨wd,dt,st⟩ := fin.mem_toFinset.mp h
  have nt : Seven.nextSwitch j.h y w d := by
    refine ⟨wd,st,fun c l r => ?_⟩
    rcases le_total c t with p|p
    · exact min₀ c (fin.mem_toFinset.mpr ⟨l,p,r⟩)
    exact dt.trans p
  have clean := (j.quiet_test q ready close ((start.trans_lt wd).trans_le le_self_add)
    (dt.trans end₀)).2
  exact hi.not_ge ((Fourteen.lower j.ok.2 sw nt on (own_guard _ clean)).trans dt)

theorem firstSilence (q : Quiet j.s j.L j.h x a b)
    (ready : 2*j.s.high ≤ a) (loc : y = Ten.shift x r j.M.B)
    (len : a+j.s.low = w) (end₀ : w+j.s.low ≤ b)
    (st : switch j.h y z) (nt : Seven.nextSwitch j.h y z w)
    (lat : (j.data y z).kind = .latent) (live : (j.data y w).kind.live) :
    ∀ u ∈ Set.Ico a (a+2*j.s.low), ¬ Control.extRequest (j.inputAt x u) r true := by
  have close : |y-x| ≤ (j.s.B:ℤ) := by
    change |y-x| ≤ (j.M.B:ℤ)
    cases r <;> simp [loc,Ten.shift]
  have early : a < w := by rw [← len]; exact lt_add_of_pos_right _ (limits j.s).2.2.1
  have gg := (j.quiet_test q ready close (early.trans_le le_self_add) (le_self_add.trans end₀)).2
  have prev : j.present y z := (p.present j.n _).mpr (lat.trans_ne (by decide))
  have lo : z+j.s.low ≤ w := Fourteen.lower j.ok.2 st nt prev (own_guard _ gg)
  have on : j.present y w := (p.present j.n _).mpr live.1
  obtain ⟨v,_,_,_,eq,out⟩ := Fourteen.observation j.ok.2 j.ground.regular.right
    j.ground.regular.finite st nt prev gg
  have step : Control.Follows (j.inputAt y v) (j.data y w) := j.physical _ _ _ out
  have off : ¬(j.inputAt y v).center.2.kind.live := by
    change j.h y v = j.h y z at eq
    change ¬(j.cell (j.h y v)).2.kind.live
    rw [eq];exact fun h => h.2 lat
  rintro u ⟨left,right⟩ req
  rw [two_mul,← add_assoc,len] at right
  have gd := (j.quiet_test q ready (x:=x) (by simp)
    (left.trans_lt (lt_add_of_pos_right _ ((limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1)))
    (right.le.trans end₀)).2
  rcases lt_or_ge u w with old|new
  · have za : z ≤ a := le_of_add_le_add_right (lo.trans_eq len.symm)
    have same : j.h y u = j.h y z := throughout j.ground.regular.right nt (za.trans left) old
    have here : j.present y u := by change j.M.L.present (j.h y u);rw [same];exact prev
    have mark := (requestedAt gd loc here req).1
    change (j.cell (j.h y u)).2.kind.live at mark
    rw [same] at mark
    exact mark.2 lat
  have same := firstHold q ready close nt.2.1 on early.le new right (right.le.trans end₀)
  have here : j.present y u := by change j.M.L.present (j.h y u);rw [same];exact on
  have ad := (requestedAt gd loc here req).2
  change (j.cell (j.h y u)).2.wish (!r) = .growth (!r) at ad
  rw [same] at ad
  exact off (WorkBand.Cycle.Shelter.Duet.FirstInk.offeredLive step live ad)
end
end Gacs.Paper.Frontier.Stage.WingLine
