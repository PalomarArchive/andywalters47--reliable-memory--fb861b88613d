module

public import Gacs.Paper.Time19.PressureSteadyGoal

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
variable {g : Goal} {e : Round g}
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}

theorem stands.on (s : stands e c i t) : (col e.j c i.val t).kind = .germ := s.1

theorem stands.addr (s : stands e c i t) : (col e.j c i.val t).core.val.addr.val = i.val := s.2.1

theorem stands.mark (s : stands e c i t) : markedAt e (body e.j c i.val) i.val t := ⟨s.1,s.2.1⟩
theorem stands.from₀ (s : stands e c i t) : (onset e c i:Time) ≤ t := s.2.2

theorem stands.onAt (s : stands e c i t)
    (eq : e.j.h (body e.j c i.val) u = e.j.h (body e.j c i.val) t) : (col e.j c i.val u).kind = .germ := by
  unfold col Stage.data
  rw [eq];exact s.1

theorem stands.move (s : stands e c i t)
    (eq : e.j.h (body e.j c i.val) u = e.j.h (body e.j c i.val) t)
    (later : t ≤ u ∨ (onset e c i:Time) ≤ u := by
      first | exact .inl (by assumption) | exact .inl (le_of_lt (by assumption))) : stands e c i u := by
  refine ⟨?_,?_,later.elim s.2.2.trans id⟩
  · unfold col Stage.data
    rw [eq];exact s.1
  · unfold col Stage.data
    rw [eq];exact s.2.1

/-- The home read at u, when the same record was seen at a date t between the read and now. -/
theorem Step.atRead (s : Step e (body e.j c i.val) u q) (st : stands e c i q) (was : stands e c i t)
    (eq : e.j.h (body e.j c i.val) t = e.j.h (body e.j c i.val) u) : stands e c i u :=
  s.stood st (by unfold markedAt Stage.data; rw [←eq]; exact was.mark)

theorem stands.since (st : stands e c i b) (le : t ≤ b)
    (last : ∀ w ≤ b, switch e.j.h (body e.j c i.val) w → w ≤ t) : stands e c i t := by
  have const : ∀ u ∈ Set.Icc t b, e.j.h (body e.j c i.val) u = e.j.h (body e.j c i.val) b := by
    intro u hu
    by_contra diff
    obtain ⟨a,x,z,s⟩ := Thirteen.change_between e.j.ground.regular.right hu.2 (Ne.symm diff)
    exact (hu.1.trans_lt x).not_ge (last a z s)
  refine st.back ?_ le fun u hu => .inr (const u hu)
  unfold markedAt Stage.data
  rw [const t ⟨le_rfl,le⟩]; exact st.mark

theorem steady.stay (clear : steady e c b) (seed : Seeded) (cap : b ≤ e.stop)
    (st : stands e c i q) (low : q ≤ t) (up : t ≤ b) : stands e c i t := by
  obtain ⟨near,alive⟩ := clear i q (low.trans up) st
  have m := remain seed (nearGuard near) (up.trans cap) (fun h => alive (h.grow up)) st.from₀ low st.mark
  exact ⟨m.1,m.2,st.from₀.trans low⟩

theorem stands.ready (st : stands e c i q) (seed : Seeded)
    (clear : steady e c b) (cap : b ≤ e.stop) (up : q ≤ b) :
    proper (col e.j c i.val q) :=
  strictStage seed g e _ (nearGuard (clear i q up st).1) q (up.trans cap) st.1

/-- The color of the cell at one address of the colony. -/
abbrev ink₀ (e : Round g) (c : ℤ) (i : Address e.j.s) (t : Time) := (col e.j c i.val t).core.val.color

theorem stands.next (st : stands e c i q) (src : stands e c k q)
    (space : near (installed g).plan e.j.n e.x (body e.j c i.val))
    (endAt : q ≤ e.stop) (place : k.val = i.val + sign r) :
    ((atCol e.j c i.val q).side r).2 = col e.j c k.val q ∧
      (ink₀ e c i q = ink₀ e c k q → (atCol e.j c i.val q).adjacent r = true) := by
  have old : e.j.present (body e.j c i.val) q := ((installed g).present _ _).mpr
    (st.on.trans_ne (by decide : Kind.germ ≠ .vac))
  have live : (e.j.data (donor e.j (body e.j c i.val) r) q).kind.live := by
    rw [donorBody,←place]
    change (col e.j c k.val q).kind.live
    rw [src.on];decide
  have seen := livePort_raw e.waiting.1 space.inside ((endAt.trans e.time).trans le_self_add)
    (r:=r) live old
  have there : e.j.present (donor e.j (body e.j c i.val) r) q := ((installed g).present _ _).mpr live.1
  rw [donorBody,←place] at seen
  exact ⟨seen.1,fun same => seen.2 ((installed g).fits_ink e.j.n same)⟩

theorem further.refl (r : Bool) (x : ℤ) : further r x x := by cases r <;> simp [further]

theorem further.trans {a b c : ℤ} (p : further r a b) (d : further r b c) : further r a c := by
  cases r <;> simp only [further,Bool.false_eq_true,ite_false,ite_true] at * <;> omega

theorem stands.extendsFrom (st : stands e c i q) (w : proper (col e.j c i.val q)) (r : Bool) :
    further r i.val (limitAt e c i q r) := by
  rw [←st.addr] -- only the left endpoint index is used here
  cases r
  · exact w.2.2.2.1
  exact w.2.2.2.2

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
