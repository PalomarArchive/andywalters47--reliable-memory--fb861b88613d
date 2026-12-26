module

public import Race.Order
public import Race.Utility25

/-! §§14.4, 14.6, 14.16, 21.12. What a cell beside a bidding cell reads when all that stands there has one color.
`Dyed` says so for the ground around z. Then no cell there carries a mark, and a donor is read across a gap too. -/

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
variable {g : Goal} {e : Round g} {x y z : ℤ} {T a b q t u : Time} {r : Bool} {L : ℕ}

/-- Whatever stands within six cells of z up to date T has one color. -/
structure Dyed (e : Round g) (z : ℤ) (T : Time) : Prop where
  cap : T ≤ e.stop
  safe : |z - e.x| ≤ 77*big (installed g).plan e.j.n
  hue : ∀ x y, |x-z| ≤ 6*(e.j.s.B:ℤ) → |y-z| ≤ 6*(e.j.s.B:ℤ) → ∀ s ≤ T, ∀ t ≤ T, e.j.present x s → e.j.present y t →
    (e.j.data x s).core.val.color = (e.j.data y t).core.val.color

theorem unitB (e : Round g) : 0 < (e.j.s.B:ℤ) ∧ 23*(e.j.s.B:ℤ) ≤ big (installed g).plan e.j.n :=
  ⟨by exact_mod_cast (limits e.j.s).2.1,by exact_mod_cast (Eleven.step (installed g).plan.large e.j.n).bigW⟩

namespace Dyed
variable (D : Dyed e z T)
include D

theorem sooner {T' : Time} (le : T' ≤ T) : Dyed e z T' :=
  ⟨le.trans D.cap,D.safe,fun x y hx hy s hs t ht => D.hue x y hx hy s (hs.trans le) t (ht.trans le)⟩

theorem nearby (close : |y-z| ≤ 6*(e.j.s.B:ℤ)) : near (installed g).plan e.j.n e.x y := by
  have := unitB e; have := D.safe
  rw [abs_le] at *
  unfold near
  omega

theorem fit (hx : |x-z| ≤ 6*(e.j.s.B:ℤ)) (hy : |y-z| ≤ 6*(e.j.s.B:ℤ)) (paid : t ≤ T) (p : e.j.present x t)
    (q : e.j.present y t) : e.j.M.L.fits (e.j.h x t) (e.j.h y t) :=
  (installed g).fits_ink e.j.n (D.hue x y hx hy t paid t paid p q)

/-- What a present cell near z sees is a germ of its own color. -/
theorem seen (seed : Seeded) (place : |y-z| ≤ 4*(e.j.s.B:ℤ)) (paid : q ≤ T) (present : e.j.present y q) (r : Bool)
    (live : ((sight e.j y q).side r).2.kind.live) :
    ((sight e.j y q).side r).2.kind = .germ ∧ Control.alike (sight e.j y q) r := by
  rcases actualSide e.j y q r with vacancy|⟨x,side,on,eq⟩
  · rw [vacancy] at live
    exact (live.1 rfl).elim
  have far : |x-z| ≤ 6*(e.j.s.B:ℤ) := by
    change Ten.nearSide e.j.s.B y r x at side
    rw [abs_le] at place ⊢
    cases r <;> simp [Ten.nearSide] at side <;> omega
  have belt := nearGuard (D.nearby far)
  have germ := noMembers seed g e x belt q (paid.trans D.cap) on
  have there : e.j.present x q := ((installed g).present _ _).mpr on.1
  refine ⟨by rw [eq];exact germ,?_⟩
  unfold Control.alike
  change (e.j.data y q).core.val.color = _
  rw [eq,calmInk seed belt (paid.trans D.cap) germ]
  exact D.hue y x (place.trans (by have := unitB e; omega)) far q paid q paid present there

/-- No mark was ever set there. -/
theorem unmarked (seed : Seeded) (place : |y-z| ≤ 4*(e.j.s.B:ℤ)) (paid : q ≤ T) (present : e.j.present y q) (r : Bool) :
    ¬Control.hueMark (sight e.j y q) r := by
  suffices ∀ n : ℕ, ∀ v : Time, ⌊v⌋₊ = n → v ≤ T → e.j.present y v → ¬Control.hueMark (sight e.j y v) r from
    this _ q rfl paid present
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v date upTo here mark
    rcases mark with ⟨k,no⟩|⟨_,trust,held⟩
    · exact no (D.seen seed place upTo here r (by rw [k];decide)).2
    have trust' : (e.j.data y v).kind = .germ ∨ (e.j.data y v).kind = .latent ∧ (e.j.data y v).death.dying = true := trust
    have held' : Control.hueHeld (e.j.data y v) r := held
    have aged : ¬Control.firstRead (e.j.data y v) := by
      intro f
      rcases trust' with k|⟨_,k⟩
      · exact Kind.noConfusion (k.symm.trans f.1)
      exact Bool.noConfusion (k.symm.trans f.2.1)
    have space := nearGuard (D.nearby (place.trans (by have := unitB e; omega)))
    obtain ⟨u,older,delay,on,act⟩ := priorAged (seed g e.j) space (upTo.trans D.cap) (((installed g).present _ _).mp here) aged
    refine ih _ (older.trans_eq date) u rfl ((le_self_add.trans delay).trans upTo) on ?_
    exact (Control.held_marks _ _ (Control.marks_write act (((installed g).present _ _).mp on) (trust'.imp id And.left)) r).mp held'

theorem plain (seed : Seeded) (place : |y-z| ≤ 4*(e.j.s.B:ℤ)) (paid : q ≤ T) (present : e.j.present y q) :
    ¬Control.strange (sight e.j y q) :=
  fun ⟨r,k,no⟩ => no (D.seen seed place paid present r (by rw [k];decide)).2

theorem kin (seed : Seeded) (paid : q ≤ T) (r : Bool) : Control.kin (sight e.j z q) r := fun c live =>
  D.seen seed (by rw [sub_self,abs_zero];have := unitB e;omega) paid (((installed g).present _ _).mpr (by
    have c' : (e.j.data z q).kind = .germ ∨ (e.j.data z q).kind = .latent := c
    rcases c' with c|c <;> rw [c] <;> decide)) r live

/-- A cell y near the live cell z reads it, across a gap too, and it is adjacent exactly on the grid of z. -/
theorem sees {w : ℤ} (area : |w-z| ≤ 4*(e.j.s.B:ℤ)) (side : Ten.nearSide e.j.s.B y r w) (day : q ≤ T) (present : e.j.present y q)
    (live : (e.j.data w q).kind.live) :
    ((sight e.j y q).side r).2 = e.j.data w q ∧ ((sight e.j y q).adjacent r = true ↔ y = Ten.shift w (!r) e.j.s.B) := by
  let j := e.j
  let a := Ten.neighborhood j.M.L j.M.B (atTime j.h q) y
  have B := unitB e
  have close : |y-w| ≤ 2*(e.j.s.B:ℤ) := by
    rw [abs_le]; cases r <;> simp [Ten.nearSide] at side <;> omega
  have reach : |y-z| ≤ 6*(e.j.s.B:ℤ) := by
    rw [abs_le] at *; omega
  have donor : j.present w q := ((installed g).present _ _).mpr live.1
  have edge : Ten.neighbor j.M.L j.M.B (atTime j.h q) y r w := by
    refine ⟨present,donor,side,?_⟩
    intro u pos bad
    have high := j.M.P.pos.trans_le j.M.P.ordered
    have active : Ten.active j.M.P.upper q q := ⟨lt_add_of_pos_right _ (by positivity),le_self_add⟩
    apply dayGuard e.waiting.1 (D.nearby reach).inside (((day.trans D.cap).trans e.time).trans le_self_add)
      q le_rfl le_self_add q active
    refine ⟨u,(Ten.in_I (B:=j.M.B)).mpr ?_,bad⟩
    change Ten.nearSide j.M.B y r w at side
    change 10*y-31*(j.M.B:ℤ) ≤ 10*u ∧ 10*u < 10*y+41*(j.M.B:ℤ)
    change 0 < (j.M.B:ℤ) ∧ _ at B
    cases r <;> simp [Ten.straddles,Ten.nearSide] at pos side <;> omega
  have exactSide := Ten.port_of_neighbor j.M.L (B:=j.M.B) (w:=atTime j.h q) (j.ground.regular.legal q) edge
  have atSite : a.side r = j.h w q := by
    change (Ten.port _ _ _ _ _).1 = _
    rw [exactSide];rfl
  have liveLetter : Fourteen.seenLetter j.M.L (a.side r) := by
    rw [atSite]
    exact ⟨donor,fun dormant => live.2 (((installed g).latent_iff _ _).mp dormant)⟩
  obtain ⟨seen,adj⟩ := Fourteen.unchanged j.M.L a r present liveLetter
  constructor
  · change (j.cell ((Fourteen.ports j.M.L a).side r)).2 = (j.cell (j.h w q)).2
    rw [seen,atSite]
  change (Fourteen.ports j.M.L a).adjacent r = true ↔ _
  rw [adj]
  change (Ten.port _ _ _ _ _).2 = _ ↔ _
  rw [exactSide]
  change decide (w = Ten.shift y r j.M.B ∧ j.M.L.fits (j.h y q) (j.h w q)) = true ↔ y = Ten.shift w (!r) j.M.B
  have fit : j.M.L.fits (j.h y q) (j.h w q) :=
    D.fit reach (area.trans (by omega)) day present donor
  simp only [fit,and_true,decide_eq_true_eq]
  cases r <;> simp [Ten.shift] <;> omega

theorem visible (side : Ten.nearSide e.j.s.B y r z) (day : q ≤ T) (present : e.j.present y q)
    (live : (e.j.data z q).kind.live) :
    ((sight e.j y q).side r).2 = e.j.data z q ∧ ((sight e.j y q).adjacent r = true ↔ y = Ten.shift z (!r) e.j.s.B) :=
  D.sees (by rw [sub_self,abs_zero]; have := unitB e; omega) side day present live

end Dyed
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Dyed.visible
