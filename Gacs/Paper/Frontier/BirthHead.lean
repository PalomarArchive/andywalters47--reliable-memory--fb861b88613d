module

public import Gacs.Paper.Frontier.BirthShape

/-! §14.2. For any vacant center and issuing sides the control
assembled on this call is a function of the chosen color only. -/

@[expose] public section

namespace Gacs.Paper.Control.Natal
open Twelve Thirteen Fourteen Seventeen
open scoped Control
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
variable {s : Level} (i : Ten.Input (S s)) (h : i.center = vac s)
include h

theorem counts (p : D s → Track Bool) :
    fieldCount i p = fun _ => count 1 := by
  funext j
  have no : ¬ fieldPort i j := fun t => Kind.noConfusion
    (show Kind.vac = .member from (show i.center.2.kind = .vac by rw [h];rfl).symm.trans t.2.1)
  simp [fieldCount,no]

theorem arms : growTick i = fun _ _ => loaded _ := by
  funext j g
  have no : ¬extRequest i j g := fun t => t.1 (by rw [h];rfl)
  simp [growTick,dueExt,no,cancel]

theorem messages : wishStep i = fun _ => .latent := by
  funext j
  have no : ¬ announces i j := fun t => t.1.1.1.1 (by change i.center.2.kind = .vac; rw [h];rfl)
  have germ : ¬germWants i.center.2.sprout j := by rw [h];exact fun t => Kind.noConfusion t.1
  have ext : ¬extending i j := fun t =>
    (Nat.lt_irrefl 0) ((show ((front i).center.age.val = 0) from
      (by unfold front read;rw [h];rfl)) ▸ t.2.1.1)
  have grow : ¬growingTo i j := by
    intro t
    have g : (front i).center.growing j = false := by unfold front read; rw [h];rfl
    exact Bool.false_ne_true (g.symm.trans t.2.2.1)
  simp [wishStep,no,germ,grow,ext]

theorem depth : depthStep i = fun _ => count 1 := by
  funext j
  have no : ¬ observesRear (read i) j := fun t => t.1.2.1.1 (by unfold read;rw [h];rfl)
  exact ite_eq_right no

omit h in
theorem newborn : HeadGoal := by
  intro s i h live
  have gone : i.center.2.kind = .vac := by rw [h];rfl
  have visible : (freshLatent i).kind ≠ .vac := by change Kind.latent ≠ .vac;decide
  rw [update,change,ite_eq_left gone,birthEdit,ite_eq_left live,
    commit,ite_eq_right visible,assembled,depth i h,messages i h,arms i h,
    counts i h,show Lantern.lane i = fun _ _ => count 1 from by
      funext g j; simp [Lantern.lane,gone]]
  have c : requestsStep i = fun _ => unloaded := funext fun _ => ite_eq_left gone
  rw [c]
  rcases i with ⟨x,y,z⟩
  change x = vac s at h
  subst x
  rfl

end Gacs.Paper.Control.Natal
