module

public import Gacs.Paper.S17.Lend
public import Gacs.Paper.S17.ApertureAges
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

/-! §17.2. True Watch-depth and support through all measured updates of a fresh member. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
namespace Chain
open RecoveryWindow
variable {r : Rims j.s} {dir : Bool} {n : ℕ} {u : Time}

variable (g : StripOn j x r a b) (lo : r.L ≤ k) (hi : k < r.R)
include g lo hi


/-- Every rear observation in this measured prefix is supported
by the actual held grant, with the true address and adjacency bit. -/
theorem StripOn.view (f : funded j.s) (chain : j.chainAt x r a u k dir)
    (au : a ≤ u) (now : u ≤ t) (stop : t ≤ b) (count : n < delta) :
    let y := Nineteen.place j.s x (RecoveryWindow.behind k dir n)
    let z := Nineteen.place j.s x (RecoveryWindow.behind k dir (n+1))
    let input := localView j.portal j.h y t
    observesRear input (!dir) ∧ input.side (!dir) = j.portal.repair (j.h z t) ∧
      supportsAt (Control.cells (j.readControl y t)) (!dir) := by
  let y := Nineteen.place j.s x (RecoveryWindow.behind k dir n)
  obtain ⟨on,valid,eq⟩ := g.port (dir:=dir) lo hi count.le
  obtain ⟨m,h,l⟩ := g.link lo hi f chain au now stop count.le
  have ne : ¬endCell (!dir) (j.occupant y t).toHead := by
    have addr := g.current.aligned _ on t (au.trans now) stop m
    change ¬index (j.A.F (j.A.h (Seventeen.baseAt j.A x (RecoveryWindow.behind k dir n)) t)).toHead = _
    rw [index,addr,Int.emod_eq_of_lt (by omega) (by change (RecoveryWindow.behind k dir n:ℤ) < j.s.Q;omega)]
    exact valid
  have check := g.inspect.checks _ on _ ⟨au.trans now,stop⟩
  rw [←eq] at l
  obtain ⟨pair,read⟩ := Seventeen.actual_pair (portal:=j.portal) (fun _ => rfl)
    j.ground check (j:= !dir) l
  rw [eq] at read
  refine ⟨⟨pair,ne⟩,read,⟨?_,?_⟩,fun _ => ?_⟩
  · exact pair.1
  · exact pair.2
  change ((localView j.portal j.h y t).side (!dir)).kind = .member
  rw [show (localView j.portal j.h y t).side (!dir) = _ from read]
  exact h

/-- Every member behind the chosen one is tested and braced on both sides. -/
theorem StripOn.braced (f : funded j.s) (chain : j.chainAt x r a u k dir)
    (au : a ≤ u) (now : u ≤ t) (stop : t ≤ b) (count : n < delta) :
    let z := Nineteen.place j.s x (RecoveryWindow.behind k dir (n+1))
    member j.A z t ∧ guard j.A.M j.A.h z t true ∧ Seventeen.braced (neighborsAt j.A z t) := by
  obtain ⟨_,_,eq⟩ := g.port (dir:=dir) lo hi count.le
  obtain ⟨on₁,_,eq₁⟩ := g.port (dir:=dir) lo hi (Nat.succ_le_of_lt count)
  obtain ⟨here,there,l⟩ := g.link lo hi f chain au now stop count.le
  obtain ⟨_,far,l₁⟩ := g.link lo hi f chain au now stop (Nat.succ_le_of_lt count)
  have test := g.inspect.checks _ on₁ _ ⟨au.trans now,stop⟩
  have back : near j.A (Nineteen.place j.s x (RecoveryWindow.behind k dir (n+1))) (!(!dir)) =
      Nineteen.place j.s x (RecoveryWindow.behind k dir n) := by
    have h := Gap15.back_site j.A (Nineteen.place j.s x (RecoveryWindow.behind k dir n)) (!dir)
    rw [eq] at h
    exact h
  refine ⟨there,test,braced_of_links j.ground test ?_⟩
  intro side
  by_cases way : side = !dir
  · rw [way]
    refine .inl ⟨?_,by rw [eq₁]; exact far⟩
    unfold Gap15.neighborsAt
    rw [eq₁]
    exact l₁
  have way' : side = !(!dir) := by cases side <;> cases dir <;> simp_all
  rw [way']
  refine .inl ⟨?_,by rw [back]; exact here⟩
  unfold Gap15.neighborsAt
  rw [back]
  exact Thirteen.swap _ _ _ l

/-- After forty-four dwells the propagated depth on the supporting
side of every such member exceeds the Purge threshold. -/
theorem StripOn.depth (f : funded j.s) (chain : j.chainAt x r a u k dir)
    (au : a ≤ u) (now : u+44*j.s.high ≤ t) (stop : t ≤ b) :
    let y := Nineteen.place j.s x k
    let h := j.readControl y t
    supportsAt (Control.cells h) (!dir) ∧ delta < (h.center.2.depth (!dir)).val := by
  have support := (g.view lo hi f chain au (le_self_add.trans now) stop
    (by decide : 0 < delta)).2.2
  rw [show RecoveryWindow.behind k dir 0 = k by simp [RecoveryWindow.behind]] at support
  have ready : u+2*j.s.high+42*j.s.high ≤ t := by
    rw [add_assoc,← add_mul]
    norm_num
    exact now
  suffices back : Backing j.portal j.h (Nineteen.place j.s x k) (!dir) (u+2*j.s.high) t from
    ⟨support,back.deep j.writesFace ready le_rfl⟩
  let line := fun n => Nineteen.place j.s x (RecoveryWindow.behind k dir n)
  refine ⟨line,by simp [line,RecoveryWindow.behind],?_⟩
  intro m short
  have on := (g.port (dir:=dir) lo hi short.le).1
  have live (w) (l : u ≤ w) (h : w ≤ t) : (j.A.F (j.A.h (Nineteen.place j.s x (RecoveryWindow.behind k dir m)) w)).kind.live := by
    have member₀ := (g.link lo hi f chain au l (h.trans stop) short.le).1
    rw [show (j.A.F _).kind = .member from member₀]
    trivial
  refine ⟨⟨j.ground.tests,j.ground.regular.right,j.ground.regular.finite,
    fun w l h => (j.ground.letters _ (live w (le_self_add.trans l) h)).1,
    fun w l h => g.inspect.checks _ on _ ⟨au.trans (le_self_add.trans l),h.trans stop⟩⟩,?_⟩
  intro w l h
  have lock := g.view lo hi f chain au (le_self_add.trans l) (h.trans stop) short
  have awake := awake_of_braced (actualLives j) j.ground
    (fun _ lo' hi' => g.braced lo hi f chain au lo' (hi'.trans (h.trans stop)) short) l le_rfl
  exact ⟨lends_of_awake (A:=j.A) (fun _ => rfl) lock.1 lock.2.1 awake,lock.2.1⟩
end Chain
end Stage

end
end Gacs.Paper.Frontier
