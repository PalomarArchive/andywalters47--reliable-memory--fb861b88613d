module

public import Gacs.Paper.S17.SourceLife

/-! 17.2 → repayment in Crossing.steady. A donor protected on both faces cannot die alongside the child. A grant before the first observed dwell is paid by its own death announcement reserve. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol near)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {i : ℕ} {j : Bool}
    {a b u v d t : Time} {f : Gap15.Fields A}

def braced (i : Ten.Input (Cell s)) := ∀ j, supportsAt i j ∨ endCell j i.center.toHead

/-- Only local writes. The active rule admits no death of a braced member
except at the terminal cut, and resets its death announcement. -/
structure LifeRules (A : Scene s S D) (m : Gap15.DieTable A) : Prop where
  timed : Gap15.Timed m
  born : ∀ i z, Ten.produced A.M.L A.M.Tr i z →
    (A.F i.center).kind = .latent → (A.F z).kind = .member → (A.F z).dying.self = false
  reset : ∀ w y z, Ten.produced A.M.L A.M.Tr (Ten.neighborhood A.M.L A.M.B w y) z →
    (A.F (w y)).kind = .member → (A.F z).kind = .member →
    braced (basis (view A.M.L A.F A.M.B w y)) → (A.F z).dying.self = false
  stays : ∀ w y z, Ten.produced A.M.L A.M.Tr (Ten.neighborhood A.M.L A.M.B w y) z →
    (A.F (w y)).kind = .member → ¬Gap15.terminal (A.F (w y)) →
    braced (basis (view A.M.L A.F A.M.B w y)) →
    (A.F z).kind = .member ∧ (A.F z).dying.self = false
  /-- A new member starts with a long death count, each live write spends at most one unit
  of it, and a dying cell has little left. -/
  fuse : ∃ left : S → ℕ,
    (∀ i z, Ten.produced A.M.L A.M.Tr i z → (A.F i.center).kind = .latent →
      (A.F z).kind = .member → 200 ≤ left z) ∧
    (∀ v w, Gap15.permittedWrite A v w → (A.F v).kind.live → (A.F w).kind.live →
      left v ≤ left w+1) ∧
    ∀ v, (A.F v).dying.self = true → left v ≤ 133

/-- A new member does not announce its death within two upper periods of its installation. -/
theorem LifeRules.calm {m : Gap15.DieTable A} (life : LifeRules A m)
    (ratio : A.M.P.upper ≤ 2*A.M.P.lower) {i : Ten.Input S}
    (made : Ten.produced A.M.L A.M.Tr i (A.h x v)) (old : (A.F i.center).kind = .latent)
    (run : MemberRun A x v b) (soon : b < v+2*A.M.P.upper) :
    (A.F (A.h x b)).dying.self = false := by
  obtain ⟨left,born,spend,late⟩ := life.fuse
  have start := born _ _ made old (run.live _ ⟨le_rfl,run.first⟩)
  have paid := run.slips spend 4 (soon.le.trans (by
    rw [show ((4:ℕ):Time)*A.M.P.lower = 2*(2*A.M.P.lower) by push_cast; ring]
    gcongr))
  by_contra on
  have := late _ (Bool.eq_true_of_not_eq_false on)
  omega

/-- On the assigned physical spacing an actual pair in the masked view
also appears in the raw input consumed by 14.22. -/
theorem raw_pair (f : Gap15.Fields A) (h : paired (neighborsAt A y t) j) :
    paired (repairCells (readAt f y t)) j := by
  have a : (view A.M.L A.F A.M.B (atTime A.h t) y).adjacent j := h.1
  have eq := (location A.M.L A.F a).2.2
  have addr : (Gap15.Fields.nearby (A:=A) y t).adjacent j = true := by
    simp only [view,ports] at a
    split at a
    · exact a
    contradiction
  refine ⟨addr,?_⟩
  have m := h.2
  simp only [neighborsAt,basis,eq] at m
  change siblings (f.repair (A.h y t)).toActor.toCell
    (f.repair ((Gap15.Fields.nearby (A:=A) y t).side j)).toActor.toCell j
  rw [f.actor,f.actor,Gap15.contactSite (A:=A) addr]
  exact m

/-- For a continuous member lifetime the tested first loss is a real exit
from all live kinds, whether or not the cut happens at this date. -/
theorem lost_life (g : Ground A) (p : Gap15.Table A)
    (lt : v < d) (sw : switch A.h y d) (gone : ¬member A y d)
    (old : ∀ b, v ≤ b → b < d → member A y b) (test : guard A.M A.h y d true) :
    ¬(A.F (A.h y d)).kind.live := by
  have site : baseAt A y 0 = y := by simp [baseAt]
  have l : Loss A y 0 v d := by
    constructor
    · exact lt
    · rwa [site]
    · rwa [site]
    rw [site]
    exact old
  simpa only [site] using l.dead g p (by rwa [site])

/-- After the pending installation, a fully sheltered member with no
terminal event cannot die before or at the child's loss. Only neighbors of a
member still alive are examined. No permanence of the donor is assumed. -/
theorem parent_survives (g : Ground A) (p : Protocol f) (life : LifeRules A p.kill)
    (u₀ : u < v) (lag : v < u+A.M.P.upper) (w : v ≤ d)
    (init : member A y u) (off : (A.F (A.h y u)).dying.self = false)
    (hot : ∀ b ∈ Set.Icc u d, guard A.M A.h y b true)
    (clean : ∀ b ∈ Set.Ico u d, member A y b →
      ∀ e ∈ Set.Ioc b d, ¬member A y e → ¬Gap15.terminal (A.F (A.h y b)))
    (cover : ∀ b ∈ Set.Ico v d, (∀ q ∈ Set.Icc u b, member A y q) → braced (neighborsAt A y b)) :
    MemberRun A y u d := by
  refine ⟨g,u₀.le.trans w,?_,hot⟩
  intro z l
  by_contra n
  obtain ⟨b,b₀,bt,sw,fail,old⟩ := firstExit g.regular.right g.regular.finite
    (x:=y) (P:=fun v => (A.F v).kind = .member) l.1 init n
  have bd := bt.trans l.2
  have dead := lost_life g p.table b₀ sw fail old (hot b ⟨b₀.le,bd⟩)
  have live : (A.F (A.h y u)).kind.live := by rw [show (A.F (A.h y u)).kind = .member from init]; trivial
  have length := mature life.timed g b₀ p.ratio
    (fun i q _ => arm_self A.M (hot i ⟨q.1.le,q.2.trans bd⟩))
    live off (fun i q => clean i ⟨q.1,q.2.trans_le bd⟩ (old _ q.1 q.2) b ⟨q.2,bd⟩ fail) dead
  obtain ⟨r,z₀,k,_⟩ := prior g.regular.finite (zero_le.trans_lt b₀) sw
  have priorMem := old _ (le_max_left u r) (max_lt b₀ k.1)
  rw [throughout g.regular.right k (le_max_right _ _) (max_lt b₀ k.1)] at priorMem
  have seen := (g.letters _ (by rw [priorMem]; trivial)).1
  obtain ⟨i,_,e,short,_,step⟩ := observation g.tests g.regular.right g.regular.finite
    z₀ k seen (hot b ⟨b₀.le,bd⟩)
  have late : v ≤ i := by
    rw [two_mul,←add_assoc] at length
    exact lag.le.trans (le_of_add_le_add_right (length.trans short.le))
  have ib := (lt_add_of_pos_right _ (div_pos A.M.P.pos (by norm_num) :
    0 < A.M.P.lower/4)).trans_le e
  have mem := old _ (u₀.le.trans late) ib
  exact fail (life.stays (atTime A.h i) y _ step mem
    (clean i ⟨u₀.le.trans late,ib.trans_le bd⟩ mem b ⟨ib,bd⟩ fail)
    (cover i ⟨late,ib.trans_le bd⟩ (fun _ h => old _ h.1 (h.2.trans_lt ib)))).1

end
end Gacs.Paper.Seventeen
