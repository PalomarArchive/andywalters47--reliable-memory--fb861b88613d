module

public import Gacs.Paper.Uniform.LiveOutside
public import Gacs.Paper.Uniform.LiveParityOrdinary
public import Gacs.Paper.Uniform.LiveLane23

/-! §19.1. On ordinary Compute calls the active old inputs give the same narrow action and the same real broad command at every watched low position. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section


open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open scoped Classical Template.Eval
namespace Warp
open Systematic
variable {v : Visit} {i j t n b k : ℕ}

open Pulse Pulse.BusRun Systematic.Repair
variable {p : Plan} {m : ℕ} {V : Literal p m} {s : Level} {D : Seed s}
    {x : ℤ} {z r : ℕ} {y : Wave.Triple s}

def matrix (q : Task) (f : Need → Rows) := ((q.pending.map f).getD {})

variable {c : Clock}
theorem projectedOrder (codec : p.codec = Syntax.program) (a : ordinary (v.compute c))
    (pos : Wave.inside v.s v.addr) (ok : Height.Scale v.s.plan r) (hk : Systematic.watch k) :
    matching (matrix (v.compute c) p.codec) (matrix (v.compute c) wires) k := by
  rw [codec,matrix,matrix]
  cases g : (v.compute c).pending with
  | none => exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  | some u => exact matchingAt a pos ok hk u g

theorem merged {a b : Orders} (w : sibling a b k) (o : Orders) :
    sibling (Live.merge o a) (Live.merge o b) k := by
  simp only [sibling,Live.merge,w.1,w.2,and_self]

theorem woven {a b : Rows} (w : matching a b k) (o : Orders) (q : Option Need)
    (I : Ten.Input View) (seen : Bool → Bool) :
    weave I (visible (narrowRow o a q) seen) k = weave I (visible (narrowRow o b q) seen) k := by
  have p : sibling (narrowRow o a q) (narrowRow o b q) k := by
    apply merged
    cases q with
    | none => exact ⟨rfl,rfl⟩
    | some u =>
      change sibling (scalarJob u a.narrow) (scalarJob u b.narrow) k
      unfold scalarJob
      cases u.scope <;> first | exact w.2 | exact ⟨rfl,rfl⟩
  have f : (narrowRow o a q).put = (narrowRow o b q).put := rfl
  simp only [weave,visible,f,p.1,p.2]
  rfl

theorem direct (codec : p.codec = Syntax.program) (I : Ten.Input View)
    (adv : Bool) (a : ordinary (v.compute (clock s I.center.head.age)))
    (pos : Wave.inside s I.center.head.addr) (ok : Height.Scale s.plan r)
    (cfg : Config) (eq : v = Systematic.visit s cfg I.center) (h : I.center.head.member = true)
    (past : s.compute ≤ I.center.head.age) (future : I.center.head.age < s.process)
    (h₀ : Systematic.needed k) :
    (issueWith p.codec s cfg I false adv).mail.narrow k =
      perform v (clock s I.center.head.age) (lines I.center) k := by
  subst v
  refine Eq.trans ?_ (Systematic.update adv cfg h past future h₀)
  let z := Systematic.visit s cfg I.center
  let q := z.compute (clock s I.center.head.age)
  have eq : (⟨s,I.center.head.addr,cfg.setup⟩ : Visit).issue
      cfg.upperUtility I.center.head I.center.old.votes.order = q := by
    rw [Visit.issue,ite_eq_right (by exact fun e => future.not_ge e.1),ite_eq_left h];rfl
  rw [Gacs.Paper.Uniform.Live.Deck23.issue_late s p.codec cfg I false adv _ past,Gacs.Paper.Uniform.Live.Deck23.issue_late s wires cfg I false adv _ past]
  change weave _ (visible (Protection.route _ _ _ _ _ (narrowRow _ _ _)) _) k = weave _ (visible (Protection.route _ _ _ _ _ (narrowRow _ _ _)) _) k
  simp only [Protection.before future]
  simp only [eq]
  exact woven (projectedOrder codec a pos ok h₀.1) _ _ _ _


end Warp

end
end Gacs.Paper.Uniform.Live.Parity


