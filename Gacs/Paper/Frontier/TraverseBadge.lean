module

public import Gacs.Paper.Frontier.TraverseInvoice

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace Traverse
open Control Stage
set_option maxHeartbeats 820000
variable {s : Level} {c : Ten.Input (S s)} {d : D s} {e : Edit s} {i : Bool}

def slotInside (v : D s) (b : Bool) :=
  v.kind = .member ∧ ¬endCell b v.core.val.toHead

/-- A repair bid is from a member strictly inside the edge.
An arm advertisement, even at the previous switch, cannot have
come from such a member. -/
theorem edgeWish {b : Bool} (wide : Gap15.funded s) (act : Follows c d)
    (live : d.kind.live) {g : Bool} (wish : d.repair.wish b = Fourteen.ext g b) :
    ¬slotInside d b := by
  have order : growingTo c b ∨ extending c b := by
    by_contra! h
    obtain ⟨q,rfl⟩ := act.on live.1
    rw [put_repair] at wish
    have raw : wishStep c b = Fourteen.ext g b :=
      ((Control.assembled c (change c)).other_bid b (Fourteen.ext g b)
        (by cases g <;> simp [Fourteen.ext]) (by cases g <;> simp [Fourteen.ext])).mp wish
    rw [wishStep,ite_eq_right h.1,ite_eq_right h.2] at raw
    cases g <;> simp only [Fourteen.ext,Bool.false_eq_true,ite_false,ite_true] at raw
    all_goals split_ifs at raw
  have fact : c.center.2.core.val.age.val ≤ Gap15.stopAt s ∧
      (c.center.2.kind.extension b ∨
        (c.center.2.core.val.addr.val = endAddr s b ∧ c.center.2.kind = .member)) := by
    rcases order with h|h
    · exact ⟨h.2.1,h.2.2.2.2.1.imp_left And.left⟩
    exact ⟨h.2.1.2.trans wide.retrieved,h.2.2.2.1.imp_left And.left⟩
  have was : c.center.2.kind.live := by
    rcases fact.2 with (h|h)|⟨_,h⟩ <;> rw [h] <;> simp [Kind.live]
  have keep : change c = proceed c d.death := by
    rcases (act.survivor was live).2 with ⟨_,k⟩|⟨e,_⟩
    · exact k
    have k : c.center.2.core.val.age.val = s.U-1 := e.1
    have := (stopRoom _ fact.1).2
    omega
  rintro ⟨mem,inner⟩
  have cm : c.center.2.kind = .member := by rw [act.kind,keep] at mem; exact mem
  have addr : d.core.val.addr = c.center.2.core.val.addr := by
    have h := congrArg Head.addr (act.head live.1)
    rw [keep] at h
    exact h
  have out := fact.2.resolve_left (by rw [cm]; simp [Kind.extension])
  apply inner
  have legal : Twelve.legal d.core.val.toHead := d.core.property
  have e : innerAddr s d.core.val.addr.val := by simpa [Twelve.legal,show d.core.val.kind = .member from mem] using legal
  unfold endCell index
  rw [Int.emod_eq_of_lt e.1 e.2,addr]
  exact out.1

def badge (v : D s) (i : Bool) (m : Option Bool) :=
  match m with
  | none => slotInside v (!i)
  | some g => ¬slotInside v (!i) ∧
    v.core.val.age.val ≤ Gap15.stopAt s ∧
    (if g then Gap15.growAt s < v.core.val.age.val else v.core.val.age.val ≤ s.compute)

theorem badgeOf {v : D s} {m : Option Bool} (wide : Gap15.funded s)
    (act : Follows c v) (live : v.kind.live) {k : Ten.Input (S s)}
    (side : (k.side i).2 = v) (b : bill k i m) : badge v i m := by
  subst v
  cases m with
  | none =>
    have a : Seventeen.offer (read k) i := b
    exact ⟨a.1.1,fun e => a.1.2.1 (.inl ⟨a.1.1,e⟩)⟩
  | some g =>
    have a : extRequest k i g := b
    refine ⟨edgeWish wide act live a.2.2.2.1,?_⟩
    have t := a.2.1
    cases g
    · have l : (k.side i).2.core.val.age.val ≤ s.compute := t.2
      exact ⟨l.trans wide.retrieved,l⟩
    exact ⟨t.2.1,t.1⟩

end Traverse

end
end Gacs.Paper.Frontier
