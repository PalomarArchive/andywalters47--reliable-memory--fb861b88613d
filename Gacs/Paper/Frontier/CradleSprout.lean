module

public import Gacs.Paper.Frontier.CradleYoungGoal

/-! In the cone before membership, only a surviving previous germ can post a non-dormant order. Its copied age is bounded at that very switch. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {s : Level} {S D : Type} {A : Scene s S D}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j : Bool}
open SelfOrg Nineteen Control FirstHue
open scoped Control
variable {p : Design} {δ : ℝ} {r : Stage p δ} {k : ℕ}

variable {I : Ten.Input (Control.S s)} {d : Control.D s}

theorem kept (low : k+1 < s.U) (old : Young I.center.2 k)
    (live : I.center.2.kind.live) (m : Follows I d) : Young d (k+1) := by
  intro alive
  obtain ⟨g,young⟩ := old live
  have before : ¬ending I := by
    intro c
    have e : I.center.2.core.val.age.val = s.U-1 := c.1
    omega
  have head := m.head alive.1
  obtain ⟨_,a⟩ := (m.survivor live alive).2.resolve_right (fun e => before e.1)
  rw [a] at head
  have dur := age_limit (i:=I) (fun w => Kind.noConfusion (g.symm.trans w))
  exact ⟨(congrArg Head.kind head).trans g,(congrArg (fun x => x.age.val) head).le.trans
    (dur.trans (Nat.succ_le_succ young))⟩

def Permission (d : Control.D s) (b : Bool) (k : ℕ) :=
  d.repair.wish b = .latent ∨ d.repair.wish b = .germ ∧ d.core.val.age.val ≤ k

theorem posted (low : k+1 < s.U) (old : Young I.center.2 k)
    (on : I.center.2.kind ≠ .vac) (m : Follows I d) (alive : d.kind.live) (b : Bool) :
    Permission d b (k+1) := by
  have order : d.repair.wish b = .latent ∨
      d.repair.wish b = .germ ∧ I.center.2.kind.live := by
    have kinds : I.center.2.kind = .germ ∨ I.center.2.kind = .latent :=
      or_iff_not_imp_right.mpr fun a => (old ⟨on,a⟩).1
    obtain ⟨x,rfl⟩ := m.on alive.1
    rw [put_repair]
    simp only [Control.D.repair,Control.D.actor]
    split
    · exact .inl rfl
    change wishStep I b = .latent ∨ wishStep I b = .germ ∧ I.center.2.kind.live
    rw [Time19.Chase.Series.localWish kinds b]
    split
    · rename_i g
      have eq : I.center.2.kind = .germ := g.1
      exact .inr ⟨rfl,by rw [eq]; decide⟩
    exact .inl rfl
  exact order.imp_right fun e => ⟨e.1,(kept low old e.2 m alive).2⟩

theorem copied {e : Edit s} (lat : I.center.2.kind = .latent)
    (side : ∀ b, I.adjacent b = true → Permission (I.side b).2 (!b) k)
    (w : Wake I e) (alive : e.kind.live) :
    e.kind = .germ ∧ e.core.val.age.val ≤ k := by
  cases w with
  | start => exact ⟨rfl,Nat.zero_le _⟩
  | hold => exact False.elim (alive.2 lat)
  | gone => exact False.elim (alive.1 rfl)
  | member b q adj _ =>
    have e : (I.side b).2.repair.wish (!b) = .member := q.2.1
    rcases side b adj with h|⟨h,_⟩ <;> exact False.elim (Kind.noConfusion (h.symm.trans e))
  | expand b _ _ _ q adj _ _ =>
    rcases q with ⟨rfl,g⟩|⟨v,_,g⟩
    · have e : (I.side b).2.repair.wish (!b) = .germ := g.2.1
      rcases side b adj with h|⟨_,a⟩
      · exact False.elim (Kind.noConfusion (h.symm.trans e))
      exact ⟨rfl,a⟩
    have e : (I.side b).2.repair.wish (!b) = Fourteen.ext v (!b) := g.1.2.2.2.1
    rcases side b adj with h|⟨h,_⟩ <;> rw [h] at e <;> cases v <;> contradiction

end
end Gacs.Paper.Frontier.Cradle.Splice

