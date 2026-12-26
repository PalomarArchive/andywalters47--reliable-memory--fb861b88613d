module

public import Gacs.Paper.Uniform.LiveRibbonSpread

/-! §§18.5,19.11. Transport an actual pair of spread bands.
The second transfer, whether direct or via the end buffer,
does not clobber the low band moved by the first. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Repair
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}

variable {f : ℕ → Act} {u : Bool} {j₀ j₁ n₀ n₁ n₂ n₃ : ℕ} {ok : ℕ → Prop}


def cross (s : Level) (a b c z : ℕ) (u : Bool) : Copy :=
  ⟨lane (Slot.box a u) c,lane (Slot.box b u) z,Live.span s⟩

structure FromTo (s : Level) (a b c z : ℕ) : Prop where
  start : a < 29
  stop : b < 29
  different : a ≠ b
  left : enough s c
  right : enough s z

theorem FromTo.ready (ab : FromTo s.next a b c z) (e : Bool) :
    LocalCopy.Ready s (cross s.next a b c z e) := by
  have pos := ab.start
  have lim := ab.stop
  have l : Slot.box a e < 58 := by unfold Slot.box;cases e <;> simp <;> omega
  have r : Slot.box b e < 58 := by unfold Slot.box;cases e <;> simp <;> omega
  have opp : (lane (Slot.box a e) c).place ≠ (lane (Slot.box b e) z).place := by
    simp [lane,Mail.equality,ab.different]
  exact ⟨⟨slim ab.left,slim ab.right,Or.inl rfl,spanPos s.next,
    ⟨show Slot.box a e < 60 by omega,show Slot.box b e < 60 by omega,opp⟩⟩,
    Fabric.three_windows _,fun h => l.ne (Place.bank.inj h),fun h => r.ne (Place.bank.inj h)⟩

variable {y : Wave.Triple s}

theorem splitPair (run : Interval v y n (40*s.next.Q)
    (transferPair s.next a b c z (Live.span s.next))) :
    Interval v y n (20*s.next.Q) ((cross s.next a b c z false).run s.next) ∧
    Interval v y (n+20*s.next.Q) (20*s.next.Q) ((cross s.next a b c z true).run s.next) := by
  refine ⟨run.slice 0 _ _ (by omega) ?_,run.slice _ _ _ (by omega) ?_⟩
  · intro t e
    simp only [transferPair,Nat.zero_add,decide_eq_false e.not_ge,Nat.mod_eq_of_lt e]
    rfl
  intro t e
  have u : (20*s.next.Q+t)%(20*s.next.Q) = t := by
    rw [Nat.add_comm,Nat.add_mod_right,Nat.mod_eq_of_lt e]
  simp only [transferPair,decide_eq_true (Nat.le_add_right _ t),u]
  rfl

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

variable (g : FromTo s.next a b c z)
    (run : Interval v y n (20*s.next.Q) ((cross s.next a b c z u).run s.next))
include g run

theorem movedRest :
    HeldOn v d x n (n+20*s.next.Q) (fun k => u = false → k ≠ b) := by
  have f := g.ready u
  constructor
  · intro q
    unfold field LocalCopy.packed
    apply congrArg (Fabric.gather s.next)
    funext j
    let w := unitAt (s:=s) j.val
    have eq := LocalCopy.apart h reads md cd.inner room run f (trueColumn q j)
      (L:=.stack s.next.P) rfl (k:=w.val) (show w.val < s.next.P from w.isLt)
      (by simp [buffer]) (.inl (by simp [cross,lane]))
    unfold LocalCopy.word oldWord at eq
    rw [part_piece _ w,part_piece _ w] at eq
    exact eq
  intro k l e z₀ r
  apply congrArg (Fabric.gather s.next)
  funext j
  have clean : Place.bank (low k) ≠ (cross s.next a b c z u).dst.place := by
    cases u <;> simp [low,cross,lane,Mail.equality] at e ⊢
    exact e
  exact LocalCopy.apart h reads md cd.inner room run f (subcolumn r j) (lowerAvailable _ l)
    (k:=0) (by change 0 < 1;decide) (free l) (.inl clean)

omit run in
theorem movedLow (run : Interval v y n (20*s.next.Q) ((cross s.next a b c z false).run s.next)) :
    tray v d x (n+20*s.next.Q) b z = tray v d x n a c := by
  apply congrArg (Fabric.gather s.next)
  funext j
  have eq := LocalCopy.copied h reads md cd.inner room run (g.ready false) j.val j.isLt
  exact (tray_slice _ _ _ _ _ _ _).symm.trans (eq.trans (tray_slice _ _ _ _ _ _ _))

omit run in
theorem moving (run : Interval v y n (40*s.next.Q)
    (transferPair s.next a b c z (Live.span s.next))) :
    HeldOn v d x n (n+40*s.next.Q) (fun k => k ≠ b) ∧
    tray v d x (n+40*s.next.Q) b z = tray v d x n a c := by
  obtain ⟨l,r⟩ := splitPair run
  rw [show n+40*s.next.Q=n+20*s.next.Q+20*s.next.Q by omega]
  have front := movedRest h reads md cd room g l
  have after := movedRest h reads md cd room g r
  exact ⟨(front.limit (fun _ _ y _ => y)).next (after.limit (fun _ _ _ e => by cases e)),
    (after.lanes _ g.stop (by simp) _ g.right).trans (movedLow h reads md cd room g l)⟩


end
end Gacs.Paper.Uniform.Live.Systematic.Repair
