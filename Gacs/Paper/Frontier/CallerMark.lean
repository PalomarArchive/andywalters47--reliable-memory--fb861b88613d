module

public import Gacs.Paper.Frontier.CallerCapture

/-! §10.16 → §20.2. To rule out a duplicate it suffices to control the encoded upper tick on continued occupancy, or the prior death mark on erasure. A vacancy header with true Rand takes the reader's idle fallback. That fallback also clears the death mark. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}


set_option maxRecDepth 3200
def Changed (x z : Control.D s) :=
  (z.kind = .vac → x.death.dying = true) ∧ (z.kind ≠ .vac → z.tick = !x.tick)

theorem event (s : Level) (a : Upper.Sizes) (P : Nine.Rules) (F : Nine.Params)
    (i : Ten.Input (Upper.Raw s a)) (on : i.center.2.1.kind ≠ .vac) :
    Changed i.center.2.1 (Upper.rule a P F i).1 := by
  rw [Upper.rule_head]
  unfold Changed
  rw [Control.put_kind,Control.put_tick]
  exact ⟨fun e => (Control.licensed _ on e).2.1,fun l => Control.toggle _ l⟩

theorem vacancy (s : Level) (a : Upper.Sizes) (z : Upper.Raw s a)
    (gone : z.2.1.kind = .vac) :
    (LetterRead.raw s a (Desk.narrow z) (Upper.project s a z.2).2).2.1.death.dying = false := by
  rw [LetterRead.raw,LetterRead.combine,LetterRead.base,LetterRead.control,
    LetterRead.read,dite_eq_left gone]
  split <;> rfl

theorem changedRaw (s : Level) (a : Upper.Sizes) (x z : Upper.Raw s a)
    (mark : Changed x.2.1 z.2.1) :
    ¬((LetterRead.raw s a (Desk.narrow z) (Upper.project s a z.2).2).2.1.tick = x.2.1.tick ∧
      (LetterRead.raw s a (Desk.narrow z) (Upper.project s a z.2).2).2.1.death.dying = x.2.1.death.dying) := by
  rintro ⟨same,out⟩
  by_cases gone : z.2.1.kind = .vac
  · have e := vacancy s a z gone
    rw [out,mark.1 gone] at e
    exact Bool.noConfusion e
  rw [LetterRead.restored z (fun g => (gone g).elim)] at same
  exact (Bool.not_eq_self _).mp ((mark.2 gone).symm.trans same)

theorem stain_tick {l : Level} {k : ℕ} (c : Bool) (y : Upper.Letter l k) : (Upper.stain c y).2.1.tick = y.2.1.tick := by
  unfold Upper.stain; split <;> rfl

theorem stain_dying {l : Level} {k : ℕ} (c : Bool) (y : Upper.Letter l k) :
    (Upper.stain c y).2.1.death.dying = y.2.1.death.dying := by
  unfold Upper.stain; split <;> rfl

/-- The same for the letter in any paint: the two fields do not show the color. -/
theorem paintedRaw (s : Level) (a : Upper.Sizes) (x z : Upper.Raw s a) (mark : Changed x.2.1 z.2.1)
    (y : Upper.Raw s a) (word : y = LetterRead.raw s a (Desk.narrow z) (Upper.project s a z.2).2)
    (c : Bool) (same : Upper.stain c y = x) : False := by
  have t : y.2.1.tick = x.2.1.tick := (stain_tick c y).symm.trans (congrArg (fun q : Upper.Raw s a => q.2.1.tick) same)
  have d : y.2.1.death.dying = x.2.1.death.dying :=
    (stain_dying c y).symm.trans (congrArg (fun q : Upper.Raw s a => q.2.1.death.dying) same)
  have no := changedRaw s a x z mark
  rw [← word] at no
  exact no ⟨t,d⟩

open Live.Parity Parity.Height
theorem different {r : ℕ} (ok : Scale P.plan r) (room : Ribbon.Room (P.lev n) r)
    (w : Block (P.floor n).S (P.lev n).Q) (x z : (P.floor (n+1)).S)
    (mark : Changed x.2.1 z.2.1) (holds : Covered ok w z) :
    content (Ribbon.wires P n ok room).reader.tracks w ≠ x := by
  have eq := letter_close (Ribbon.wires P n ok room).reader.tracks
    (g:=fun _ => Ribbon.emptyPacket (P.lev n) r) (close ok w z holds) (Ribbon.dummy ok w)
  have word : letter (Ribbon.wires P n ok room).reader.tracks w =
      LetterRead.raw (P.lev n) (P.slots n) (Desk.narrow z) (Upper.project (P.lev n) (P.slots n) z.2).2 := by
    rw [eq,Ribbon.pack_eq]
    erw [Ribbon.recover room z]
    rw [WidthZero.unique (s:=P.lev n) (Upper.project (P.lev n) (P.slots n) z.2).2]
    rfl
  exact fun same => paintedRaw (P.lev n) (P.slots n) x z mark _ word _ same


end
end Gacs.Paper.Frontier.Caller

