module

public import Gacs.Paper.Frontier.CallerBase

/-! §§19.7,20.2. The literal writer reads the current panel on all legal occupied outputs. This is a property of an actual transition including a possible repeated call at the same final age. No conditions on stored messages, clocks of the neighboring sites or the output of the processor. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}


/-- What the program of an upper cell reads. The center and the contacts are the actual ones; a side without contact
has lost its color. -/
def upper (P : Tower) (n : ℕ) (i : Ten.Input (P.floor (n+1)).S) : Sample :=
  ⟨P.lev n,P.slots n,⟨i.center,(Upper.tone i).side,i.adjacent⟩⟩

theorem toned {t : Level} {k : ℕ} (i : Ten.Input (Upper.Letter t k)) :
    (⟨i.center,(Upper.tone i).side,i.adjacent⟩ : Ten.Input (Upper.Letter t k)) = Upper.tone i := by
  unfold Upper.tone; split <;> rfl

theorem upper_clean {i : Ten.Input (P.floor (n+1)).S} (h : Ten.clean (P.floor (n+1)).L i) : Table.clean (upper P n i) :=
  Eq.mpr (congrArg (Ten.clean (Upper.alphabet (P.lev n).next (Upper.aux (P.lev n) (P.slots n)))) (toned i)) (Upper.tone_clean h)

theorem side_cases {t : Level} {k : ℕ} (i : Ten.Input (Upper.Letter t k)) (b : Bool) :
    ∃ c, (Upper.tone i).side b = Upper.dye c (i.side b) := by
  unfold Upper.tone; split
  · exact ⟨_,(Upper.dye_self _).symm⟩
  unfold Upper.stain
  dsimp only
  split
  · exact ⟨_,(Upper.dye_self _).symm⟩
  · exact ⟨_,rfl⟩

/-- A side as read is the actual letter up to its color. -/
theorem upper_side (i : Ten.Input (P.floor (n+1)).S) (b : Bool) :
    ∃ c, (upper P n i).data.side b = Upper.dye (s := P.lev (n+1)) (k := Upper.aux (P.lev n) (P.slots n)) c (i.side b) :=
  side_cases i b

theorem upper_kind (i : Ten.Input (P.floor (n+1)).S) (b : Bool) :
    ((upper P n i).data.side b).2.1.kind = (P.cell (n+1) (i.side b)).2.kind := Upper.tone_kind i b

/-- The guard shows every live neighbor, up to its color. -/
theorem upper_seen (i : Ten.Input (P.floor (n+1)).S) (b : Bool) (live : (P.cell (n+1) (i.side b)).2.kind.live) :
    ∃ c, (upper P n i).blur.data.side b = Upper.dye (s := P.lev (n+1)) (k := Upper.aux (P.lev n) (P.slots n)) c (i.side b) := by
  obtain ⟨c,e⟩ := upper_side i b
  have here : (((upper P n i).data.side b).2.1.kind).live := Eq.mpr (congrArg Twelve.Kind.live (upper_kind i b)) live
  exact ⟨c,(ite_eq_left here).trans e⟩

theorem upper_member (i : Ten.Input (P.floor (n+1)).S) (b : Bool) (live : (P.cell (n+1) (i.side b)).2.kind = .member) :
    ∃ c, (upper P n i).blur.data.side b = Upper.dye (s := P.lev (n+1)) (k := Upper.aux (P.lev n) (P.slots n)) c (i.side b) :=
  upper_seen i b (by rw [live]; exact ⟨by decide,by decide⟩)

/-- The paint does not touch the memory of a neighbor. -/
theorem upper_bank (i : Ten.Input (P.floor (n+1)).S) (b : Bool) :
    bank P (n+1) ((upper P n i).data.side b) = bank P (n+1) (i.side b) := by
  obtain ⟨c,e⟩ := upper_side i b
  exact (congrArg (bank P (n+1)) e).trans rfl

variable (same : P.program.rules = (machine v).rules Template.calls)
    {i : Ten.Input (P.floor (n+1)).S} {z : (P.floor (n+1)).S}
    (step : Ten.produced (P.floor (n+1)).L (P.floor (n+1)).Tr i z)
include same step

theorem upperRow : z.2 = Table.output (machine v) (upper P n i) := by
  have h : z.2 = Upper.tr (P.lev n) (P.slots n) P.program.rules (P.args n) (Upper.tone i) := step.2
  rw [same] at h
  exact h.trans (congrArg (Upper.tr (P.lev n) (P.slots n) ((machine v).rules Template.calls) (P.args n)) (toned i).symm)

/- A vacant input issues at most a latent letter. Therefore
a live output used by an actual program call has an old cell. -/
omit same in
theorem priorCell (live : (P.cell (n+1) z).2.kind.live) :
    (upper P n i).data.center.2.1.kind ≠ .vac := by
  let x := upper P n i
  have w := Control.with_result x.old x.old.center.2.result
  have k : (Control.put (Template.next x) x.old.center.2.result).kind = (P.cell (n+1) z).2.kind := by
    rw [Control.put_kind]
    have u : z.2 = Upper.tr (P.lev n) (P.slots n) P.program.rules (P.args n) (upper P n i).data :=
      Eq.trans (step.2 : z.2 = Upper.tr (P.lev n) (P.slots n) P.program.rules (P.args n) (Upper.tone i))
        (congrArg (Upper.tr (P.lev n) (P.slots n) P.program.rules (P.args n)) (toned i).symm)
    exact ((congrArg (fun d : Upper.Output (P.lev n) (P.slots n) => d.1.kind) u).trans
      (Upper.kind _ _ _ _ (upper P n i).data)).symm
  intro empty
  exact live.2 (k.symm.trans (w.fresh empty (k.trans_ne live.1)).1)

theorem upperVote (present : (P.cell (n+1) z).2.kind ≠ .vac) :
    carried P (n+1) i.center z := by
  have e := upperRow same step
  have b : (Table.output (machine v) (upper P n i)).1.kind ≠ .vac := by
    rw [←e]
    exact present
  unfold carried
  change z.2.1.result = _
  rw [e]
  exact literal v _ (upper_clean step.1) b

omit step in
theorem wrote {i : Ten.Input (P.floor n).S} {z : (P.floor n).S}
    (act : Ten.produced (P.floor n).L (P.floor n).Tr i z)
    (present : (P.cell n z).2.kind ≠ .vac) : carried P n i.center z := by
  cases n with
  | zero => exact baseVote act
  | succ n => exact upperVote same act present


end
end Gacs.Paper.Frontier.Caller

