module

public import Gacs.Paper.Gap15.RimCold

/-! §16.4. Freeze messages enter a full colony only through a member or one of its two direct neighbors, including across a split. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

variable {side : Bool}
theorem rim_source (row : Nineteen.cohort j.r j.h o t) (l : k < j.s.Q)
    (previous : ∀ x, j.rim o x → resident j.r j.h o ⟨x,t⟩ →
        ¬shortPin side n (headAt j.r j.h ⟨x,t⟩).frozen) :
    let i := j.inputAt (Nineteen.place j.s o k) t
    Thirteen.paired (rows (Control.pulseRead i)) side →
      ¬shortPin side n ((Control.pulseRead i).side side).frozen := by
  intro i link
  let z := Nineteen.place j.s o k
  let y := Ten.shift z side j.M.B
  have adj : (j.inputAt z t).adjacent side = true := link.1
  have seen : (i.side side).2 = j.data y t := (nearby adj).2
  have read : (Control.cells i).side side = headAt j.r j.h ⟨y,t⟩ :=
    congrArg (fun z => z.repair.toCell) seen
  have sib : siblings (headAt j.r j.h ⟨z,t⟩) ((Control.cells i).side side) side := link.2
  have loc : y = z + sign side * j.s.B := (site_eq (s:=j.s) z side).symm
  change ¬shortPin side n ((Control.cells i).side side).frozen
  rw [read]
  rcases j.cohort_port l row side with edge|inside
  · have work := sib.2.2.1.resolve_right (end_no_split edge)
    rw [read] at sib work
    exact previous _ (j.rim_side l side) (same_base (s:=j.s) (r:=j.r) (h:=j.h) (j:=⟨z,t⟩) (i:=⟨y,t⟩)
      (o:=o) (u:=side) (j.cohort_resident row l) work loc sib)
  exact previous _ (j.rim_side l side) inside.2.2

theorem rim_pins (safe : j.pitchGuard o a b)
    (whole : ∀ t ∈ Set.Icc a b, Nineteen.cohort j.r j.h o t)
    (ends : ∀ x t, j.rim o x → t ∈ Set.Icc a b → resident j.r j.h o ⟨x,t⟩ →
      (headAt j.r j.h ⟨x,t⟩).kind ≠ .member → (headAt j.r j.h ⟨x,t⟩).frozen.val = 0)
    (due : j.pinTime a n ≤ v) (hi : v ≤ b) (near : j.rim o x) (here : resident j.r j.h o ⟨x,v⟩) :
    ¬shortPin side n (headAt j.r j.h ⟨x,v⟩).frozen := by
  induction n generalizing v x with
  | zero => exact no_short _ _
  | succ n ih =>
    rw [next_pinTime] at due
    have av : a ≤ j.pinTime a n := le_self_add
    have iv : j.pinTime a n ≤ v := le_self_add.trans due
    by_cases mem : (headAt j.r j.h ⟨x,v⟩).kind = .member
    · obtain ⟨k,on,rfl⟩ := j.in_pitch here mem
      let y := Nineteen.place j.s o k
      have run : MemberRun j.A y (j.pinTime a n) v :=
        ⟨j.ground,iv,
          fun t q => ((whole t ⟨av.trans q.1,q.2.trans hi⟩).2 k on).2,
          fun t q => safe k on t ⟨av.trans q.1,q.2.trans hi⟩⟩
      refine j.fade_from (r:=side) (n:=n) run due (fun t g => ?_) (fun t g => ?_) (fun t g => ?_)
        (firm := by
          by_cases low : n+1 < Twelve.reach
          · exact .inl low
          have wide : 62 ≤ n := by change ¬n+1 < 63 at low; omega
          exact .inr fun u g => j.row_firm safe whole on
            ((j.pinTime_wide a wide).trans g.1) (g.2.trans hi))
      all_goals
        obtain ⟨l,h⟩ := g
        have q : t ∈ Set.Icc a b := ⟨av.trans l,h.trans hi⟩
      · exact j.row_quiet (side:=side) (whole _ q) on (safe _ on _ q)
      · exact j.rim_source (n:=n) (side:=side) (whole _ q) on
          (fun _ g r => ih l q.2 g r)
      exact ih l q.2 near (j.cohort_resident (whole _ q) on)
    have off := ends _ _ near ⟨av.trans iv,hi⟩ here mem
    intro p
    have sign := p.1
    cases side <;> simp [points,off] at sign


end Stage

end
end Gacs.Paper.Frontier

