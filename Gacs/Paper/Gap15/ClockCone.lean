module

public import Gacs.Paper.Gap15.ClockRecess

/-! G · §16.4 → §20.2. A backward wait chain that starts sufficiently young and deep remains strictly inside the actual row. A same-age step decreases radius. An earlier-age step can increase radius only by one. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage.Solid
variable {p : Design} {δ : ℝ} {j : Stage p δ} {o : ℤ} {w : Time} {i : ℕ}


def clipped (j : Stage p δ) (o x : ℤ) (t : Time) :=
  resident j.r j.h o ⟨x,t⟩ ∧
    2*(age j.r j.h ⟨x,t⟩ 0 + radius j.r j.h ⟨x,t⟩ + 64) ≤ j.s.Q

theorem clipped.site (now : clipped j o x v) :
    ∃ k, recessed j.s Twelve.reach k ∧ x = Nineteen.place j.s o k := by
  let y := (headAt j.r j.h ⟨x,v⟩).addr.val
  have g : 2*(age j.r j.h ⟨x,v⟩ 0 + (y-(j.s.Q:ℤ)/2).natAbs + 64) ≤ j.s.Q := now.2
  have e : x = o+y*j.s.B := now.1.2.2
  refine ⟨y.toNat,?_,?_⟩
  · unfold recessed Twelve.reach delta; omega
  change x = o+↑y.toNat*j.s.B
  rw [Int.toNat_of_nonneg (by omega),e]

theorem clipped.change (now : clipped j o x v) (same : j.h x v = j.h x u) :
    clipped j o x u := by
  obtain ⟨head,_,ag,rad⟩ := j.data_eq same 0
  simpa only [clipped,resident,head,ag,rad] using now

theorem clipped.next {d : ℕ}
    (st : Seven.nextSwitch j.h x w v) (lag : v ≤ w+j.s.high)
    (early : w ≤ u) (prior : u < v) (date : v < u+j.s.high)
    (act : Control.Follows (j.inputAt x u) (j.data x v))
    (old : j.openWait x w v)
    (now : clipped j o x v)
    (own : clipped j o x w → j.bank a 0 d x w)
    (near : ∀ y, clipped j o y u → Timed j.r j.h a ⟨y,u⟩ 0 d) :
    j.bank a 0 d x v := by
  have eq := throughout j.ground.regular.right st early prior
  obtain ⟨head,count,ag,rad⟩ := j.data_eq eq 0
  have valid : eligible (headAt j.r j.h ⟨x,u⟩)
      (noSplitWait (Control.cells (j.inputAt x u))) := by
    rw [head]
    exact ⟨old.1,old.2.1,old.2.2.1.imp_right (fun p => p u early prior),old.2.2.2⟩
  obtain ⟨home,stay,kind⟩ := j.running_step 0 act valid now.1
  have dist := stay.trans rad
  have le : age j.r j.h ⟨x,u⟩ 0 ≤ age j.r j.h ⟨x,v⟩ 0 := by
    rcases kind with ⟨a,_⟩|⟨a,_⟩|⟨a,_⟩ <;> omega
  have bound := now.2
  have paid := own ((show clipped j o x u from ⟨home,by omega⟩).change eq)
  rcases kind with ⟨same,c⟩|⟨next,c⟩|⟨same,c,y,place,line⟩
  · exact Reserved.count paid rfl (same.trans ag) dist st.1.le lag (c.trans_eq count)
  · rw [ag] at next
    exact Reserved.tick paid rfl next dist st.1 lag (march_range _).1 c
      (fun _ => throughout j.ground.regular.right st)
  have path := near y ⟨place,by
    rcases line.2 with ⟨aa,bb⟩|⟨aa,bb⟩ <;> omega⟩
  apply Timed.blocked path _ prior.le date c
  unfold DelayLink at line ⊢
  rw [same,stay]
  exact line


end Stage.Solid

end
end Gacs.Paper.Frontier
