module

public import Gacs.Paper.S17.FirstDirection

/-! 17.2 → candidate handover. Derive alignment at every intermediate time by following genuine earlier members. Test only first end addresses and any unpaired survivor. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ}
namespace Window
variable (z : Window p d)

/-- Among all wrong addresses seen at one observation, choose the
one with earliest first entry. Its issuing neighbor must already
have been present strictly earlier, and must also be wrong now.
The minimum exists because this is a finite colony, even though
physical switch dates are real. -/
theorem placed_through (reserve : Gap15.funded z.j.s)
    (removed : z.removed) (age : z.youngThrough) (one : z.singleLife) (origin : z.firstAddress)
    (old : z.edgeRead) (grants : z.grantRead) (past : z.recoveryPast) :
    z.addressesThrough := by
  intro i iq v l e m
  by_contra no
  let set := (Finset.range z.j.s.Q).filter (fun k => z.here k v ∧ z.idAt k v ≠ k)
  have mem (k : ℕ) : k ∈ set ↔ k < z.j.s.Q ∧ z.here k v ∧ z.idAt k v ≠ k := by
    simp only [set,Finset.mem_filter,Finset.mem_range]
  have inside {k} (h : k ∈ set) : ¬z.survivesAt k := by
    obtain ⟨q,_,wrong⟩ := (mem k).mp h
    exact fun a => wrong (z.old_placed reserve old one origin past q a l e)
  have all : ∀ k, ∃ u, k ∈ set → u ≤ v ∧ z.begins k u := by
    intro k
    by_cases h : k ∈ set
    · obtain ⟨u,y⟩ := z.entry_before removed (inside h) l ((mem k).mp h).2.1
      exact ⟨u,fun _ => y⟩
    exact ⟨z.a,fun h₀ => (h h₀).elim⟩
  choose date enter using all
  obtain ⟨k,ks,first⟩ := Finset.exists_min_image set date ⟨i,(mem i).mpr ⟨iq,m,no⟩⟩
  obtain ⟨uv,en⟩ := enter k ks
  obtain ⟨_,j,jq,live,step,u,a,b,early⟩ := z.receipt reserve age origin grants past
    (inside ks) en uv e
  have js := (mem j).mpr ⟨jq,live,mt step ((mem k).mp ks).2.2⟩
  exact (enter j js).2.old u a (b.trans_le (first j js)) early

/-- The isolated old endpoint, if one exists, is the only old
piece with no prior edge of its own. Initial addresses are
inspected only at the two physical ends. All later coverage,
retention and placement follow on the stated writer histories. -/
theorem from_ends (reserve : Gap15.funded z.j.s)
    (removed : z.removed) (edges : z.oldEdges)
    (age : z.youngThrough) (one : z.singleLife) (origin : z.firstAddress)
    (src : z.sourceCheck) (port : z.portCheck) (free : z.freeCheck) (strip : z.stripCheck)
    (old : z.edgeRead) (grants : z.grantRead) (meet : z.shoulderCheck)
    (elapsed : z.recoveryElapsed) (deadline : z.recoveryDeadline)
    (past : z.recoveryPast) (guard₀ : z.recoveryView) (period : z.recoveryPeriod)
    (ahead : TailClean z.j.s z.j.L z.j.h z.e.left z.joinedBy) :
    ∃ v, z.e.old < v ∧ v ≤ z.e.now ∧ candidate z.j.r z.j.h z.e.left v := by
  have start : z.a ≤ z.readyBy := le_self_add.trans (z.ordinary_budget.trans le_self_add)
  have base : z.shoulder := fun _ iq out => z.standing old one iq out le_rfl start
  exact z.repaired reserve removed edges age
    (z.hold reserve removed age one origin old grants past)
    (z.placed_through reserve removed age one origin old grants past)
    base src port free strip old grants meet elapsed deadline past guard₀ period ahead

end Window
end
end Gacs.Paper.Frontier
