module

public import Gacs.Paper.Time19.PressureFromMax

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)

variable {g : Goal} {e : Round g}
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}

theorem MaxCount.later (h : MaxCount e c k u) (seed : Seeded) (ok : Ordered e c b)
    (before : u ≤ b) (reach : datedAge e c k u < datedAge e c k b) :
    sizeAt e c k b = 5*e.j.s.Q := by
  obtain ⟨f,actual⟩ := common_proof seed g e c b ok.cap ok.clear
  have book := uniformRecord seed g e c b ok.cap ok.clear f actual
  have core := ok.clear.stay seed ok.cap h.read.1 before le_rfl
  obtain ⟨q,hi,old,age⟩ := witnessed seed ok.cap ok.clear core h.mid _ reach
  have next : sizeAt e c k q = 5*e.j.s.Q := by
    change datedAge e c k q = datedAge e c k u + 1 at age
    have test : datedAge e c k u+2 = (stamp (col e.j c k.val u).core.val).gate := by
      rw [h.read.raw seed (ok.before before)]
      exact h.read.2
    rw [sizeAt,book.width hi old,age,Stamp.series,←book u before k h.read.1,
      Stamp.later,ite_eq_left test,Stamp.width_roll]
    exact (actual u before k h.read).trans h.width
  exact le_antisymm (Nat.le_of_lt_succ (col e.j c k.val b).core.val.size.isLt)
    (next.ge.trans (centerMonotone seed ok.cap ok.clear book h.mid old hi))

theorem MaxCount.sameEnds (h : MaxCount e c k u) (seed : Seeded) (ok : Ordered e c b)
    (before : u ≤ b) (i : Address e.j.s) :
    ∀ r, limitAt e c i b r = germEnd e.j.s r := by
  obtain ⟨old,last⟩ := everyPitch seed g e c u (ok.before before) k h i
  have st := ok.clear.stay seed ok.cap old before le_rfl
  intro r
  have move := (endpointTrace seed g e c b ok.cap ok.clear b le_rfl i st r).2 u before old
  rw [last] at move
  have limit := ((col e.j c i.val b).ends r).property
  rw [Set.mem_Ico] at limit
  have equal : ((installed g).lev e.j.n).Q = e.j.s.Q := rfl
  unfold limitAt at move ⊢
  cases r <;> simp [further,germEnd] at move ⊢ <;> omega

/-- After the count of the full width every cell which has passed that age shows it. -/
theorem MaxCount.wide (h : MaxCount e c k u) (seed : Seeded) (ok : Ordered e c b) (before : u ≤ b)
    (st : stands e c i b) (large : datedAge e c k u < datedAge e c i b) : sizeAt e c i b = 5*e.j.s.Q := by
  obtain ⟨z,label,core,high,_⟩ := centerAge seed ok.cap ok.clear (ok.paired _ le_rfl) st
  obtain rfl : z = k := Subtype.ext (label.trans h.mid.symm)
  obtain ⟨q,hi,prior,eq⟩ := witnessed seed ok.cap ok.clear core label _ high
  have moved := large.trans_eq eq.symm
  have start := le_of_not_gt (fun early => moved.not_ge
    (agesForward seed (before.trans ok.cap) (ok.clear.earlier before) prior early.le))
  have next := h.later seed (ok.before hi) start moved
  obtain ⟨f,book⟩ := ok.rules
  rw [sizeAt,book.width hi prior,eq,←book.width le_rfl st] at next
  exact next

theorem stillMax : StillMax := by
  intro seed g e c b ok k u before h i grows
  have old := (everyPitch seed g e c u (ok.before before) k h i).1
  have st := ok.clear.stay seed ok.cap old before le_rfl
  refine ⟨?_,h.sameEnds seed ok before i⟩
  have large : datedAge e c k u < datedAge e c i b := by
    by_contra! small
    have dull := h.toCounting.sameGate seed ok before old small
    exact dull.2.not_ge ((st.ready seed ok.clear ok.cap le_rfl).beyond grows)
  exact h.wide seed ok before st large

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
