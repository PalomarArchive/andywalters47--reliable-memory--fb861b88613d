module

public import Gacs.Paper.S19.Stamp

/-! §19.5 → §20.2. An occupied pair keeps its original packet in scope until its second switch, including a switch to vacancy. -/

@[expose] public section

namespace Gacs.Paper.Nineteen
open MeasureTheory Eleven SelfOrg Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L A : Layer} (r : Reader s L A) (h : History ℤ L.S) (x : ℤ)

variable {r h x} {u w v : Time}

/-- At any present candidate, even without a guard, its
proposed core passed conflict and damage validation. -/
theorem from_now (d : discrete h) (stamp : candidate r h x v)
    (present : A.L.present (decoded r h x v)) :
    decoded r h x v = fromRow r h x v := by
  obtain ⟨z,k,_,f⟩ := actual r h d present
  have e := le_antisymm k.1 (le_of_not_gt fun p => k.2.2.2 _ p le_rfl stamp)
  rwa [e] at f

/-- Repeated young rows do not overwrite a prior packet. A
present interval extending to another structural observation
retains the original record as a possible choice, even at the
two-period deadline itself. -/
theorem covers_end (d : discrete h) (start : captures r h x u)
    (order : u ≤ v) (bound : v ≤ u+2*s.next.high)
    (seen : ∀ t ∈ Set.Ico u v, A.L.present (decoded r h x t))
    (stamp : candidate r h x v) : supported r h x u v := by
  refine ⟨start,order,bound,?_⟩
  intro t q
  rcases q.2.eq_or_lt with p|p
  · subst t
    have pos : 0 < (lookback s:Time) := by
      have scale := (stages s).1
      have size : 0 < s.Q := by omega
      have up := (scales_pos s.plan.large s.n).2.2
      unfold lookback
      positivity
    exact ⟨v,order,le_rfl,lt_add_of_pos_right _ pos,stamp⟩
  obtain ⟨z,read,_,_⟩ := actual r h d (seen _ ⟨q.1,p⟩)
  rcases le_total u z with a|a
  · exact ⟨z,a,read.1,read.2.1,read.2.2.1⟩
  exact ⟨u,le_rfl,q.1,read.2.1.trans_le (add_le_add_left a _),start.1⟩

/-- Even a vacancy-valued second switch with a full terminal
candidate needs an actual new capture. Neither failure of a
transient packet nor expiry of an older cache can cause it. -/
theorem capture_end (d : discrete h) (start : captures r h x u)
    (order : u < v) (bound : v ≤ u+2*s.next.high)
    (present : A.L.present (decoded r h x u))
    (same : ∀ t ∈ Set.Ico u v, decoded r h x t = decoded r h x u)
    (diff : decoded r h x v ≠ decoded r h x u)
    (safe : ¬marked s L h x v ∧ unobstructed r h x v)
    (stamp : candidate r h x v) : captures r h x v := by
  have on : ∀ t ∈ Set.Ico u v, A.L.present (decoded r h x t) :=
    fun t g => (same t g).symm ▸ present
  have c := covers_end d start order.le bound on stamp
  have nonempty : (commits r h x v).Nonempty := by
    obtain ⟨i,k⟩ := grid_candidate r h x d start.1
    exact ⟨i,(in_commits ..).mpr (k ▸ c)⟩
  let z := ((commits r h x v).max' nonempty : Time)
  have picked : currentWord r h x z v := last_capture d nonempty
  have uz : u ≤ z := le_of_not_gt (fun a => picked.2 _ a c)
  rcases picked.1.2.1.eq_or_lt with e|e
  · exact e ▸ picked.1.1
  have old : z ∈ Set.Ico u v := ⟨uz,e⟩
  obtain ⟨w,_,a,b,g⟩ := c.2.2.2 v ⟨order.le,le_rfl⟩
  have current : last r h x v v :=
    ⟨le_rfl,b.trans_le (add_le_add_left a _),stamp,fun _ p q _ => p.not_ge q⟩
  apply False.elim
  apply diff
  exact (at_last r h d current safe.1 safe.2).trans
    ((retained_at d picked).trans ((raw_at r h d picked.1.1).symm.trans
    ((from_now d picked.1.1.1 (on _ old)).symm.trans (same _ old))))

/-- The observed low endpoint and the old-side expiry test
locate a genuinely late full member row inside the interval. -/
theorem late_between (d : discrete h) (start : captures r h x u)
    (order : u < v) (bound : v ≤ u+2*s.next.high)
    (present : A.L.present (decoded r h x u))
    (same : ∀ t ∈ Set.Ico u v, decoded r h x t = decoded r h x u)
    (diff : decoded r h x v ≠ decoded r h x u)
    (safe : ¬marked s L h x v ∧ unobstructed r h x v)
    (stamp : candidate r h x v)
    : ∃ b, u < b ∧ b < v ∧ v ≤ b+s.next.high ∧
       candidate r h x b ∧ members r h x b ∧ highRow r h x b := by
  have on : ∀ t ∈ Set.Ico u v, A.L.present (decoded r h x t) :=
    fun t g => (same t g).symm ▸ present
  exact another_capture d start (capture_end d start order bound present same diff safe stamp)
    order (covers_end d start order.le bound on stamp).2.2.2

end
end Gacs.Paper.Nineteen
