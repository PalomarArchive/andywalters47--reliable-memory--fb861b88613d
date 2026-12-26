module

public import Gacs.Paper.S19.Candidate

/-! §19.5 → §20.2. Separate the current full member row from the committed packet of the same work period. -/

@[expose] public section

namespace Gacs.Paper.Nineteen
open MeasureTheory Eleven SelfOrg Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L A : Layer} (r : Reader s L A) (h : History ℤ L.S) (x : ℤ)

/-- The first complete post-Finish row may have its last reset at
either edge. A middle pitch leaves room for the two clock lanes
and their initial observations. -/
def lowRow (v : Time) :=
  4*(stateRow r h x v (s.Q/2)).age.val ≤ 3*s.Q

def highRow (v : Time) :=
  4*s.U ≤ 4*(stateRow r h x v (s.Q/2)).age.val + 3*s.Q

/-- Entry into a period with no surviving predecessor. A predecessor
expiring exactly at v is counted on the earlier side of the cut. -/
def vacantBefore (v : Time) :=
  ¬∃ z, z < v ∧ v ≤ z+lookback s ∧ candidate r h x z

/-- Require the two physical observation dwells of §14.18
before using the word. A genuinely occupied initial row can
be read at t = 0. A dormant start has to pay both dwells. -/
def settled (v : Time) :=
  ∀ t, t ≤ v → v ≤ t+2*s.high → members r h x t ∧ lowRow r h x t

/-- Long enough for every old Healing load and mark of an undisturbed
full row to clear, capped by the colony width so that it always
fits in the low band. Negligible against one work period. -/
def settleDwells (s : Level) : ℕ := min 900000000000 s.Q

def settleSpan (s : Level) : Time := (settleDwells s:Time)*s.high

theorem settle_two (s : Level) : 2 ≤ settleDwells s := by
  have := (Twelve.stages s).1
  unfold settleDwells
  omega

theorem settle_width (s : Level) : settleDwells s ≤ s.Q := min_le_right _ _

theorem settle_cap (s : Level) : settleSpan s ≤ 900000000000*s.high :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left _ _) zero_le

/-- On every actual colony the cap is the whole clearing time. -/
theorem settle_full (s : Level) (wide : 900000000000 ≤ s.Q) :
    settleSpan s = 900000000000*s.high := by
  rw [settleSpan,settleDwells,min_eq_left wide]
  norm_num

/-- A row settled for the whole clearing time, not just two dwells. -/
def patient (v : Time) :=
  ∀ t, t ≤ v → v ≤ t+settleSpan s → members r h x t ∧ lowRow r h x t

/-- An actual empty structural lookback starts a new cohort.
The other permissible start is a complete old row close to
the cut. Only the evidence of a previous period uses one H*.
Expiry of a structural reading still uses two QH. -/
def anchor (z : Time) :=
  vacantBefore r h x z ∨ (members r h x z ∧ highRow r h x z)

/-- Capture the first settled row after entry or an observed
cut. The header, parity and payload all come from this row. -/
def captures (v : Time) :=
  candidate r h x v ∧ settled r h x v ∧
    ∃ z, z ≤ v ∧ v ≤ z+s.next.high ∧ candidate r h x z ∧ anchor r h x z ∧
      (∀ t, z ≤ t → t < v → candidate r h x t → ¬patient r h x t) ∧ patient r h x v

/-- Keep the printed two-Q occupancy test continuously. No memory
of a word can survive an empty structural observation interval. -/
def linkedDates (u v : Time) :=
  ∀ t ∈ Set.Icc u v, ∃ z, u ≤ z ∧ z ≤ t ∧ t < z+lookback s ∧ candidate r h x z

/-- A §10.16 centered pair occupies at most two upper periods.
A capture cannot be retained for longer than that interval at
the latest structural candidate. -/
def supported (u v : Time) :=
  captures r h x u ∧ u ≤ v ∧ v ≤ u+2*s.next.high ∧ linkedDates r h x u v

def commits (v : Time) :=
  (Finset.range (⌊v⌋₊+1)).filter fun j : ℕ => supported r h x (j:Time) v

def currentWord (u v : Time) :=
  supported r h x u v ∧ ∀ w, u < w → ¬supported r h x w v

/-- The deterministic old-state part of the decoder can use its own
past. The damage marker and conflict deletion are separate. -/
def retained (v : Time) :=
  if p : (commits r h x v).Nonempty then
    content r.tracks (block s L h x ((commits r h x v).max' p))
  else A.L.vacancy.vac

theorem in_commits {j : ℕ} {v : Time} :
    j ∈ commits r h x v ↔ supported r h x (j:Time) v := by
  rw [commits,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff,Nat.le_floor_iff zero_le]
  exact ⟨And.right,fun h => ⟨h.2.1,h⟩⟩

variable {r h x} {u v w : Time}

theorem patient.settled (q : patient r h x v) : settled r h x v := fun t a b =>
  q t a (b.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast settle_two s) zero_le) _))

theorem captures.patient (c : captures r h x v) : patient r h x v := by
  obtain ⟨_,_,_,_,_,_,_,_,q⟩ := c
  exact q

/-- No reliance on positive initial time or an earlier switch. -/
theorem captures.self (c : captures r h x v) : currentWord r h x v v := by
  have p : 0 < (lookback s:Time) := by
    have z := (stages s).1
    have q : 0 < s.Q := by omega
    have l := (scales_pos s.plan.large s.n).2.2
    unfold lookback
    positivity
  refine ⟨⟨c,le_rfl,le_self_add,?_⟩,fun _ h bad => h.not_ge bad.2.1⟩
  exact fun t k => ⟨v,le_rfl,k.1,k.2.trans_lt (lt_add_of_pos_right _ p),c.1⟩

theorem settled.now (q : settled r h x v) :
    members r h x v ∧ lowRow r h x v := q v le_rfl le_self_add

theorem initial_capture (c : candidate r h x 0) (m : members r h x 0)
    (low : lowRow r h x 0) : captures r h x 0 := by
  have q : patient r h x 0 := by
    intro t h _
    rw [le_antisymm h zero_le]
    exact ⟨m,low⟩
  refine ⟨c,q.settled,0,le_rfl,le_self_add,c,Or.inl ?_,?_,q⟩
  · exact fun ⟨_,e,_⟩ => e.not_ge zero_le
  exact fun _ l e => (e.not_ge l).elim

/-- The two midpoint bands cannot overlap. -/
theorem lowRow.not_high (l : lowRow r h x v) : ¬highRow r h x v := by
  unfold lowRow at l
  unfold highRow Level.U
  have := (stages s).1
  omega

theorem last_capture (d : discrete h) (p : (commits r h x v).Nonempty) :
    currentWord r h x ((commits r h x v).max' p) v := by
  refine ⟨(in_commits ..).mp (Finset.max'_mem _ _),?_⟩
  intro z l q
  obtain ⟨j,rfl⟩ := grid_candidate r h x d q.1.1
  exact l.not_ge (Nat.cast_le.mpr (Finset.le_max' _ _ ((in_commits ..).mpr q)))

theorem currentWord.unique (a : currentWord r h x u v) (b : currentWord r h x w v) :
    u = w :=
  le_antisymm (le_of_not_gt fun g => b.2 _ g a.1)
    (le_of_not_gt fun g => a.2 _ g b.1)

theorem retained_at (d : discrete h) (q : currentWord r h x u v) :
    retained r h x v = content r.tracks (block s L h x u) := by
  obtain ⟨j,rfl⟩ := grid_candidate r h x d q.1.1.1
  have p : (commits r h x v).Nonempty := ⟨j,(in_commits ..).mpr q.1⟩
  rw [retained,dite_eq_left p,(last_capture d p).unique q]

end
end Gacs.Paper.Nineteen
