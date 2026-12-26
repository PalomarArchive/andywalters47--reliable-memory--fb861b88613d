module

public import Gacs.Paper.S19.FirstPacket
public import Gacs.Paper.S19.QuietStamp
public import Gacs.Paper.Frontier.Snapshot

/-! §19.5 → §20.2. Protected full colonies renew structural observations during the actual straddled wave. -/

@[expose] public section

namespace Gacs.Paper.Nineteen
open MeasureTheory Eleven SelfOrg Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L A : Layer} (r : Reader s L A) (h : History ℤ L.S) (x : ℤ)

variable {r h x} {t v u : Time} {M : Ten.Rob L.S L.D}

/-- Both one-period and split domains are preserved by
literal equality of the Q constituent letters. -/
theorem cohort.congr (q : cohort r h x t)
    (same : ∀ i < s.Q, h (place s x i) u = h (place s x i) t) : cohort r h x u := by
  have eq (i : ℕ) (k : i < s.Q) : stateRow r h x u i = stateRow r h x t i :=
    congrArg r.state (same i k)
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro i k
    rw [eq i k]; exact q.1.1.1 i k
  · intro i k
    rw [eq i (by omega),eq _ k]; exact q.1.1.2 i k
  · intro i k
    rw [eq i k];exact q.1.2 i k
  intro i k
  rw [eq i k,same i k]
  exact q.2 i k

/-- A real lower call renews the reading less than one H
before the queried date. The active lower progress test
is already charged by the upper-level direct reserve. -/
theorem cohort.latest (m : cohort r h x t) (reg : Regular L.L.vacancy s.B h)
    (same : M.L = L.L) (width : M.B = s.B) (large : M.P.upper = s.high)
    (pass : Fourteen.passed M h) (ready : reserve s L h x t) :
    ∃ v ≤ t, t < v+s.high ∧ candidate r h x v := by
  obtain ⟨v,vt,event,held⟩ := Frontier.finalStamp (s:=s) reg x t
  have pos : 0 < s.Q := by have := (stages s).1; omega
  have on : L.L.present (h x t) := by
    simpa only [place,Nat.cast_zero,zero_mul,add_zero] using (m.2 _ pos).1
  have paid := ready.recent same width large pass on (b:=v) (by
    simpa only [place,Nat.cast_zero,zero_mul,add_zero] using held 0 pos)
  exact ⟨v,vt,paid,event,ready.unhurt_before paid vt,
    m.congr (fun i k => held i k v le_rfl vt)⟩

/-- The printed structural timeout suffices for an arbitrarily
long split-work wave. No upper period conclusion is used. -/
theorem cohort.link (c : candidate r h x u) (reg : Regular L.L.vacancy s.B h)
    (same : M.L = L.L) (width : M.B = s.B) (large : M.P.upper = s.high)
    (pass : Fourteen.passed M h)
    (row : ∀ b ∈ Set.Icc u t, cohort r h x b)
    (ready : ∀ b ∈ Set.Icc u t, reserve s L h x b) :
    linkedDates r h x u t := by
  intro b hb
  obtain ⟨w,wb,bw,g⟩ := (row b hb).latest reg same width large pass (ready b hb)
  have lt : s.high ≤ lookback s := by
    have size := (stages s).1
    change s.high ≤ ↑(2*s.Q*upper s.plan.R s.n)
    rw [Nat.cast_mul]
    exact le_mul_of_one_le_left zero_le (by exact_mod_cast (by omega : 1 ≤ 2*s.Q))
  have near := bw.trans_le (add_le_add_right lt _)
  rcases le_total u w with l|l
  · exact ⟨w,l,wb,near,g⟩
  exact ⟨u,le_rfl,hb.1,near.trans_le (add_le_add_left l _),c⟩

end
end Gacs.Paper.Nineteen
