module

public import Gacs.Paper.S17.Install

/-! Lemma 14.7 → 17.2(4–5) → 20.2. Charge physical creation at
each vacant target, including the time in which a competing
creator can disappear and be replaced. Keep the 14.5 adjacency reset and inspect the first seven reads to separate the unopposed and contested clocks. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input Rob)

def creatingDelay : ℕ := 610

structure Request where
  on : Bool
  wait : Counter creatingDelay
  deriving Fintype

def unloaded : Request := ⟨false,loaded creatingDelay⟩

def rearmDebt := 603
def rearmed : Request := ⟨false,⟨rearmDebt,by decide⟩⟩

def ordinaryRequest (q : Request) : Request :=
  ⟨q.on || (waitStep true q.wait).1,(waitStep true q.wait).2⟩

/-- A fresh timer is inspected on its first seven occupied reads.
A visible neighbor cancels the short launch even without adjacency.
If all seven are empty the last nine calls are ordinary. An actual
adjacency always reloads the 603-call lock. -/
def requestStep (near seen : Bool) (q : Request) : Request :=
  if near then rearmed
  else if q.on || decide (q.wait.val ≤ rearmDebt) then ordinaryRequest q
  else if seen then rearmed
  else if q.wait.val = rearmDebt+1 then ⟨false,⟨9,by decide⟩⟩
  else ordinaryRequest q

/-- The request is up and carries no mark. The timer of a request which is up is never 0
after an ordinary call, so the value 0 is free to mark a request that is about to be taken back. -/
def settled (q : Request) : Prop := q.on = true ∧ q.wait.val ≠ 0

instance test_settled (q : Request) : Decidable (settled q) :=
  inferInstanceAs (Decidable (q.on = true ∧ q.wait.val ≠ 0))

def cost (q : Request) :=
  if q.on then (if q.wait.val = 0 then 1 else 0) else if q.wait.val = 0 then creatingDelay+1 else q.wait.val

def hard (q : Request) := if q.on ∨ rearmDebt < q.wait.val then 0 else q.wait.val

def quick (q : Request) := if q.on then 0 else
  if rearmDebt < q.wait.val then q.wait.val - 594 else q.wait.val

def testing (q : Request) := if q.on then 0 else q.wait.val-rearmDebt

theorem info (q : Request) : cost q ≤ 611 ∧ (cost q = 0 ↔ settled q) := by
  have h := q.wait.isLt
  simp only [cost,settled,creatingDelay] at *
  split_ifs <;> simp_all; omega

theorem ordinary_wait (q : Request) : (ordinaryRequest q).wait.val ≠ 0 := by
  unfold ordinaryRequest waitStep loaded creatingDelay
  simp only [Bool.not_true,Bool.false_or,decide_eq_true_eq]
  split_ifs <;> simp; omega

theorem ordinary (q : Request) :
    (ordinaryRequest q).on = true ↔ q.on = true ∨ q.wait.val = 1 := by
  unfold ordinaryRequest
  simp only [Bool.or_eq_true]
  rw [fires]

theorem regular (q : Request) (e : q.on = false) (l : 1 < q.wait.val) :
    (ordinaryRequest q).on = false ∧ (ordinaryRequest q).wait.val = q.wait.val-1 := by
  simp [ordinaryRequest,waitStep,e,show q.wait.val ≠ 0 by omega,show q.wait.val ≠ 1 by omega]

/-- Vacancy service still uses at most 611 calls, including
one for a corrupt zero. A cancellation never increases the debt. -/
theorem service (q : Request) (seen : Bool) :
    cost (requestStep false seen q) = 0 ∨ cost (requestStep false seen q) < cost q := by
  rw [(info _).2]
  by_cases h : q.on = true
  · exact Or.inl (by
      rw [show requestStep false seen q = ordinaryRequest q by simp [requestStep,h]]
      exact ⟨(ordinary _).mpr (.inl h),ordinary_wait _⟩)
  have e := Bool.eq_false_iff.mpr h
  by_cases z : q.wait.val = 0
  · right
    simp [requestStep,ordinaryRequest,waitStep,cost,e,z,loaded,creatingDelay,rearmDebt]
  by_cases u : q.wait.val = 1
  · left
    rw [show requestStep false seen q = ordinaryRequest q by simp [requestStep,e,u,rearmDebt]]
    exact ⟨(ordinary _).mpr (.inr u),ordinary_wait _⟩
  obtain ⟨a,b⟩ := regular q e (by omega)
  have g : cost (ordinaryRequest q) < cost q := by
    have t : q.wait.val - 1 ≠ 0 := by omega
    simp only [cost,e,a,b,Bool.false_eq_true,ite_false,t,z]; omega
  right
  simp only [requestStep,Bool.false_eq_true,ite_false,e,Bool.false_or,decide_eq_true_eq]
  split
  · exact g
  split
  · simp [cost,rearmed,e,z,rearmDebt]; unfold rearmDebt at *; omega
  split
  · simp [cost,e,z]; unfold rearmDebt at *; omega
  exact g

/-- The ordinary lock cannot lose more than one paid call per
switch. A fresh countdown always costs at least sixteen calls. -/
theorem request_bounds (q : Request) (near seen : Bool) :
    hard q ≤ hard (requestStep near seen q)+1 ∧
    quick q ≤ quick (requestStep near seen q)+1 ∧
    (near = true → hard (requestStep near seen q) = 603) := by
  have max := q.wait.isLt
  change q.wait.val < 611 at max
  have f : hard rearmed = 603 ∧ quick rearmed = 603 := by decide
  have m : hard q ≤ 603 ∧ quick q ≤ 603 := by
    unfold quick hard rearmDebt; split_ifs <;> omega
  cases near
  case true => simp [requestStep,f.1,f.2]; omega
  simp only [requestStep,Bool.false_eq_true,ite_false,false_implies,and_true]
  by_cases h : q.on = true
  · simp [hard,quick,h]
  have e := Bool.eq_false_iff.mpr h
  by_cases u : q.wait.val ≤ 1
  · have t : hard q ≤ 1 ∧ quick q ≤ 1 := by
      unfold quick hard rearmDebt; split_ifs <;> omega
    omega
  obtain ⟨a,b⟩ := regular q e (by omega)
  have g : hard q ≤ hard (ordinaryRequest q)+1 ∧
      quick q ≤ quick (ordinaryRequest q)+1 := by
    by_cases y : q.wait.val ≤ 603
    · simp [hard,quick,a,b,e,rearmDebt,not_lt.mpr y,show ¬603 < q.wait.val-1 by omega]
      omega
    by_cases v : q.wait.val = 604
    · simp [hard,quick,a,b,e,rearmDebt,v]
    simp [hard,quick,a,b,e,rearmDebt,show 603 < q.wait.val-1 by omega,lt_of_not_ge y]
    omega
  split
  · exact g
  split
  · omega
  split
  · rename_i h₁
    simp [quick,hard,e,h₁,rearmDebt] at h₁ ⊢
  exact g

/-- While the seven credits are positive, any visible read
reloads a hard lock. Otherwise each read spends one credit. -/
theorem inspect (q : Request) (near seen : Bool) (t : 0 < testing q) :
    hard (requestStep near seen q) = 603 ∨
      (seen = false ∧ testing q ≤ testing (requestStep near seen q)+1) := by
  have e : q.on = false := by
    cases h : q.on <;> simp_all [testing]
  have x : 603 < q.wait.val := by simpa [testing,e,rearmDebt] using t
  obtain ⟨a,b⟩ := regular q e (by omega)
  have f : hard rearmed = 603 := by decide
  have n : ¬q.wait.val ≤ rearmDebt := by change ¬q.wait.val ≤ 603; omega
  cases near
  case true => exact Or.inl f
  cases seen
  case true => left; simpa only [requestStep, e, Bool.false_or, Bool.false_eq_true,
      decide_eq_true_eq, ite_false, ite_true, ite_eq_right n] using f
  right
  refine ⟨rfl,?_⟩
  simp only [requestStep,e,Bool.false_or,Bool.false_eq_true,decide_eq_true_eq,ite_false,
    ite_eq_right n]
  split
  · rename_i h
    simp [testing,e,h,rearmDebt]
  simp [testing,a,b,e,rearmDebt]
  omega

/-- A request which is up is marked first and taken back at the next such call. -/
def shut (near : Bool) (q : Request) : Request :=
  if near = false ∧ settled q then ⟨true,⟨0,by decide⟩⟩ else rearmed

/-- A caller which is not bold keeps its lock as long as it sees a neighbour. -/
def guardedStep (near seen bold : Bool) (q : Request) : Request :=
  if seen && !bold then shut near q else requestStep near seen q

/-- One call never takes back a request which is up without a mark. -/
theorem settled_stays (seen bold : Bool) (q : Request) (h : settled q) :
    (guardedStep false seen bold q).on = true := by
  unfold guardedStep
  split
  · rw [shut,ite_eq_left ⟨rfl,h⟩]
  rw [show requestStep false seen q = ordinaryRequest q by simp [requestStep,h.1]]
  exact (ordinary _).mpr (.inl h.1)

theorem guarded_free (near : Bool) {seen bold : Bool} (q : Request) (h : bold = true ∨ seen = false) :
    guardedStep near seen bold q = requestStep near seen q := by
  rcases h with rfl|rfl <;> simp [guardedStep]

theorem guarded_open (near bold : Bool) (q : Request) :
    guardedStep near false bold q = requestStep near false q := guarded_free _ _ (.inr rfl)

theorem guarded_near (seen bold : Bool) (q : Request) : guardedStep true seen bold q = rearmed := by
  unfold guardedStep
  split
  · simp [shut]
  simp [requestStep]

theorem guarded_bounds (q : Request) (near seen bold : Bool) :
    hard q ≤ hard (guardedStep near seen bold q)+1 ∧
    quick q ≤ quick (guardedStep near seen bold q)+1 ∧
    (near = true → hard (guardedStep near seen bold q) = 603) := by
  unfold guardedStep
  split
  · have f : hard rearmed = 603 ∧ quick rearmed = 603 := by decide
    have m : hard q ≤ 603 ∧ quick q ≤ 603 := by
      have := q.wait.isLt
      change q.wait.val < 611 at this
      unfold quick hard rearmDebt; split_ifs <;> omega
    unfold shut
    split
    · rename_i u
      exact ⟨by simp [hard,u.2.1],by simp [quick,u.2.1],fun n => by simp [u.1] at n⟩
    rw [f.1,f.2]
    exact ⟨by omega,by omega,fun _ => rfl⟩
  exact request_bounds q near seen

theorem guarded_inspect (q : Request) (near seen bold : Bool) (t : 0 < testing q) :
    hard (guardedStep near seen bold q) = 603 ∨
      (seen = false ∧ testing q ≤ testing (guardedStep near seen bold q)+1) := by
  unfold guardedStep
  split
  · left
    have off : q.on = false := by cases h : q.on <;> simp_all [testing]
    rw [shut,ite_eq_right (by simp [settled,off])]
    decide
  exact inspect q near seen t

variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S} {x : ℤ}
    {a t : Time} {j : Bool}

structure Issuer (s : Level) (M : Rob S D) where
  fields : S → Actor s
  req : S → Bool → Request
  agrees : ∀ z j, (fields z).creating j = (req z j).on
  occupied : ∀ z, M.L.present z ↔ (fields z).kind ≠ .vac
  /-- The fresh wish of the caller is as strong as any growth claim on its neighbour. -/
  bold : Config ℤ S → ℤ → Bool → Bool
  /-- Cells of one color fit. At the bottom a dormant cell fits everything. -/
  fitting : ∀ u v, M.L.present u → M.L.present v →
    ((fields u).color = (fields v).color ∨ (s.n = 0 ∧ (fields u).kind = .latent)) → M.L.fits u v
  strict : s.n ≠ 0 → ∀ u v, M.L.fits u v → (fields u).color = (fields v).color
  action : ∀ w x z, M.L.present (w x) → M.L.present z →
    Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B w x) z →
    ∀ j, req z j = guardedStep ((view M.L fields M.B w x).adjacent j)
      (decide (((view M.L fields M.B w x).side j).kind ≠ .vac)) (bold w x j) (req (w x) j)

variable (p : Issuer s M)

/-- No neighbour, so nothing is in sight. -/
theorem Issuer.blank {w : Config ℤ S} (free : ¬∃ y, Ten.neighbor M.L M.B w x j y) :
    ((view M.L p.fields M.B w x).side j).kind = .vac := by
  have none : ¬M.L.present M.L.vacancy.vac := fun y => y M.L.vacancy.empty
  have off := mt (p.occupied _).mpr none
  have m : ¬seenLetter M.L M.L.vacancy.vac := fun h₁ => none h₁.1
  simp [view,ports,Ten.neighborhood,Ten.port_of_absent _ free,m,not_not.mp off]

/-- At each call which is really made toward side j the caller is bold or sees nothing there. -/
def Issuer.free (h : History ℤ S) (x : ℤ) (j : Bool) (a t : Time) : Prop :=
  ∀ b v, a ≤ b → b ≤ v → v ≤ t →
    Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B (atTime h b) x) (h x v) →
    p.bold (atTime h b) x j = true ∨ ((view M.L p.fields M.B (atTime h b) x).side j).kind = .vac

/-- No call which is really made sees an adjacent neighbour. The target is empty, or it is held by a cell of
the other color. -/
def Issuer.still (h : History ℤ S) (x : ℤ) (j : Bool) (a t : Time) : Prop :=
  ∀ b v, a ≤ b → b ≤ v → v ≤ t →
    Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B (atTime h b) x) (h x v) →
    (view M.L p.fields M.B (atTime h b) x).adjacent j = false

theorem announced_still (r : IntervalChecks M h x a t) (quiet : p.still h x j a t)
    (free : p.free h x j a t) (d : a+612*M.P.upper ≤ t) :
    settled (p.req (h x t) j) := by
  let debt := fun z => if M.L.present z then cost (p.req z j) else 0
  have g : pays M h x a t debt := by
    intro b c l bc ct w
    have h₀ := r.occupied c (l.trans bc) ct
    have h₁ := r.occupied b l (bc.trans ct)
    have e := p.action _ _ _ h₁ h₀ w j
    rw [quiet b c l bc ct w,guarded_free _ _ ((free b c l bc ct w).imp_right fun q => by simp [q])] at e
    simp only [debt,ite_eq_left h₀,ite_eq_left h₁,e]
    exact service _ _
  have y := paid_ready r (N := 611) (fun z => by
    unfold debt
    split
    · exact (info _).1
    norm_num) g (by norm_num [tau]; exact d)
  have q := r.occupied t (le_self_add.trans d) le_rfl
  rw [←(info _).2]
  simpa only [debt,ite_eq_left q] using y

/-- Every date from 612 upper periods of vacancy onward
shows the raw Creating request, without a mark, at a continuously served donor. -/
theorem announced_settled (r : IntervalChecks M h x a t)
    (v : ∀ b, a ≤ b → b ≤ t → ¬M.L.present (h (Ten.shift x j M.B) b))
    (free : p.free h x j a t) (d : a+612*M.P.upper ≤ t) :
    settled (p.req (h x t) j) :=
  announced_still p r (fun b _ l bc ct _ =>
    no_link (x := x) (w := atTime h b) (M := M) p.fields j (v _ l (bc.trans ct))) free d

theorem announced (r : IntervalChecks M h x a t)
    (v : ∀ b, a ≤ b → b ≤ t → ¬M.L.present (h (Ten.shift x j M.B) b))
    (free : p.free h x j a t) (d : a+612*M.P.upper ≤ t) :
    (p.fields (h x t)).creating j = true :=
  (p.agrees _ _).trans (announced_settled p r v free d).1

end
end Gacs.Paper.Seventeen
