module

public import Gacs.Paper.Frontier.DuetPairRunGoal

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1200000
variable {s : Level} {P : Tower} {n i k : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ}
variable {x o : ℤ} {q t : Time} {d : Bool}
open Splice
variable {b : Bool} {u v₀ w : Time} {r : ℕ}
open Ribbon RS
variable {l : Fin 3} {z : ℕ}
open Gap15 Seventeen.Locus
variable {h : Time}

variable {p₀ : ℕ}

open WorkBand.Cycle.Shelter.Duet
namespace Wing
def LongGoal (l : Fin 3) : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {b : Bool} {u v₀ : Time},
    Band j o u v₀ b l → ∀ i < j.s.Q, ∀ t ∈ Set.Icc u v₀,
    Rain.turn j.s l + j.s.Q ≤ tickAt j (pitch j o i) t → u+268*j.s.high ≤ t

theorem aged (row : Band j o u v₀ b l) (site : i < j.s.Q) (n : ℕ) (hn : n ≤ 900) :
    ∀ t ∈ Set.Icc u v₀, WorkBand.Cycle.Shelter.Duet.launch j.s l + n < posAge j (pitch j o i) t →
    ∃ w, u < w ∧ w ≤ t ∧ switch j.h (pitch j o i) w ∧ u+(n:Time)*j.s.low ≤ w := by
  induction n
  all_goals
    intro t here high
    have size := (stages j.s).1
    have cap : ∀ k : ℕ, k ≤ 900 → WorkBand.Cycle.Shelter.Duet.launch j.s l+k < WorkBand.Cycle.Shelter.Duet.commit j.s l := by
      intro k hk;unfold WorkBand.Cycle.Shelter.Duet.commit;omega
    obtain ⟨q,w,begin₀,stop,act,old⟩ := moment j row site
      (Nat.le_add_right _ _) (cap _ hn)
    have inside : w ≤ t := le_of_not_gt (fun h => high.not_ge (old t ⟨here.1,h⟩))
    have paid := begin₀.trans act.paid.before
    refine ⟨w,paid,inside,act.fired,?_⟩
    first
    | simpa only [Nat.cast_zero,zero_mul,add_zero] using paid.le
    | rename_i n ih
      have den := act.age
      obtain ⟨y,ly,mid,first,span⟩ := ih (by omega) q
        ⟨begin₀.le,act.paid.before.le.trans stop⟩ (by omega)
      obtain ⟨z,atZ,switches,last⟩ := prior j.ground.regular.finite
        (zero_le.trans_lt paid) act.fired
      have zy := last y (mid.trans_lt act.paid.before) first
      have present : j.M.L.present (j.h (pitch j o i) z) :=
        (a.design.present _ _).mpr
          (row.live z ⟨(ly.trans_le zy).le,switches.1.le.trans stop⟩ i site).1.live.1
      have seen := (row.clear i site w ⟨paid.le,stop⟩ w le_rfl
        (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))).2
      have next : z+j.s.low ≤ w := Fourteen.lower j.ground.tests atZ switches present
        (own_guard _ seen)
      rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
      exact (add_le_add_left (span.trans zy) _).trans next

theorem long : LongGoal l := by
  intro g K a δ j o b u v₀ row i site t here later
  have size := (stages j.s).1
  obtain ⟨w,_,finish,_,paid⟩ := aged (a:=a) row site 900 le_rfl t here (by
    unfold tickAt Rain.clock Rain.turn Rain.width at later
    unfold WorkBand.Cycle.Shelter.Duet.launch
    omega)
  have slack := (limits j.s).2.2.2.2
  have charge : 268*j.s.high ≤ (↑(900:ℕ):Time)*j.s.low := by
    rify at slack ⊢
    linarith [show 0 ≤ (j.s.low:ℝ) from by positivity]
  exact (add_le_add_right charge _).trans (paid.trans finish)

def PairGoal (l : Fin 3) : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {b : Bool} {u v₀ : Time},
    Band j o u v₀ b l → funded j.s → Checkpoints j o u v₀ →
    ∀ i, i+1 < j.s.Q → ∀ t, u+268*j.s.high ≤ t → t ≤ v₀ →
    let l := tickAt j (pitch j o i) t
    let h := tickAt j (pitch j o (i+1)) t
    (Rain.base j.s + 5 ≤ l ∨ Rain.base j.s + 5 ≤ h) →
    l ≤ h+1 ∧ h ≤ l+1

theorem pair : PairGoal l := by
  intro g K a δ j o b u v₀ row funds inspect i next t lag stop
  obtain ⟨w,h⟩ := exists_add_of_le (le_add_self.trans lag : 268*j.s.high ≤ t)
  rw [add_comm] at h
  have late : u ≤ w := le_of_add_le_add_right (lag.trans h.le)
  have cover := inspect w t late h.symm stop
  have gap : w+267*j.s.high < t := by
    conv => rhs;rw [h]
    have nz : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) nz) _
  have monitor (k : ℕ) (loc : k < j.s.Q) : Watched j (pitch j o k) o w t := by
    obtain ⟨c,reads⟩ := cover.site (l:=k) (by unfold innerAddr;omega)
    have bound := (cover k loc).span
    refine ⟨?_,c,reads,bound⟩
    intro v first done
    have past := late.trans (le_self_add.trans first.le)
    obtain ⟨m,addr,_⟩ := row.live v ⟨past,done.trans stop⟩ k loc
    exact ⟨m,addr,c.lifetime (z':=⟨pitch j o k,t⟩) done
      (fun q time => (row.live q ⟨past.trans time.1,time.2.trans stop⟩ k loc).1.live)
      first le_rfl (reads v ⟨le_self_add.trans first.le,done⟩) bound⟩
  obtain ⟨left,right⟩ := skew j funds next (monitor i (by omega)) (monitor _ next) gap le_rfl
  dsimp only [tickAt,Rain.clock]
  intro above
  omega

theorem aligned (row : Band j o u v₀ b l) (funds : funded j.s)
    (inspect : Checkpoints j o u v₀)  :
    Sync (a:=a) j o u v₀ l := by
  intro i site t here k lo _ born d h backward target
  have lag := long a j row i site t here (by rw [born];omega)
  have big : Rain.base j.s + 5 ≤ Rain.turn j.s l + k := by have := (stages j.s).1;have := (extent j.s l).1;omega
  cases d
  · have pos := backward rfl
    have lim : i-1+1 = i := by omega
    have step := pair a j row funds inspect (i-1) (by omega) t lag here.2
    rw [lim,born] at step
    exact (step (.inr big)).symm
  have step := pair a j row funds inspect i target t lag here.2
  rw [born] at step
  exact step (.inl big)


end Wing
end
end Gacs.Paper.Frontier.Cradle.Glass

