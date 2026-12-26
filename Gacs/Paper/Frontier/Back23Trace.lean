module

public import Gacs.Paper.Frontier.Back23Geometry

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Back23
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Access Stage Stage.Ballot
open WorkBand WorkBand.Cycle WorkBand.Cycle.MailTime
open WorkBand.Loading WorkBand.Loading.Post
open scoped Classical
noncomputable section
set_option maxRecDepth 4700
set_option maxHeartbeats 1200000
variable {g : Gacs.Paper.Frontier.Goal} {K : ℕ}
    {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)} {δ : ℝ} {j : Stage a.design δ}

variable {s : Level} {X x y m n : ℤ} {d l p : Bool}
  {e : j.Task} {q u v w : Time} {i : ℕ}

/-- The lower spacing follows from the actual separated configuration. The port
bound gives a strict upper distance even on a displaced grid. -/
theorem peer_span (near : Ten.neighbor j.M.L j.M.B (atTime j.h u) x (!d) y) :
    distance j.s x d y := by
  have gap := j.ground.regular.legal u
  have f := gap x y near.1 near.2.1
  have b := gap y x near.2.1 near.1
  have h : Ten.nearSide j.s.B x (!d) y := near.2.2.1
  cases d
  · exact ⟨f h.1,h.2⟩
  · exact ⟨b h.2,by simp [Ten.nearSide] at h;omega⟩

def reserveAt (j : Stage a.design δ) (q : Time) (n : ℕ) :=
  q-six j + (n:Time)*(2*j.M.P.upper)

theorem lift_reserve (n : ℕ) :
    reserveAt j q n+2*j.M.P.upper = reserveAt j q (n+1) := by
  unfold reserveAt
  push_cast
  ring

theorem reserve_le (n : ℕ) (low : reserveAt j q n ≤ u) (high : u ≤ q) : paid j q u :=
  ⟨high,tsub_le_iff_right.mp (le_self_add.trans low)⟩

theorem Wide.last (W : Wide e q) (n : ℕ) (inStrip : strip j.s e.x x)
    (low : reserveAt j q (n+1) ≤ v) (high : v ≤ q)
    (live : (data j x v).kind.live) (on : flag j x v d l = true) :
    ∃ u, reserveAt j q n < u ∧ u < v ∧ addr j x u = addr j x v ∧ reason j x u d l := by
  have present : j.M.L.present (j.h x v) := (j.ground.letters _ live).1
  obtain ⟨w,lw,wv,same,alt⟩ := SteadyBirth.origin (M:=j.M) (h:=j.h)
    j.ground.tests j.ground.regular ((lift_reserve n).le.trans low) le_rfl
    (fun b l g => W.guards x inStrip b (reserve_le n l (g.trans high))) present
  have wq := wv.trans high
  have hw := reserve_le n lw.le wq
  have signal : flag j x w d l = true := by unfold flag at on ⊢;rw [←same];exact on
  have alive : (data j x w).kind.live := by unfold data at live ⊢;rw [←same];exact live
  rcases alt with born|⟨u,lu,uw,seen,made⟩
  · exact Bool.noConfusion (signal.symm.trans (W.birth x inStrip w hw born alive d l))
  have hu := reserve_le n lu.le (uw.le.trans wq)
  obtain ⟨_,before,cause⟩ := W.write x inStrip u w hu hw uw seen made alive d l signal
  refine ⟨u,lu,uw.trans_le wv,?_,cause⟩
  rw [before]
  unfold addr data
  rw [same]

/-- The integer bound n is the remaining number of paid calls. Its time reserve
is maintained even if the read and write switches at different sites interleave. -/
theorem Wide.trace (W : Wide e q) (n : ℕ)
    (spot : At j.s e.x d l x (addr j x v))
    (low : reserveAt j q n ≤ v) (high : v ≤ q)
    (live : (data j x v).kind.live) (on : flag j x v d l = true)
    (left : rank j.s l (coord j.s d (addr j x v)) < n) :
    Found e q d := by
  induction n generalizing x v l with
  | zero => omega
  | succ n ih =>
    obtain ⟨u,lu,uv,stable,cause⟩ := W.last n spot.inside low high live on
    have uq := uv.trans_le high
    rw [←stable] at spot left
    rcases cause with ⟨rfl,endAt,member,safe⟩|⟨y,p,near,yes,prior,valid,step⟩
    · have a := align endAt
      have other : opposite j.s e.x d (base j.s x (addr j x u)) := spot.home
      refine ⟨base j.s x (addr j x u),x,u,uq,?_,other.1,other.2,?_,spot.inside,
        W.guards x spot.inside u (reserve_le n lu.le uq.le),member,a,safe⟩
      · exact (tsub_lt_iff_right W.lead).mp (le_self_add.trans_lt lu)
      · rw [base,a,sub_add_cancel]
    · have hop : link j.s x d l (coord j.s d (addr j x u)) y p (coord j.s d (addr j y u)) := step
      exact ih (spot.earlier valid hop (peer_span near)) lu.le uq.le yes prior
        ((hop.drops valid spot.valid).trans_le (Nat.le_of_lt_succ left))

end
end Gacs.Paper.Frontier.Cradle.Glass.Back23
