module

public import Cont.Wordflag
public import Cont.Service

/-! **One record of a sender row, without a task.** Let a stretch end at hi, whatever its start was, and let the base bid from hi to the
end of a retirement. Then the row has no order to retire, it is captured soon after hi, and from Process on it carries the growth flag. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Gacs.Paper.Frontier.Stage.Pending Gacs.Paper.Frontier.Stage.Ballot
open Gacs.Paper.Frontier.Stage.Doom Gacs.Paper.Frontier.WorkBand Gacs.Paper.Frontier.WorkBand.Cycle
open scoped Classical ENNReal
noncomputable section

variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {z : ℤ} {lo hi : Time}

/-- The base z bids on its side l at the time t. -/
def bidsAt (j : Stage (Assembly.receiver.design g) g.val) (z : ℤ) (l : Bool) (t : Time) : Prop :=
  ∃ w, Ten.bid j.U.L j.U.Tr l (decoded j.r j.h z t) w

/-- A base which bids has a candidate in its lookback. -/
theorem bidsAt.supported {l : Bool} {t : Time} (b : bidsAt j z l t) : Doom.supportedAt j z t := by
  obtain ⟨w,b⟩ := b
  obtain ⟨y,k,_,_⟩ := Nineteen.actual j.r j.h j.gridline b.1.1
  exact ⟨y,k.1,k.2.1,k.2.2.1⟩

/-- **The letter in the row asked already.** The row was captured in the stretch, and its base bids at the end of it. -/
theorem asked_of {pivot : ℕ} (b : Stretch j z lo hi pivot) {c : Time} (lc : lo ≤ c) (ch : c ≤ hi) (cap : captures j.r j.h z c) {l : Bool}
    (bid : bidsAt j z l hi) : asked j z lo hi (!l) := by
  obtain ⟨w,bid⟩ := bid
  obtain ⟨v,last,⟨c',cur,_⟩,eq⟩ := Nineteen.actual j.r j.h j.gridline bid.1.1
  have cv : c ≤ v := le_of_not_gt fun n => last.2.2.2 c n ch cap.1
  have cc : c ≤ c' := by
    by_contra! n
    exact cur.2 c n ⟨cap,cv,cur.1.2.2.1.trans (add_le_add_left n.le _),cur.1.2.2.2.start_at n.le cap.1⟩
  have home := machineHome (Ribbon.receiver305 g) j b ⟨lc.trans cc,cur.1.2.1.trans last.1⟩ cur.1.1
    (Eq.mp (congrArg j.U.L.present (eq.trans (Nineteen.retained_at j.gridline cur))) bid.1.1)
  have e : (atMachine (Ribbon.receiver305 g) j z lo hi).center = decoded j.r j.h z hi :=
    home.trans (eq.trans (Nineteen.retained_at j.gridline cur)).symm
  have r := bid_request (Assembly.receiver.design g) (j.n+1) bid
  have nl := mt ((Assembly.receiver.design g).latent_iff (j.n+1) _).mpr bid.1.2
  unfold asked
  rw [e]
  exact ⟨⟨r.1,nl⟩,r.2⟩

/-- **One record of a sender row.** -/
theorem sender_record (b : Stretch j z lo hi (j.s.Q/2)) (paid : lo+(lead j.s:Time)*j.s.high ≤ hi)
    (clear : j.clearBand z lo (horizon j.s hi)) {c : Time} (lc : lo ≤ c) (ch : c ≤ hi) (old : captures j.r j.h z c) {l : Bool} (bids : ∀ t, hi ≤ t → t ≤ horizon j.s hi → bidsAt j z l t) :
    ∃ v, hi < v ∧ v ≤ splitEnd j.s hi ∧ captures j.r j.h z v ∧ j.U.L.present (fromRow j.r j.h z v) ∧
      ∀ t ∈ Set.Icc lo hi, ∀ i < j.s.Q, j.s.process < Ballot.ageAt j (Nineteen.place j.s z i) t →
        (j.cell (j.h (Nineteen.place j.s z i) t)).2.core.val.doomed = false ∧
        (j.cell (j.h (Nineteen.place j.s z i) t)).2.core.val.growing (!l) = true := by
  have room := Assembly.receiver.room g
  have late : splitEnd j.s hi ≤ horizon j.s hi := full_price j.s hi
  have kept : j.undoomed z hi := by
    refine undoomed_of_kept g b fun vac => ?_
    obtain ⟨q,hq,no⟩ := retires_soon g b paid vac clear
    exact no (bids q hq.1 hq.2).supported
  have band : j.clearBand z lo (splitEnd j.s hi) := clearBand_mono clear le_rfl late
  obtain ⟨v,v1,v2,cap⟩ := postCut b room paid band kept
  have band' : j.clearBand z lo v := clearBand_mono band le_rfl v2
  have clip : Caller.Clip j z lo hi v (j.s.Q/2) :=
    ⟨room,b.strip,paid,b.late,kept,v1.le,.inl v2,j.outer_rim band',untilEnd b band'⟩
  have on := speaks j b clip cap
  obtain ⟨w,bid⟩ := bids v v1.le (v2.trans late)
  have eq : decoded j.r j.h z v = fromRow j.r j.h z v := Nineteen.from_now j.gridline cap.1 bid.1.1
  have bid' : Ten.bid j.U.L j.U.Tr l (fromRow j.r j.h z v) w := eq ▸ bid
  have want := bid_request (Assembly.receiver.design g) (j.n+1) bid'
  have nl := mt ((Assembly.receiver.design g).latent_iff (j.n+1) _).mpr bid'.1.2
  exact ⟨v,v1,v2,cap,on,word_flags j b clip cap (asked_of b lc ch old (bids hi le_rfl (le_horizon j.s hi))) ⟨want.1,nl⟩ want.2⟩

end
end Gacs.Paper.SteadyBirth
