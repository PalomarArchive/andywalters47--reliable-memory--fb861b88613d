module

public import Soundings23.Pin
public import Soundings23.AnteStamp23
public import Estuary23.Result

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Soundings
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4800
set_option maxHeartbeats 2800000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}
  {init : j.startBirth} {a : Row j e} {c w U : Time}

theorem recoverRow (old : OldStrike j e) : Nonempty (Row j e) := by
  obtain ⟨X,b,owner,short,P,W,k,d,x,z,warm,date,age,early,bound,on,quiet,
      mature,home,kind,ink,place,hit,start,recent,cost,T,y,window,offset,signal,last,owners⟩ := old
  exact ⟨⟨X,b,owner,short,P,W,k,d,x,z,_,rfl,warm,date,age,early,bound,on,quiet,
    ⟨mature,home,kind,ink⟩,place,hit,start,recent,cost,T,y,window,offset,signal,last,owners⟩⟩

namespace Row
variable (a : Row j e)
theorem near : |a.o-e.x| ≤ (j.s.next.B:ℤ) := by
  rw [a.side]
  cases a.d <;> simp [Ten.shift]

theorem mem : belonging j.A a.o a.y a.T := by
  rw [a.side]
  exact a.signal.2.2.1

theorem reserve : a.T+3*j.s.high ≤ e.v := by
  have size := Tide.large_half j
  have pos := Damage.positive j.s
  have old := a.old
  have last := a.owner.2.1
  have win := a.window
  rify at size pos old last win ⊢;linarith only [size,pos,old,last,win]

theorem stop : a.z ≤ e.v :=
  (le_self_add.trans a.offset).trans a.signal.1.le

theorem dry : j.clearBand a.o (a.z+18*j.s.high) a.T := by
  have price := passage_room j.s (Assembly.receiver.room g)
  have wide := Tide.large_half j
  have pos := Damage.positive j.s
  have before := a.signal.1
  have stop : e.v ≤ e.a+2*j.s.next.high := e.soon
  have whole : j.protectedBand a.o e.a e.a a.T := by
    apply j.flank_watch e.wideAt a.near
    · rify at price wide pos ⊢;linarith only [price,wide,pos]
    rify at stop before price wide pos ⊢;linarith only [stop,before,price,wide,pos]
  have strike : j.strike a.o e.a a.T a.x a.z :=
    ⟨a.reachAt,a.start,le_self_add.trans (a.offset.trans le_self_add),a.hit⟩
  intro w hr q l u bad
  have low := a.start
  have left : e.a < q+3*j.s.high := by rify at l low pos ⊢;linarith only [l,low,pos]
  have soon := (j.near_hit whole strike ⟨hr,left,u,bad⟩).2.1
  rify at soon l;linarith only [soon,l]

theorem recentCap (cap : captures j.r j.h a.o c) (prior : c ≤ a.T) :
    c < a.z+21*j.s.high :=
  lt_of_not_ge fun bad => a.last c bad prior ((add_le_add_left prior _).trans a.reserve) cap

theorem latest (init : j.startBirth) (old : Prior a) :
    ∃ c, captures j.r j.h a.o c ∧ 3*j.s.high ≤ c ∧ c ≤ a.T ∧ c < a.z+21*j.s.high ∧
      a.z ≤ c+j.s.next.high+603*halfRead j.s ∧
      ∀ t, t ≤ a.T → captures j.r j.h a.o t → t ≤ c := by
  obtain ⟨Y,b,owner,early⟩ := old
  obtain ⟨l,d,E,t,_,paid,prev,ends,upper,lo,hi,stamp,_⟩ :=
    Recent.anteStamp init a.near a.reachAt a.hit a.cost a.offset a.signal.1 a.mem owner early
  have dt : d ≤ a.T :=
    prev.le.trans ((le_self_add.trans ends.le).trans
      ((le_self_add.trans lo).trans (le_self_add.trans a.offset)))
  let F := (Finset.Iic ⌊a.T⌋₊).filter (fun n : ℕ => captures j.r j.h a.o n)
  have listed {n : ℕ} : n ∈ F ↔ (n : Time) ≤ a.T ∧ captures j.r j.h a.o n := by
    rw [Finset.mem_filter,Finset.mem_Iic,Nat.le_floor_iff (by exact zero_le)]
  obtain ⟨n,rfl⟩ := grid_candidate _ _ _ j.gridline stamp.1
  have on := listed.mpr ⟨dt,stamp⟩
  have nonempty : F.Nonempty := ⟨n,on⟩
  let c : Time := F.max' nonempty
  obtain ⟨byT,cap⟩ := listed.mp (Finset.max'_mem F nonempty)
  have nc : (n:Time) ≤ c := Nat.cast_le.mpr (Finset.le_max' _ _ on)
  refine ⟨c,cap,le_add_self.trans (paid.trans nc),byT,a.recentCap cap byT,
    hi.trans (add_le_add_left (upper.trans (add_le_add_left nc _)) _),?_⟩
  intro t past live
  obtain ⟨m,rfl⟩ := grid_candidate _ _ _ j.gridline live.1
  exact Nat.cast_le.mpr (Finset.le_max' _ _ (listed.mpr ⟨past,live⟩))

end Row

end
end Gacs.Paper.Frontier.Cradle.Glass.Soundings
