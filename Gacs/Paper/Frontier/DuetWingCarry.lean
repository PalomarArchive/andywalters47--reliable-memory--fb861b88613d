module

public import Gacs.Paper.Frontier.DuetWingFire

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
open SelfOrg Control FirstHue Seventeen
def CarryGoal : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {b : Bool} {u v₀ : Time},
    ∀ l : Fin 3, Band j o u v₀ b l → Sync (a:=a) j o u v₀ l →
    ∀ i < j.s.Q, ∀ t ∈ Set.Icc u v₀,
    Rain.turn j.s l + j.s.Q + 2*i < tickAt j (pitch j o i) t →
    tickAt j (pitch j o i) t ≤ Rain.turn j.s l + 2*j.s.Q →
    tapeAt (a:=a) j o i t Systematic.relay = inkAt j o v₀ ∧
      tapeAt (a:=a) j o i t Header.prepared = Start.LiftDigits.bit j.s.next i (inkAt j o v₀)

def PlacedGoal : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {b : Bool} {u v₀ : Time},
    ∀ l : Fin 3, Band j o u v₀ b l → Sync (a:=a) j o u v₀ l →
    ∀ {r : ℕ}, Scale j.s.plan r →
    laidOut j.s (asleep j.s (inkAt j o v₀)) (fun z => Ballot.focus (board (a:=a) j o u v₀ l z)) 0

theorem carry : CarryGoal := by
  intro g K a δ j o b u v₀ l row sync i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi t here early late
    obtain ⟨lo,lim⟩ := extent j.s l
    let step := Rain.turn j.s l
    let p := fun m : Thread => m Systematic.relay = inkAt j o v₀ ∧
      m Header.prepared = Start.LiftDigits.bit j.s.next i (inkAt j o v₀)
    have give : ∀ q w, u ≤ q → w ≤ v₀ → PhysicalRead j.A (pitch j o i) q w →
        step + j.s.Q + 2*i ≤ tickAt j (pitch j o i) q →
        tickAt j (pitch j o i) q < step + 2*j.s.Q →
        p (tapeAt (a:=a) j o i w) := by
      intro q w inq done call first last
      unfold step at first last
      obtain ⟨k,eq⟩ := exists_add_of_le (show Rain.turn j.s l ≤ tickAt j (pitch j o i) q by omega)
      obtain ⟨job,_,col,write⟩ := fire a j row i hi q w inq done call l k (by omega) eq
      rw [write]
      apply Ballot.copy job (by omega)
      by_cases zero : i = 0
      · rw [Start.LiftSlot.input,ite_eq_left zero,col,zero]
      have r : q ∈ Set.Icc u v₀ := ⟨inq,call.before.le.trans done⟩
      have size : i-1 < j.s.Q := by omega
      obtain ⟨live,tape⟩ := peers a j row hi r false (fun _ => by omega) size
      have close := sync i hi q r k (by omega) (by omega) eq false (fun _ => by omega) size
      simp only [Bool.false_eq_true,ite_false] at close
      rw [Start.LiftSlot.input,ite_eq_right zero,ite_eq_left live,tape]
      exact (ih (i-1) (by omega) size q r (by omega) (by omega)).1
    let start := step + j.s.Q + 2*i + 1
    have up : Rain.turn j.s l < start := by unfold start step;omega
    have cap : start ≤ Rain.turn j.s l + 347*j.s.Q := by unfold start step;omega
    obtain ⟨edge,q,inq,call,eq⟩ := cut a j row i hi start up cap
    have before := atOrBefore edge here (show start ≤ tickAt j (pitch j o i) t from early)
    have active := give q _ inq.le edge.2.1 call (by unfold start at eq;omega)
      (by unfold start at eq;omega)
    apply preserve a j row i hi _ t edge.1.le before here.2
      (up.le.trans edge.2.2.1.symm.le) p active
    intro v w init after fin read prev
    have first := edge.2.2.1.ge.trans (minAge (a:=a) row hi edge.1.le after (fin.trans here.2) read)
    have last := (ordered a j row i hi v t init (read.before.le.trans fin) here.2).trans late
    unfold start step at first
    rcases lt_or_eq_of_le last with lt|eq
    · exact give _ _ init (fin.trans here.2) read (by unfold step;omega) lt
    obtain ⟨job,tape,_,write⟩ :=
      fire a j row i hi v w init (fin.trans here.2) read l (2*j.s.Q) (by omega) eq
    unfold p
    rw [write,idle (a:=a) hi job (show own Systematic.relay by unfold own Systematic.relay Slot.work;omega),
      idle (a:=a) hi job (show own Header.prepared by unfold own Header.prepared;omega),tape]
    exact prev

theorem podium (row : Band j o u v₀ b l) (site : i < j.s.Q)
    (n : z ≤ (Ballot.plan j.s l).duration) :
    Enter (a:=a) j o u v₀ i (Rain.turn j.s l + (2*j.s.Q+3*z))
      (bankTime (a:=a) j o u v₀ l i z) := by
  have limit := fee j.s l a.scale
  obtain ⟨lo,hi⟩ := extent j.s l
  exact (cut a j row i site _ (by omega) (by omega)).1

theorem placed : PlacedGoal := by
  intro g K a δ j o b u v₀ l row sync r ok i h
  have fit : checks j.s * (54*j.s.P) ≤ j.s.Q/2 := by
    rw [←Height.even j.s ok]; exact Height.mail j.s ok
  have here : i < j.s.Q := by omega
  dsimp only
  rw [Start.LiftSlot.below,Ballot.focus,ite_eq_left (show own Header.prepared by unfold own Header.prepared;omega)]
  have entry := podium (a:=a) (l:=l) row here (Nat.zero_le _)
  exact (carry a j l row sync i here _ ⟨entry.1.le,entry.2.1⟩
    (by rw [entry.2.2.1];omega) (by rw [entry.2.2.1];omega)).2


end Wing
end
end Gacs.Paper.Frontier.Cradle.Glass

