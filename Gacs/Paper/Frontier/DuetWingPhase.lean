module

public import Gacs.Paper.Frontier.DuetWingCarry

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
def StillGoal : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {b : Bool} {u v₀ : Time},
    ∀ l : Fin 3, Band j o u v₀ b l → ∀ z, z < (Ballot.plan j.s l).duration →
    ∀ i < j.s.Q, ∀ k, own k → (Ballot.gate j.s l z i).action k = .keep →
    ∀ t ∈ Set.Icc u v₀, edgeAge j.s l z ≤ tickAt j (pitch j o i) t →
    tickAt j (pitch j o i) t < edgeAge j.s l z + 3 →
    tapeAt (a:=a) j o i t k = board (a:=a) j o u v₀ l z i k

def PhaseGoal : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {b : Bool} {u v₀ : Time},
    ∀ l : Fin 3, Band j o u v₀ b l → Sync (a:=a) j o u v₀ l →
    (Ballot.plan j.s l).Phase (Ballot.dst l)
      (fun z => Ballot.focus (board (a:=a) j o u v₀ l z)) 0

theorem ticket (row : Band j o u v₀ b l) (site : i < j.s.Q)
    (lim : z < (Ballot.plan j.s l).duration) (ok : own k)
    (start : u ≤ q) (stop : t ≤ v₀) (event : PhysicalRead j.A (pitch j o i) q t)
    (lo : edgeAge j.s l z ≤ tickAt j (pitch j o i) q)
    (hi : tickAt j (pitch j o i) q < edgeAge j.s l z + 3) :
    tapeAt (a:=a) j o i t k =
      if tickAt j (pitch j o i) q = edgeAge j.s l z + 1 then
        actBit (Live.Caller.PulseIO.operand (eye a j o i q))
          (tapeAt (a:=a) j o i q k) ((Ballot.gate j.s l z i).action k)
      else tapeAt (a:=a) j o i q k := by
  obtain ⟨c,e⟩ := exists_add_of_le lo
  have small : c < 3 := by omega
  have price := fee j.s l a.scale
  have due : tickAt j (pitch j o i) q = Rain.turn j.s l + (2*j.s.Q+3*z+c) := by
    rw [e,edgeAge,Nat.add_assoc]
  obtain ⟨job,old,_,out⟩ :=
    fire a j row i site q t start stop event l _ (by omega) due
  have paid := Pulse.header (s:=j.s) a.scale (Ballot.bankLimit l)
  have safe := Pulse.dedicated paid.toDedicated z
  rw [out,Ballot.firingGate lim small job ok ((safe i site).1.2.2 k),old,e]
  simp only [Nat.add_right_inj]

theorem still : StillGoal := by
  intro g K a δ j o b u v₀ l row z size i site k ok off t here lo hi
  have cut₀ := podium (a:=a) row site size.le
  have le := atOrBefore cut₀ here lo
  have before : Rain.turn j.s l ≤ tickAt j (pitch j o i) (bankTime (a:=a) j o u v₀ l i z) := by
    rw [cut₀.2.2.1]
    exact Nat.le_add_right _ _
  apply preserve a j row i site _ t cut₀.1.le le here.2 before
    (fun m => m k = board (a:=a) j o u v₀ l z i k) rfl
  intro q w start after endAt act good
  have low := cut₀.2.2.1.ge.trans (minAge (a:=a) row site cut₀.1.le after (endAt.trans here.2) act)
  have high := (ordered a j row i site q t start (act.before.le.trans endAt) here.2).trans_lt hi
  rw [ticket (a:=a) row site size ok start (endAt.trans here.2) act low high,off,actBit,ite_self]
  exact good

theorem operand (row : Band j o u v₀ b l) (sync : Sync (a:=a) j o u v₀ l) (site : i < j.s.Q)
    (lim : z < (Ballot.plan j.s l).duration)
    (start : u ≤ q) (stop : t ≤ v₀) (event : PhysicalRead j.A (pitch j o i) q t)
    (live : tickAt j (pitch j o i) q = edgeAge j.s l z + 1)
    (r : Ref) (st : Pulse.stable j.s.Q i (Ballot.gate j.s l z) r) :
    Live.Caller.PulseIO.operand (eye a j o i q) r =
      Parity.source (Ballot.focus (board (a:=a) j o u v₀ l z)) i r := by
  obtain ⟨ok,pos,bound,off⟩ := st
  have valid : q ∈ Set.Icc u v₀ := ⟨start,event.before.le.trans stop⟩
  have price := fee j.s l a.scale
  have due : tickAt j (pitch j o i) q = Rain.turn j.s l + (2*j.s.Q+3*z+1) := by
    rw [live,edgeAge,Nat.add_assoc]
  have budget : 2*j.s.Q+3*z+1 < 512*j.s.Q := by omega
  rw [Pulse.addresses (x:=fun _ => Ballot.focus (board (a:=a) j o u v₀ l z)) (t:=0)]
  simp only [Ballot.focus,ite_eq_left ok]
  cases side : r.1 with
  | none =>
    have old := (fire a j row i site q t start stop event l _ budget due).2.1
    rw [Live.Caller.PulseIO.ground _ ok side,old]
    have e : Pulse.cell i r = i := by simp [Pulse.cell,side]
    rw [e] at off ⊢
    exact still a j l row z lim i site _ ok off _ valid (by omega) (by omega)
  | some d =>
    have e : Pulse.cell i r = if d then i+1 else i-1 := by cases d <;> simp [Pulse.cell,side]
    rw [e] at bound off ⊢
    have good : d = false → 0 < i := fun f => pos (by rw [side,f])
    obtain ⟨vis,eq⟩ := peers a j row site valid d good bound
    obtain ⟨lo,hi⟩ := sync i site q valid _ (by omega) (by omega) due d good bound
    rw [Live.Caller.PulseIO.side _ ok side vis,eq]
    exact still a j l row z lim _ bound _ ok off _ valid (by unfold edgeAge;omega) (by unfold edgeAge;omega)

theorem phase : PhaseGoal := by
  intro g K a δ j o b u v₀ l row sync z size i site k _
  rw [Nat.zero_add]
  change i < j.s.Q at site
  let age := edgeAge j.s l z
  let old := board (a:=a) j o u v₀ l z
  let new := board (a:=a) j o u v₀ l (z+1)
  let source := Parity.source (Ballot.focus old) i
  let op := (Ballot.gate j.s l z i).action k
  change Ballot.focus new i k = actBit source (Ballot.focus old i k) op
  have paid := Pulse.header (s:=j.s) a.scale (Ballot.bankLimit l)
  have safe := Pulse.dedicated paid.toDedicated z
  by_cases no : ¬own k
  · have h : op = .keep := by by_contra h;exact no (((safe i site).2 k h).1)
    simp only [h,actBit,Ballot.focus,ite_eq_right no]
  have ok := of_not_not no
  have price := fee j.s l a.scale
  have born := podium (a:=a) row site size.le
  have exit := podium (a:=a) row site (show z+1 ≤ (Ballot.plan j.s l).duration from size)
  have nextAge : Rain.turn j.s l + (2*j.s.Q+3*(z+1)) = age+3 := by
    unfold age edgeAge;omega
  rw [nextAge] at exit
  obtain ⟨base,max⟩ := extent j.s l
  simp only [Ballot.focus,ite_eq_left ok]
  by_cases h : op = .keep
  · rw [h,actBit]
    have overlap := atOrBefore born ⟨exit.1.le,exit.2.1⟩ (by rw [exit.2.2.1]; unfold age edgeAge;omega)
    exact preserve a j row i site _ _ born.1.le overlap exit.2.1
      ((Nat.le_add_right _ _).trans born.2.2.1.ge)
      (fun m => m k = old i k) rfl (by
        intro q w start after fin act prev
        have lower := born.2.2.1.ge.trans (minAge (a:=a) row site born.1.le after
          (fin.trans exit.2.1) act)
        have upper := exit.2.2.2 q ⟨start,act.before.trans_le fin⟩
        unfold op at h
        rw [ticket (a:=a) row site size ok start (fin.trans exit.2.1) act lower upper,h,actBit,ite_self]
        exact prev)
  have start : Rain.turn j.s l < age + 2 := by unfold age edgeAge;omega
  have cap : age + 2 ≤ Rain.turn j.s l + 347*j.s.Q := by unfold age edgeAge;omega
  obtain ⟨hit,q,started,read,ageq⟩ := cut a j row i site (age+2) start cap
  have yes : tickAt j (pitch j o i) q = edgeAge j.s l z + 1 := by change _ = age+1;omega
  have initial :
      tapeAt (a:=a) j o i (face (a:=a) j o u v₀ i (age+2)) k =
        actBit source (old i k) op := by
    rw [ticket (a:=a) row site size ok started.le hit.2.1 read
      (by rw [yes];omega) (by rw [yes];omega),ite_eq_left yes]
    exact Pulse.depends ((safe i site).2 k h).2 h (operand (a:=a) row sync site size started.le hit.2.1 read yes) _ _
  have overlap := atOrBefore hit ⟨exit.1.le,exit.2.1⟩ (by rw [exit.2.2.1];omega)
  exact preserve a j row i site _ _ hit.1.le overlap exit.2.1 (start.le.trans hit.2.2.1.ge)
    (fun m => m k = actBit source (old i k) op) initial (by
      intro q w init after fin act prev
      have lower := hit.2.2.1.ge.trans (minAge (a:=a) row site hit.1.le after
        (fin.trans exit.2.1) act)
      have upper := exit.2.2.2 q ⟨init,act.before.trans_le fin⟩
      rw [ticket (a:=a) row site size ok init (fin.trans exit.2.1) act
        (by change age ≤ _;omega) upper,ite_eq_right (by change _ ≠ age+1;omega)]
      exact prev)


end Wing
end
end Gacs.Paper.Frontier.Cradle.Glass

