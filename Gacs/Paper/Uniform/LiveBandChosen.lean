module

public import Gacs.Paper.Uniform.LiveBandVote

/-! §19.11. Follow each final high-band ballot through the real staggered member calls, regardless of unused high positions. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Bands
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z r : ℕ} {y : Wave.Triple s}


variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s) (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

variable {g : TableAt} {q : Task} (run : SpanAt v y n N g)
    (off : ∀ i t, t < N → g i t = q) (pos : 0 < N)
    (A : Ballot s q k a) (u : k < 30) (l : a+2 < 30)
    (addr : Wave.inside s.next i)
include run off pos A u l addr

set_option maxHeartbeats 650000 in
theorem chosen (bit : Fin (Seed.width s)) (value : Bool)
    (eq : ∀ j, a ≤ j → j ≤ a+2 → mark v d x i n j true bit = value) :
    mark v d x i (n+N) k true bit = value := by
  let t := date s.next i (n+N)-1
  let last := n+(N-1)
  have lo : date s.next i last ≤ t := by unfold last t date;omega
  have hi : t+1 = date s.next i (n+N) := by unfold t date;omega
  have before : t ≤ date s.next i (last+1) := by unfold last t date;omega
  have here : LocalCopy.during s.next i last t := by unfold LocalCopy.during last t date;omega
  have paid : LocalCopy.active s.next last := run.paid (by omega)
  have job (z : ℤ) (b : Wave.inside s.next z) :
      issuedAt v y z last = q := (run.row (N-1) (by omega) z b).trans (off _ _ (by omega))
  have stays (j : ℕ) (e : a ≤ j) (b : j ≤ a+2) :
      (d.pack v x t i).center (mailAt (highBox room (k:=j) (by omega))) bit = value := by
    have z : j < 30 := by omega
    have st := A.stable j e b
    have kept := keeps h reads md cd room z paid
      (fun i r => by rw [job i r];exact st) addr true lo before
    have a₀ := holds h reads md cd room z
      (run.start (N-1) _ (by omega) (fun _ _ _ => rfl))
      (fun i t e => by rw [off i t (by omega)];exact st)
    unfold oldWord at kept
    have kept := (part_box (d.array v (x+i) t) (highBox room z) 0).symm.trans kept
    exact (congrFun (kept.trans (a₀ i addr true)) bit).trans (eq _ e b)
  have cl := (h.sound t (by have := here.time addr (by have := lengths s.next paid;omega);omega) (here.late paid)).clock
  have r := instruction A (job i addr) d x t u
  have response := Recover.counting ((slots Access.fixed s).bus s)
    (v.out (extra m) (suffix m) (d.site v x t i)) (d.pack v x t i)
    (LocalCopy.outgoing v d x i t y last) (highBox room u) (highBox room (k:=a) (by omega))
    (highBox room (k:=a+1) (by omega)) (highBox room l) r.1 r.2 bit
  rw [stays a le_rfl (by omega),stays (a+1) (by omega) (by omega),stays (a+2) (by omega) le_rfl] at response
  rw [Bands.actual room u,← hi,Seed.next_mail cl x i reads.cost _,(LocalCopy.broad h reads addr paid here md cd.inner).1]
  exact response.trans (by cases value <;> rfl)


end
end Gacs.Paper.Uniform.Live.Parity.Bands
