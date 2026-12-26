module

public import Gacs.Paper.Uniform.LiveParityActual

/-! §19.3. The real pair of payload code windows has the same information endpoint as the direct pass. Internal calls, including all intermediate parity times, need not simulate direct copies. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N b c k j z : ℕ}


namespace Repair
open Parity Parity.Pulse Parity.Pulse.BusRun

variable {src dst off A r : ℕ} {g : TableAt} {root : Turn.seat s.next x = 0}
    {y : Wave.Triple s}

theorem lowBits (room : Slot.boxes ≤ mailCount s) (b : k < 30)
    (j : Fin (Seed.width s)) (i : ℕ) :
    Repair.atAge v d x i n k j =
      Pulse.atAge s.next (board v d x) j n i (Live.low k) := by
  have h : Live.low k < mailCount s := (lower room b).isLt
  rw [Repair.atAge,observed _ _ _ _ _ room b,Pulse.atAge,board,dite_eq_left h]
  rfl

theorem immediate (w : SpanAt v y n N g) {V : ℕ}
    (time : off+V ≤ N) (pos : 0 < V)
    (f : ∀ i t, t < V → Simple p (g i (off+t))) :
    ∀ i, Wave.inside s.next i → Simple p (issuedAt v y i (n+off+V-1)) := by
  intro i b
  rw [show n+off+V-1=n+(off+(V-1)) by omega,w.row _ (by omega) i b]
  exact f _ _ (by omega)

variable (h : Colonies v d) (reads : TwoReads v d root y) (md : p.mode = .guarded)
    (room : Slot.boxes ≤ mailCount s)
    (w : SpanAt v y n N g)
    (bound : off+2*(visitAt p s 0).code ≤ N)
    (job : ∀ i z, z < 2*(visitAt p s 0).code → g i (off+z) =
      (visitAt p s i).payload false (.bank src A) (.bank dst A) z)
    (a : A ≤ 2*Live.span s.next)
    (l : src < 30) (u : dst < 30) (e : src ≠ dst)
include h reads md room w bound job a l u e

theorem payloadEnd (ok : Height.Scale s.plan r) (cd : p.codec = Syntax.program)
    (set : p.setup = 305) (z : enough s.next A) :
    tray v d x (n+off+2*(visitAt p s 0).code) dst A = tray v d x (n+off) src A := by
  have cc : (visitAt p s 0).code = Pulse.fee s.next := by unfold visitAt;rw [set];rfl
  rw [cc] at job bound ⊢
  have b₁ := begins_left h reads md set w bound (src:=src) (A:=A) (dst:=dst)
    (fun i t b => job i t b)
  have b₂ := begins_right h reads md set w bound (src:=src) (A:=A) (dst:=dst)
    (fun i t b => job i t b)
  have g₁ := BusRun.wide reads.cost room ok cd a l u e b₁
  have g₂ := BusRun.wide reads.cost room ok cd a l u e b₂
  let pos := Height.staging s.next A src dst
  have win : Pulse.Windows s.next pos (n+off) (Pulse.fee s.next) (board v d x) :=
    ⟨fun j => (g₁ j).1,fun j => (g₂ j).1,fun j => (g₁ j).2,fun j => (g₂ j).2⟩
  have o := fun j => Pulse.payload (s:=s.next) ok j a l u e
  have fit := Height.allowed s.next ok a (by omega : src < 40) (by omega : dst < 40) e
  rw [two_mul,← Nat.add_assoc]
  apply congrArg (Fabric.gather s.next)
  funext j k
  have r : A+j.val < pos.N := Int.ofNat_lt.mp (subcolumn z j).2
  rw [lowBits room u,lowBits room l]
  exact (Pulse.ending o win r (o false).low k).trans
    ((Layout.Spread.passed fit (Pulse.passage o win) k r).trans (Pulse.starting o win r (o false).src k))

theorem eitherPayload (cd : Writing p s) (z : enough s.next A)
    (pos : 0 < 2*(visitAt p s 0).code) :
    tray v d x (n+off+2*(visitAt p s 0).code) dst A = tray v d x (n+off) src A := by
  rcases cd with f|⟨f,b,r,ok⟩
  · have phase := w.segment off _ bound (Repair.modify dst (copyAct src))
      (by intro i t b;rw [job i t b];exact installs_copy _ _ _ _ _ _ u)
    exact recode h reads md (.inl f) room phase pos u l z (ite_eq_left rfl)
      (ite_eq_right e) (fun _ _ => straight f _)
  exact payloadEnd h reads md room w bound job a l u e ok f b z

end Repair


end
end Gacs.Paper.Uniform.Live.Systematic

