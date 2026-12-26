module

public import Gacs.Paper.Uniform.LivePaceMove23
public import Gacs.Paper.Uniform.LiveSign23

@[expose] public section

/- Signal E as a literal term, and the rack that carries it. -/
namespace Gacs.Paper.Uniform.Live.Fit23
open Twelve Template Access
open scoped Classical Template.Eval Control
noncomputable section
set_option maxHeartbeats 800000

variable (m : ℕ)

def hereA : Signed 62 (fun x => (current x.blur).head.addr) :=
  (headIn none).addr.rename (by intro x; change _ = (x.blur.seen.center.2).core.val.addr.val; rw [seen x]; rfl)
def thereA (j : Bool) : Signed 62 (fun x => (side j x.blur).head.addr) :=
  (headIn (some j)).addr.rename (by intro x; rw [(sensed j x.blur).1,seen x]; rfl)

def coordS (d : Bool) {f : Sample → ℤ} (a : Signed 62 f) : Signed 64 (fun x => Sign23.coord x.s d (f x)) := by
  cases d
  · exact ((((Signed.ofNat sizeQ).sub (Signed.lit 1)).widen (k := 62)).sub a).widen
  · exact a.widen

def endS : Signed 2 (fun x => (x.s.Q:ℤ)-1) := (Signed.ofNat sizeQ).sub (Signed.lit 1)

def gateF {n : ℕ} {p : Sample → Prop} {b : Sample → Bool} (a : Gate n (fun x => p x.blur))
    (h : ∀ x, p x ↔ b x = true) : Flag m n b :=
  (Form.use (f := fun x => if p x then 1 else 0) a).change (by
    intro x _; have := h x; by_cases k : p x <;> cases e : b x <;> simp_all)

def laneG (l : Bool) {f : Sample → ℤ} (a : Signed 64 (fun x => f x.blur)) : Flag m 70 (fun x => Sign23.lane x.s l (f x)) := by
  cases l
  · exact (gateF m (p := fun x => (x.s.Q:ℤ)-1 ≤ f x ∧ f x ≤ 2*(x.s.Q:ℤ)-2)
      (Gate.and (Signed.le (endS.widen (k := 64)) a)
        (Signed.le a ((((Signed.ofNat ((Num.lit 2).mul sizeQ)).sub (Signed.lit 2)).rename
          (g := fun x => 2*(x.s.Q:ℤ)-2) (by intro x; push_cast; rfl)).widen (k := 64)))) (by intro x; simp [Sign23.lane])).widen
  · exact (gateF m (p := fun x => 1-(x.s.Q:ℤ) ≤ f x ∧ f x ≤ (x.s.Q:ℤ)-1)
      (Gate.and (Signed.le (((Signed.lit (d := 0) 1).sub (Signed.ofNat sizeQ)).widen (k := 64)) a)
        (Signed.le a (endS.widen (k := 64)))) (by intro x; simp [Sign23.lane])).widen

abbrev aB (d : Bool) (x : Sample) : ℤ := Sign23.coord x.s d (current x).head.addr
abbrev bB (d : Bool) (x : Sample) : ℤ := Sign23.coord x.s d (side (!d) x).head.addr

def litF (d l : Bool) : Flag m 71 (fun x => Sign23.lit ((pre x).side (!d)) d l) :=
  let p := sideChannel m (!d) d l .age
  (Packet.widen p (e := 69)).any (fun _ => Stamp.adj) p.tag.adj.widen

def safeF : Flag m 70 (fun x => safe x.s (some (current x).head.age)) :=
  let mg := (waitFor m).widen (e := 62)
  let lo := (Test.flag (mg.lt (Access.age m))).widen (e := 69)
  let hi := (Test.flag (((Access.age m).add mg).le ((Form.use process : Form m 1 (fun x => x.s.process)).widen (e := 63)))).widen (e := 69)
  (Flag.both lo hi).change (by
    intro x _; apply congrArg Bool.toNat; apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true]
    exact ⟨fun h => decide_eq_true ⟨of_decide_eq_true h.1,of_decide_eq_true h.2⟩,
      fun h => ⟨decide_eq_true (of_decide_eq_true h).1,decide_eq_true (of_decide_eq_true h).2⟩⟩)

def causeF (d l : Bool) : Flag m 90 (fun x => Sign23.cause x.s (pre x) d l) :=
  let a : Signed 64 (fun x => aB d x.blur) := coordS d hereA
  let b : Signed 64 (fun x => bB d x.blur) := coordS d (thereA (!d))
  let top := gateF m (p := fun x => aB d x = (x.s.Q:ℤ)-1) (a.eq (endS.widen)) (b := fun x => decide (aB d x = (x.s.Q:ℤ)-1)) (by simp)
  let own := Flag.both (Flag.bit (d := 71) (!l)) (Flag.both (top.widen (e := 71)) (Flag.both ((Access.member m).widen (e := 70)) ((safeF m)))|>.widen)
  let near := gateF m (p := fun x => bB d x + 1 = aB d x) ((b.add (Signed.lit 1)).eq a.widen) (b := fun x => decide (bB d x + 1 = aB d x)) (by simp)
  let touch : Flag m 72 (fun x => (looks (input x)).adjacent (!d)) :=
    (Form.use ((adj (!d)).rename (by
      intro x; change (x.seen.adjacent (!d)).toNat = ((looks (input x.blur)).adjacent (!d)).toNat
      rw [(sensed (!d) x.blur).2.2.2.2,seen x])) : Flag m 30 (fun x => (looks (input x)).adjacent (!d))).widen
  let along := Flag.both (touch.widen (e := 74)) (Flag.both (near.widen (e := 73)) (Flag.both ((laneG m l b).widen (e := 72)) ((litF m d l).widen (e := 72))))
  let low := gateF m (p := fun x => aB d x ≤ 0) (a.le (Signed.lit 0)) (b := fun x => decide (aB d x ≤ 0)) (by simp)
  let seam := gateF m (p := fun x => aB d x = 0 ∨ bB d x = (x.s.Q:ℤ)-1)
    (Gate.or (a.eq (Signed.lit 0)) (b.eq (endS.widen))) (b := fun x => decide (aB d x = 0 ∨ bB d x = (x.s.Q:ℤ)-1)) (by simp)
  let cross := Flag.both (Flag.bit (d := 74) l) (Flag.both (low.widen (e := 74)) (Flag.both (seam.widen (e := 73))
    (Flag.both ((laneG m false b).widen (e := 72)) ((litF m d false).widen (e := 72)))))
  let live : Flag m 65 (fun x => (side (!d) x).head.live) := looksAt m (!d)
  ((Flag.either (own.widen (e := 80)) (Flag.both (live.widen (e := 79)) ((Flag.either (along.widen (e := 76)) cross).widen (e := 79)))).widen).change
    (by intro x _; rfl)

end
end Gacs.Paper.Uniform.Live.Fit23
