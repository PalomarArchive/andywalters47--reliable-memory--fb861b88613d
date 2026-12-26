module

public import Gacs.Paper.Uniform.LiveFit23
public import Gacs.Paper.Uniform.LivePinBase23

@[expose] public section

/- The exact Seal23.select, as literal terms on the deployed sample. -/
namespace Gacs.Paper.Uniform.Live.Fit23
open Twelve Template Access
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable (m : ℕ)

abbrev T (x : Sample) := (current x).head.age
abbrev Old (x : Sample) : Memory := (current x).old

def q : Form m 1 (fun x => x.s.Q) := Form.use sizeQ
def step : Form m 9 (fun x => Seal23.spacing x.s) :=
  let r : Form m 1 (fun x => x.s.plan.R) := Form.use ratio
  let k : Form m 3 (fun x => x.s.plan.K) := Form.use Names.scale
  let p : Form m 4 (fun x => x.s.next.P) := Form.use Names.upperPackets
  let a := (k.widen (e := 5)).add (r.widen.mul p)
  ((Form.const 256).mul ((a.add (Form.const 1)).widen (e := 7))).mul (q m).widen

def count : Form m 63 (fun x => T x / Seal23.spacing x.s) := (Access.age m).div (step m).widen
def gone : Form m 63 (fun x => T x % Seal23.spacing x.s) := (Access.age m).mod (step m).widen
def times (k : ℕ) : Form m 2 (fun x => k*x.s.Q) := (Form.const k).mul (q m)
def openAt : Form m 3 (fun x => 4096*x.s.Q + x.s.Q) := (times m 4096).add (q m).widen

def ofTest {d : ℕ} {p : Sample → Prop} [DecidablePred p] {b : Sample → Bool}
    (a : Test m d p) (h : ∀ x, (p x ↔ b x = true)) : Flag m d b :=
  Form.change a (by intro x _; have := h x; by_cases k : p x <;> cases e : b x <;> simp_all)

def sampleF : Flag m 67 (fun x => decide (0 < T x/Seal23.spacing x.s ∧ T x/Seal23.spacing x.s ≤ 512)) :=
  ofTest m (((Form.const 0).lt (count m)).both ((count m).le (Form.const 512))) (by simp)
def resetF : Flag m 68 (fun x => decide (0 < T x/Seal23.spacing x.s ∧ T x/Seal23.spacing x.s ≤ 512) &&
    T x%Seal23.spacing x.s == 0) :=
  Flag.both (sampleF m) (ofTest m ((gone m).eq (Form.const 0)) (by simp))
def cutF : Flag m 68 (fun x => decide (0 < T x/Seal23.spacing x.s ∧ T x/Seal23.spacing x.s ≤ 512) &&
    T x%Seal23.spacing x.s == 4096*x.s.Q) :=
  Flag.both (sampleF m) (ofTest m ((gone m).eq (times m 4096).widen) (by simp))
def firstF : Flag m 68 (fun x => (T x/Seal23.spacing x.s)%16 == 1) :=
  ofTest m (((count m).mod (Form.const 16)).eq (Form.const 1)) (by simp)
def listenF : Flag m 68 (fun x => decide (0 < T x/Seal23.spacing x.s ∧ T x/Seal23.spacing x.s ≤ 512) &&
    decide (0 < T x%Seal23.spacing x.s ∧ T x%Seal23.spacing x.s < 4096*x.s.Q)) :=
  Flag.both (sampleF m) (ofTest m
    (((Form.const 0).lt (gone m)).both ((gone m).lt (times m 4096).widen)) (by simp))
def lastF : Flag m 69 (fun x => decide (0 < T x/Seal23.spacing x.s ∧ T x/Seal23.spacing x.s ≤ 512) &&
    (T x/Seal23.spacing x.s)%16 == 0) :=
  Flag.both (sampleF m).widen (ofTest m (((count m).mod (Form.const 16)).eq (Form.const 0)) (by simp))
/-- The band a cell is in after the last comparison, and its place there. -/
abbrev turn (x : Sample) : ℕ := (T x%Seal23.spacing x.s-(4096*x.s.Q+x.s.Q))/(12*x.s.Q)
abbrev since (x : Sample) : ℕ := (T x%Seal23.spacing x.s-(4096*x.s.Q+x.s.Q))%(12*x.s.Q)
def pastF : Form m 64 (fun x => T x%Seal23.spacing x.s-(4096*x.s.Q+x.s.Q)) := (gone m).sub (openAt m).widen
def turnF : Form m 65 turn := (pastF m).div (times m 12).widen
def sinceF : Form m 65 since := (pastF m).mod (times m 12).widen
abbrev voting (x : Sample) : Bool := (decide (0 < T x/Seal23.spacing x.s ∧ T x/Seal23.spacing x.s ≤ 512) &&
    (T x/Seal23.spacing x.s)%16 == 0) && decide (4096*x.s.Q+x.s.Q ≤ T x%Seal23.spacing x.s ∧ turn x < 7)
def votingF : Flag m 70 voting :=
  Flag.both (lastF m) (ofTest m
    ((((openAt m).widen (e := 65)).le ((gone m).widen (e := 65))).both ((turnF m).lt (Form.const 7))) (by simp))
def waveF : Flag m 71 (fun x => voting x && decide (since x ≤ 10*x.s.Q)) :=
  Flag.both (votingF m) (ofTest m (((sinceF m).le (times m 10).widen).widen (e := 70)) (by simp))
def snapF : Flag m 71 (fun x => voting x && since x == 6*x.s.Q) :=
  Flag.both (votingF m) (ofTest m (((sinceF m).eq (times m 6).widen).widen (e := 70)) (by simp))
def commitF : Flag m 70 (fun x => (decide (0 < T x/Seal23.spacing x.s ∧ T x/Seal23.spacing x.s ≤ 512) &&
    (T x/Seal23.spacing x.s)%16 == 0) && T x%Seal23.spacing x.s == 4096*x.s.Q+x.s.Q+84*x.s.Q) :=
  Flag.both (lastF m) (ofTest m (((gone m).eq (((openAt m).add (times m 84).widen).widen)).widen (e := 69))
    (by simp))

def bitF (n : ℕ) (h : n < Ribbon.count := by decide) : Flag m 67 (fun x => (Old x).narrow n) :=
  Access.tap m none ⟨n,h⟩
def adjF (j : Bool) : Flag m 67 (fun x => ((Old x).latch.port j).adj) := atAdj m none j

def componentF (r : ℕ) (h : r < 6) : Flag m 67 (fun x => Seal23.component (Old x) r) := by
  by_cases k : r < 4
  · exact (bitF m (4+r) (by unfold Ribbon.count; omega)).change
      (by intro x _; simp [Seal23.component,k])
  exact (adjF m (r == 5)).change (by intro x _; simp [Seal23.component,k])

def differF (r : ℕ) (h : r < 6) : Flag m 72 (fun x => (Old x).narrow (10+r) != Seal23.component (Old x) r) :=
  (Flag.neg (Test.flag (Flag.same (bitF m (10+r) (by unfold Ribbon.count; omega)) (componentF m r h)))).change
    (by intro x _; dsimp only; cases (Old x).narrow (10+r) <;> cases Seal23.component (Old x) r <;> rfl)

def anyF : Flag m 90 (fun x => Seal23.differs (Old x)) :=
  let a := Flag.either (differF m 0 (by decide)) (differF m 1 (by decide))
  let b := Flag.either a (differF m 2 (by decide)).widen
  let c := Flag.either b (differF m 3 (by decide)).widen
  let d := Flag.either c (differF m 4 (by decide)).widen
  let e := Flag.either d (differF m 5 (by decide)).widen
  (e.widen (e := 90)).change (by
    intro x _; simp only [Seal23.differs,List.any_cons,List.any_nil,Bool.or_false,Bool.or_assoc])

/-- The five echoes, counted. -/
def majorF : Flag m 80 (fun x => Seal23.major5 (Old x).narrow) :=
  let b (n : ℕ) (h : n < Ribbon.count := by decide) : Flag m 71 (fun x => (Old x).narrow n) := (bitF m n h).widen
  (Test.flag ((Form.const 3).le ((((((b 11).add (b 12)).add ((b 13).widen (e := 72))).add ((b 14).widen (e := 73))).add
    ((b 15).widen (e := 74)))))).widen.change (fun _ _ => rfl)

/-- What a cell says by itself in the present band. -/
abbrev spoken (x : Sample) : Bool := if turn x < 2 then (Old x).narrow 18
  else (current x).head.addr.toNat == Seal23.speak x.s.Q (turn x-2) && (Old x).narrow 10
def ownPlace : Form m 63 (fun x => (current x).head.addr.toNat) :=
  Form.use ((headIn none).addr.toNat)
def speakF : Form m 72 (fun x => Seal23.speak x.s.Q (turn x-2)) :=
  let a : Form m 66 (fun x => turn x-2) := (turnF m).sub (Form.const 2)
  let u : Form m 2 (fun x => x.s.Q/5) := (q m).div (Form.const 5)
  let v : Form m 2 (fun x => x.s.Q/10) := (q m).div (Form.const 10)
  ((a.mul u.widen).add v.widen).widen
def spokenF : Flag m 80 spoken :=
  let c : Test m 78 (fun x => turn x < 2) := ((turnF m).lt (Form.const 2)).widen
  let e : Flag m 76 (fun x => (current x).head.addr.toNat == Seal23.speak x.s.Q (turn x-2)) :=
    ofTest m (((ownPlace m).widen (e := 72)).eq (speakF m)) (by simp)
  Flag.choose c (bitF m 18).widen ((Flag.both e (bitF m 10).widen).widen (e := 78))

def echoF : Flag m 70 (fun x => (Old x).narrow 16 || (Old x).narrow 17) :=
  (Flag.either ((bitF m 16).widen (e := 68)) ((bitF m 17).widen (e := 68)))

end
end Gacs.Paper.Uniform.Live.Fit23
