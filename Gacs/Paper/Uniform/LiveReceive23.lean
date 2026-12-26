module

public import Gacs.Paper.Uniform.LiveReception23
public import Gacs.Paper.Uniform.LiveTapTerm23

@[expose] public section

/- Every narrow bit and the whole latch of the patched receiver, on the deployed
call, inside the old register budget 246. -/
namespace Gacs.Paper.Uniform.Live.Fit23
open Twelve Template Access
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {m : ℕ} (p : Access.Plan) {tap : Sample → Seal23.Tap} (tc : TapCode m tap)

abbrev sel (tap : Sample → Seal23.Tap) (x : Sample) (raw : Memory) : Memory :=
  Seal23.select x.s.Q (Seal23.spacing x.s) (current x).head.addr.toNat (T x) (looks (input x)) (tap x) raw

/-- The patched result at the actual call. -/
def rawly (x : Sample) : Effect :=
  rawIssue p.codec x.s (p.cfg x.s) (looks (input x)) (cut x) (adv x) (same x)

def after (tap : Sample → Seal23.Tap) (x : Sample) : Effect :=
  Seal23.patch x.s.Q (Seal23.spacing x.s) x.s (p.cfg x.s) (looks (input x)) (tap x) (cut x)
    (rawly p x)

theorem after_call (x : Sample) : (p.call x).effect = after p realTap x := reply p x

def hot (x : Sample) : Bool :=
  p.mode == .guarded && (current x).head.member && !(cut x) && decide (T x < x.s.compute)

theorem after_mail (x : Sample) : (after p tap x).mail =
    if hot p x then sel tap x (rawly p x).mail else (rawly p x).mail :=
  Seal23.patch_mail _ _ _ _ _ _ _ _

theorem after_orders (x : Sample) : (after p tap x).orders = (rawly p x).orders := rfl

def hotF : Flag m 161 (hot p) :=
  let a := Flag.both (Flag.bit (m := m) (d := 65) (p.mode == .guarded)) (Access.member m)
  let c := Test.flag ((Access.age m).lt ((Form.use compute : Form m 1 _).widen))
  Flag.both (Flag.both (a.widen (e := 159)) ((Flag.neg ((crossed m).widen (e := 157))).widen)) (c.widen (e := 160))

def heldF (j hi : Bool) : Flag m 67 (fun x => (Old x).narrow (Slot.box (Slot.retrieved j) hi)) :=
  bitF m _ (by cases j <;> cases hi <;> decide)

def recvF : Flag m 47 (fun x => (Old x).latch.receiving) := Access.receiving m

abbrev resetB (x : Sample) := decide (0 < T x/Seal23.spacing x.s ∧ T x/Seal23.spacing x.s ≤ 512) &&
    T x%Seal23.spacing x.s == 0
abbrev listenB (x : Sample) := decide (0 < T x/Seal23.spacing x.s ∧ T x/Seal23.spacing x.s ≤ 512) &&
    decide (0 < T x%Seal23.spacing x.s ∧ T x%Seal23.spacing x.s < 4096*x.s.Q)

abbrev got (tap : Sample → Seal23.Tap) (x : Sample) (j : Bool) : Seal23.Pair :=
  Seal23.receive (Old x) (resetB x) (listenB x) (tap x) j

theorem received (o : Memory) (r l : Bool) (t : Seal23.Tap) (j : Bool) (g : Seal23.Pair → Bool)
    (z : g ⟨false,false,false⟩ = false) :
    (if (!o.latch.receiving) = true then g (Seal23.localPair o j) else if r = true then false else
      if l = true then (if (t j).isSome = true then g ((t j).getD default) else g (Seal23.localPair o j))
      else g (Seal23.localPair o j)) = g (Seal23.receive o r l t j) := by
  unfold Seal23.receive
  cases o.latch.receiving <;> cases r <;> cases l <;> cases t j <;> simp [z]

/-- One projection of the received pair. All three share this circuit. -/
def fieldF (j : Bool) (g : Seal23.Pair → Bool) (z : g ⟨false,false,false⟩ = false)
    (old : Flag m 67 (fun x => g (Seal23.localPair (Old x) j)))
    (new : Flag m 160 (fun x => g ((tap x j).getD default))) :
    Flag m 170 (fun x => g (got tap x j)) :=
  let fresh := Flag.choose (Flag.yes (tc.seen j)) new (old.widen (e := 160))
  let a := Flag.choose (Flag.yes ((listenF m).widen (e := 162))) fresh (old.widen (e := 162))
  let b := Flag.choose (Flag.yes ((resetF m).widen (e := 164))) (Flag.bit false) a
  let c := Flag.choose (Flag.yes ((Flag.neg ((recvF (m := m)).widen (e := 48))).widen (e := 166)))
    (old.widen (e := 166)) b
  (c.widen (e := 170)).change (fun x _ => congrArg Bool.toNat
    (received (Old x) (resetB x) (listenB x) (tap x) j g z))

def loF (j : Bool) : Flag m 170 (fun x => (got tap x j).lo) :=
  fieldF tc j Seal23.Pair.lo rfl (heldF j false) (tc.lo j)
def hiF (j : Bool) : Flag m 170 (fun x => (got tap x j).hi) :=
  fieldF tc j Seal23.Pair.hi rfl (heldF j true) (tc.hi j)
def adjacentF (j : Bool) : Flag m 170 (fun x => (got tap x j).adj) :=
  fieldF tc j Seal23.Pair.adj rfl (adjF m j) (tc.adj j)

def insideF (d : Bool) : Flag m 71 (fun x => if d then decide ((current x).head.addr.toNat+1 < x.s.Q)
    else decide (0 < (current x).head.addr.toNat)) := by
  cases d
  · exact (Test.flag (Form.use (((Signed.lit (d := 0) 0).widen (k := 62)).lt (headIn none).addr) :
      Test m 66 (fun x => (0:ℤ) < (current x).head.addr))).widen.change (by
        intro x _; simp)
  · let e : Test m 67 (fun x => (current x).head.addr + 1 < (x.s.Q:ℤ)) :=
      Form.use (((headIn none).addr.add ((Signed.lit (d := 0) 1).widen (k := 62))).lt ((Signed.ofNat sizeQ).widen (k := 63)))
    exact (Test.flag e).widen.change (by
      intro x _
      have h := (stages x.s).1
      apply congrArg Bool.toNat
      simp only [↓reduceIte,decide_eq_decide]
      omega)

def flowF (d : Bool) : Flag m 90 (fun x => Seal23.poll x.s.Q (current x).head.addr.toNat (spoken x) (looks (input x)) d) :=
  let near : Flag m 67 (fun x => ((looks (input x)).side d).old.narrow (16+d.toNat)) :=
    Access.tap m (some d) ⟨16+d.toNat,by cases d <;> decide⟩
  (Flag.either ((spokenF m).widen (e := 81)) ((Flag.both (insideF d) near.widen).widen (e := 81))).widen


/-- The new narrow bit of the selector, or none where it copies the raw result. -/
def owned (i : ℕ) : Bool := (decide (4 ≤ i) && decide (i < 8)) || (decide (10 ≤ i) && decide (i ≤ 18))

theorem select_other (x : Sample) (r : Memory) (i : ℕ) (h : owned i = false) :
    (sel tap x r).narrow i = r.narrow i := by
  have : ¬(4 ≤ i ∧ i < 8) ∧ ¬(10 ≤ i ∧ i < 16) ∧ i ≠ 16 ∧ i ≠ 17 ∧ i ≠ 18 := by
    simp [owned] at h; omega
  obtain ⟨a,b,c,d,e⟩ := this
  simp [sel,Seal23.select,a,b,c,d,e]

theorem select_owned (x : Sample) (r r' : Memory) (i : ℕ) (h : owned i = true) :
    (sel tap x r).narrow i = (sel tap x r').narrow i := by
  have : (4 ≤ i ∧ i < 8) ∨ (10 ≤ i ∧ i < 16) ∨ i = 16 ∨ i = 17 ∨ i = 18 := by
    simp [owned] at h; omega
  rcases this with a|a|a|a|a
  · simp [sel,Seal23.select,a]
  · have : ¬(4 ≤ i ∧ i < 8) := by omega
    simp [sel,Seal23.select,a,this]
  all_goals subst a; simp [sel,Seal23.select]

def pairF (i : ℕ) (h : 4 ≤ i ∧ i < 8) : Flag m 220 (fun x => (sel tap x {}).narrow i) := by
  by_cases e : i%2 = 0
  · exact (loF tc (decide (6 ≤ i))).widen.change (by
      intro x _; simp [sel,Seal23.select,h,e,got,resetB,listenB]; rfl)
  exact (hiF tc (decide (6 ≤ i))).widen.change (by
      intro x _; simp [sel,Seal23.select,h,e,got,resetB,listenB]; rfl)

/-- Storage: first the opening sample of the group, then the echoes. -/
def holdF (i : ℕ) (h : 10 ≤ i ∧ i < 16) : Flag m 220 (fun x => (sel tap x {}).narrow i) :=
  let g := Flag.both (cutF m) (firstF m)
  let old : Flag m 90 (fun x => (Old x).narrow i) := (bitF m i (by unfold Ribbon.count; omega)).widen
  let heard : Flag m 90 (fun x => (Old x).narrow 16 || (Old x).narrow 17) := (echoF m).widen
  let early : Flag m 71 (fun x => decide (turn x < 2)) := (Test.flag ((turnF m).lt (Form.const 2))).widen
  let late : Flag m 71 (fun x => decide (2 ≤ turn x)) := (Test.flag ((Form.const 2).le (turnF m))).widen
  let first : Flag m 90 (fun x => (voting x && since x == 6*x.s.Q) && i == 10 && decide (turn x < 2)) :=
    (Flag.both (Flag.both (snapF m) (Flag.bit (i == 10))) (early.widen (e := 72))).widen
  let place : Flag m 71 (fun x => i == 9+turn x) :=
    ofTest m (((Form.const i).eq (((Form.const 9).add (turnF m)))).widen (e := 71)) (by simp)
  let next : Flag m 90 (fun x => (voting x && since x == 6*x.s.Q) && i == 9+turn x && decide (2 ≤ turn x)) :=
    (Flag.both (Flag.both (snapF m) place) (late.widen (e := 72))).widen
  let one : Flag m 91 (fun x => turn x == 1) := (ofTest m ((turnF m).eq (Form.const 1)) (by simp)).widen
  let two : Flag m 94 (fun x => (turn x == 1 && (Old x).narrow 10) || ((Old x).narrow 16 || (Old x).narrow 17)) :=
    Flag.either (Flag.both one (bitF m 10).widen) (heard.widen (e := 92))
  let a := Flag.choose (Flag.yes next) heard old
  let b := Flag.choose (Flag.yes (first.widen (e := 94))) two (a.widen (e := 94))
  (Flag.choose (Flag.yes (g.widen (e := 96))) ((componentF m (i-10) (by omega)).widen (e := 96)) b).widen.change (by
      intro x _
      have : ¬(4 ≤ i ∧ i < 8) := by omega
      simp only [sel,Seal23.select,h,this,and_self,↓reduceIte]; rfl)

def laneF (d : Bool) : Flag m 220 (fun x => (sel tap x {}).narrow (16+d.toNat)) :=
  (Flag.choose (Flag.yes ((waveF m).widen (e := 90))) (flowF d)
    ((bitF m (16+d.toNat) (by cases d <;> decide)).widen (e := 90))).widen.change (by
      intro x _; cases d <;> simp [sel,Seal23.select,turn,since,spoken,voting] <;> rfl)

def vetoF : Flag m 220 (fun x => (sel tap x {}).narrow 18) :=
  let old := bitF m 18
  let new := Flag.both ((Flag.neg ((firstF m).widen (e := 69))).widen (e := 95))
    ((Flag.either (old.widen (e := 90)) (anyF m)).widen (e := 95))
  (Flag.choose (Flag.yes ((cutF m).widen (e := 96))) new (old.widen (e := 96))).widen.change (by
      intro x _; simp [sel,Seal23.select]; rfl)

def ownF (i : ℕ) (h : owned i = true) : Flag m 220 (fun x => (sel tap x {}).narrow i) := by
  by_cases a : 4 ≤ i ∧ i < 8
  · exact pairF tc i a
  by_cases b : 10 ≤ i ∧ i < 16
  · exact holdF i b
  by_cases c : i = 16
  · subst c; exact laneF false
  by_cases d : i = 17
  · subst d; exact laneF true
  have e : i = 18 := by simp [owned] at h; omega
  subst e; exact vetoF

/-- NARROW FIT. The old writer stays at 246 and so does the new one. -/
def narrowF (raw : ∀ i : Fin Ribbon.count, Flag m 246 (fun x => (rawly p x).mail.narrow i.val))
    (i : Fin Ribbon.count) : Flag m 246 (fun x => (after p tap x).mail.narrow i.val) := by
  by_cases h : owned i.val = true
  · exact (Flag.before (hotF p) (ownF tc i.val h) (raw i) (by decide) (by decide)).change (by
      intro x _
      dsimp only
      rw [after_mail]
      by_cases k : hot p x = true
      · simp only [k,↓reduceIte]; rw [select_owned x {} (rawly p x).mail i.val h]
      · simp only [k,↓reduceIte,Bool.false_eq_true])
  exact (raw i).change (by
      intro x _
      dsimp only
      rw [after_mail]
      split
      · rw [select_other x _ i.val (Bool.eq_false_iff.mpr h)]
      · rfl)

theorem opened (a b : ℕ) (c o : Bool) (n : Thread) :
    (if decide (a < b) = true then true else (o && (!c || Seal23.major5 n))) =
      (if a < b then true else o && (!c || Seal23.major5 n)) := by
  by_cases h : a < b <;> simp [h]

/-- The latch keeps every old field except the two adjacency bits and the open bit. -/
def openF : Flag m 100 (fun x => (sel tap x {}).latch.receiving) :=
  let early := Test.flag ((Access.age m).lt ((step m).widen (e := 62)))
  let stay := Flag.either ((Flag.neg ((commitF m).widen (e := 79)))) (majorF m)
  let old := Flag.both ((recvF (m := m)).widen (e := 82)) stay
  (Flag.choose (Flag.yes (early.widen (e := 83))) (Flag.bit true) old).widen.change (by
    intro x _
    apply congrArg Bool.toNat
    exact opened (T x) (Seal23.spacing x.s) _ (Old x).latch.receiving (Old x).narrow)

def receptionF : Reception m 180 (fun x => (sel tap x {}).latch) :=
  ⟨(openF (tap := tap)).widen,fun j =>
    let a := previous m j
    ⟨a.age.widen,((adjacentF tc j).widen (e := 180)).change (fun _ _ => rfl),a.doomed.widen,a.newborn.widen,a.atAge.widen⟩⟩

def latchF (raw : Encoded m 246 (fun x => Store.latch x.s) (fun x => (rawly p x).mail.latch)) : Encoded m 246 (fun x => Store.latch x.s) (fun x => (after p tap x).mail.latch) :=
  (Form.before (Flag.yes (hotF p)) (receptionF tc).encode raw
    (by decide) (by decide)).change (by
      intro x _
      dsimp only
      rw [after_mail]
      by_cases k : hot p x = true
      · simp only [k,↓reduceIte]; rfl
      · simp only [k,↓reduceIte,Bool.false_eq_true])

end
end Gacs.Paper.Uniform.Live.Fit23
