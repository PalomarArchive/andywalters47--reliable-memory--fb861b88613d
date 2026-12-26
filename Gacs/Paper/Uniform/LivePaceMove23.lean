module

public import Gacs.Paper.Uniform.LivePaceTerm23
public import Gacs.Paper.Uniform.LivePaceShape23

@[expose] public section

/- The shift itself: which index, which packet, which source box. -/
namespace Gacs.Paper.Uniform.Live.Fit23
open Twelve Template Access Pace23
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable (m : ℕ) (k land : Bool)

abbrev up (f : Field) : Packet m 90 (peerAt k land true f) := peerF m k land true f
abbrev dat (f : Field) (x : Sample) : Stamp := (up m k land f).data x

def validF {v : Sample → Stamp} (t : Tag m 90 v) : Flag m 95 (fun x => valid (G x) (v x)) :=
  let q : Form m 90 (fun x => x.s.Q) := (Form.use sizeQ : Form m 1 _).widen
  (Flag.both (Test.flag (t.origin.eq t.target)) ((Test.flag (t.target.lt q)).widen (e := 94))).change
    (by intro x _; apply congrArg Bool.toNat; apply Bool.eq_iff_iff.mpr; simp [valid]; intro _; rfl)

/-- A peer packet is present and well formed. -/
abbrev soundB (f : Field) (x : Sample) : Bool := (peerAt k land true f x).isSome && valid (G x) (dat m k land f x)
def soundF (f : Field) : Flag m 97 (soundB m k land f) :=
  (Flag.both ((up m k land f).seen.widen (e := 96)) ((validF m (up m k land f).tag).widen (e := 96)))

abbrev nextB (x : Sample) : ℕ := Pace23.next (G x) ((current x).old.rack k land .newborn)
def nextF : Form m 100 (nextB k land) :=
  let p := mineF m k land .newborn
  let v := validF m p.tag
  let one := p.tag.target.add (Form.const 1)
  let w := Test.flag (one.lt ((Form.use sizeQ : Form m 1 (fun x => x.s.Q)).widen))
  let c := Flag.both (p.seen.widen (e := 96)) (Flag.both v w.widen).widen
  (Form.choose (Flag.yes c) (one.widen (e := 97)) (Form.const 0)).widen.change (by
    intro x _
    rcases p.exact x with h|h
    · simp only [nextB,Pace23.next,h,Option.isSome_some,Bool.true_and]; rfl
    · simp only [nextB,Pace23.next,h]; rfl)

/-- The addressed index of the step. -/
abbrev indexB (x : Sample) : ℕ :=
  if (portAt k land true x).isSome = true then (if soundB m k land .newborn x = true then (dat m k land .newborn x).target else 0)
  else nextB k land x
def indexF : Form m 104 (indexB m k land) :=
  Form.choose (Flag.yes ((hasF m k land true).widen (e := 102)))
    ((Form.choose (Flag.yes (soundF m k land .newborn)) ((up m k land .newborn).tag.target.widen (e := 97))
      (Form.const 0)).widen (e := 102)) ((nextF m k land).widen (e := 102))

abbrev passB (x : Sample) : Bool :=
  soundB m k land .newborn x && (soundB m k land .util x && soundB m k land .pay x && soundB m k land .doomed x) &&
  ((dat m k land .util x).target == (dat m k land .newborn x).target &&
   (dat m k land .pay x).target == (dat m k land .newborn x).target &&
   (dat m k land .doomed x).target == (dat m k land .newborn x).target)
def passF : Flag m 101 (passB m k land) :=
  let t (f : Field) : Flag m 94 (fun x => (dat m k land f x).target == (dat m k land .newborn x).target) :=
    ofTest m ((up m k land f).tag.target.eq (up m k land .newborn).tag.target) (by simp)
  Flag.both (Flag.both ((soundF m k land .newborn).widen (e := 99))
      (Flag.both (Flag.both (soundF m k land .util) (soundF m k land .pay)) ((soundF m k land .doomed).widen (e := 98))))
    ((Flag.both (Flag.both (t .util) (t .pay)) ((t .doomed).widen (e := 95))).widen (e := 100))

abbrev bornB (x : Sample) : Bool :=
  !land && (current x).head.member && (current x).head.addr == (indexB m k land x : ℤ)
def bornF : Flag m 112 (bornB m k land) :=
  (Flag.both (Flag.both (Flag.bit (d := 65) (!land)) (Access.member m)).widen
    ((atSlot (d := 40) ((indexF m k land).widen)).widen (e := 111)))

abbrev laneB (x : Sample) : Bool := (portAt k land true x).getD false

theorem advance_eq (x : Sample) : Pace23.advance (G x) (pre x) k land =
    if bornB m k land x = true then Pace23.born (current x).head
    else if passB m k land x = true then
      ⟨stamped (leg (!k) x) (dat m k land .newborn x),true,
        .move (stamped (leg (!k) x) (dat m k land .doomed x)) (track k (laneB k land x) .doomed),
        .move (stamped (leg (!k) x) (dat m k land .util x)) (track k (laneB k land x) .util),
        .move (stamped (leg (!k) x) (dat m k land .pay x)) (track k (laneB k land x) .pay)⟩
    else Pace23.blank (indexB m k land x) :=
  Pace23.advance_shape (G x) (pre x) k land (fun f => dat m k land f x) (fun f => (up m k land f).exact x)

/-- The seam decoration, one level above the peer packets. -/
def decoF {v : Sample → Stamp} (q : Tag m 90 v) : Tag m 94 (fun x => stamped (leg (!k) x) (v x)) := by
  let a := pick m (!k) (fun e => e == .touching)
  let b := pick m (!k) (fun e => e == .extended)
  exact {
    origin := Form.change q.origin.widen (by intro x _; cases leg (!k) x <;> rfl)
    target := Form.change q.target.widen (by intro x _; cases leg (!k) x <;> rfl)
    posted := Form.change q.posted.widen (by intro x _; cases leg (!k) x <;> rfl)
    flag := Form.change q.flag.widen (by intro x _; dsimp only; cases leg (!k) x <;> rfl)
    adj := Form.change (Flag.choose ((Flag.yes a).widen (e := 92)) (Flag.bit true)
      (Flag.choose ((Flag.yes b).widen (e := 90)) (Flag.bit false) q.adj))
        (by intro x _; dsimp only; cases leg (!k) x <;> rfl) }

def laneF' : Flag m 90 (laneB k land) :=
  (Flag.choose (Flag.yes ((blockF m k land true).widen (e := 88))) (Flag.bit false)
      ((pick m (!k) (fun e => (path e true land).getD false)).widen (e := 88))).change (by
        intro x _; dsimp only [laneB]; rw [port_eq]
        change (if _ then false else (path (leg (!k) x) true land).getD false).toNat =
          (Option.getD (if _ then none else path (leg (!k) x) true land) false).toNat
        split <;> rfl)

def boxF (f : Field) : Form m 92 (fun x => track k (laneB k land x) f) :=
  (Form.choose (Flag.yes (laneF' m k land)) (Form.const (track k true f)) (Form.const (track k false f))).change
    (by intro x _; cases laneB k land x <;> rfl)

/-- What a moved field does when the lane turns. -/
def shiftF (f h : Field) : Action m 116 (fun x =>
    if bornB m k land x = true then .post (issued (current x).head h)
    else if passB m k land x = true then .move (stamped (leg (!k) x) (dat m k land f x)) (track k (laneB k land x) f)
    else .clear) :=
  Action.choose (Flag.yes ((bornF m k land).widen (e := 114))) (Action.post ((issuedTag m h).widen (e := 114)))
    ((Action.choose (Flag.yes (passF m k land)) (Action.move ((decoF m k (up m k land f).tag).widen (e := 101))
      ((boxF m k land f).widen (e := 101))) Action.clear).widen (n := 114))

def placeF : Action m 116 (fun x => .post (Pace23.advance (G x) (pre x) k land).index) :=
  let blankTag : Tag m 104 (fun x => ⟨indexB m k land x,indexB m k land x,0,false,false⟩) :=
    ⟨indexF m k land,indexF m k land,Form.const 0,Flag.bit false,Flag.bit false⟩
  (Action.choose (Flag.yes ((bornF m k land).widen (e := 114))) (Action.post ((issuedTag m .newborn).widen (e := 114)))
    ((Action.choose (Flag.yes ((passF m k land).widen (e := 104))) (Action.post ((decoF m k (up m k land .newborn).tag).widen (e := 104)))
      (Action.post blankTag)).widen (n := 114))).rename (by
        intro x; rw [advance_eq m]; split
        · rfl
        split <;> rfl)

def markF : Tag m 104 (fun x => Pace23.marker (current x).head (ownAge k land x) (Pace23.ready (G x) (pre x) k land)) := by
  let a := mineF m k land .age
  let r := readyF m k land
  let old : Form m 98 (fun x => rest (ownAge k land x) - 1) :=
    let t := a.tag.target
    let some2 := Form.choose ((Form.const 2).le t) (Form.const 1) ((t.sub (Form.const 1)).widen (e := 93))
    (Form.choose (Flag.yes (a.seen.widen (e := 95))) some2 (Form.const 0)).widen.change (by
      intro x _
      rcases a.exact x with h|h
      · simp only [ownAge,rest,h,Option.isSome_some,↓reduceIte,Option.map_some,Option.getD_some]
        split <;> omega
      · simp only [ownAge,rest,h]; rfl)
  let n : Form m 104 (fun x => if Pace23.ready (G x) (pre x) k land = true then 2 else rest (ownAge k land x) - 1) :=
    Form.choose (Flag.yes r) (Form.const 2) old.widen
  let p : Flag m 92 (fun x => phase (ownAge k land x)) := phaseF m a
  let f : Flag m 104 (fun x => if Pace23.ready (G x) (pre x) k land = true then !phase (ownAge k land x) else phase (ownAge k land x)) :=
    Flag.choose (Flag.yes r) ((Flag.neg p).widen (e := 102)) (p.widen (e := 102))
  exact ⟨n,n,(Access.age m).widen (e := 104),f,Flag.bit false⟩

/-- Every field's edit in one Pace call. -/
def editF (f : Field) : Action m 118 (fun x => (Pace23.physical x.s (pre x) k land).edit f) := by
  let r := Flag.yes ((readyF m k land).widen (e := 116))
  have shape (x : Sample) : Pace23.physical x.s (pre x) k land =
      ⟨Pace23.marker (current x).head (ownAge k land x) (Pace23.ready (G x) (pre x) k land),
        if Pace23.ready (G x) (pre x) k land = true then some (Pace23.advance (G x) (pre x) k land) else none,
        (Pace23.physical x.s (pre x) k land).tap⟩ := by
    unfold Pace23.physical Pace23.step; dsimp only; split <;> simp_all <;> rfl
  cases f
  · exact ((Action.post (markF m k land)).widen (n := 118)).rename (by intro x; rw [shape]; rfl)
  · exact (Action.choose r (shiftF m k land .doomed .doomed) Action.keep).rename (by
      intro x; rw [shape]; split
      · simp only [Pace23.Call.edit]; rw [advance_eq m]; split; · rfl
        split <;> rfl
      · rfl)
  · exact (Action.choose r (placeF m k land) Action.keep).rename (by
      intro x; rw [shape]; split <;> rfl)
  · exact (Action.choose r (shiftF m k land .util .util) Action.keep).rename (by
      intro x; rw [shape]; split
      · simp only [Pace23.Call.edit]; rw [advance_eq m]; split; · rfl
        split <;> rfl
      · rfl)
  · exact (Action.choose r (shiftF m k land .pay .pay) Action.keep).rename (by
      intro x; rw [shape]; split
      · simp only [Pace23.Call.edit]; rw [advance_eq m]; split; · rfl
        split <;> rfl
      · rfl)

/-- PACE RACK FIT. Same guard, same 122 allowance, same rackOut. -/
def paceRack : Encoded m 179 (fun x => Store.rack x.s) (fun x => Pace23.sent x.s (pre x)) :=
  rackOut m _ (fun k l f => (sealedWrite .guarded l f
    (((editF m k l f).finish ((mineF m k l f).widen (e := 118))).widen (e := 122))).widen)

end
end Gacs.Paper.Uniform.Live.Fit23
