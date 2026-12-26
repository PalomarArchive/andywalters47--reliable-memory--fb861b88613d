module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveLocalReceipt

/-! §18.5. When the two unit-width ranges coincide, the
advancing call is the local old-word copy. On this machine
unit width forces ordinary bank locations, since P ≥ 9. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


variable {Q d₀ d₁ d₂ : ℕ} {c : Copy} {w : Location}

variable {L : Place} {k : ℕ}

variable {N : ℕ}


def atSlice (v : Literal p m) (d : Seed s) (x : ℤ) (n : ℕ) (w : Location) (k : ℕ) :=
  word v d x (raw w k) n w.place (k % w.place.w)

theorem narrowBank (g : Allocated s L) (e : L.w = 1) :
    ∃ z, L = .bank z ∧ z < 60 := by
  cases L with
  | bank z => exact ⟨z,rfl,g⟩
  | stack w =>
    have h : 9 ≤ s.next.P := s.next.plan.wide.trans
      (Eleven.divides_colony s.next.plan s.next.n).1
    have a : w = 1 := e
    have b : w = s.next.P := g
    omega


variable {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (dry : ∀ z, Bare (p.codec z).wide)
    (room : Slot.boxes ≤ mailCount s)
include h reads md dry room

variable (a : inside s.next i) {l : Leg} (r : Day v y n l)
    (go : l.tick ≠ 0) (eq : l.route.src.start = l.route.dst.start)
include a r go eq

omit md dry room reads in
include root in
theorem sameOrder :
    let t := atEnd s.next i n
    let c := l.route
    outgoing v d x i t y n =
      c.remember (c.aligned i.toNat (Gacs.Paper.Uniform.Live.Deck23.lanesOf s.next (d.port v x t i) {})) := by
  let w := edgesAt v d x i (atEnd s.next i n) l.route.travel
  have cur := face_now (root:=root) h a r.now (last s.next i n).1
  have live : w.center.who.member = true := cur.2.2.2
  have site : w.center.who.addr = i := cur.2.1
  have stay : ¬(i < 0 ∨ (s.next.Q:ℤ) ≤ i) := by unfold inside at a;omega
  dsimp only
  rw [jobEnd a r]
  unfold w at live site
  simp only [Leg.step,live,site,Bool.true_or,Bool.not_true,Bool.false_or,
    decide_eq_false stay,Bool.false_eq_true,↓reduceIte,beq_iff_eq,go,eq]

theorem alignedRead (w : Ports s l.route) (f : l.route.src.place.w = 1)
    (g : l.route.dst.place.w = 1) (atSite : l.route.finish i.toNat = true) :
    word v d x i (n+1) l.route.dst.place 0 = word v d x i n l.route.src.place 0 := by
  obtain ⟨a₀,m₀,a₁⟩ := narrowBank w.source f
  obtain ⟨b₀,m₁,b₁⟩ := narrowBank w.sink g
  let A : Box s := ⟨a₀,smallBox room a₁⟩
  let B : Box s := ⟨b₀,smallBox room b₁⟩
  let t := atEnd s.next i n
  let c := l.route
  let o := Gacs.Paper.Uniform.Live.Deck23.lanesOf s.next (d.port v x t i) {}
  have out : outgoing v d x i t y n = c.remember (o.take b₀ (none,a₀)) := by
    rw [sameOrder (root:=root) h a r go eq]
    simp only [Copy.aligned,atSite,Bool.not_true,Bool.false_eq_true,↓reduceIte,m₀,m₁]
    rfl
  have z := (initial s.next (d.port v x t i) c).copyOut B b₁ A
  have b := rowRead h reads a r.now (last s.next i n).1 md dry B A none
    (by rw [out];exact z.1) (by rw [out];exact z.2)
  rw [(last s.next i n).2] at b
  refine Eq.trans ?_ (steady h reads a r.now (last s.next i n).1 md dry room
    w.source (show 0 < l.route.src.place.w by omega) (r.task _ a))
  unfold word oldWord
  rw [m₁,m₀,part_box _ B,part_box _ A]
  exact b

omit a r go eq in
theorem alignedEnd (b : Schedule v y n N c) (w : Ports s c)
    (rgt : Extent c.length s.next.Q c.dst) (e : c.src.start = c.dst.start)
    (f : c.src.place.w = 1) (g : c.dst.place.w = 1) (time : 0 < N)
    (z : k < c.length) :
    atSlice v d x (n+N+1) c.dst k = atSlice v d x n c.src k := by
  let i : ℤ := raw c.dst k
  have inCol : inside s.next i :=
    ⟨by unfold i;omega,Int.ofNat_lt.mpr ((rgt.bounds z).2.trans_le rgt.fits)⟩
  have here : c.finish i.toNat = true := decide_eq_true (rgt.bounds z)
  have same := alignedRead h reads md dry room inCol (b N le_rfl) time.ne' e w f g here
  have kept := fixedLeg h reads md dry room inCol b w.source (by omega : 0 < c.src.place.w)
    w.sink w.separate (Nat.le_succ N)
  have u : raw c.src k = raw c.dst k := by simp [raw,e,f,g]
  unfold atSlice; rw [u,f,g,Nat.mod_one]
  exact same.trans kept

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

