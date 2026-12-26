module

public import Gacs.Paper.Uniform.LiveParityReturn

/-! §19.3 → Packet. The data array is defined directly from
the old low spread, lane by lane. The mirrored parity addresses
are produced by the same local program for either side. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


namespace Layout
open RS.Stripes (lanes dimension)
variable {P A H N c src dst : ℕ}

/-- Wide gates execute in parallel at each old base-bit index. -/
abbrev Pass (c : ℕ) := Fin c → Trace

def pl (N P n A H src dst : ℕ) (side : Bool) : Shape where
  N := N
  W := 54*P
  P := P
  n := n
  src := src
  dst := dst
  order := fun g j => Stripes.logical n j g
  input := input P (54*P) A H side
  transport := transport P (54*P) A H side
  target := target P (54*P) A H side

def side (h : Fin (lanes P c)) := decide ((dimension h).1.val = 1)

def key (h : Fin (lanes P c)) := (dimension h).2.1.val
def base (h : Fin (lanes P c)) := (dimension h).2.2

def dataWord (d : ℕ) (X : Pass c) (A H t src : ℕ) (long : 8*P ≤ n) :
    Block (Stripes.Row (lanes P c) d) n :=
  fun y => Stripes.bundle fun h k =>
    let g := (Stripes.payloadPlace long c h (Fin.castAdd 8 y)).val
    X (base h) t (dataAt P A H (side h) g (key h) k.val) src

theorem datum (long : 8*P ≤ n) (h : Fin (lanes P c)) (y : Fin n) :
    let g := (Stripes.payloadPlace long c h (Fin.castAdd 8 y)).val
    ¬(8*key h ≤ g ∧ g < 8*key h+8) := by
  have b : 8*key h+8 ≤ n := by
    have z : key h < P := (dimension h).2.1.isLt
    omega
  intro g q
  have v := (Stripes.missing b (Stripes.exchange b (Fin.castAdd 8 y))).mpr q
  rw [Equiv.symm_apply_apply,Fin.val_castAdd] at v
  exact y.isLt.not_ge v

structure Enough (d N P n A H src dst : ℕ) : Prop where
  pair : 2 ≤ P
  long : 8*P ≤ n
  width : RS.width d = 54*P
  size : H = n*(54*P)
  room : n+2*4+1 ≤ 2^RS.width d
  virtual : (n+8)*(P*(54*P)) ≤ N
  actual : A+P*(2*H) ≤ N
  free : Shape.Safe src
  safe : Shape.Safe dst
  apart : src ≠ dst

variable {X : Pass c} (b : Enough d N P n A H src dst)
include b

theorem written (h : Fin (lanes P c)) (z : Check) (q : Fin (RS.width d))
    (p : (pl N P n A H src dst (side h)).Run (X (base h)) t) :
    let a := pl N P n A H src dst (side h)
    let i := checkAt P A H (side h) (key h) z q
    let E := Stripes.payloadPlace b.long c
    X (base h) (t+a.length) i dst = Stripes.lane E
      ((Stripes.code d E b.room).encode (dataWord d X A H t src b.long)) h (Fin.natAdd n z) q := by
  have keylt : key h < P := (dimension h).2.1.isLt
  obtain ⟨fit,what,from_,_⟩ := directed b.pair keylt z.isLt b.long b.size
    (q.isLt.trans_eq b.width) b.actual (side h)
  apply Shape.complete (Stripes.payloadPlace b.long c) b.room
    (dataWord d X A H t src b.long) h p b.width.symm b.virtual
    (quiet b.free.1) b.safe keylt q (fun _ => rfl) _ fit what from_
  intro y k
  dsimp only [Shape.coord,pl,Stripes.split,dataWord]
  rw [input_at _ _ _ _ _ (k.isLt.trans_eq b.width) keylt,Stripes.stripe_bundle]
  exact ⟨data_inside b.pair keylt (Fin.isLt _) b.long b.size
    (datum b.long h y) (k.isLt.trans_eq b.width) b.actual,rfl⟩

end Layout


end
end Gacs.Paper.Uniform.Live.Parity

