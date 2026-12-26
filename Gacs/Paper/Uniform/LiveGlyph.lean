module

public import Gacs.Paper.Uniform.LiveSpelling
public import Gacs.Paper.Uniform.BootSpelling

/-! I → 19.5. Spelling a single parameter word on Cpt.
Bit zero is the list continuation. Positions 1 through p
are the same numeral string already used by Interpr. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk
open Nine Template
open scoped Classical
noncomputable section

def ink (s : Bits) (o i : ℕ) : Bool :=
  if o ≤ i then (s[i-o]?).getD false else false
def tile (n : ℕ) := true :: number.write n
def width (n : ℕ) := 1 + Boot.p n

theorem tile_size (n : ℕ) : (tile n).length = width n := by
  rw [tile,List.length_cons,Boot.prefix_size,Nat.add_comm]; rfl

private theorem shift (s : Bits) {k : ℕ} (h : k ≠ 0) :
    (true::s)[k]? = s[k-1]? := by cases k; contradiction; rfl

theorem tile_at (n b i : ℕ) :
    ink (tile n) b i =
      (if b ≤ i ∧ i < width n + b then
        if i-b = 0 then true
        else if i-b = Boot.p n then false
        else if (i-b-1)%2 = 0 then true else n.testBit ((i-b-1)/2)
       else false) := by
  by_cases k : b ≤ i ∧ i < width n + b
  · have u : i-b ≤ Boot.p n := by unfold width at k; omega
    rw [ink,ite_eq_left k.1,ite_eq_left k]
    by_cases e : i-b = 0
    · rw [e]; rfl
    rw [ite_eq_right e,tile,shift _ e,
      Boot.header_digit _ _ (by omega) u,Option.getD_some,Boot.digit,
      Nat.testBit_eq_decide_div_mod_eq]
  rw [ink,ite_eq_right k]
  split
  · rw [List.getElem?_eq_none (by rw [tile_size]; omega)]; rfl
  rfl

variable {m : ℕ} {f o i : Sample → ℕ}

def size (x : Form m 32 f) : Form m 41 (fun t => Boot.p (f t)) :=
  ((Form.const 2).mul x.digitsCount).add (Form.const 1) |>.widen

def tileWidth (x : Form m 32 f) : Form m 49 (fun t => width (f t)) :=
  ((Form.const 1).add (size x)).widen

def bit (x : Form m 32 f) (b : Form m 50 o) (k : Form m 68 i) :
    Flag m 99 (fun t => ink (tile (f t)) (o t) (i t)) := by
  let j := k.sub b.widen
  let r := j.sub (Form.const 1)
  let d := x.widen.bitAt (r.div (Form.const 2))
  let even := (r.mod (Form.const 2)).eq (Form.const 0)
  let l := Flag.choose even (Flag.bit true) d.widen
  let endAt := j.eq (size x).widen
  let q := Flag.choose endAt.widen (Flag.bit false) l
  let value := Flag.choose (j.eq (Form.const 0)).widen (Flag.bit true) q
  let enabled := Test.both (b.widen.le k) (k.lt ((tileWidth x).append b).widen)
  exact (Flag.choose enabled.widen value (Flag.bit false)).widen.change (by
    intro t _
    exact congrArg Bool.toNat (tile_at _ _ _).symm)

end
end Gacs.Paper.Uniform.Live.Desk
