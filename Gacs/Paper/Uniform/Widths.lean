module

public import Gacs.Paper.Uniform.Input

/-! I → Upper.emit. All level-dependent binary shift values come
from four named powers of two. The machine multiplies them when
a product of several formats is needed. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Thirteen Fourteen Frontier
open Binary (Format)
open scoped Classical
noncomputable section

def shiftAddr : Radix 1 (fun x => Binary.address x.s) := Num.named 18 (fun _ => rfl)
def shiftAge : Radix 1 (fun x => Binary.number x.s.U) := Num.named 19 (fun _ => rfl)
def shiftSize : Radix 1 (fun x => Binary.number (5*x.s.Q+1)) := Num.named 20 (fun _ => rfl)
def shiftEnd : Radix 1 (fun x => Binary.number (x.s.U+5*x.s.plan.R*x.s.Q)) :=
  Num.named 21 (fun _ => rfl)

/-- Given the existing age radix, only two choices remain for the
extra register. This needs no additional level-specific parameter. -/
theorem residenceShift (u : ℕ) (hu : 1 < u) :
    (if 100*u+1 ≤ 64*2^Nat.clog 2 u then 64*2^Nat.clog 2 u else 128*2^Nat.clog 2 u) =
      2^Nat.clog 2 (100*u+1) := by
  have a := Nat.le_pow_clog (by decide : 1 < 2) u
  have b : 2^Nat.clog 2 u < 2*u := by
    have p := Nat.clog_pos (by decide : 1 < 2) hu
    have q := Nat.pow_pred_clog_lt_self 2 hu
    calc
      _ = 2^(Nat.clog 2 u).pred * 2 := by
        rw [←pow_succ,show (Nat.clog 2 u).pred + 1 = Nat.clog 2 u from Nat.succ_pred_eq_of_pos p]
      _ < 2*u := by omega
  split
  · rename_i k
    have lo : Nat.clog 2 u+5 < Nat.clog 2 (100*u+1) := by
      rw [Nat.lt_clog_iff_pow_lt (by decide : 1 < 2),pow_add]
      norm_num; omega
    have hi : Nat.clog 2 (100*u+1) ≤ Nat.clog 2 u+6 := by
      apply Nat.clog_le_of_le_pow
      rw [pow_add]; norm_num; omega
    rw [show Nat.clog 2 (100*u+1) = Nat.clog 2 u+6 by omega,pow_add]
    norm_num; omega
  rename_i k
  have lo : Nat.clog 2 u+6 < Nat.clog 2 (100*u+1) := by
    rw [Nat.lt_clog_iff_pow_lt (by decide : 1 < 2),pow_add]
    norm_num; omega
  have hi : Nat.clog 2 (100*u+1) ≤ Nat.clog 2 u+7 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]; norm_num; omega
  rw [show Nat.clog 2 (100*u+1) = Nat.clog 2 u+7 by omega,pow_add]
  norm_num; omega

def residenceCap : Num 2 (fun x => 100*x.s.U) := (Num.lit 100).mul sizeU

def shiftResidence : Radix 8 (fun x => Binary.number (100*x.s.U+1)) :=
  let small := (Num.lit 64).mul shiftAge
  let large := (Num.lit 128).mul shiftAge
  let limit := residenceCap.add (Num.lit 1)
  (choose (Num.le limit small.widen) small.widen large.widen).rename
    (fun x => residenceShift x.s.U (by
      have lo := (stages x.s).1
      unfold Level.U
      omega))

def fixedShift {α : Type} (A : Format α) : Radix 1 (fun _ => A) :=
  Num.lit (2^A.width)

def shiftBit := fixedShift Binary.bit
def shiftKind := fixedShift Binary.kind

def shiftEnds : Radix 2 (fun x => Binary.both (Binary.address x.s)) :=
  Radix.pair (A := fun x => Binary.address x.s) (B := fun x => Binary.address x.s)
    shiftAddr shiftAddr

def shiftHead : Radix 5 (fun x => Binary.head x.s) :=
  ((shiftKind.widen (k := 4)).mul ((shiftAddr.widen (k := 3)).mul
    ((shiftAge.widen (k := 2)).mul (shiftBit.mul shiftBit)))).rename (by
      intro x
      change _ = 2^((Binary.kind).width+((Binary.address x.s).width+
        ((Binary.number x.s.U).width+(Binary.bit.width+Binary.bit.width))))
      simp only [pow_add])

def shiftCell : Radix 8 (fun x => Binary.cell x.s) :=
  let bits := fixedShift (Binary.both Binary.bit)
  let last := shiftEnd.mul (fixedShift Binary.pin)
  let start := (shiftAge.widen (k := 2)).mul last
  let dom := (shiftBit.widen (k := 3)).mul start
  let size := (shiftSize.widen (k := 4)).mul dom
  let birth := (bits.widen (k := 5)).mul size
  let grow := (bits.widen (k := 6)).mul birth
  ((shiftHead.widen (k := 7)).mul grow).rename (by
    intro x
    change _ = 2^((Binary.head x.s).width+((Binary.both Binary.bit).width+
      ((Binary.both Binary.bit).width+((Binary.number (5*x.s.Q+1)).width+
      (Binary.bit.width+((Binary.number x.s.U).width+
      ((Binary.number (x.s.U+5*x.s.plan.R*x.s.Q)).width+Binary.pin.width)))))))
    simp only [pow_add])

theorem numberOf_addr {s : Level} (a : Address s) :
    numberOf (Binary.address s) a = (a.val+2*s.Q).toNat :=
  numberOf_fin (5*s.Q) ⟨_,by have h := a.property; rw [Set.mem_Ico] at h; omega⟩

theorem numberOf_pin (a : Pin) :
    numberOf Binary.pin a = (a.val+reach).toNat :=
  numberOf_fin (2*reach+1) ⟨_,by have h := a.property; rw [Set.mem_Icc] at h; omega⟩

theorem numberOf_depth (a : Depth) : numberOf Binary.depth a = a.val :=
  numberOf_fin _ ⟨a.val,Nat.lt_succ_of_le a.property.2⟩

variable {d : ℕ} {a : ∀ x : Sample, Address x.s} {p : Sample → Pin}

def addressBase : Num 2 (fun x => 2*x.s.Q) := (Num.lit 2).mul sizeQ

def Block.address (v : Block (d+2) (fun x => Binary.address x.s) a) :
    Signed (d+2) (fun x => (a x).val) :=
  ⟨_,_,v,addressBase.widen (by omega),by
    intro x; rw [numberOf_addr]; have h := (a x).property; rw [Set.mem_Ico] at h; omega⟩

def Signed.address (a : ∀ x : Sample, Address x.s) (v : Signed (d+2) (fun x => (a x).val)) :
    Block (d+4) (fun x => Binary.address x.s) a :=
  (v.add (Signed.ofNat (addressBase.widen (by omega)))).toNat.rename (by
    intro x; rw [numberOf_addr]; push_cast; rfl)

def Block.pin (v : Block (d+1) (fun _ => Binary.pin) p) :
    Signed (d+1) (fun x => (p x).val) :=
  ⟨_,_,v,Num.lit reach,by
    intro x; rw [numberOf_pin]; have h := (p x).property; rw [Set.mem_Icc] at h; omega⟩

def Signed.pin (p : Sample → Pin) (v : Signed (d+1) (fun x => (p x).val)) :
    Block (d+3) (fun _ => Binary.pin) p :=
  (v.add (Signed.lit reach)).toNat.rename (fun _ => (numberOf_pin _).symm)

end
end Gacs.Paper.Uniform.Template
