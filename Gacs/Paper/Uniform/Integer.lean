module

public import Gacs.Paper.Uniform.Gate

/-! I → Upper.emit. Signed offsets and pins are represented by
differences of unsigned temporaries. Comparisons cross-add before
the test. The toNat operation itself is truncated subtraction. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve
open scoped Classical
noncomputable section

structure Signed (d : ℕ) (f : Sample → ℤ) where
  pos : Sample → ℕ
  neg : Sample → ℕ
  up : Num d pos
  down : Num d neg
  diff : ∀ x, (pos x:ℤ) - neg x = f x

namespace Signed
variable {d k : ℕ} {f g : Sample → ℤ} {a : Sample → ℕ}

def ofNat (n : Num (d+1) a) : Signed (d+1) (fun x => (a x:ℤ)) :=
  ⟨a,fun _ => 0,n,Num.lit 0,by intro x; simp⟩

def lit (v : ℤ) : Signed (d+1) (fun _ => v) :=
  ⟨fun _ => v.toNat,fun _ => (-v).toNat,Num.lit _,Num.lit _,by intro x; omega⟩

def widen (a : Signed d f) (h : d ≤ k := by decide) : Signed k f :=
  ⟨a.pos,a.neg,a.up.widen h,a.down.widen h,a.diff⟩

def rename (a : Signed d f) (e : ∀ x, f x = g x) : Signed d g :=
  ⟨a.pos,a.neg,a.up,a.down,fun x => (a.diff x).trans (e x)⟩

def flip (a : Signed d f) : Signed d (fun x => -f x) :=
  ⟨a.neg,a.pos,a.down,a.up,by intro x; rw [← a.diff]; ring⟩

def add (a : Signed d f) (b : Signed d g) : Signed (d+1) (fun x => f x + g x) :=
  ⟨_,_,a.up.add b.up,a.down.add b.down,by intro x; rw [← a.diff,← b.diff]; push_cast; ring⟩

def sub (a : Signed d f) (b : Signed d g) : Signed (d+1) (fun x => f x - g x) :=
  (a.add b.flip).rename (fun _ => (sub_eq_add_neg _ _).symm)

def mul (a : Signed d f) (b : Signed d g) : Signed (d+2) (fun x => f x * g x) :=
  ⟨_,_,(a.up.mul b.up).add (a.down.mul b.down),(a.up.mul b.down).add (a.down.mul b.up),
    by intro x; rw [← a.diff,← b.diff]; push_cast; ring⟩

def toNat (a : Signed d f) : Num (d+1) (fun x => (f x).toNat) :=
  (a.up.sub a.down).rename (by intro x; have := a.diff x; omega)

def eq (a : Signed d f) (b : Signed d g) : Gate (d+5) (fun x => f x = g x) :=
  ((a.up.add b.down).eq (b.up.add a.down)).rewrite
    (by intro x; have := a.diff x; have := b.diff x; omega)

def lt (a : Signed d f) (b : Signed d g) : Gate (d+4) (fun x => f x < g x) :=
  ((a.up.add b.down).lt (b.up.add a.down)).rewrite
    (by intro x; have := a.diff x; have := b.diff x; omega)

def le (a : Signed d f) (b : Signed d g) : Gate (d+4) (fun x => f x ≤ g x) :=
  ((a.up.add b.down).le (b.up.add a.down)).rewrite
    (by intro x; have := a.diff x; have := b.diff x; omega)

def abs (a : Signed d f) : Signed (d+2) (fun x => |f x|) :=
  (ofNat ((a.up.sub a.down).add (a.down.sub a.up))).rename
    (by intro x; rw [← a.diff]; simp only [abs_eq_max_neg]; omega)

def ite {p : Sample → Prop} [DecidablePred p] (c : Gate d p) (a : Signed d f) (b : Signed d g) :
    Signed (d+2) (fun x => if p x then f x else g x) :=
  ⟨_,_,choose c a.up b.up,choose c a.down b.down,by
    intro x; by_cases h : p x <;> simp [h,a.diff,b.diff]⟩

theorem rem (x y n : ℕ) (h : 0 < n) :
    (((x%n+n-y%n)%n:ℕ):ℤ) = ((x:ℤ) - y) % n := by
  have u := Nat.mod_lt y h
  have k : y%n ≤ x%n+n := by omega
  rw [Int.natCast_emod,Int.natCast_sub k,Int.natCast_add,
    Int.natCast_emod,Int.natCast_emod]
  rw [Int.sub_emod,Int.add_emod]
  simp only [Int.emod_self,Int.emod_emod,add_zero]
  rw [← Int.sub_emod]

def mod (v : Signed d f) (n : Num d a) (e : ∀ x, 0 < a x) :
    Signed (d+4) (fun x => f x % a x) :=
  let h := (v.up.mod n).add (n.widen (Nat.le_succ _))
  let t := h.sub ((v.down.mod n).widen (Nat.le_succ _))
  (ofNat (t.mod (n.widen (by omega)))).rename (by
    intro x; rw [← v.diff]; exact rem _ _ _ (e x))

end Signed
end
end Gacs.Paper.Uniform.Template
