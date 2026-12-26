module

public import Gacs.Paper.Uniform.LiveParityKeep

/-! §19.1. The fixed check writer uses registers 80–97. Load
one immutable array from the old information, then compute each
check from that same array. A fresh address permutation delivers
each resulting bit to its physical parity ribbon. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


def held := 96
def ready := 97

/-- Pure address arithmetic, never field entries or output bits. -/
structure Shape where
  N : ℕ
  W : ℕ
  P : ℕ
  n : ℕ
  src : ℕ
  dst : ℕ
  order : Permute
  input : MapAt
  transport : MapAt
  target : MapAt

namespace Shape

variable (a : Shape)

def loadCost := scans a.N + 1
def load : Job := thenJob (scans a.N) (normalize a.N a.src a.input) (place result held)
def valueCost := price a.N a.W + 1
def value (z : ℕ) : Job :=
  thenJob (price a.N a.W) (reduce a.N a.W a.P a.n z held a.order) (place result ready)

def unload (z : ℕ) : Job := fun _ i =>
  if a.target i = z then write a.dst (.copy (none,result)) else {}

def sendCost := scans a.N + 1
def send (z : ℕ) : Job :=
  thenJob (scans a.N) (normalize a.N ready a.transport) (a.unload z)

def checkCost := a.valueCost + a.sendCost
def row (z : ℕ) : Job := thenJob a.valueCost (a.value z) (a.send z)

def stage : Job := fun z => a.row (z/a.checkCost) (z%a.checkCost)
def program : Job := thenJob a.loadCost a.load a.stage
def length := a.loadCost + 8*a.checkCost
def moment (t z : ℕ) := t + a.loadCost + z*a.checkCost

variable {a} {x : Trace} {z : ℕ}

def Run (a : Shape) (x : Trace) (t : ℕ) :=
  Plays a.N x t a.length a.program

theorem head (p : a.Run x t) : Plays a.N x t a.loadCost a.load := (split_run p).1

theorem step (p : a.Run x t) (e : z < 8) :
    Plays a.N x (a.moment t z) a.checkCost (a.row z) := by
  apply ((split_run p).2).block (u:=z*a.checkCost)
  · rw [← Nat.succ_mul];exact Nat.mul_le_mul_right _ e
  intro r h
  have v : 0 < a.checkCost := by unfold checkCost valueCost;omega
  rw [stage,Nat.mul_comm z,Nat.mul_add_div v,Nat.div_eq_of_lt h,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt h]

theorem begin_load (p : a.Run x t) (b : i < a.N) (e : a.input i < a.N)
    (free : External a.src) :
    x (a.moment t 0) i held = x t (a.input i) a.src := by
  obtain ⟨q,h⟩ := split_run (head p)
  rw [moment,zero_mul,Nat.add_zero,loadCost,← Nat.add_assoc,placed h b (by decide)]
  exact normalized q b e free

theorem next (a : Shape) (t z : ℕ) :
    a.moment t (z+1) = a.moment t z+a.checkCost := by
  rw [moment,moment,Nat.succ_mul];omega

theorem stop (a : Shape) (t : ℕ) :
    a.moment t 8 = t+a.length := by rw [moment,length,Nat.add_assoc]

end Shape


end
end Gacs.Paper.Uniform.Live.Parity

