module

public import Gacs.Paper.Uniform.LiveOperation

/-! I → F. The expression for each physical slot describes
a move and a separate lower-priority local operation. Fixed
addresses specialize at program generation. A variable
destination uses an actual comparator in each slot. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Template
open scoped Classical
noncomputable section

structure Wiring (m d : ℕ) (v : Sample → Orders) where
  put : Duo m d (fun t => (v t).put)
  get : Duo m d (fun t => (v t).get)
  move : ∀ j, Link m d (fun t => placeOf ((v t).move j))
  act : ∀ j, Operation m d (fun t => (v t).action j)

namespace Wiring
variable {m d e : ℕ} {v u : Sample → Orders} {a : Sample → Act} {s : Sample → ℕ}
  {k : Sample → Bool} {b : Sample → ℕ}

def clear : Wiring m (d+1) (fun _ => {}) :=
  ⟨Duo.none,Duo.none,fun _ => Link.fixed (none,0),fun _ => Operation.fixed .keep⟩

def widen (a : Wiring m d u) (h : d ≤ e := by decide) : Wiring m e u :=
  ⟨a.put.widen h,a.get.widen h,fun i => (a.move i).widen h,fun i => (a.act i).widen h⟩

def rename (a : Wiring m d u) (h : ∀ t, u t = v t) : Wiring m d v := (funext h) ▸ a

def choose {p : Sample → Prop} [DecidablePred p] (c : Test m d p)
    (x : Wiring m d u) (y : Wiring m d v) :
    Wiring m (d+2) (fun t => if p t then u t else v t) :=
  ⟨(Duo.choose c x.put y.put).rename (by intro t _; by_cases h : p t <;> simp [h]),
    (Duo.choose c x.get y.get).rename (by intro t _; by_cases h : p t <;> simp [h]),
    fun i => (Link.choose c (x.move i) (y.move i)).rename
      (by intro t; by_cases h : p t <;> simp [h]),
    fun i => (Operation.choose c (x.act i) (y.act i)).rename
      (by intro t _; by_cases h : p t <;> simp [h])⟩

def post (x : Wiring m (d+1) u) (z : Form m (d+1) s) (i : Form m (d+1) b) :
    Wiring m (d+1) (fun t => {u t with put := some (s t,b t)}) :=
  ⟨Duo.pair z i,x.get,x.move,x.act⟩

def read (x : Wiring m (d+1) u) (z : Form m (d+1) s) (i : Form m (d+1) b) :
    Wiring m (d+1) (fun t => {u t with get := some (s t,b t)}) :=
  ⟨x.put,Duo.pair z i,x.move,x.act⟩

def set (x : Wiring m d u) (j : ℕ) (op : Operation m d a) :
    Wiring m d (fun t => (u t).act j (a t)) :=
  ⟨x.put,x.get,x.move,fun i => by
    by_cases h : i = j
    · exact op.rename (by simp [Orders.act,h])
    exact (x.act i).rename (by simp [Orders.act,h])⟩

def setPeer (x : Wiring m d u) (j : ℕ) (op : Link m d (fun t => (some (k t),b t))) :
    Wiring m d (fun t => (u t).take j (some (k t),b t)) :=
  ⟨x.put,x.get,fun i => by
    by_cases h : i = j
    · exact op.rename (by simp [Orders.take,h,placeOf])
    exact (x.move i).rename (by simp [Orders.take,h]),x.act⟩

def write (x : Wiring m (d+5) u) (j : Form m (d+1) s) (op : Operation m (d+5) a) :
    Wiring m (d+7) (fun t => (u t).act (s t) (a t)) :=
  ⟨x.put.widen (by omega),x.get.widen (by omega),fun i => (x.move i).widen (by omega),
    fun i => Operation.choose ((Form.const i).eq j) op (x.act i)⟩

def peer (x : Wiring m (d+5) u) (j : Form m (d+1) s)
    (op : Link m (d+5) (fun t => (some (k t),b t))) :
    Wiring m (d+7) (fun t => (u t).take (s t) (some (k t),b t)) :=
  ⟨x.put.widen (by omega),x.get.widen (by omega),fun i =>
    (Link.choose ((Form.const i).eq j) op (x.move i)).rename (by
      intro t
      by_cases h : i = s t <;> simp [h,Orders.take,placeOf]),
    fun i => (x.act i).widen (by omega)⟩

end Wiring
end
end Gacs.Paper.Uniform.Live
