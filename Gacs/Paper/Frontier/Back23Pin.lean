module

public import Gacs.Paper.Frontier.Glow23
public import Cont.Calmly

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Back23
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Access Stage Stage.Ballot
open WorkBand WorkBand.Cycle WorkBand.Cycle.MailTime
open WorkBand.Loading WorkBand.Loading.Post
open scoped Classical
noncomputable section
set_option maxRecDepth 4700
set_option maxHeartbeats 1200000
variable {g : Gacs.Paper.Frontier.Goal} {K : ℕ}
    {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)} {δ : ℝ} {j : Stage a.design δ}


/-- Stored signal E lives in the adjacency field of the age marker only. -/
def flag (j : Stage a.design δ) (x : ℤ) (v : Time) (d l : Bool) : Bool :=
  Glow23.glow (Caller.bank (a).frame j.n (j.h x v)) d l

def data (j : Stage a.design δ) (x : ℤ) (v : Time) := (j.cell (j.h x v)).2
def addr (j : Stage a.design δ) (x : ℤ) (v : Time) := (data j x v).core.val.addr.val
def coord (s : Level) (d : Bool) (z : ℤ) := Live.Mail.place s d z

def lane (s : Level) (l : Bool) (a : ℤ) :=
  if l then 1-(s.Q:ℤ) ≤ a ∧ a ≤ (s.Q:ℤ)-1
  else (s.Q:ℤ)-1 ≤ a ∧ a ≤ 2*(s.Q:ℤ)-2

def strip (s : Level) (X x : ℤ) : Prop :=
  X-2*(s.next.B:ℤ) ≤ x ∧ x < X+3*(s.next.B:ℤ)

def six (j : Stage a.design δ) : Time := 6*(j.s.Q:Time)*j.M.P.upper
def paid (j : Stage a.design δ) (q u : Time) := u ≤ q ∧ q ≤ u + six j

def source (j : Stage a.design δ) (x : ℤ) (v : Time) (d : Bool) :=
  (data j x v).kind = .member ∧ addr j x v = Twelve.endAddr j.s d ∧
  Live.safe j.s (some (data j x v).core.val.age.val) = true

/-- Local positive cases at an actual production. The peer is a neighbor at the
old read. Its actual rack and address are used. There is no premise about earlier signs. -/
def reason (j : Stage a.design δ) (x : ℤ) (u : Time) (d l : Bool) :=
  let a := coord j.s d (addr j x u)
  (l = false ∧ a = (j.s.Q:ℤ)-1 ∧ (data j x u).kind = .member ∧
    Live.safe j.s (some (data j x u).core.val.age.val) = true) ∨
  ∃ (y : ℤ) (p : Bool),
    let b := coord j.s d (addr j y u)
    Ten.neighbor j.M.L j.M.B (atTime j.h u) x (!d) y ∧
    (data j y u).kind.live ∧ flag j y u d p = true ∧ lane j.s p b ∧
    ((p = l ∧ b+1 = a ∧ y = Ten.shift x (!d) j.M.B) ∨
     (l = true ∧ p = false ∧ a ≤ 0 ∧ (a = 0 ∨ b = (j.s.Q:ℤ)-1)))

/-- The physical input contract is restricted in space and time. Every occupied
production writing a positive bit must preserve the old address and have a local cause.
Both laws are asked only of cells that come out occupied; `Back23Law` proves them. -/
structure Wide (e : j.Task) (q : Time) : Prop where
  lead : six j ≤ q
  guards : ∀ x, strip j.s e.x x → ∀ v, paid j q v → Fourteen.guard j.M j.h x v true
  birth : ∀ x, strip j.s e.x x → ∀ v, paid j q v → Ten.birth j.M.L j.h x v →
    (data j x v).kind.live → ∀ d l, flag j x v d l = false
  write : ∀ x, strip j.s e.x x → ∀ u v, paid j q u → paid j q v → u < v → j.M.L.present (j.h x u) →
    Ten.produced j.M.L j.M.Tr (Ten.neighborhood j.M.L j.M.B (atTime j.h u) x) (j.h x v) →
    (data j x v).kind.live → ∀ d l, flag j x v d l = true →
      (data j x u).kind.live ∧ addr j x u = addr j x v ∧ reason j x u d l

/-- A real dated end in the opposite upper neighborhood, both ends of the
read chain lying inside the paid region. No decoded visibility is asserted. -/
def Found (e : j.Task) (q : Time) (d : Bool) : Prop :=
  ∃ (o y : ℤ) (v : Time), v < q ∧ q < v + six j ∧
    Ten.nearSide j.s.next.B e.x (!d) o ∧ (j.s.next.B:ℤ) ≤ |o-e.x| ∧
    y = o + Twelve.endAddr j.s d * (j.s.B:ℤ) ∧ strip j.s e.x y ∧
    Fourteen.guard j.M j.h y v true ∧ source j y v d

def Goal : Prop :=
  ∀ {g : Gacs.Paper.Frontier.Goal} {K : ℕ}
    {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)} {δ : ℝ} {j : Stage a.design δ}
    {e : j.Task} {q : Time}
    {d : Bool} {i : ℕ}, Wide e q → i < j.s.Q →
    (data j (point j e.x i) q).kind = .member → addr j (point j e.x i) q = i →
    flag j (point j e.x i) q d true = true → Found e q d

end
end Gacs.Paper.Frontier.Cradle.Glass.Back23
