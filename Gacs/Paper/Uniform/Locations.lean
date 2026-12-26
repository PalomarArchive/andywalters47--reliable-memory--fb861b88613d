module

public import Gacs.Paper.Uniform.Range

/-! I → §9.14. All three sorts of endpoints are read from the
same serialized input. The bound on their values concerns the
number of shifts. No operand value is supplied by a proof. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Reader
open Nine Process
open Strong (Triple)
noncomputable section
variable {m q : ℕ} {p : Bits} {P : Rules} {F : Params} {r : Triple q}

structure Room (m : ℕ) (F : Params) (r : Triple q) : Prop where
  word : q ≤ m
  data : (sourceWords F r).length ≤ m

theorem Room.lookup (h : Room m F r) : (directory F).length ≤ m := by
  have l := h.data
  rw [sourceWords,List.length_append] at l; omega

/-- Literal interval endpoints in an indirect reference are
bounded explicitly. All named parameters used must be present. -/
def available (m : ℕ) (F : Params) : Endpoint → Prop
  | .literal _ => True
  | .frame i => i < F.length
  | .indirect _ s => s.first ≤ m ∧ s.past ≤ m

def fits (m : ℕ) (F : Params) (r : Triple q) (a : Endpoint) :=
  available m F a ∧ index r (resolve F a) ≤ m

def fitsSlice (m : ℕ) (F : Params) (r : Triple q) (a : Slice) :=
  fits m F r a.first ∧ fits m F r a.past

def named : Reader ℕ :=
  usingValue (paired getNumber) (Process.lookup.fromPort (fun v => (v.1,v.2.2.1)))

theorem named_run (i : ℕ) (h : Room m F r) (e : i < F.length) :
    Reads named m p (context P F r) (number.write i) (44*m+30)
      (asNat (F[i]?.getD [])) := by
  have u := lookup_run (m := m) (p := p) F (inputsOf r) i F[i]
    (List.getElem?_eq_getElem e) h.data
  have d := u.fromPort (A := ℕ × Context)
    (fun v : Col ℕ × Col Context => (v.1,v.2.2.1))
    (x := (i,context P F r)) (fun _ => rfl)
  have k := ((natural i p (context P F r)).paired.use d)
  rw [List.getElem?_eq_getElem e,Option.getD_some]
  have l := h.lookup
  have f := dir_bound F
  have g := Nat.log2_le_self i
  exact k.bound (by omega)

def boundary := option (option named fixedSlice) getNumber

theorem boundary_run (a : Endpoint) (h : Room m F r) (e : fits m F r a) :
    Reads boundary m p (context P F r) (endpoint.write a) (64*m+87)
      (index r (resolve F a)) := by
  cases a with
  | literal k =>
    have a := Nat.log2_le_self k
    have l : k ≤ m := e.2
    exact ((natural k _ _).left _).bound (by omega)
  | indirect j v =>
    have l : v.first ≤ m ∧ v.past ≤ m := e.1
    exact (((fixed_slice j v h.word l.1 l.2).left _).right _).bound (by omega)
  | frame i =>
    exact (((named_run i h e.1).right _).right _).bound (by omega)

def limits := sequence boundary boundary

theorem limits_run (a : Slice) (h : Room m F r) (e : fitsSlice m F r a) :
    Reads limits m p (context P F r) (slice.write a) (128*m+175)
      ((span (locate F a) r).first,(span (locate F a) r).past) :=
  ((boundary_run a.first h e.1).seq (boundary_run a.past h e.2)).bound (by omega)

def field := usingValue (sequence chooseWord limits) select

theorem field_run (a : Source) (h : Room m F r) (e : fitsSlice m F r a.field) :
    Reads field m p (context P F r) (fieldArg.write a) (152*m+199)
      (asNat (source r (operand F a))) :=
  (((which _).seq (limits_run a.field h e)).use
    (select_run (cell r a.side) _ _ h.word e.1.2 e.2.2)).bound (by omega)

end
end Gacs.Paper.Uniform.Reader
