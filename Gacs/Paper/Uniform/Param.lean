module

public import Gacs.Paper.Uniform.Division

/-! I → §9.14. A Param instruction reads either the original
My-rules bits or a parsed named value. The index may come from
an arbitrary raw word. Counting stops on an empty remainder,
so even a disabled guard with a huge address costs O(m) passes. -/

@[expose] public section

namespace Gacs.Paper.Uniform
open Nine
namespace Process
variable {p : Bits} {m : ℕ}

def seek : Process (ℕ × ℕ) (ℕ × ℕ) :=
  (positive.second ℕ).branch
    ((down.retain ℕ).branch ((pop.second ℕ).seq (keep _ true)) (keep _)) (keep _)

private theorem seek_run (d x i : ℕ) (hx : x < 2^d) (fit : x < 2^m) (hi : i < 2^m) :
    ∃ w, seek.loop.Run m p (i,x) (14*d+8) (w,x >>> i) false := by
  induction d generalizing i x with
  | zero =>
    have e : x=0 := by rw [pow_zero] at hx; omega
    subst x
    have t := (positive_run (p := p) _ fit).second i
    rw [decide_eq_false (by decide : ¬0 < (0:ℕ))] at t
    rw [Nat.zero_shiftRight]
    exact ⟨_,((t.no (keeps _ false) _).last).bound (by decide)⟩
  | succ d ih =>
    by_cases z : x = 0
    · subst x
      obtain ⟨w,t⟩ := ih 0 i (by positivity) (by positivity) hi
      exact ⟨_,t.bound (by omega)⟩
    have t := (positive_run (p := p) _ fit).second i
    rw [decide_eq_true (show 0 < x by omega)] at t
    cases i with
    | zero =>
      have a := (down_zero (m := m) (p := p)).retain x
      rw [Nat.shiftRight_zero]
      exact ⟨0,((t.yes (a.no (keeps _ false) _) _).last).bound (by omega)⟩
    | succ i =>
      have a := (down_succ (p := p) i hi).retain x
      have b := ((pop_run (p := p) x fit).second i).seq (keeps _ true)
      have c := t.yes (a.yes b (keep _)) (keep _)
      rw [pow_succ] at hx
      obtain ⟨w,r⟩ := ih (x/2) i (by omega) (by omega) (by omega)
      rw [show x >>> (i+1) = (x/2) >>> i by
        rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,pow_succ']]
      exact ⟨w,(c.more r).bound (by omega)⟩

def symbol : Process (ℕ × ℕ) ℕ :=
  ((seek.loop.port (C := ℕ) Prod.snd).seq withOne).port (fun u => u.1 && u.2)

theorem symbol_run (s : Bits) (i : ℕ) (h : s.length ≤ m) (l : i < 2^m) (e : 0 < m) :
    symbol.Run m p (i,asNat s) (14*m+10) (bitAt s i).toNat false := by
  obtain ⟨w,a⟩ := seek_run (p := p) m _ i (word_fits _ h) (word_fits _ h) l
  have t := (a.port (C := ℕ) Prod.snd (z := asNat s >>> i) (fun _ => rfl)).seq (with_one _ e)
  apply t.port
  intro j
  change ((asNat s >>> i).testBit j && Nat.testBit 1 j) = (bitAt s i).toNat.testBit j
  rw [Nat.testBit_shiftRight,Nat.testBit_bool_toNat,
    show Nat.testBit 1 j = decide (j=0) by
      simpa using (Nat.testBit_bool_toNat true j)]
  by_cases z : j=0
  · simp [z,bit_value]
  simp [z]

end Process

namespace Reader
open Process
open Strong (Triple)
noncomputable section
variable {m q : ℕ} {p : Bits} {P : Rules} {F : Params} {r : Triple q}

def addressValue : Process (ℕ × Context) ℕ :=
  (down.retain Context).branch
    (Process.lookup.fromPort (fun z => (z.1,z.2.2.1))) (wire (fun z => z.2.1))

theorem name_bound (i : ℕ) (e : i ≤ F.length) (h : Room m F r) (l : (rules.write P).length ≤ m) :
    (parameter P F i).length ≤ m := by
  cases i with
  | zero => exact l
  | succ i =>
    have k := h.lookup
    change (F[i]?.getD []).length ≤ m
    clear h
    induction F generalizing i with
    | nil => simp
    | cons s F ih =>
      rw [dir_size] at k
      cases i with
      | zero => simpa using (show s.length ≤ m by omega)
      | succ i =>
        simp only [List.length_cons] at e
        exact ih i (by omega) (by omega)

theorem address_run (i : ℕ) (e : i ≤ F.length) (h : Room m F r) :
    addressValue.Run m p (i,context P F r) (24*m+8)
      (asNat (parameter P F i)) false := by
  have a := dir_bound F
  have b := h.lookup
  cases i with
  | zero =>
    have u := (down_zero (m := m) (p := p)).retain (context P F r)
    exact (u.no (wires _ _ (fun _ => rfl)) _).bound (by omega)
  | succ i =>
    have d := (down_succ (p := p) i (counter (m := m) (by omega))).retain (context P F r)
    have v := lookup_run (p := p) F (inputsOf r) i F[i] (List.getElem?_eq_getElem e) h.data
    have z := v.fromPort (A := ℕ × Context) (fun t : Col ℕ × Col Context => (t.1,t.2.2.1))
      (x := (i,context P F r)) (fun _ => rfl)
    rw [parameter,List.getElem?_eq_getElem e,Option.getD_some]
    exact (d.yes z _).bound (by omega)

abbrev Call := Pair × TripleReg × Context

def access : Process Call ℕ :=
  let ix : Process Call ℕ := Process.sub.fromPort (fun z => (z.2.1.1,z.1.2))
  let word : Process Call ℕ := addressValue.fromPort (fun z => (z.1.1,z.2.2))
  (ix.zip word).seq symbol

theorem access_run (i a : ℕ) (x : TripleReg) (e : i ≤ F.length) (h : Room m F r)
    (l : (rules.write P).length ≤ m) (xa : x.1 < 2^m) (ha : a < 2^m) :
    access.Run m p ((i,a),x,context P F r) (38*m+23)
      (bitAt (parameter P F i) (x.1-a)).toNat false := by
  let t := ((i,a),x,context P F r)
  have u := (sub_run (p := p) _ _ xa ha).fromPort (A := Call)
    (fun z : Col Call => (z.2.1.1,z.1.2)) (x := t) (fun _ => rfl)
  have v := (address_run (P := P) (p := p) i e h).fromPort (A := Call)
    (fun z : Col Call => (z.1.1,z.2.2)) (x := t) (fun _ => rfl)
  have k := dir_bound F
  have w := h.lookup
  exact ((u.zip v).seq (symbol_run _ _ (name_bound i e h l) (by omega) (by omega))).bound
    (by omega)

end
end Reader
end Gacs.Paper.Uniform
