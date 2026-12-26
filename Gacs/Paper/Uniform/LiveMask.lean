module

public import Gacs.Paper.Uniform.LiveProc

/-! I → F. Every old peer operand in a scheduled command is
restricted by the actual §10 input mask before it is sent.
A masked operand is the all-zero word. A masked movement
overrides any lower-priority instruction on its destination. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Twelve

def absent (shown : Bool → Bool) (r : Ref) := r.1.any (fun j => !shown j)
def copyShown (shown : Bool → Bool) (r : Ref) : Act :=
  if absent shown r then .fill false else .copy r

def andShown (shown : Bool → Bool) (r t : Ref) : Act :=
  if absent shown r || absent shown t then .fill false else .and r t

def screen (shown : Bool → Bool) : Act → Act
  | .copy a => copyShown shown a
  | .and a b => andShown shown a b
  | .xor a b => if absent shown a then copyShown shown b
      else if absent shown b then .copy a else .xor a b
  | .vote a b c => if absent shown a then andShown shown b c
      else if absent shown b then andShown shown a c
      else if absent shown c then .and a b else .vote a b c
  | op => op

def visible (o : Orders) (shown : Bool → Bool) : Orders :=
  {o with
    move := fun m => (o.move m).filter (fun p => shown p.1)
    action := fun m => if (o.move m).any (fun p => !shown p.1) then .fill false
      else screen shown (o.action m)}

def actBit (r : Ref → Bool) (old : Bool) : Act → Bool
  | .keep => old
  | .fill b => b
  | .copy a => r a
  | .xor a b => r a ^^ r b
  | .and a b => r a && r b
  | .vote a b c => majority (r a) (r b) (r c)

/-- Replacing hidden inputs by zero on each bit is exactly
the effect of rewriting the instruction. No operand outside
the old visible triple is reconstructed. -/
theorem screened (o : Act) (r : Ref → Bool) (old : Bool) (seen : Bool → Bool) :
    actBit r old (screen seen o) =
      actBit (fun a => if absent seen a then false else r a) old o := by
  cases o <;> simp only [screen,actBit,copyShown,andShown,majority]
  all_goals split_ifs <;> simp_all

end Gacs.Paper.Uniform.Live
