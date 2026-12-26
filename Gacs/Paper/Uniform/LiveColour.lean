module

public import Gacs.Paper.Frontier.LiftDigits
public import Gacs.Paper.Uniform.LiveParityLiteral

/-! §19.13. The narrow germ task sends the old address-zero
color along a single existing relay. Each site selects a bit of the
upper latent word and uses the existing scalar encoding schedule. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Emergence
open Twelve Template Parity Frontier
open Strong (Word)
open scoped Classical
noncomputable section
variable {s : Level} {m n : ℕ} {D : Sample → Need}
open Access
open Start.LiftDigits (bit)
open Parity.Syntax (execute issued coord headerTerms slot)

def forward (j : ℕ) : Act :=
  if j = 0 then .copy (none,Live.Ribbon.color) else .copy (some false,Systematic.relay)

def source (s : Level) (i : ℕ) : Act :=
  if bit s i false then .fill true else if bit s i true then forward i else .fill false

def start (u : Need) : Orders :=
  (write Systematic.relay (forward u.addr.toNat)).act Header.prepared
    (source u.level.next u.addr.toNat)

def encode (u : Need) :=
  execute (Header.atLevel u.level u.output.slot) (low u.output.slot)
    u.age u.addr.toNat (start u)

end
end Gacs.Paper.Uniform.Live.Recover.Emergence

namespace Gacs.Paper.Uniform.Live.HomeBand
open Twelve
noncomputable section
def position (s : Level) (a : ℤ) := (a+2*(s.Q:ℤ)).toNat % s.Q

def localNeed (u : Need) : Need := {u with addr := position u.level u.addr}
def write (u : Need) := Recover.Emergence.encode (localNeed u)

end
end Gacs.Paper.Uniform.Live.HomeBand
