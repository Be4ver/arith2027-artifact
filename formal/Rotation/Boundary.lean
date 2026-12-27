import Rotation.Panels

namespace Rotation.Align.Boundary

/-- Integer evidence for the two displayed examples. Units are 2^-21.
Below 8 every tick is a binary32 number, from 8 to 16 the spacing is two
ticks and from 16 to 32 the spacing is four ticks. All comparisons here
stay below 32. This is a calculation in the indicated integer model. -/
def roundTicks (z : ℕ) : ℕ :=
  if z < 16777216 then z
  else if z < 33554432 then
    2*(z/2 + if z%4=3 then 1 else 0)
  else
    4*(z/4 + if z%4>2 ∨ z%8=6 then 1 else 0)

def first (f : ℕ → ℕ) (y : ℕ) := 15*1024*f 1024+y*f y
def ref (k y : ℕ) := 15*1024*2048+(k-15)*y*(2*y)

theorem sixteen :
    first high 1147=2*16777843 ∧ first low 1147=2*266406 ∧
    roundTicks (ref 16 1147)=2*17044248 ∧
    roundTicks (roundTicks (first high 1147)+first low 1147)=2*17044250 ∧
    roundTicks (roundTicks (first low 1147)+first high 1147)=2*17044248 := by
  decide +kernel

def withLast (a : ℕ) (f : ℕ → ℕ) := roundTicks (roundTicks (a+first f 1025)+1025*f 1025)

theorem seventeen :
    first low 1025 + 1025*low 1025=2*278560 ∧ first high 1025=2*16517105 ∧
    roundTicks (ref 17 1025)=2*17829890 ∧
    withLast (withLast 0 low) high=2*17829888 ∧
    withLast (withLast 0 high) low=2*17829890 := by
  decide +kernel

end Rotation.Align.Boundary
