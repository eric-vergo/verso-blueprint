/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo
-/

/-! The solution of `ComparatorFixtures.Hole.Challenge`. -/

namespace CmpHole

/-- The answer, which the solution chooses. -/
def answer : Nat := 42

/-- The answer is positive. -/
theorem answer_pos : 0 < answer := by
  decide

end CmpHole
