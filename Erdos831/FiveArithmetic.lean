module

public import Mathlib.Data.Rat.Defs

@[expose] public section

namespace Erdos831.Five

abbrev Point := ℚ × ℚ

def points : List Point := [(0,0), (0,7), (2,6), (4,3), (6,9)]

/-- Enumerate each selection in the order in which its points occur. -/
def choosePoints {α} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, a :: rest =>
    (choosePoints k rest).map (a :: ·) ++ choosePoints (k + 1) rest

def area (a b c : Point) : ℚ :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

def distSq (a b : Point) : ℚ := (b.1-a.1)^2 + (b.2-a.2)^2

def radiusSq (a b c : Point) : ℚ :=
  distSq a b * distSq a c * distSq b c / (4 * area a b c ^ 2)

def circleDet (a b c d : Point) : ℚ :=
  distSq a b * area a c d - distSq a c * area a b d + distSq a d * area a b c

def values : List ℚ := (choosePoints 3 points).filterMap fun
  | [a,b,c] => some (radiusSq a b c)
  | _ => none

theorem nonzeroAreas : (choosePoints 3 points).all (fun
    | [a,b,c] => decide (area a b c ≠ 0)
    | _ => false) = true := by decide +kernel

theorem nonzeroCircleDets : (choosePoints 4 points).all (fun
    | [a,b,c,d] => decide (circleDet a b c d ≠ 0)
    | _ => false) = true := by decide +kernel

theorem squaredRadii : values = [25/2, 25/2, 65/2, 1625/162, 1625/18, 1625/18, 65/2, 25/2, 25/2, 1625/162] := by decide +kernel

#print axioms nonzeroAreas
#print axioms nonzeroCircleDets
#print axioms squaredRadii
end Erdos831.Five
