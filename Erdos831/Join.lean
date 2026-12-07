module

public import Erdos831.WordCoverage

@[expose] public section

namespace Erdos831.Join
open Laurent

/-- Digits are in increasing order of significance. -/
def pack4 (l : List Nat) := l.foldr (fun d n => d+4*n) 0
def digit (n i : Nat) := n / 4^i % 4
def select (n : Nat) (ix : List Nat) := pack4 (ix.map (digit n))
def project (w : List Nat) : Nat × Nat :=
  (pack4 ([0,1,3,6].map (fun i => w[i]!)),pack4 ([2,4,7,5,8,9].map (fun i => w[i]!)))

/-- Quadruple and extension digits for the deletion of one old vertex,
given the ten triples on the old five vertices and the ten new ranks
on pairs of old vertices. The six low digits refer to 01,02,12,03,13,23;
the four high digits refer to 04,14,24,34. -/
def quadKeys (a : List Nat) : List Nat :=
  [[6,7,8,9],[3,4,5,9],[1,2,5,8],[0,2,4,7],[0,1,3,6]].map
    (fun ix => pack4 (ix.map (fun i => a[i]!)))

def extension (lo hi d : Nat) : Nat :=
  match d with
  | 0 => select lo [2,4,5]+64*select hi [1,2,3]
  | 1 => select lo [1,3,5]+64*select hi [0,2,3]
  | 2 => select lo [0,3,4]+64*select hi [0,1,3]
  | 3 => select lo [0,1,2]+64*select hi [0,1,2]
  | _ => lo

def projections (r : List (List Nat)) := r.flatMap fun a => vertexMaps.map fun p =>
  project (p.map fun i => a[i]!)

def noExtension (m₀ m₁ m₂ m₃ m₄ : Nat) := (List.range 4096).all fun lo =>
  !m₄.testBit lo || (List.range 256).all fun hi =>
    !(m₀.testBit (extension lo hi 0) && m₁.testBit (extension lo hi 1) &&
      m₂.testBit (extension lo hi 2) && m₃.testBit (extension lo hi 3))

theorem noExtension_sound {m₀ m₁ m₂ m₃ m₄ lo hi : Nat} (h : noExtension m₀ m₁ m₂ m₃ m₄)
    (hl : lo<4096) (hh : hi<256) (h₀ : m₀.testBit (extension lo hi 0))
    (h₁ : m₁.testBit (extension lo hi 1)) (h₂ : m₂.testBit (extension lo hi 2))
    (h₃ : m₃.testBit (extension lo hi 3)) (h₄ : m₄.testBit lo) : False := by
  have H := (List.all_eq_true.mp h) lo (List.mem_range.mpr hl)
  rw [h₄] at H
  have J := (List.all_eq_true.mp H) hi (List.mem_range.mpr hh)
  change (!(m₀.testBit (extension lo hi 0) && m₁.testBit (extension lo hi 1) &&
    m₂.testBit (extension lo hi 2) && m₃.testBit (extension lo hi 3))) = true at J
  rw [h₀,h₁,h₂,h₃] at J
  exact Bool.noConfusion J

def rowCheck (mask : Nat → Nat) (a : List Nat) := noExtension (mask (quadKeys a)[0]!)
  (mask (quadKeys a)[1]!) (mask (quadKeys a)[2]!) (mask (quadKeys a)[3]!) (mask (quadKeys a)[4]!)
end Erdos831.Join
