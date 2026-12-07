module

public import Erdos831.RankWords

@[expose] public section
namespace Erdos831.RankedPlane
open Join Laurent

def renamed (w c : List Nat) := w.map fun k => c[k]!
def moved (w v : List Nat) := v.map fun j => w[j]!
def groupBits (ms : List Nat) := ms.foldr Nat.lor 0
def limbs (ds : List Nat) := ds.foldr (fun x y => x ||| (y <<< 1024)) 0
def orbitMask (w : List Nat) := groupBits (vertexMaps.map fun v =>
  bits ((perms 4).map fun c => pack4 (renamed (moved w v) c)))
def maskOf (rows : List (List Nat)) := groupBits (rows.map orbitMask)

theorem inside_group {ms : List Nat} {n : Nat} : (groupBits ms).testBit n ↔ ∃ m ∈ ms, m.testBit n := by
  induction ms with
  | nil => simp [groupBits]
  | cons a l ih =>
    change (a ||| groupBits l).testBit n = true ↔ _
    simp only [Nat.testBit_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp]

theorem inside_mask {r : List Nat} {n : Nat} (h : (orbitMask r).testBit n) :
    ∃ v ∈ vertexMaps, ∃ c ∈ perms 4, pack4 (renamed (moved r v) c) = n := by
  obtain ⟨m,hm,hit⟩ := inside_group.mp h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
  obtain ⟨c,hc,he⟩ := List.mem_map.mp (bits_mem.mp hit)
  exact ⟨v,hv,c,hc,he⟩

theorem catalog_cover (sets : List (List (List Nat) × Nat))
    (ok : ∀ s∈sets, maskOf s.1 = s.2) (full : groupBits (sets.map Prod.snd) = 2^(4^10)-1)
    (n : Nat) (bound : n<4^10) : ∃ r ∈ sets.flatMap Prod.fst,
    ∃ v ∈ vertexMaps, ∃ c ∈ perms 4, pack4 (renamed (moved r v) c) = n := by
  have h : (groupBits (sets.map Prod.snd)).testBit n := by rw [full,Nat.testBit_two_pow_sub_one]; exact decide_eq_true bound
  obtain ⟨m,hm,hbit⟩ := inside_group.mp h
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hm
  rw [←ok s hs] at hbit
  obtain ⟨q,hq,hr⟩ := inside_group.mp hbit
  obtain ⟨r,hrr,rfl⟩ := List.mem_map.mp hq
  exact ⟨r,List.mem_flatMap.mpr ⟨s,hs,hrr⟩,inside_mask hr⟩

end Erdos831.RankedPlane
