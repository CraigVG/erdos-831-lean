module

public import Erdos831.FaceAccess

@[expose] public section
namespace Erdos831.RankedPlane

def unpack4 (n : Nat) := List.ofFn fun i : Fin 10 => (digit n i).val

theorem unpack_pack {w : List Nat} (wl : w.length=10) (b : ∀x∈w,x<4) : unpack4 (Join.pack4 w)=w := by
  apply List.ext_getElem
  · simp [unpack4,wl]
  · intro i hi hi'
    change (List.ofFn fun j : Fin 10 => (digit (Join.pack4 w) j).val)[i] = _
    refine (List.getElem_ofFn (f := fun j : Fin 10 => (digit (Join.pack4 w) j).val) hi).trans ?_
    change Join.pack4 w / 4^i % 4 = w[i]
    rw [pack_digit w b i hi',getElem!_pos w i hi']

/-- The canonical first deletion and the membership needed for each other deletion. -/
def LocalData (F : Frame) (n : Nat) : Prop :=
  (∃ F' : Frame, Set.range F'.p = Set.range F.p ∧ F'.R = F.R ∧
    ∃ a ∈ Join.inputs, Fits F' a) ∧
  Join.project (unpack4 n) ∈ Join.projections Join.inputs

theorem local_of_catalog {rows : List (List Nat)} {rejected : List Nat}
    (cover : ∀ n < 4^10, ∃ r∈rows, ∃ v∈Laurent.vertexMaps, ∃ c∈Laurent.perms 4,
      Join.pack4 (renamed (moved r v) c) = n)
    (classify : ∀ r∈rows, r.length=10 ∧ ∀ F : Frame, ∀ c∈Laurent.perms 4, Fits F (renamed r c) →
      renamed r c ∈ Join.inputs ∨ Join.pack4 (renamed r c) ∈ rejected)
    (exclude : ∀ n∈rejected, Excluded n)
    (F : Frame) (n : Nat) (hn : n < 4^10) (h : Realizes F n) : LocalData F n := by
  obtain ⟨r,hr,v,hv,c,hc,eq⟩ := cover _ hn
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
  change Join.pack4 (renamed (moved r (Laurent.permTriples p)) c)=n at eq
  obtain ⟨len,cl⟩ := classify _ hr
  obtain ⟨F',pe,Re,fit⟩ := reindex_fits F hp hc len eq h
  rcases cl F' c hc fit with ok | bad
  · refine ⟨⟨F',pe,Re,renamed r c,ok,fit⟩,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨renamed r c,ok,List.mem_map.mpr ⟨Laurent.permTriples p,List.mem_map.mpr ⟨p,hp,rfl⟩,?_⟩⟩
    have l : (renamed (moved r (Laurent.permTriples p)) c).length=10 := by
      simp [renamed,moved,Laurent.permTriples,Laurent.triples]
    rw [←eq,unpack_pack l (renamed_lt c hc _),mapped_rename hp len]
    rfl
  · exact (exclude _ bad F' ((fits_iff (by simp [renamed,len]) (renamed_lt c hc r)).mp fit)).elim

end Erdos831.RankedPlane
