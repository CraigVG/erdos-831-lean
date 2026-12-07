module

public import SixReplay.C0011012233_1023
public import SixReplay.C0011021133_2013
public import SixReplay.C0011023311_2031
public import SixReplay.C0011012233_0123
public import SixReplay.C0011021133_0213
public import SixReplay.C0011023311_0231
public import SixReplay.C0011122233_1023
public import SixReplay.C0011022233_0123
public import SixReplay.C0011022233_1023
public import SixReplay.C0011122233_0123

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket145 : List Nat := [1024261,1024421,1024501,1025104,1025184,1025264,1026053,1026128,1026309,1026384]
theorem sound145 (n : Nat) (h : n ∈ bucket145) : Excluded n := by
  simp only [bucket145,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011012233_1023
  · exact excluded_0011021133_2013
  · exact excluded_0011023311_2031
  · exact excluded_0011012233_0123
  · exact excluded_0011021133_0213
  · exact excluded_0011023311_0231
  · exact excluded_0011122233_1023
  · exact excluded_0011022233_0123
  · exact excluded_0011022233_1023
  · exact excluded_0011122233_0123
end Erdos831.RankedPlane.Replay
