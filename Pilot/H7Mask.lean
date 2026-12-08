import Std

namespace H7Pilot
abbrev Signs := BitVec 70

def agrees (x used value : Signs) : Prop := x &&& used = value &&& used

/-- A merged partial mask denotes exactly the intersection of the input masks. -/
theorem merge_iff (x u v t s : Signs)
    (compatible : (v ^^^ s) &&& u &&& t = 0#70) :
    agrees x (u ||| t) ((v &&& u) ||| (s &&& t)) ↔
    agrees x u v ∧ agrees x t s := by
  unfold agrees
  have point : ∀ (x u v t s : Bool), (((v ^^ s) && u) && t) = false →
      ((x && (u || t)) = (((v && u) || (s && t)) && (u || t)) ↔
        (x && u) = (v && u) ∧ (x && t) = (s && t)) := by decide
  simp only [BitVec.eq_of_getLsbD_eq_iff, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_xor, BitVec.getLsbD_zero] at *
  constructor
  · intro h
    exact ⟨fun i hi => ((point _ _ _ _ _ (compatible i hi)).mp (h i hi)).1,
           fun i hi => ((point _ _ _ _ _ (compatible i hi)).mp (h i hi)).2⟩
  · intro ⟨h, k⟩ i hi
    exact (point _ _ _ _ _ (compatible i hi)).mpr ⟨h i hi, k i hi⟩

theorem reject_sound (x u v t s : Signs)
    (h : agrees x u v ∧ agrees x t s) : (v ^^^ s) &&& u &&& t = 0#70 := by
  unfold agrees at h
  have point : ∀ (x u v t s : Bool), (x && u) = (v && u) → (x && t) = (s && t) →
      (((v ^^ s) && u) && t) = false := by decide
  simp only [BitVec.eq_of_getLsbD_eq_iff, BitVec.getLsbD_and, BitVec.getLsbD_xor,
    BitVec.getLsbD_zero] at *
  exact fun i hi => point _ _ _ _ _ (h.1 i hi) (h.2 i hi)

#print axioms merge_iff
#print axioms reject_sound
end H7Pilot
