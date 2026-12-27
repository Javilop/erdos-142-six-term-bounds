import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

/- A finite bound, not an asymptotic formula. The maximum is the one defined
   upstream for Erdős problem 142. Bit i denotes the integer i. -/
namespace SixAP.N185

def mask : ℕ := 94619235492634839229874031564344329950950010946932635582

def witness : Finset ℕ :=
  (Finset.Icc 1 185).filter fun i => mask.testBit i = true

theorem size : witness.card = 114 := by
  decide +kernel

def starts (m d : ℕ) : ℕ :=
  m &&& (m >>> d) &&& (m >>> (2*d)) &&& (m >>> (3*d)) &&&
    (m >>> (4*d)) &&& (m >>> (5*d))

theorem checked (d : ℕ) (lo : 1 ≤ d) (hi : d ≤ 36) : starts mask d = 0 := by
  have all : (List.range 36).all (fun n => starts mask (n+1) == 0) = true := by
    decide +kernel
  have h := List.all_eq_true.mp all (d-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel lo] at h
  exact eq_of_beq h

theorem in_interval : witness ⊆ Finset.Icc 1 185 :=
  fun _ h => (Finset.mem_filter.mp h).1

theorem free : (witness : Set ℕ).IsAPOfLengthFree 6 := by
  rintro t ht ⟨a,d,card,eq⟩
  have lo : 1 ≤ d := by
    by_contra! h
    obtain rfl : d = 0 := by omega
    have e : t = {a} := by
      rw [eq]
      ext x
      simp only [smul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨_,_,h⟩ => h.symm, fun h => ⟨0, by simp, h.symm⟩⟩
    rw [e] at card
    simp at card
  have elem (i : ℕ) (hi : i < 6) : a + i*d ∈ witness := by
    apply ht
    rw [eq]
    exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩
  have a1 := (Finset.mem_Icc.mp (in_interval (elem 0 (by decide)))).1
  have a5 := (Finset.mem_Icc.mp (in_interval (elem 5 (by decide)))).2
  have top : d ≤ 36 := by omega
  have bits (i : ℕ) (hi : i < 6) : mask.testBit (i*d + a) = true := by
    rw [Nat.add_comm]
    exact (Finset.mem_filter.mp (elem i hi)).2
  have bad : (starts mask d).testBit a = true := by
    have b0 := bits 0 (by decide)
    have b1 := bits 1 (by decide)
    simp only [Nat.zero_mul, Nat.zero_add] at b0
    simp only [Nat.one_mul] at b1
    simp only [starts, Nat.testBit_and, Nat.testBit_shiftRight, b0, b1,
      bits 2 (by decide), bits 3 (by decide), bits 4 (by decide), bits 5 (by decide),
      Bool.and_self]
  rw [checked d lo top, Nat.zero_testBit] at bad
  contradiction

theorem bound : 114 ≤ Set.IsAPOfLengthFree.maxCard 6 185 := by
  apply le_csSup
  · refine ⟨(Finset.Icc 1 185 : Finset ℕ).card, ?_⟩
    rintro n ⟨s, sub, _, rfl⟩
    exact Finset.card_le_card sub
  · exact ⟨witness, in_interval, free, size⟩

#print axioms SixAP.N185.bound
end SixAP.N185

namespace SixAP.N195

def mask : ℕ := 98813717542609852932658080842789547638894252725819970353086

def witness : Finset ℕ :=
  (Finset.Icc 1 195).filter fun i => mask.testBit i = true

theorem size : witness.card = 119 := by
  decide +kernel

def starts (m d : ℕ) : ℕ :=
  m &&& (m >>> d) &&& (m >>> (2*d)) &&& (m >>> (3*d)) &&&
    (m >>> (4*d)) &&& (m >>> (5*d))

theorem checked (d : ℕ) (lo : 1 ≤ d) (hi : d ≤ 38) : starts mask d = 0 := by
  have all : (List.range 38).all (fun n => starts mask (n+1) == 0) = true := by
    decide +kernel
  have h := List.all_eq_true.mp all (d-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel lo] at h
  exact eq_of_beq h

theorem in_interval : witness ⊆ Finset.Icc 1 195 :=
  fun _ h => (Finset.mem_filter.mp h).1

theorem free : (witness : Set ℕ).IsAPOfLengthFree 6 := by
  rintro t ht ⟨a,d,card,eq⟩
  have lo : 1 ≤ d := by
    by_contra! h
    obtain rfl : d = 0 := by omega
    have e : t = {a} := by
      rw [eq]
      ext x
      simp only [smul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨_,_,h⟩ => h.symm, fun h => ⟨0, by simp, h.symm⟩⟩
    rw [e] at card
    simp at card
  have elem (i : ℕ) (hi : i < 6) : a + i*d ∈ witness := by
    apply ht
    rw [eq]
    exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩
  have a1 := (Finset.mem_Icc.mp (in_interval (elem 0 (by decide)))).1
  have a5 := (Finset.mem_Icc.mp (in_interval (elem 5 (by decide)))).2
  have top : d ≤ 38 := by omega
  have bits (i : ℕ) (hi : i < 6) : mask.testBit (i*d + a) = true := by
    rw [Nat.add_comm]
    exact (Finset.mem_filter.mp (elem i hi)).2
  have bad : (starts mask d).testBit a = true := by
    have b0 := bits 0 (by decide)
    have b1 := bits 1 (by decide)
    simp only [Nat.zero_mul, Nat.zero_add] at b0
    simp only [Nat.one_mul] at b1
    simp only [starts, Nat.testBit_and, Nat.testBit_shiftRight, b0, b1,
      bits 2 (by decide), bits 3 (by decide), bits 4 (by decide), bits 5 (by decide),
      Bool.and_self]
  rw [checked d lo top, Nat.zero_testBit] at bad
  contradiction

theorem bound : 119 ≤ Set.IsAPOfLengthFree.maxCard 6 195 := by
  apply le_csSup
  · refine ⟨(Finset.Icc 1 195 : Finset ℕ).card, ?_⟩
    rintro n ⟨s, sub, _, rfl⟩
    exact Finset.card_le_card sub
  · exact ⟨witness, in_interval, free, size⟩

#print axioms SixAP.N195.bound
end SixAP.N195

namespace SixAP.N210

def mask : ℕ := 3184856232648628932017576589037085729556078890805524239954190142

def witness : Finset ℕ :=
  (Finset.Icc 1 210).filter fun i => mask.testBit i = true

theorem size : witness.card = 127 := by
  decide +kernel

def starts (m d : ℕ) : ℕ :=
  m &&& (m >>> d) &&& (m >>> (2*d)) &&& (m >>> (3*d)) &&&
    (m >>> (4*d)) &&& (m >>> (5*d))

theorem checked (d : ℕ) (lo : 1 ≤ d) (hi : d ≤ 41) : starts mask d = 0 := by
  have all : (List.range 41).all (fun n => starts mask (n+1) == 0) = true := by
    decide +kernel
  have h := List.all_eq_true.mp all (d-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel lo] at h
  exact eq_of_beq h

theorem in_interval : witness ⊆ Finset.Icc 1 210 :=
  fun _ h => (Finset.mem_filter.mp h).1

theorem free : (witness : Set ℕ).IsAPOfLengthFree 6 := by
  rintro t ht ⟨a,d,card,eq⟩
  have lo : 1 ≤ d := by
    by_contra! h
    obtain rfl : d = 0 := by omega
    have e : t = {a} := by
      rw [eq]
      ext x
      simp only [smul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨_,_,h⟩ => h.symm, fun h => ⟨0, by simp, h.symm⟩⟩
    rw [e] at card
    simp at card
  have elem (i : ℕ) (hi : i < 6) : a + i*d ∈ witness := by
    apply ht
    rw [eq]
    exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩
  have a1 := (Finset.mem_Icc.mp (in_interval (elem 0 (by decide)))).1
  have a5 := (Finset.mem_Icc.mp (in_interval (elem 5 (by decide)))).2
  have top : d ≤ 41 := by omega
  have bits (i : ℕ) (hi : i < 6) : mask.testBit (i*d + a) = true := by
    rw [Nat.add_comm]
    exact (Finset.mem_filter.mp (elem i hi)).2
  have bad : (starts mask d).testBit a = true := by
    have b0 := bits 0 (by decide)
    have b1 := bits 1 (by decide)
    simp only [Nat.zero_mul, Nat.zero_add] at b0
    simp only [Nat.one_mul] at b1
    simp only [starts, Nat.testBit_and, Nat.testBit_shiftRight, b0, b1,
      bits 2 (by decide), bits 3 (by decide), bits 4 (by decide), bits 5 (by decide),
      Bool.and_self]
  rw [checked d lo top, Nat.zero_testBit] at bad
  contradiction

theorem bound : 127 ≤ Set.IsAPOfLengthFree.maxCard 6 210 := by
  apply le_csSup
  · refine ⟨(Finset.Icc 1 210 : Finset ℕ).card, ?_⟩
    rintro n ⟨s, sub, _, rfl⟩
    exact Finset.card_le_card sub
  · exact ⟨witness, in_interval, free, size⟩

#print axioms SixAP.N210.bound
end SixAP.N210
