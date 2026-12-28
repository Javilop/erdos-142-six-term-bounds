import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

/- A finite bound, not an asymptotic formula. The maximum is the one defined
   upstream for Erdős problem 142. Bit i denotes the integer i. -/
namespace SixAP.N152

def mask : ℕ := 11233820554775434038451221973586484540414556094

def witness : Finset ℕ :=
  (Finset.Icc 1 152).filter fun i => mask.testBit i = true

theorem size : witness.card = 97 := by
  decide +kernel

def starts (m d : ℕ) : ℕ :=
  m &&& (m >>> d) &&& (m >>> (2*d)) &&& (m >>> (3*d)) &&&
    (m >>> (4*d)) &&& (m >>> (5*d))

theorem checked (d : ℕ) (lo : 1 ≤ d) (hi : d ≤ 30) : starts mask d = 0 := by
  have all : (List.range 30).all (fun n => starts mask (n+1) == 0) = true := by
    decide +kernel
  have h := List.all_eq_true.mp all (d-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel lo] at h
  exact eq_of_beq h

theorem in_interval : witness ⊆ Finset.Icc 1 152 :=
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
  have top : d ≤ 30 := by omega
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

theorem bound : 97 ≤ Set.IsAPOfLengthFree.maxCard 6 152 := by
  apply le_csSup
  · refine ⟨(Finset.Icc 1 152 : Finset ℕ).card, ?_⟩
    rintro n ⟨s, sub, _, rfl⟩
    exact Finset.card_le_card sub
  · exact ⟨witness, in_interval, free, size⟩

#print axioms SixAP.N152.bound
end SixAP.N152

namespace SixAP.N166

def mask : ℕ := 175000254368876141203798853993369971645753166913270

def witness : Finset ℕ :=
  (Finset.Icc 1 166).filter fun i => mask.testBit i = true

theorem size : witness.card = 104 := by
  decide +kernel

def starts (m d : ℕ) : ℕ :=
  m &&& (m >>> d) &&& (m >>> (2*d)) &&& (m >>> (3*d)) &&&
    (m >>> (4*d)) &&& (m >>> (5*d))

theorem checked (d : ℕ) (lo : 1 ≤ d) (hi : d ≤ 33) : starts mask d = 0 := by
  have all : (List.range 33).all (fun n => starts mask (n+1) == 0) = true := by
    decide +kernel
  have h := List.all_eq_true.mp all (d-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel lo] at h
  exact eq_of_beq h

theorem in_interval : witness ⊆ Finset.Icc 1 166 :=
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
  have top : d ≤ 33 := by omega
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

theorem bound : 104 ≤ Set.IsAPOfLengthFree.maxCard 6 166 := by
  apply le_csSup
  · refine ⟨(Finset.Icc 1 166 : Finset ℕ).card, ?_⟩
    rintro n ⟨s, sub, _, rfl⟩
    exact Finset.card_le_card sub
  · exact ⟨witness, in_interval, free, size⟩

#print axioms SixAP.N166.bound
end SixAP.N166

namespace SixAP.N171

def mask : ℕ := 5599980381558956424929705674584370168854323187643358

def witness : Finset ℕ :=
  (Finset.Icc 1 171).filter fun i => mask.testBit i = true

theorem size : witness.card = 106 := by
  decide +kernel

def starts (m d : ℕ) : ℕ :=
  m &&& (m >>> d) &&& (m >>> (2*d)) &&& (m >>> (3*d)) &&&
    (m >>> (4*d)) &&& (m >>> (5*d))

theorem checked (d : ℕ) (lo : 1 ≤ d) (hi : d ≤ 34) : starts mask d = 0 := by
  have all : (List.range 34).all (fun n => starts mask (n+1) == 0) = true := by
    decide +kernel
  have h := List.all_eq_true.mp all (d-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel lo] at h
  exact eq_of_beq h

theorem in_interval : witness ⊆ Finset.Icc 1 171 :=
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
  have top : d ≤ 34 := by omega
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

theorem bound : 106 ≤ Set.IsAPOfLengthFree.maxCard 6 171 := by
  apply le_csSup
  · refine ⟨(Finset.Icc 1 171 : Finset ℕ).card, ?_⟩
    rintro n ⟨s, sub, _, rfl⟩
    exact Finset.card_le_card sub
  · exact ⟨witness, in_interval, free, size⟩

#print axioms SixAP.N171.bound
end SixAP.N171

namespace SixAP.N176

def mask : ℕ := 187036196523076073343262775217755983880726424825296830

def witness : Finset ℕ :=
  (Finset.Icc 1 176).filter fun i => mask.testBit i = true

theorem size : witness.card = 109 := by
  decide +kernel

def starts (m d : ℕ) : ℕ :=
  m &&& (m >>> d) &&& (m >>> (2*d)) &&& (m >>> (3*d)) &&&
    (m >>> (4*d)) &&& (m >>> (5*d))

theorem checked (d : ℕ) (lo : 1 ≤ d) (hi : d ≤ 35) : starts mask d = 0 := by
  have all : (List.range 35).all (fun n => starts mask (n+1) == 0) = true := by
    decide +kernel
  have h := List.all_eq_true.mp all (d-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel lo] at h
  exact eq_of_beq h

theorem in_interval : witness ⊆ Finset.Icc 1 176 :=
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
  have top : d ≤ 35 := by omega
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

theorem bound : 109 ≤ Set.IsAPOfLengthFree.maxCard 6 176 := by
  apply le_csSup
  · refine ⟨(Finset.Icc 1 176 : Finset ℕ).card, ?_⟩
    rintro n ⟨s, sub, _, rfl⟩
    exact Finset.card_le_card sub
  · exact ⟨witness, in_interval, free, size⟩

#print axioms SixAP.N176.bound
end SixAP.N176

namespace SixAP.N178

def mask : ℕ := 741529858148136588617170130944410556055215338571415022

def witness : Finset ℕ :=
  (Finset.Icc 1 178).filter fun i => mask.testBit i = true

theorem size : witness.card = 110 := by
  decide +kernel

def starts (m d : ℕ) : ℕ :=
  m &&& (m >>> d) &&& (m >>> (2*d)) &&& (m >>> (3*d)) &&&
    (m >>> (4*d)) &&& (m >>> (5*d))

theorem checked (d : ℕ) (lo : 1 ≤ d) (hi : d ≤ 35) : starts mask d = 0 := by
  have all : (List.range 35).all (fun n => starts mask (n+1) == 0) = true := by
    decide +kernel
  have h := List.all_eq_true.mp all (d-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel lo] at h
  exact eq_of_beq h

theorem in_interval : witness ⊆ Finset.Icc 1 178 :=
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
  have top : d ≤ 35 := by omega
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

theorem bound : 110 ≤ Set.IsAPOfLengthFree.maxCard 6 178 := by
  apply le_csSup
  · refine ⟨(Finset.Icc 1 178 : Finset ℕ).card, ?_⟩
    rintro n ⟨s, sub, _, rfl⟩
    exact Finset.card_le_card sub
  · exact ⟨witness, in_interval, free, size⟩

#print axioms SixAP.N178.bound
end SixAP.N178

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

namespace SixAP.N188

def mask : ℕ := 771982143076699628772570063016086187697480838752948381630

def witness : Finset ℕ :=
  (Finset.Icc 1 188).filter fun i => mask.testBit i = true

theorem size : witness.card = 115 := by
  decide +kernel

def starts (m d : ℕ) : ℕ :=
  m &&& (m >>> d) &&& (m >>> (2*d)) &&& (m >>> (3*d)) &&&
    (m >>> (4*d)) &&& (m >>> (5*d))

theorem checked (d : ℕ) (lo : 1 ≤ d) (hi : d ≤ 37) : starts mask d = 0 := by
  have all : (List.range 37).all (fun n => starts mask (n+1) == 0) = true := by
    decide +kernel
  have h := List.all_eq_true.mp all (d-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel lo] at h
  exact eq_of_beq h

theorem in_interval : witness ⊆ Finset.Icc 1 188 :=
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
  have top : d ≤ 37 := by omega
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

theorem bound : 115 ≤ Set.IsAPOfLengthFree.maxCard 6 188 := by
  apply le_csSup
  · refine ⟨(Finset.Icc 1 188 : Finset ℕ).card, ?_⟩
    rintro n ⟨s, sub, _, rfl⟩
    exact Finset.card_le_card sub
  · exact ⟨witness, in_interval, free, size⟩

#print axioms SixAP.N188.bound
end SixAP.N188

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

namespace SixAP.N199

def mask : ℕ := 1581019387894258322034665543059966264030916941803814550738878

def witness : Finset ℕ :=
  (Finset.Icc 1 199).filter fun i => mask.testBit i = true

theorem size : witness.card = 121 := by
  decide +kernel

def starts (m d : ℕ) : ℕ :=
  m &&& (m >>> d) &&& (m >>> (2*d)) &&& (m >>> (3*d)) &&&
    (m >>> (4*d)) &&& (m >>> (5*d))

theorem checked (d : ℕ) (lo : 1 ≤ d) (hi : d ≤ 39) : starts mask d = 0 := by
  have all : (List.range 39).all (fun n => starts mask (n+1) == 0) = true := by
    decide +kernel
  have h := List.all_eq_true.mp all (d-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel lo] at h
  exact eq_of_beq h

theorem in_interval : witness ⊆ Finset.Icc 1 199 :=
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
  have top : d ≤ 39 := by omega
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

theorem bound : 121 ≤ Set.IsAPOfLengthFree.maxCard 6 199 := by
  apply le_csSup
  · refine ⟨(Finset.Icc 1 199 : Finset ℕ).card, ?_⟩
    rintro n ⟨s, sub, _, rfl⟩
    exact Finset.card_le_card sub
  · exact ⟨witness, in_interval, free, size⟩

#print axioms SixAP.N199.bound
end SixAP.N199

namespace SixAP.N201

def mask : ℕ := 6323881769279724706495681730639941701047246924255917613447102

def witness : Finset ℕ :=
  (Finset.Icc 1 201).filter fun i => mask.testBit i = true

theorem size : witness.card = 122 := by
  decide +kernel

def starts (m d : ℕ) : ℕ :=
  m &&& (m >>> d) &&& (m >>> (2*d)) &&& (m >>> (3*d)) &&&
    (m >>> (4*d)) &&& (m >>> (5*d))

theorem checked (d : ℕ) (lo : 1 ≤ d) (hi : d ≤ 40) : starts mask d = 0 := by
  have all : (List.range 40).all (fun n => starts mask (n+1) == 0) = true := by
    decide +kernel
  have h := List.all_eq_true.mp all (d-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel lo] at h
  exact eq_of_beq h

theorem in_interval : witness ⊆ Finset.Icc 1 201 :=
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
  have top : d ≤ 40 := by omega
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

theorem bound : 122 ≤ Set.IsAPOfLengthFree.maxCard 6 201 := by
  apply le_csSup
  · refine ⟨(Finset.Icc 1 201 : Finset ℕ).card, ?_⟩
    rintro n ⟨s, sub, _, rfl⟩
    exact Finset.card_le_card sub
  · exact ⟨witness, in_interval, free, size⟩

#print axioms SixAP.N201.bound
end SixAP.N201

namespace SixAP.N206

def mask : ℕ := 202370517280993292478104713670365688956281483790778638176156638

def witness : Finset ℕ :=
  (Finset.Icc 1 206).filter fun i => mask.testBit i = true

theorem size : witness.card = 126 := by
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

theorem in_interval : witness ⊆ Finset.Icc 1 206 :=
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

theorem bound : 126 ≤ Set.IsAPOfLengthFree.maxCard 6 206 := by
  apply le_csSup
  · refine ⟨(Finset.Icc 1 206 : Finset ℕ).card, ?_⟩
    rintro n ⟨s, sub, _, rfl⟩
    exact Finset.card_le_card sub
  · exact ⟨witness, in_interval, free, size⟩

#print axioms SixAP.N206.bound
end SixAP.N206

namespace SixAP.N209

def mask : ℕ := 1618940622103170917389553706906467755355347126388939429623865150

def witness : Finset ℕ :=
  (Finset.Icc 1 209).filter fun i => mask.testBit i = true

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

theorem in_interval : witness ⊆ Finset.Icc 1 209 :=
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

theorem bound : 127 ≤ Set.IsAPOfLengthFree.maxCard 6 209 := by
  apply le_csSup
  · refine ⟨(Finset.Icc 1 209 : Finset ℕ).card, ?_⟩
    rintro n ⟨s, sub, _, rfl⟩
    exact Finset.card_le_card sub
  · exact ⟨witness, in_interval, free, size⟩

#print axioms SixAP.N209.bound
end SixAP.N209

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

namespace SixAP.N419

def mask : ℕ := 2363212043288659584143824106573313586827753434549622346466940485643692877093544253980114320086230140727734028217849153077180142

def witness : Finset ℕ :=
  (Finset.Icc 1 419).filter fun i => mask.testBit i = true

theorem size : witness.card = 233 := by
  decide +kernel

def starts (m d : ℕ) : ℕ :=
  m &&& (m >>> d) &&& (m >>> (2*d)) &&& (m >>> (3*d)) &&&
    (m >>> (4*d)) &&& (m >>> (5*d))

theorem checked (d : ℕ) (lo : 1 ≤ d) (hi : d ≤ 83) : starts mask d = 0 := by
  have all : (List.range 83).all (fun n => starts mask (n+1) == 0) = true := by
    decide +kernel
  have h := List.all_eq_true.mp all (d-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel lo] at h
  exact eq_of_beq h

theorem in_interval : witness ⊆ Finset.Icc 1 419 :=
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
  have top : d ≤ 83 := by omega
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

theorem bound : 233 ≤ Set.IsAPOfLengthFree.maxCard 6 419 := by
  apply le_csSup
  · refine ⟨(Finset.Icc 1 419 : Finset ℕ).card, ?_⟩
    rintro n ⟨s, sub, _, rfl⟩
    exact Finset.card_le_card sub
  · exact ⟨witness, in_interval, free, size⟩

#print axioms SixAP.N419.bound

theorem after (n : ℕ) (hn : 419 ≤ n) : 233 ≤ Set.IsAPOfLengthFree.maxCard 6 n := by
  apply le_csSup
  · refine ⟨(Finset.Icc 1 n : Finset ℕ).card, ?_⟩
    rintro k ⟨s, sub, _, rfl⟩
    exact Finset.card_le_card sub
  · refine ⟨witness, ?_, free, size⟩
    intro x hx
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp (in_interval hx)
    exact Finset.mem_Icc.mpr ⟨ha,le_trans hb hn⟩

theorem at420 : 233 ≤ Set.IsAPOfLengthFree.maxCard 6 420 := after 420 (by decide)

#print axioms after
#print axioms at420
end SixAP.N419

namespace SixAP.N420

def mask : ℕ := 5287722977228449817617304445724883423231698522157321737854137937347447066442833340167269462017749067896773477859472484207491006

def witness : Finset ℕ :=
  (Finset.Icc 1 420).filter fun i => mask.testBit i = true

theorem size : witness.card = 234 := by
  decide +kernel

def starts (m d : ℕ) : ℕ :=
  m &&& (m >>> d) &&& (m >>> (2*d)) &&& (m >>> (3*d)) &&&
    (m >>> (4*d)) &&& (m >>> (5*d))

theorem checked (d : ℕ) (lo : 1 ≤ d) (hi : d ≤ 83) : starts mask d = 0 := by
  have all : (List.range 83).all (fun n => starts mask (n+1) == 0) = true := by
    decide +kernel
  have h := List.all_eq_true.mp all (d-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel lo] at h
  exact eq_of_beq h

theorem in_interval : witness ⊆ Finset.Icc 1 420 :=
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
  have top : d ≤ 83 := by omega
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

theorem bound : 234 ≤ Set.IsAPOfLengthFree.maxCard 6 420 := by
  apply le_csSup
  · refine ⟨(Finset.Icc 1 420 : Finset ℕ).card, ?_⟩
    rintro n ⟨s, sub, _, rfl⟩
    exact Finset.card_le_card sub
  · exact ⟨witness, in_interval, free, size⟩

#print axioms SixAP.N420.bound

theorem after (n : ℕ) (hn : 420 ≤ n) : 234 ≤ Set.IsAPOfLengthFree.maxCard 6 n := by
  apply le_csSup
  · refine ⟨(Finset.Icc 1 n : Finset ℕ).card, ?_⟩
    rintro k ⟨s, sub, _, rfl⟩
    exact Finset.card_le_card sub
  · refine ⟨witness, ?_, free, size⟩
    intro x hx
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp (in_interval hx)
    exact Finset.mem_Icc.mpr ⟨ha,le_trans hb hn⟩

#print axioms after
end SixAP.N420
