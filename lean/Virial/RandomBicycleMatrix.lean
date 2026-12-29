import Virial.RandomBicycleTilt

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle.Explore
open Inverse.Lift Inverse.Estimation

variable {b n N : ℕ} {u v : Stub (sheets N) → Fin b}
    {P : Law (Pairing (sheets N) 9)}

def matrix (N : ℕ) (u v : Stub n → Fin b) : Port n → Port n → ℝ
  | (.inl i,j), (.inr l,h) => slot N (u (i,j)) (v (l,h))
  | (.inr i,j), (.inl l,h) => slot N (u (l,h)) (v (i,j))
  | _, _ => 0

def network (h : Uniform P u v N) (hn : 0 < N) : Kernel (sheets N) N where
  W := matrix N u v
  pos := by
    rintro ⟨i|i,j⟩ ⟨l|l,h⟩ <;> simp only [matrix] <;> first | exact le_rfl | exact (slot_bound _ _ _).1
  small := by
    rintro ⟨i|i,j⟩ ⟨l|l,h⟩ <;> simp only [matrix] <;> first | exact (slot_bound _ _ _).2 | positivity
  symm := by rintro ⟨i|i,j⟩ ⟨l|l,h⟩ <;> rfl
  row := by
    rintro ⟨i|i,j⟩
    · simpa only [Port,Vertex,Stub,Inverse.Stub,Fintype.sum_prod_type,Fintype.sum_sum_type,
        matrix,sum_const_zero,zero_add] using (slot_rows h hn (i,j)).1
    · simpa only [Port,Vertex,Stub,Inverse.Stub,Fintype.sum_prod_type,Fintype.sum_sum_type,
        matrix,sum_const_zero,add_zero] using (slot_rows h hn (i,j)).2

theorem network_cost (h : Uniform P u v N) (hn : 0 < N) (a : Datum (sheets N)) :
    product (network h hn) a.2 a.1 = baseMass N u v a := by
  refine prod_congr rfl fun i _ => ?_
  simp only [network,matrix,L,R,slot,oldPrice,Fin.val_inj]

end Virial.RandomMatching.Bicycle.Explore
