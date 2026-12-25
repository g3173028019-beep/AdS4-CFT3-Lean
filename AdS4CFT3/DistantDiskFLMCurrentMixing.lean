import AdS4CFT3.DistantDiskFLMCurrentTail
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Degenerate conserved currents with a non-diagonal kinetic matrix

The leading-separated replica contraction pairs two copies of the
current two-point coefficient C with two copies of its inverse.
We do not diagonalize or normalize away a physical charge convention.
For real symmetric nondegenerate C and its symmetric inverse, the
complete four-index contraction is exactly the number of independent
currents. The modular Lorentz trace and this species trace factorize.
Contact terms at coincident points are outside this separated input.
-/
noncomputable section
open Real Set Filter Matrix
open scoped BigOperators Topology
namespace AdS4CFT3.DistantDiskFLM.Vector

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def fullFlavor (C D : Matrix ι ι ℝ) :=
  ∑i:ι,∑j:ι,∑k:ι,∑l:ι,D i j*C i k*D k l*C j l

theorem flavor_composition (C D : Matrix ι ι ℝ) (HC : C.IsSymm) (HD : D.IsSymm) :
    fullFlavor C D=∑i:ι,∑l:ι,(D*C) i l*(D*C) l i := by
  unfold fullFlavor
  have symC (i j : ι) : C i j=C j i := by exact congrFun (congrFun HC.eq j) i
  calc _ = ∑i:ι,∑j:ι,∑l:ι,∑k:ι,D i j*C i k*D k l*C j l := by
          apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
          rw [Finset.sum_comm]
       _ = ∑i:ι,∑l:ι,∑j:ι,∑k:ι,D i j*C i k*D k l*C j l := by
          apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
       _ = _ := by
          apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro l _
          simp only [Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
          conv_rhs => rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro k _
          rw [symC i k,show D k l=D l k by exact congrFun (congrFun HD.eq l) k]; ring

theorem multiplicity (C D : Matrix ι ι ℝ) (HC : C.IsSymm) (HD : D.IsSymm) (inv : D*C=1) :
    fullFlavor C D=(Fintype.card ι:ℝ) := by
  rw [flavor_composition C D HC HD,inv]
  simp [Matrix.one_apply]

def mixedCurrentExchange (C D : Matrix ι ι ℝ) (r R x : ℝ) (n m l : V) :=
  fullFlavor C D*currentExchange r R x n m l

theorem current_species_tail (C D : Matrix ι ι ℝ) (HC : C.IsSymm) (HD : D.IsSymm) (inv : D*C=1)
    (r R x : ℝ) :
    mixedCurrentExchange C D r R x ![1,0,0] ![1,0,0] sep=
      (Fintype.card ι:ℝ)*(64/105)*(r*R)^4*x^8 := by
  unfold mixedCurrentExchange; rw [multiplicity C D HC HD inv,equal_time_current]; ring

theorem current_basis_independence {κ : Type*} [Fintype κ] [DecidableEq κ]
    (C D : Matrix ι ι ℝ) (C' D' : Matrix κ κ ℝ)
    (HC : C.IsSymm) (HD : D.IsSymm) (H : D*C=1)
    (HC' : C'.IsSymm) (HD' : D'.IsSymm) (H' : D'*C'=1) (e : ι≃κ)
    (r R x : ℝ) (n m l : V) :
    mixedCurrentExchange C D r R x n m l=mixedCurrentExchange C' D' r R x n m l := by
  unfold mixedCurrentExchange; rw [multiplicity C D HC HD H,multiplicity C' D' HC' HD' H',Fintype.card_congr e]

#print axioms multiplicity
#print axioms current_species_tail
#print axioms current_basis_independence
end AdS4CFT3.DistantDiskFLM.Vector
