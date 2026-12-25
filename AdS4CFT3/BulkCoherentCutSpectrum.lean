import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Coherent displacements leave the regulated bulk entanglement spectrum fixed

With a spatial UV regulator write a bipartite pure state as an
amplitude matrix M : H_B* → H_A. A product of local unitaries
acts by M ↦ U M V†. Its inside reduced density matrix is M M†;
outside-unitary cancellation and inside similarity imply equality
of the full characteristic polynomials and their spectral entropies.
The standard free-field input for a coherent state on a time slice
is the spatial factorization of its Weyl displacement. It is explicit
where used, not a claim that continuum local algebras are type I.
-/
noncomputable section
open Matrix Filter Set
open scoped Topology
namespace AdS4CFT3.BulkCoherentSpectrum

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

def reduced (M : Matrix n m ℂ) := M*M.conjTranspose
def act (U : Matrix n n ℂ) (V : Matrix m m ℂ) (M : Matrix n m ℂ) := U*M*V.conjTranspose
def spectralEntropy (D : Matrix n n ℂ) :=
  (D.charpoly.roots.map (fun z:ℂ=> -z.re*Real.log z.re)).sum
def entropy (M : Matrix n m ℂ) := spectralEntropy (reduced M)

theorem reduced_kernel (M : Matrix n m ℂ) (a b : n) :
    reduced M a b=∑j:m,M a j*star (M b j) := by
  simp [reduced,Matrix.mul_apply,Matrix.conjTranspose_apply]

theorem trace_over_outside (U : Matrix n n ℂ) (V : Matrix m m ℂ)
    (Vunit : V.conjTranspose*V=1) (M : Matrix n m ℂ) :
    reduced (act U V M)=U*reduced M*U.conjTranspose := by
  unfold reduced act; simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  calc
    _=U*(M*(V.conjTranspose*V)*M.conjTranspose)*U.conjTranspose := by simp only [Matrix.mul_assoc]
    _=_ := by rw [Vunit,Matrix.mul_one]

theorem cut_spectrum (U : Matrix n n ℂ) (V : Matrix m m ℂ)
    (Uunit : U.conjTranspose*U=1) (Vunit : V.conjTranspose*V=1) (M : Matrix n m ℂ) :
    (reduced (act U V M)).charpoly=(reduced M).charpoly := by
  rw [trace_over_outside U V Vunit]
  rw [Matrix.charpoly_mul_comm (U*reduced M) U.conjTranspose,←Matrix.mul_assoc,Uunit,Matrix.one_mul]

theorem same_entropy (U : Matrix n n ℂ) (V : Matrix m m ℂ)
    (Uunit : U.conjTranspose*U=1) (Vunit : V.conjTranspose*V=1) (M : Matrix n m ℂ) :
    entropy (act U V M)=entropy M := by
  unfold entropy spectralEntropy; rw [cut_spectrum U V Uunit Vunit]

/-- This is the cutwise factorization data of the regulated Weyl
operator, not an equality of reduced entropies in the inputs. -/
structure LocalDisplacement (vac exc : Matrix n m ℂ) where
  inside : Matrix n n ℂ
  outside : Matrix m m ℂ
  inside_unit : inside.conjTranspose*inside=1
  outside_unit : outside.conjTranspose*outside=1
  factorizes : exc=act inside outside vac

theorem finite_cut_entropy {vac exc : Matrix n m ℂ} (D : LocalDisplacement vac exc) :
    entropy exc-entropy vac=0 := by
  rw [D.factorizes,same_entropy D.inside D.outside D.inside_unit D.outside_unit,sub_self]

theorem no_relative_shape_force {vac exc : ℝ→Matrix n m ℂ} {s : ℝ}
    (D : ∀ᶠ h in 𝓝 s,Nonempty (LocalDisplacement (vac h) (exc h))) :
    HasDerivAt (fun h=>entropy (exc h)-entropy (vac h)) 0 s := by
  apply (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [D] with h dh; exact finite_cut_entropy dh.some

/-- Vacuum subtraction is performed before the regulator is removed;
the two divergent absolute entropies need not exist as numbers. -/
theorem continuum_subtraction {ι : Type*} {N M : ι→Type*} [∀k,Fintype (N k)] [∀k,Fintype (M k)]
    [∀k,DecidableEq (N k)] [∀k,DecidableEq (M k)] (F : Filter ι)
    (vac exc : (k:ι)→Matrix (N k) (M k) ℂ)
    (D : ∀ᶠ k in F,Nonempty (LocalDisplacement (vac k) (exc k))) :
    Tendsto (fun k=>entropy (exc k)-entropy (vac k)) F (𝓝 (0:ℝ)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [D] with k dk; exact (finite_cut_entropy dk.some).symm

#print axioms cut_spectrum
#print axioms no_relative_shape_force
end AdS4CFT3.BulkCoherentSpectrum
