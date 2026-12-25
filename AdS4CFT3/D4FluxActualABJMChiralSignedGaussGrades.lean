import AdS4CFT3.D4FluxActualABJMChiralSignedRowSelection
import AdS4CFT3.D4FluxActualResidualHomogeneousOrbitLabels

/-! # Exact signed GNO dressing grade of a diagonal chiral monomial

Use the CS Gauss convention #A−#B=k m for the common
matched-node magnetic charge on a row. Actual residual
phase invariance is precisely existence of a unique integral
signed row flux profile when k>0. The actual matter grade
is k sum |m_i| plus twice the number of opposite-orientation
pairs. Thus a vanishing net topological charge need not
mean zero matter cost; negative and mixed rows are retained.
Under the standard diagonal N=2 chiral BPS dimension
input Δ=D/2 this gives exact dressed BPS grading. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualABJMChiralSignedGaussGrades
open MvPolynomial
open D4FluxActualSingleFlavorDressingImage (ActualExponent)
open D4FluxActualMultiflavorResidualRing (Row row weight)
open D4FluxActualABJMChiralSignedRowSelection (countA countB signedWeight signedAllowed weight_split)
open D4FluxActualResidualHomogeneousOrbitLabels (degree_split)
variable {N k:ℕ}
def gauss (d:ActualExponent N) (m:Fin N→ℤ):Prop:=∀i:Fin N,signedWeight (row d i)=(k:ℤ)*m i
def topological (m:Fin N→ℤ):ℤ:=∑i,m i
def signedTotal (d:ActualExponent N):ℤ:=∑i:Fin N,signedWeight (row d i)
def pairCount (r:Row):ℕ:=min (countA r) (countB r)
def pairTotal (d:ActualExponent N):ℕ:=∑i:Fin N,pairCount (row d i)
def absFlux (m:Fin N→ℤ):ℕ:=∑i:Fin N,(m i).natAbs
theorem actual_gauss_witness (d:ActualExponent N):
    signedAllowed k d↔∃m:Fin N→ℤ,gauss (k:=k) d m:=by
  constructor
  · intro H
    choose m hm using H
    exact ⟨m,hm⟩
  · rintro ⟨m,H⟩ i
    exact ⟨m i,H i⟩
theorem unique_profile {k:ℕ} (hk:0<k) {d:ActualExponent N} {m n:Fin N→ℤ}
    (hm:gauss (k:=k) d m) (hn:gauss (k:=k) d n):m=n:=by
  funext i
  exact mul_left_cancel₀ (show (k:ℤ)≠0 by exact_mod_cast hk.ne') ((hm i).symm.trans (hn i))
theorem exact_gauss_profile {k:ℕ} (hk:0<k) (d:ActualExponent N):
    signedAllowed k d↔∃!m:Fin N→ℤ,gauss (k:=k) d m:=by
  rw [actual_gauss_witness]
  constructor
  · rintro ⟨m,H⟩
    exact ⟨m,H,fun n hn=>unique_profile hk hn H⟩
  · rintro ⟨m,H,_⟩
    exact ⟨m,H⟩
theorem row_degree_abs_pairs (r:Row):
    weight r=(signedWeight r).natAbs+2*pairCount r:=by
  rw [weight_split,signedWeight,pairCount]
  omega
theorem row_grade {d:ActualExponent N} {m:Fin N→ℤ} (h:gauss (k:=k) d m) (i:Fin N):
    weight (row d i)=k*(m i).natAbs+2*pairCount (row d i):=by
  rw [row_degree_abs_pairs,h i,Int.natAbs_mul,Int.natAbs_natCast]
theorem exact_matter_grade {d:ActualExponent N} {m:Fin N→ℤ} (h:gauss (k:=k) d m):
    d.degree=k*absFlux m+2*pairTotal d:=by
  rw [degree_split]
  simp_rw [row_grade h,Finset.sum_add_distrib,←Finset.mul_sum,absFlux,pairTotal]
theorem exact_signed_charge {d:ActualExponent N} {m:Fin N→ℤ} (h:gauss (k:=k) d m):
    signedTotal d=(k:ℤ)*topological m:=by
  unfold signedTotal topological
  unfold gauss at h
  simp_rw [h,←Finset.mul_sum]
theorem lower_bound_flux_pair {d:ActualExponent N} {m:Fin N→ℤ} (h:gauss (k:=k) d m):
    k*absFlux m≤d.degree:=by rw [exact_matter_grade h];omega
theorem pure_orientation_iff {d:ActualExponent N} {m:Fin N→ℤ} (h:gauss (k:=k) d m):
    d.degree=k*absFlux m↔∀i:Fin N,countA (row d i)=0∨countB (row d i)=0:=by
  rw [exact_matter_grade h]
  have E:pairTotal d=0↔∀i:Fin N,pairCount (row d i)=0:=by
    unfold pairTotal
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _=>Nat.zero_le _)]
    simp
  constructor
  · intro H
    have Z:pairTotal d=0:=by omega
    intro i
    have T:=E.mp Z i
    unfold pairCount at T
    omega
  · intro H
    have Z:pairTotal d=0:=E.mpr (fun i=>by unfold pairCount;rcases H i with X|X <;> simp [X])
    omega
theorem exact_BPS_grade {d:ActualExponent N} {m:Fin N→ℤ} (h:gauss (k:=k) d m):
    (d.degree:ℝ)/2=(k:ℝ)*(absFlux m:ℝ)/2+pairTotal d:=by
  rw [exact_matter_grade h];push_cast;ring
end AdS4CFT3.D4FluxActualABJMChiralSignedGaussGrades
#print axioms AdS4CFT3.D4FluxActualABJMChiralSignedGaussGrades.exact_gauss_profile
#print axioms AdS4CFT3.D4FluxActualABJMChiralSignedGaussGrades.exact_BPS_grade
