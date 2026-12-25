import AdS4CFT3.D4FluxActualQuadraticLinearOverlap
import AdS4CFT3.D4FluxActualTensorHarmonicCoordinates

/-! # Genuine linear and quadrupole scalar harmonics behind the overlap

The coordinate span is the entire actual degree-one scalar
harmonic polynomial sector: the linear polynomial coefficient
readback is injective, and its rank equals the previously
proved actual harmonic rank eight. A homogeneous quadratic
matrix polynomial has exact Cartesian Laplacian 2 tr A.
Thus the symmetric tracefree scalar quadrupole insertion and
the coordinate modes used in the true Haar overlap really
belong to the physical scalar angular harmonic sectors.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualQuadraticLinearHarmonics
open D4FluxActualQuadraticLinearOverlap (Vec Mat trace tracefree linear quad)
open D4FluxActualHaarFourthEvenMoments (eval_X)
open D4FluxActualTensorPolynomialTT (scalarHarmonic scalarLap scalarLap_apply degree_one_second)
open D4FluxRaritaActualEulerHomogeneity (homogeneous_iff)
open D4FluxActualTensorVectorHarmonic (H H_mem)
open D4FluxActualTensorHarmonicCoordinates (hdim hdim_formula scalar_finite)
open D4FluxRealSpherePolynomialDensity (evalPoly)
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxChiralRaritaTwoFormRank (Axis)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

def linPoly (v:Vec):P:=∑i:Axis,v i • X i
def quadPoly (A:Mat):P:=∑i:Axis,∑j:Axis,A i j • ((X i:P)*X j)

theorem eval_lin (v:Vec):evalPoly (linPoly v)=linear v:=by
  simp only [linPoly,map_sum,map_smul,eval_X,linear]
theorem eval_quad (A:Mat):evalPoly (quadPoly A)=quad A:=by
  simp only [quadPoly,map_sum,map_smul,map_mul,eval_X,quad]

theorem lin_homogeneous (v:Vec):(linPoly v).IsHomogeneous 1:=by
  unfold linPoly
  apply IsHomogeneous.sum
  intro i _
  rw [smul_eq_C_mul]
  exact (show (X i:P).IsHomogeneous 1 from isHomogeneous_X _ _).C_mul _
theorem lin_harmonic (v:Vec):scalarHarmonic 1 (linPoly v):=by
  have E:=(homogeneous_iff (linPoly v) 1).mpr (lin_homogeneous v)
  refine ⟨E,?_⟩
  rw [scalarLap_apply]
  exact Finset.sum_eq_zero (fun i _=>degree_one_second (by simpa using E) i i)

theorem quad_homogeneous (A:Mat):(quadPoly A).IsHomogeneous 2:=by
  unfold quadPoly
  apply IsHomogeneous.sum
  intro i _
  apply IsHomogeneous.sum
  intro j _
  rw [smul_eq_C_mul]
  exact ((show (X i:P).IsHomogeneous 1 from isHomogeneous_X _ _).mul
    (show (X j:P).IsHomogeneous 1 from isHomogeneous_X _ _)).C_mul _

theorem coordinate_prod_second (a i j:Axis):
    pderiv a (pderiv a ((X i:P)*X j))=if a=i∧a=j then 2 else 0:=by
  by_cases E:a=i
  · subst i
    by_cases J:a=j
    · subst j
      simp [pderiv_mul]
      ring
    · simp [pderiv_mul,pderiv_X_of_ne J,J]
  · by_cases J:a=j
    · subst j
      simp [pderiv_mul,pderiv_X_of_ne E,E]
    · simp [pderiv_mul,pderiv_X_of_ne E,pderiv_X_of_ne J,E,J]

theorem lap_coordinate_prod (i j:Axis):scalarLap ((X i:P)*X j)=if i=j then 2 else 0:=by
  rw [scalarLap_apply]
  simp_rw [coordinate_prod_second]
  by_cases E:i=j
  · subst j
    simp [Finset.sum_ite_eq']
  · have H(a:Axis): ¬(a=i∧a=j):=fun Q=>E (Q.1.symm.trans Q.2)
    simp [H,E]

theorem lap_quad (A:Mat):scalarLap (quadPoly A)=trace A • (2:P):=by
  unfold quadPoly
  simp only [map_sum,map_smul,lap_coordinate_prod]
  calc
    _=∑i:Axis,A i i • (2:P):=by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ h;simp [Ne.symm h]
      · simp
    _=_:=by rw [trace,Finset.sum_smul]

theorem quad_harmonic (A:Mat) (H:tracefree A):scalarHarmonic 2 (quadPoly A):=by
  refine ⟨(homogeneous_iff (quadPoly A) 2).mpr (quad_homogeneous A),?_⟩
  rw [lap_quad,H,zero_smul]

def linearCoeffs:Vec→ₗ[ℂ]H 1 where
  toFun v:=⟨linPoly v,(H_mem 1 _).mpr (lin_harmonic v)⟩
  map_add' u v:=by
    apply Subtype.ext
    simp only [linPoly,Pi.add_apply,add_smul,Finset.sum_add_distrib,Submodule.coe_add]
  map_smul' a v:=by
    apply Subtype.ext
    change (∑i:Axis,(a*v i) • (X i:P))=a • ∑i:Axis,v i • (X i:P)
    rw [Finset.smul_sum]
    simp only [smul_smul]

theorem coefficient_linear (v:Vec) (i:Axis):(linPoly v).coeff (Finsupp.single i 1)=v i:=by
  unfold linPoly
  rw [MvPolynomial.coeff_sum,Finset.sum_eq_single i]
  · simp [MvPolynomial.coeff_smul,X]
  · intro j _ h
    simp [MvPolynomial.coeff_smul,X,show Finsupp.single i (1:ℕ)≠Finsupp.single j 1 by
      intro E
      have Q:=congrArg (fun a:Axis→₀ℕ=>a i) E
      simp [Finsupp.single_apply,Ne.symm h] at Q]
  · simp

theorem linearCoeffs_injective:Function.Injective linearCoeffs:=by
  intro u v E
  funext i
  have H:=congrArg (fun f:H 1=>f.1.coeff (Finsupp.single i 1)) E
  change (linPoly u).coeff (Finsupp.single i 1)=(linPoly v).coeff (Finsupp.single i 1) at H
  simpa only [coefficient_linear] using H

theorem linearCoeffs_surjective:Function.Surjective linearCoeffs:=by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=linearCoeffs) _).mp linearCoeffs_injective
  have R:Module.finrank ℂ (H 1)=8:=by
    change hdim 1=8
    rw [hdim_formula]
    decide
  rw [R,Module.finrank_pi_fintype]
  simp

theorem every_linear_harmonic (f:P) (hf:scalarHarmonic 1 f):∃v:Vec,linPoly v=f:=by
  obtain ⟨v,E⟩:=linearCoeffs_surjective ⟨f,(H_mem 1 _).mpr hf⟩
  exact ⟨v,congrArg (fun g:H 1=>g.1) E⟩

end D4FluxActualQuadraticLinearHarmonics
#print axioms AdS4CFT3.D4FluxActualQuadraticLinearHarmonics.quad_harmonic
#print axioms AdS4CFT3.D4FluxActualQuadraticLinearHarmonics.every_linear_harmonic
