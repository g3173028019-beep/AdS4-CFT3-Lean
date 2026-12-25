import AdS4CFT3.D4FluxActualHaarFormHilbertRestriction
import AdS4CFT3.D4FluxActualFormRadialHarmonicDecomposition

/-! # Actual round angular pairing makes exterior creation and contraction adjoint

In the actual ordered orthonormal coframe, basis restrictions
have the scalar Haar pairing exactly when their exterior indices
agree. The previously checked true wedge/contraction signs
therefore give adjointness on each genuine basis pair. Extend by
the true monomial×exterior span of the chosen exterior grades.
Real coordinate multiplication is self-adjoint in the actual
sphere measure, hence normal wedge and interior radial
contraction are adjoints in the physical form Hilbert pairing. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualHaarExteriorAdjoint
open D4FluxAmbientFormOscillator (Axis degree compose_apply radial wedgeRadial)
open D4FluxAmbientFormGradeShift (degree_x degree_p)
open D4FluxActualAmbientExteriorForms (P A Form actual right right_tmul wA cA)
open D4FluxActualAmbientHodgeStar (S exbasis)
open D4FluxActualExteriorBasisCreation (lower creation_in creation_out contraction_absent contraction_present)
open D4FluxActualExteriorGradeParity (lower_erase_same)
open D4FluxAmbientHodgeBasisSigns (lower_insert_same)
open D4FluxActualAmbientFormEvaluation (coeff coeff_tmul)
open D4FluxActualHaarFormHilbertRestriction (H Grade coordinates restrict restrict_coordinate coeff_coordinate)
open D4FluxActualFormRadialHarmonicDecomposition (gradeOnly gradeOnly_mem grade_span)
open D4FluxActualFormHomogeneousShellRank (tensorBasis basis_apply degree_basis)
open D4FluxRealSphereAngularMeasure (embed)
open D4FluxRealSpherePolynomialDensity (coord evalPoly eval_apply star_coord)
open D4FluxRealSphereRotationalGreen (pair integral_pair)
open D4FluxRaritaHomogeneousSphereRestriction (complexify)
open scoped TensorProduct InnerProductSpace

theorem coeff_tmul_basis (f:P) (s t:S):
    coeff t (f⊗ₜ[ℂ]exbasis s)=if s=t then f else 0:=by
  simp [coeff_tmul,Module.Basis.repr_self,Finsupp.single_apply,eq_comm] <;>split_ifs <;>simp
theorem basis_pair (p:ℕ) (f g:P) (s t:S):
    inner ℂ (restrict p (f⊗ₜ[ℂ]exbasis s)) (restrict p (g⊗ₜ[ℂ]exbasis t))=
      if s=t∧s.card=p then pair (evalPoly f) (evalPoly g) else 0:=by
  rw [PiLp.inner_apply]
  change (∑i:Grade p,inner ℂ (coordinates p (restrict p (f⊗ₜ[ℂ]exbasis s)) i)
    (coordinates p (restrict p (g⊗ₜ[ℂ]exbasis t)) i))=_
  simp only [restrict_coordinate,coeff_tmul_basis]
  by_cases hs:s.card=p
  · let j:Grade p:=⟨s,hs⟩
    rw [Finset.sum_eq_single j]
    · change inner ℂ (embed (evalPoly (if s=s then f else 0)))
        (embed (evalPoly (if t=s then g else 0)))=_
      by_cases H:s=t
      · subst t;simp [hs,pair]
      · simp [H,Ne.symm H,hs]
    · intro i _ hi
      have H:s≠i.1:=fun E=>hi (Subtype.ext E.symm)
      simp [H]
    · simp
  · rw [if_neg (fun h=>hs h.2)]
    apply Finset.sum_eq_zero
    intro i _
    have H:s≠i.1:=fun E=>hs (E ▸ i.2)
    simp [H]

theorem basis_wedge_contract (p:ℕ) (i:Axis) (f g:P) {s t:S} (hs:s.card=p) (ht:t.card=p+1):
    inner ℂ (restrict (p+1) (actual.w i (f⊗ₜ[ℂ]exbasis s))) (restrict (p+1) (g⊗ₜ[ℂ]exbasis t))=
      inner ℂ (restrict p (f⊗ₜ[ℂ]exbasis s)) (restrict p (actual.c i (g⊗ₜ[ℂ]exbasis t))) :=by
  rw [show actual.w i=right (wA i) from rfl,show actual.c i=right (cA i) from rfl,right_tmul,right_tmul]
  by_cases Hs:i∈s
  · rw [creation_in i s Hs,TensorProduct.tmul_zero,map_zero,inner_zero_left]
    by_cases Ht:i∈t
    · rw [contraction_present i t Ht,TensorProduct.tmul_smul,map_smul,inner_smul_right,basis_pair]
      have E:s≠t.erase i:=fun he=>Finset.notMem_erase i t (he ▸ Hs)
      simp [E]
    · rw [contraction_absent i t Ht,TensorProduct.tmul_zero,map_zero,inner_zero_right]
  · rw [creation_out i s Hs,TensorProduct.tmul_smul,map_smul,inner_smul_left,basis_pair]
    by_cases Ht:i∈t
    · rw [contraction_present i t Ht,TensorProduct.tmul_smul,map_smul,inner_smul_right,basis_pair]
      have Hcard:(insert i s).card=p+1:=by rw [Finset.card_insert_of_notMem Hs,hs]
      by_cases E:insert i s=t
      · have Q:s=t.erase i:=by rw [←E,Finset.erase_insert Hs]
        have R:lower i t=lower i s:=by rw [←E,lower_insert_same]
        rw [if_pos ⟨E,Hcard⟩,if_pos ⟨Q,hs⟩,R]
        simp
      · have Q:s≠t.erase i:=fun h=>E (by rw [h,Finset.insert_erase Ht])
        rw [if_neg (fun h=>E h.1),if_neg (fun h=>Q h.1),mul_zero,mul_zero]
    · have E:insert i s≠t:=fun h=>Ht (h ▸ Finset.mem_insert_self i s)
      rw [contraction_absent i t Ht,TensorProduct.tmul_zero,map_zero,inner_zero_right,
        if_neg (fun h=>E h.1),mul_zero]

theorem wedge_contract (p:ℕ) (i:Axis) {T U:Form}
    (hT:degree actual T=(p:ℂ) • T) (hU:degree actual U=((p+1:ℕ):ℂ) • U):
    inner ℂ (restrict (p+1) (actual.w i T)) (restrict (p+1) U)=
      inner ℂ (restrict p T) (restrict p (actual.c i U)):=by
  have HT:T∈Submodule.span ℂ (tensorBasis '' {s|s.2.card=p}):=by
    rw [←grade_span];exact (gradeOnly_mem _ _).mpr hT
  have HU:U∈Submodule.span ℂ (tensorBasis '' {s|s.2.card=p+1}):=by
    rw [←grade_span];exact (gradeOnly_mem _ _).mpr hU
  clear hT hU
  induction HT using Submodule.span_induction with
  | mem T hT=>
    rcases hT with ⟨s,hs,rfl⟩
    induction HU using Submodule.span_induction with
    | mem U hU=>
      rcases hU with ⟨t,ht,rfl⟩
      rw [basis_apply,basis_apply]
      exact basis_wedge_contract p i _ _ hs ht
    | zero=>simp
    | add x y _ _ hx hy=>simp [map_add,inner_add_right,hx,hy]
    | smul r x _ hx=>simp [map_smul,inner_smul_right,hx]
  | zero=>simp
  | add x y _ _ hx hy=>simp [map_add,inner_add_left,hx,hy]
  | smul r x _ hx=>simp [map_smul,inner_smul_left,hx]

theorem coord_pair (i:Axis) (f g:P):
    pair (evalPoly (MvPolynomial.X i*f)) (evalPoly g)=pair (evalPoly f) (evalPoly (MvPolynomial.X i*g)):=by
  rw [map_mul,map_mul,show evalPoly (MvPolynomial.X i)=coord i from MvPolynomial.aeval_X coord i]
  rw [integral_pair,integral_pair]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with n
  simp only [ContinuousMap.mul_apply,RCLike.inner_apply,map_mul]
  have H:star (coord i n)=coord i n:=by
    change star ((n.1 i:ℝ):ℂ)=((n.1 i:ℝ):ℂ)
    simp
  change (starRingEnd ℂ) (coord i n)=coord i n at H
  rw [H]
  ring
theorem coordinate_adjoint (p:ℕ) (i:Axis) (T U:Form):
    inner ℂ (restrict p (actual.x i T)) (restrict p U)=
      inner ℂ (restrict p T) (restrict p (actual.x i U)):=by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro s _
  change inner ℂ (coordinates p (restrict p (actual.x i T)) s) (coordinates p (restrict p U) s)=
    inner ℂ (coordinates p (restrict p T) s) (coordinates p (restrict p (actual.x i U)) s)
  simp only [restrict_coordinate,coeff_coordinate]
  exact coord_pair i _ _
theorem normal_adjoint (p:ℕ) {T U:Form}
    (hT:degree actual T=(p:ℂ) • T) (hU:degree actual U=((p+1:ℕ):ℂ) • U):
    inner ℂ (restrict (p+1) (wedgeRadial actual T)) (restrict (p+1) U)=
      inner ℂ (restrict p T) (restrict p (radial actual U)):=by
  simp only [wedgeRadial,radial,compose_apply,map_sum,sum_inner,inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  have HT:degree actual (actual.x i T)=(p:ℂ) • actual.x i T:=by
    rw [degree_x,hT,map_smul]
  rw [wedge_contract p i HT hU,coordinate_adjoint]
  rw [actual.xc]
end D4FluxActualHaarExteriorAdjoint
#print axioms AdS4CFT3.D4FluxActualHaarExteriorAdjoint.wedge_contract
#print axioms AdS4CFT3.D4FluxActualHaarExteriorAdjoint.normal_adjoint
