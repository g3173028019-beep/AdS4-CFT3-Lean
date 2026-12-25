import AdS4CFT3.TwistedABJMActualTripledMixedPressureTransfer
import AdS4CFT3.TwistedABJMActualNaturalArcSignedIndex
import AdS4CFT3.TwistedABJMActualUniversalOddGenusMoments

/-! # Actual mixed/wall absolute spectrum receives the cyclic lift

The cyclic determinant activation criterion puts a regular
physical mixed lift into the original finite ACTIVE Weyl
spectrum, not a spurious singular Bethe variety. The full
universal mixed/wall absolute budget is then at least the
actual original cyclic handle modulus. Combined with the
true transverse pressure formula, this rules out any
uniform mixed absolute suppression on the strict selected
shape-gap region IF the physical base selected limit and
subleading transverse correction hold. No cancellation of
the complete signed sum is suppressed by this estimate.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter

def actualUniversalMixedAbsolute(N k:ℕ)(θ:Fin 4→ℝ)
    (B:balanced (actualPhysicalAngleFugacity θ))(H:Flavors):ℝ:=
  let ny:=unit_chemical_ne_zero (actual_angle_fugacity_unit θ)
  letI:Fintype (Quotient (activeWeylSetoid N k 1 (actualPhysicalAngleFugacity θ))):=
    @Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k 1 ny B)
  ∑o:Quotient (activeWeylSetoid N k 1 (actualPhysicalAngleFugacity θ)),
    if actualNaturalArcSector (actualSplitAngleCenter θ) (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) o=2 then
      ‖actualUniversalHandleEigenvalue ny B H o‖ else 0

attribute [local irreducible] handleElement actualUniversalHandleEigenvalue physicalWeylOrbitalWeight in
set_option maxHeartbeats 300000 in
theorem actual_universal_mixed_absolute_bound {N k:ℕ}(θ:Fin 4→ℝ)
    (B:balanced (actualPhysicalAngleFugacity θ))(H:Flavors)(HL:PhysicalHalfLift (actualPhysicalAngleFugacity θ) H)
    (z:CoeffPoint N)(V:ActiveOriginalVacuum k 1 (actualPhysicalAngleFugacity θ) z)
    (F:¬actualForwardPointArc (actualSplitAngleCenter θ) (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) z)
    (R:¬actualReversePointArc (actualSplitAngleCenter θ) (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) z):
    ‖handleElement k 1 (actualPhysicalAngleFugacity θ) (lowerTuple z) (upperTuple z)‖≤
      actualUniversalMixedAbsolute N k θ B H:=by
  let Q:=Quotient (activeWeylSetoid N k 1 (actualPhysicalAngleFugacity θ))
  let ny:=unit_chemical_ne_zero (actual_angle_fugacity_unit θ)
  letI:Fintype Q:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k 1 ny B)
  let o:Q:=Quotient.mk _ ⟨z,V⟩
  let f(o:Q):ℝ:=if actualNaturalArcSector (actualSplitAngleCenter θ) (actualSplitLowerAngle θ)
      (actualSplitUpperAngle θ) o=2 then ‖actualUniversalHandleEigenvalue ny B H o‖ else 0
  change ‖handleElement k 1 (actualPhysicalAngleFugacity θ) (lowerTuple z) (upperTuple z)‖≤∑q:Q,f q
  have E:actualNaturalArcSector (actualSplitAngleCenter θ) (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) o=2:=by
    unfold actualNaturalArcSector
    change (if actualForwardPointArc _ _ _ z then 0 else if actualReversePointArc _ _ _ z then 1 else 2)=2
    rw [if_neg F,if_neg R]
  have A':actualUniversalHandleEigenvalue ny B H o=handleElement k 1 (actualPhysicalAngleFugacity θ) (lowerTuple z) (upperTuple z):=
    actual_universal_handle_eigenvalue_original ny B HL (⟨z,V⟩:ActiveOriginalPoint N k 1 (actualPhysicalAngleFugacity θ))
  have A:f o=‖handleElement k 1 (actualPhysicalAngleFugacity θ) (lowerTuple z) (upperTuple z)‖:=by
    unfold f
    rw [if_pos E,A']
  rw [←A]
  exact single_le_sum (fun q _=>by unfold f;split_ifs <;>positivity) (mem_univ o)

theorem actual_tripled_active_mixed_absolute_bound {m κ:ℕ}(hm:0<m)(ω:ℂ)(hω:IsPrimitiveRoot ω 3)
    (φ:Fin 4→ℝ)(P:∀a,0<φ a∧φ a<Real.pi)(Bal:∑a:Fin 4,φ a=2*Real.pi)
    (θB:balanced (actualPhysicalAngleFugacity (actualTripledMixedAngles φ)))
    (H:Flavors)(HL:PhysicalHalfLift (actualPhysicalAngleFugacity (actualTripledMixedAngles φ)) H)
    (z:CoeffPoint m)(V:ActiveOriginalVacuum κ 1 (actualPhysicalAngleFugacity φ) z)
    (x y:Fin m→ℂ)(X:quotientPoint 3 x=lowerTuple z)(Y:quotientPoint 3 y=upperTuple z)
    (Reg:OriginalRegularVacuum (3*κ) 1 (actualPhysicalAngleFugacity (actualTripledMixedAngles φ)) (actualTripledMixedPoint ω x y))
    (T:actualTripledTransverseDet ω κ φ x y≠0):
    ‖(handleElement κ 1 (actualPhysicalAngleFugacity φ) (lowerTuple z) (upperTuple z))^3*
      (actualTripledTransverseDet ω κ φ x y/((3:ℂ)^(4*m)*(actualTripledBaseJacobian κ φ z)^2))^2‖≤
      actualUniversalMixedAbsolute (m*3) (3*κ) (actualTripledMixedAngles φ) θB H:=by
  have V':ActiveOriginalVacuum (3*κ) 1 (actualPhysicalAngleFugacity (actualTripledMixedAngles φ))
      (actualTripledMixedPoint ω x y):=⟨Reg,(actual_tripled_mixed_handle_nonzero_iff ω hω φ z V x y X Y).mpr T⟩
  have nx:∀i,x i≠0:=fun i Q=>V.1.2.2.1.1 i (by
    have A:=congrFun X i;change x i^3=lowerTuple z i at A;rw [Q,zero_pow (by decide)] at A;exact A.symm)
  have ny:∀j,y j≠0:=fun j Q=>V.1.2.2.1.2.1 j (by
    have A:=congrFun Y j;change y j^3=upperTuple z j at A;rw [Q,zero_pow (by decide)] at A;exact A.symm)
  obtain ⟨P',B'⟩:=actual_tripled_mixed_angles_physical φ P Bal
  have Par:=(actual_split_centered_parameters (actualTripledMixedAngles φ) P' B').1
  obtain ⟨F,R⟩:=actual_tripled_mixed_no_coherent_arc ω hω ⟨0,hm⟩ x y nx ny Par.2.1 Par.2.2.2
  rw [←actual_tripled_mixed_exact_handle_ratio ω hω φ z V x y X Y]
  exact actual_universal_mixed_absolute_bound (actualTripledMixedAngles φ) θB H HL _ V' F R

theorem actual_tripled_mixed_absolute_pressure_not_subleading (ω:ℂ)(hω:IsPrimitiveRoot ω 3)(κ:ℕ)
    (α:Angles)(A:principalAngles α)(C:centralPrincipalAngles α)
    (G:9*selectedGenusThreeShapeSquared (actualTripledNormalizedAngles α)<selectedGenusThreeShapeSquared α)
    (hκ:0<κ)
    (z:∀m:ℕ,CoeffPoint m)(x y:∀m:ℕ,Fin m→ℂ)
    (φ:Fin 4→ℝ)(Eφ:φ=selectedPhysicalChemicalAngle α)
    (V:∀m,ActiveOriginalVacuum κ 1 (actualPhysicalAngleFugacity φ) (z m))
    (X:∀m,quotientPoint 3 (x m)=lowerTuple (z m))(Y:∀m,quotientPoint 3 (y m)=upperTuple (z m))
    (Reg:∀m,OriginalRegularVacuum (3*κ) 1 (actualPhysicalAngleFugacity (actualTripledMixedAngles φ))
      (actualTripledMixedPoint ω (x m) (y m)))
    (T:∀ᶠm in atTop,actualTripledTransverseDet ω κ φ (x m) (y m)≠0)
    (B:balanced (actualPhysicalAngleFugacity (actualTripledMixedAngles φ)))
    (H:Flavors)(HL:PhysicalHalfLift (actualPhysicalAngleFugacity (actualTripledMixedAngles φ)) H)
    (L:Tendsto (fun m:ℕ=>Real.log ‖handleElement κ 1 (actualPhysicalAngleFugacity φ)
      (lowerTuple (z m)) (upperTuple (z m))‖/physicalExtensiveScale m) atTop
      (𝓝 (selectedGenusThreePhysicalCoefficient κ α)))
    (K:Tendsto (fun m:ℕ=>(Real.log ‖actualTripledTransverseDet ω κ φ (x m) (y m)‖-
      2*Real.log ‖actualTripledBaseJacobian κ φ (z m)‖)/physicalExtensiveScale m) atTop (𝓝 0)):
    ∃ε:ℝ,0<ε∧∀ᶠm in atTop,
      selectedGenusThreePhysicalCoefficient (3*κ) (actualTripledNormalizedAngles α)+ε<
      Real.log (actualUniversalMixedAbsolute (m*3) (3*κ) (actualTripledMixedAngles φ) B H)/
        physicalExtensiveScale (m*3):=by
  have P:∀a,0<φ a∧φ a<Real.pi:=by
    rw [Eφ]
    intro a
    unfold selectedPhysicalChemicalAngle
    constructor
    · positivity [(C a).1]
    · linarith [mul_lt_mul_of_pos_left (C a).2 (by positivity:0<2*Real.pi)]
  have Bal:∑a:Fin 4,φ a=2*Real.pi:=by rw [Eφ];exact (selected_physical_chemical_angle_principal A).2
  have Q:=actual_tripled_selected_coefficient_competition hκ C (actual_tripled_normalized_principal α A C).2 G
  let c:=selectedGenusThreePhysicalCoefficient (3*κ) (actualTripledNormalizedAngles α)
  let u:=selectedGenusThreePhysicalCoefficient κ α/Real.sqrt 3
  let ε:=(u-c)/2
  have pos:0<ε:=by unfold ε u c;linarith
  have E:c+ε<u:=by unfold ε;linarith
  have M:=actual_tripled_mixed_physical_pressure_limit ω hω κ φ z x y V X Y T
    (selectedGenusThreePhysicalCoefficient κ α) 0 L K
  have M':Tendsto (fun m:ℕ=>Real.log ‖handleElement (3*κ) 1 (actualPhysicalAngleFugacity (actualTripledMixedAngles φ))
    (lowerTuple (actualTripledMixedPoint ω (x m) (y m))) (upperTuple (actualTripledMixedPoint ω (x m) (y m)))‖/
    physicalExtensiveScale (m*3)) atTop (𝓝 u):=by simpa only [mul_zero,zero_div,add_zero,u] using M
  refine ⟨ε,pos,?_⟩
  filter_upwards [M'.eventually (lt_mem_nhds E),T,eventually_ge_atTop (1:ℕ)] with m J A' hm
  have hm':0<m:=by omega
  have W:=actual_tripled_active_mixed_absolute_bound hm' ω hω φ P Bal B H HL
    (z m) (V m) (x m) (y m) (X m) (Y m) (Reg m) A'
  rw [←actual_tripled_mixed_exact_handle_ratio ω hω φ (z m) (V m) (x m) (y m) (X m) (Y m)] at W
  have np:0<‖handleElement (3*κ) 1 (actualPhysicalAngleFugacity (actualTripledMixedAngles φ))
    (lowerTuple (actualTripledMixedPoint ω (x m) (y m)))
    (upperTuple (actualTripledMixedPoint ω (x m) (y m)))‖:=
    norm_pos_iff.mpr ((actual_tripled_mixed_handle_nonzero_iff ω hω φ (z m) (V m) (x m) (y m) (X m) (Y m)).mpr A')
  have scale:0<physicalExtensiveScale (m*3):=by
    unfold physicalExtensiveScale
    have Hm:(0:ℝ)<(m*3:ℕ):=by exact_mod_cast (show 0<m*3 by omega)
    exact mul_pos Hm (Real.sqrt_pos.2 Hm)
  exact J.trans_le (div_le_div_of_nonneg_right (Real.log_le_log np W) scale.le)

#print axioms actual_tripled_active_mixed_absolute_bound
#print axioms actual_tripled_mixed_absolute_pressure_not_subleading
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
