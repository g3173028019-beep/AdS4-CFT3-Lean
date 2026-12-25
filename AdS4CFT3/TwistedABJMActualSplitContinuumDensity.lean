import AdS4CFT3.TwistedABJMSignedForceDiskMass
/-! # Independent microscopic weak-law destinations reduce to the real saddle
The continuum formula consists of the two independently integrated
disk masses and the signed wall selector applied to the radial residual.
On the true three affine cells the signed selector is exactly the
corresponding positive/negative tail, and all remaining terms are
polynomial in density and flow. This permits direct integration at
collapsed tails and avoids any division by an empty-site density. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.IndependentDisk
open Real
open AdS4CFT3.Twisted AdS4CFT3.Twisted.Charges
open AdS4CFT3.Twisted.CyclicSector.SplitDiagonal
open AdS4CFT3.Twisted.CyclicSector.ContinuumSplits

def localSplitDensity (b:Bool)(α β η k t r v:ℝ):ℝ:=
    let D:=sortedChemicalCharges α β η
    2*r^2*fullSplitMass b α β (η-v)+
      r*signedSelector b α β (η-v)*(k*t+(D.e-D.sum*v)*r)

def positiveResidual (D:Charges)(t r w:ℝ):ℝ:=max (residual D t r w) 0
def negativeResidual (D:Charges)(t r w:ℝ):ℝ:=max (-(residual D t r w)) 0
def splitCellTest (b:Bool)(D:Charges)(t r w:ℝ):ℝ:=
  if b then firstCellDensity D r w (positiveResidual D t r w)
  else secondCellDensity D r w (negativeResidual D t r w)

theorem splitCellTest_cont (b:Bool)(D:Charges):Continuous (fun z:ℝ×ℝ×ℝ=>splitCellTest b D z.1 z.2.1 z.2.2):=by
  cases b <;> unfold splitCellTest firstCellDensity secondCellDensity positiveResidual negativeResidual residual <;>simp only [if_true,if_false,Bool.false_eq_true] <;>fun_prop

theorem splitCellTest_empty (b:Bool)(D:Charges)(t:ℝ):splitCellTest b D t 0 0=0:=by
  cases b <;>simp [splitCellTest,firstCellDensity,secondCellDensity]

theorem selector_positive_negative_residual {α β q J:ℝ}(A:0<α)(B:0<β)(S:α+β<π)
    (Hpos:0<J→q=α-π/2)(Hneg:J<0→q=π/2-β):
    signedSelector true α β q*J=max J 0 ∧
      signedSelector false α β q*J=max (-J) 0:=by
  have ⟨L,U⟩:=selector_at_walls A B S
  rcases lt_trichotomy J 0 with h|h|h
  · rw [Hneg h]
    simp only [signedSelector,if_true,if_false,Bool.false_eq_true,U,
      max_eq_right h.le,max_eq_left (neg_nonneg.mpr h.le)]
    constructor <;>ring
  · simp [h]
  · rw [Hpos h]
    simp only [signedSelector,if_true,if_false,Bool.false_eq_true,L,
      max_eq_left h.le,max_eq_right (neg_nonpos.mpr h.le)]
    constructor <;>ring

theorem local_split_matches_cell_test {α β η t r v w:ℝ}(A:0<α)(B:0<β)(S:α+β<π)
    (W:w=r*v)
    (Hpos:0<residual (sortedChemicalCharges α β η) t r w→η-v=α-π/2)
    (Hneg:residual (sortedChemicalCharges α β η) t r w<0→η-v=π/2-β)
    (b:Bool):
    localSplitDensity b α β η 1 t r v=splitCellTest b (sortedChemicalCharges α β η) t r w:=by
  let D:=sortedChemicalCharges α β η
  have E:t+(D.e-D.sum*v)*r=residual D t r w:=by rw [W];unfold residual;ring
  have F:=selector_positive_negative_residual A B S Hpos Hneg
  have id (b:Bool):2*r^2*fullSplitMass b α β (η-v)=
    if b then firstCellDensity D r w 0 else secondCellDensity D r w 0:=by
    unfold D sortedChemicalCharges fullSplitMass firstCellDensity secondCellDensity αSplit βSplit
    cases b <;> simp [W] <;>ring
  unfold localSplitDensity splitCellTest
  change 2*r^2*fullSplitMass b α β (η-v)+
      r*signedSelector b α β (η-v)*(1*t+(D.e-D.sum*v)*r)=_
  rw [one_mul,E,id b]
  change (if b = true then firstCellDensity D r w 0 else secondCellDensity D r w 0)+
    r*signedSelector b α β (η-v)*residual D t r w= _
  rw [show r*signedSelector b α β (η-v)*residual D t r w=r*(signedSelector b α β (η-v)*residual D t r w) by ring]
  change signedSelector true α β (η-v)*residual D t r w=max (residual D t r w) 0 ∧
    signedSelector false α β (η-v)*residual D t r w=max (-residual D t r w) 0 at F
  cases b
  · simp only [Bool.false_eq_true,if_false,F.2]
    unfold secondCellDensity negativeResidual
    dsimp [D]
    ring
  · simp only [if_true,F.1]
    unfold firstCellDensity positiveResidual
    dsimp [D]
    ring

def integrateActualCells (D:Charges)(μ:ℝ)(F:ℝ→ℝ→ℝ→ℝ):ℝ:=
    (tB D μ-tA D μ)*(∫u in (0:ℝ)..1,let c:=leftCell D μ u;F c.1 c.2.1 c.2.2.1)+
    (tC D μ-tB D μ)*(∫u in (0:ℝ)..1,let c:=midCell D μ u;F c.1 c.2.1 c.2.2)+
    (tD D μ-tC D μ)*(∫u in (0:ℝ)..1,let c:=rightCell D μ u;F c.1 c.2.1 c.2.2.1)

theorem actual_split_cell_integral {D:Charges}(H:D.positive){μ:ℝ}(M:0≤μ)(b:Bool):
    integrateActualCells D μ (splitCellTest b D)=
      if b then firstSplitIntegral D μ else secondSplitIntegral D μ:=by
  cases b <;> unfold integrateActualCells firstSplitIntegral secondSplitIntegral
  · simp only [Bool.false_eq_true,if_false]
    congr 1
    · congr 1
      · congr 1;apply intervalIntegral.integral_congr;intro u hu
        have U:u∈Set.Icc (0:ℝ) 1:=(Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)) ▸ hu
        have Z:=actual_signed_wall_profiles H M U.1 U.2
        simp only [splitCellTest,Bool.false_eq_true,if_false,negativeResidual,Z.2.2.1]
      · congr 1;apply intervalIntegral.integral_congr;intro u _
        simp only [splitCellTest,Bool.false_eq_true,if_false,negativeResidual,
          interior_cell_continuum_residual_zero H μ u,neg_zero,max_self,mix,mul_zero,zero_add]
    · congr 1;apply intervalIntegral.integral_congr;intro u hu
      have U:u∈Set.Icc (0:ℝ) 1:=(Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)) ▸ hu
      have Z:=actual_signed_wall_profiles H M U.1 U.2
      simp only [splitCellTest,Bool.false_eq_true,if_false,negativeResidual,Z.2.1,mix,mul_zero,zero_add]
  · simp only [if_true]
    congr 1
    · congr 1
      · congr 1;apply intervalIntegral.integral_congr;intro u hu
        have U:u∈Set.Icc (0:ℝ) 1:=(Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)) ▸ hu
        have Z:=actual_signed_wall_profiles H M U.1 U.2
        simp only [splitCellTest,if_true,positiveResidual,Z.2.2.2,mix,mul_zero,zero_add]
      · congr 1;apply intervalIntegral.integral_congr;intro u _
        simp only [splitCellTest,if_true,positiveResidual,interior_cell_continuum_residual_zero H μ u,
          max_self,mix,mul_zero,zero_add]
    · congr 1;apply intervalIntegral.integral_congr;intro u hu
      have U:u∈Set.Icc (0:ℝ) 1:=(Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)) ▸ hu
      have Z:=actual_signed_wall_profiles H M U.1 U.2
      simp only [splitCellTest,if_true,positiveResidual,Z.1]

theorem local_split_level_scaling (b:Bool)(α β η d t r v:ℝ):
    localSplitDensity b α β η (d^2) t (d*r) v=d^2*localSplitDensity b α β η 1 (d*t) r v:=by
  unfold localSplitDensity
  dsimp;ring

theorem integrated_split_cell_coefficient {D:Charges}(H:D.positive){μ k:ℝ}(M:0≤μ)(K:0<k)
    (E:μ^2=2*k*D.prod)(b:Bool):
    -(integrateActualCells D μ (splitCellTest b D)/k)=
      if b then -(μ/3)*(1/D.a-1/D.b) else -(μ/3)*(1/D.c-1/D.d):=by
  have ⟨A,B⟩:=normalized_split_level_coefficients H K E
  rw [actual_split_cell_integral H M]
  cases b <;> simp [A,B] <;>ring

#print axioms local_split_matches_cell_test
#print axioms integrated_split_cell_coefficient
end AdS4CFT3.Twisted.CyclicSector.IndependentDisk

