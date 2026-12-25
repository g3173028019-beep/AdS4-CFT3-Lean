import AdS4CFT3.TwistedFlavorProfileIntegral
import AdS4CFT3.TwistedABJMActualSplitContinuumDensity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
/-! # Original whole-line physical profile, both independent magnetic fluxes
The integral is now the ordinary Lebesgue integral of the existing
BHZ continuum site, not a new profile defined on a surrogate space.
Its KKT contact condition selects the correct signed wall at all
positive-density sites. Empty sites contribute exactly zero. The
unit-level moment then scales to arbitrary fixed positive k and
matches the physically normalized magnetic lattice. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.IndependentDisk
open Real Set MeasureTheory
open AdS4CFT3.Twisted AdS4CFT3.Twisted.Charges
open AdS4CFT3.Twisted.FlavorCertificate
open AdS4CFT3.Twisted.CyclicSector.SplitDiagonal
open AdS4CFT3.Twisted.CyclicSector.ContinuumSplits

theorem kkt_signed_wall_support {D:Charges}(H:D.positive){μ t r v:ℝ}
    (K:KKT D μ t r v)(rp:0<r):
    (0<J D t r v→v=D.a) ∧ (J D t r v<0→v= -D.c):=by
  have lo: -D.c≤D.a:=by linarith [H.1,H.2.2.1]
  have AL:=K.contact (-D.c) ⟨le_rfl,lo⟩
  have AR:=K.contact D.a ⟨lo,le_rfl⟩
  constructor
  · intro Jp
    apply le_antisymm K.angle.2
    by_contra! Z
    exact (not_lt_of_ge AR) (mul_neg_of_pos_of_neg (mul_pos rp Jp) (sub_neg.mpr Z))
  · intro Jn
    apply le_antisymm _ K.angle.1
    by_contra! Z
    exact (not_lt_of_ge AL) (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg rp Jn) (sub_pos.mpr Z))

theorem original_continuum_site_split_density {α β η:ℝ}(A:0<α)(B:0<β)(S:α+β<π)
    (H:(sortedChemicalCharges α β η).positive){μ:ℝ}(M:0<μ)(b:Bool)(t:ℝ):
    let D:=sortedChemicalCharges α β η
    localSplitDensity b α β η 1 t (rho D μ t) (phase D μ t)=
      evalSite D μ (splitCellTest b D) t:=by
  intro D
  let r:=rho D μ t;let v:=phase D μ t;let w:=flow D μ t
  have K:=site_kkt H M t
  change KKT D μ t r v at K
  have W:r*v=w:=rho_phase H M t
  change localSplitDensity b α β η 1 t r v=splitCellTest b D t r w
  by_cases z:r=0
  · have wz:w=0:=by rw [←W,z,zero_mul]
    rw [z,wz,splitCellTest_empty]
    unfold localSplitDensity
    ring
  have rp:0<r:=lt_of_le_of_ne K.density (Ne.symm z)
  have ⟨hp,hn⟩:=kkt_signed_wall_support H K rp
  have E:residual D t r w=J D t r v:=by unfold residual J;rw [←W];ring
  have Vp:0<residual D t r w→η-v=α-π/2:=by
    intro j
    rw [E] at j
    rw [hp j]
    unfold sortedChemicalCharges;dsimp;ring
  have Vn:residual D t r w<0→η-v=π/2-β:=by
    intro j
    rw [E] at j
    rw [hn j]
    unfold sortedChemicalCharges;dsimp;ring
  exact local_split_matches_cell_test A B S W.symm Vp Vn b

theorem exact_original_unit_profile_split {α β η:ℝ}(A:0<α)(B:0<β)(S:α+β<π)
    (H:(sortedChemicalCharges α β η).positive){μ:ℝ}(M:0<μ)(b:Bool):
    let D:=sortedChemicalCharges α β η
    (∫t:ℝ,localSplitDensity b α β η 1 t (rho D μ t) (phase D μ t))=
      if b then firstSplitIntegral D μ else secondSplitIntegral D μ:=by
  intro D
  have ord:D.ordered:=by
    unfold D sortedChemicalCharges ordered;dsimp;constructor <;>linarith
  have Z: (∫t:ℝ,localSplitDensity b α β η 1 t (rho D μ t) (phase D μ t))=
      ∫t:ℝ,evalSite D μ (splitCellTest b D) t:=by
    apply integral_congr_ae;filter_upwards with t
    exact original_continuum_site_split_density A B S H M b t
  rw [Z]
  have E:=evalSite_integral H ord M (splitCellTest_empty b D) (splitCellTest_cont b D)
  change (∫t:ℝ,evalSite D μ (splitCellTest b D) t)=integrateActualCells D μ (splitCellTest b D) at E
  rw [E,actual_split_cell_integral H M.le]

def physicalLevelPrice (D:Charges):ℝ:=sqrt (2*D.prod)
def physicalLevelDensity (D:Charges)(k t:ℝ):ℝ:=sqrt k*rho D (physicalLevelPrice D) (sqrt k*t)
def physicalLevelPhase (D:Charges)(k t:ℝ):ℝ:=phase D (physicalLevelPrice D) (sqrt k*t)

theorem actual_original_profile_magnetic_coefficient {α β η k:ℝ}(A:0<α)(B:0<β)(S:α+β<π)
    (H:(sortedChemicalCharges α β η).positive)(K:0<k)(b:Bool):
    let D:=sortedChemicalCharges α β η;
    -(∫t:ℝ,localSplitDensity b α β η k t (physicalLevelDensity D k t) (physicalLevelPhase D k t))=
      (if b then -(sqrt (2*k*D.prod)/3)*(1/D.a-1/D.b) else
        -(sqrt (2*k*D.prod)/3)*(1/D.c-1/D.d)) := by
  intro D
  have P:0<D.prod:=by
    change 0<(sortedChemicalCharges α β η).prod
    rcases H with ⟨a,b,c,e⟩
    unfold Charges.prod
    positivity
  let μ:=physicalLevelPrice D
  let d:=sqrt k
  have mp:0<μ:=sqrt_pos.mpr (by positivity)
  have dp:0<d:=sqrt_pos.mpr K
  have m2:μ^2=2*D.prod:=sq_sqrt (by positivity)
  have d2:d^2=k:=sq_sqrt K.le
  let F:=fun t=>localSplitDensity b α β η 1 t (rho D μ t) (phase D μ t)
  have sc(t:ℝ):localSplitDensity b α β η k t (physicalLevelDensity D k t) (physicalLevelPhase D k t)=d^2*F (d*t):=by
    change localSplitDensity b α β η k t (d*rho D μ (d*t)) (phase D μ (d*t))=_
    conv_lhs=>arg 5;rw [←d2]
    exact local_split_level_scaling b α β η d t _ _
  have unit: (∫t:ℝ,F t)=if b then firstSplitIntegral D μ else secondSplitIntegral D μ:=
    exact_original_unit_profile_split A B S H mp b
  have mass:(∫t:ℝ,F (d*t))=d⁻¹*(∫t:ℝ,F t):=by
    rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr dp),smul_eq_mul]
  have C:=normalized_split_level_coefficients H zero_lt_one (by simpa only [mul_one] using m2)
  simp only [div_one] at C
  change firstSplitIntegral D μ=μ/3*(1/D.a-1/D.b) ∧ secondSplitIntegral D μ=μ/3*(1/D.c-1/D.d) at C
  have normPrice:sqrt (2*k*D.prod)=d*μ:=by
    unfold d μ physicalLevelPrice
    rw [←sqrt_mul K.le]
    congr 1;ring
  simp_rw [sc,integral_const_mul,mass,unit,normPrice]
  cases b
  · simp only [Bool.false_eq_true,if_false,C.2]
    field_simp [dp.ne'] <;>ring
  · simp only [if_true,C.1]
    field_simp [dp.ne'] <;>ring

#print axioms original_continuum_site_split_density
#print axioms actual_original_profile_magnetic_coefficient
end AdS4CFT3.Twisted.CyclicSector.IndependentDisk

