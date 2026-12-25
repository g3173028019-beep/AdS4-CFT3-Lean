import AdS4CFT3.ThermalHairPolarDynamicIncomingCharacteristic
import AdS4CFT3.ThermalHairPolarDynamicWeylBandLimits
import AdS4CFT3.ThermalHairPolarDynamicWeylSpectralBounds
import AdS4CFT3.ThermalHairPolarDynamicFiniteGrowthSpectrum

/-!
# Analytic actual two-source pencil and finite real growth spectrum

The two physical incoming columns at every frequency and
their holomorphic source entries are the only family inputs.
Their spanning of all decaying canonical-phase solutions,
the determinant kernel criterion, Dirichlet-free Weyl
normalization, off-axis reality and finite growth cutoffs
are all derived in the actual original constrained system.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

def growthHalfplane:Set ℂ:={z|0<z.re}

structure AnalyticIncomingSource (P:PhysicalWeylProblem) where
  basis : ∀z:ℂ,0<z.re→PhysicalIncomingBasis P z
  m : Fin 2→ℂ→ℂ
  α : Fin 2→ℂ→ℂ
  β : Fin 2→ℂ→ℂ
  mAnalytic : ∀i,AnalyticOnNhd ℂ (m i) growthHalfplane
  αAnalytic : ∀i,AnalyticOnNhd ℂ (α i) growthHalfplane
  βAnalytic : ∀i,AnalyticOnNhd ℂ (β i) growthHalfplane
  mRead : ∀z (h:0<z.re) i,(basis z h).m i=m i z
  αRead : ∀z (h:0<z.re) i,(basis z h).α i=α i z
  βRead : ∀z (h:0<z.re) i,(basis z h).β i=β i z

namespace AnalyticIncomingSource
variable {P:PhysicalWeylProblem} (C:AnalyticIncomingSource P)

def dirichletDet (z:ℂ):ℂ:=C.m 0 z*C.α 1 z-C.m 1 z*C.α 0 z
def scalarNumerator (z:ℂ):ℂ:=C.m 0 z*C.β 1 z-C.m 1 z*C.β 0 z
def robinDet (κ:ℝ) (z:ℂ):ℂ:=(κ:ℂ)*C.dirichletDet z-C.scalarNumerator z
def response (z:ℂ):ℂ:=C.scalarNumerator z/C.dirichletDet z

theorem dirichlet_analytic : AnalyticOnNhd ℂ C.dirichletDet growthHalfplane:=
  ((C.mAnalytic 0).mul (C.αAnalytic 1)).sub ((C.mAnalytic 1).mul (C.αAnalytic 0))

theorem numerator_analytic : AnalyticOnNhd ℂ C.scalarNumerator growthHalfplane:=
  ((C.mAnalytic 0).mul (C.βAnalytic 1)).sub ((C.mAnalytic 1).mul (C.βAnalytic 0))

theorem robin_analytic (κ:ℝ):AnalyticOnNhd ℂ (C.robinDet κ) growthHalfplane:=
  ((analyticOnNhd_const.mul C.dirichlet_analytic)).sub C.numerator_analytic

theorem read_dirichlet (z:ℂ) (h:0<z.re):(C.basis z h).dirichletDet=C.dirichletDet z:=by
  unfold PhysicalIncomingBasis.dirichletDet dirichletDet
  rw [C.mRead,C.mRead,C.αRead,C.αRead]

theorem read_numerator (z:ℂ) (h:0<z.re):(C.basis z h).scalarNumerator=C.scalarNumerator z:=by
  unfold PhysicalIncomingBasis.scalarNumerator scalarNumerator
  rw [C.mRead,C.mRead,C.βRead,C.βRead]

theorem read_robin (κ:ℝ) (z:ℂ) (h:0<z.re):(C.basis z h).robinDet κ=C.robinDet κ z:=by
  unfold PhysicalIncomingBasis.robinDet robinDet
  rw [C.read_dirichlet,C.read_numerator]

theorem dirichlet_free_iff (B:WeylBackground P) {z:ℂ} (h:0<z.re):
    DirichletFree P z ↔ C.dirichletDet z≠0:=by
  have zn:z≠0:=by intro e;rw [e,Complex.zero_re] at h;exact lt_irrefl _ h
  rw [←C.read_dirichlet z h]
  exact (C.basis z h).dirichlet_free_iff B zn

theorem robin_mode_iff (B:WeylBackground P) {z:ℂ} (h:0<z.re) (κ:ℝ):
    RealRobinMode P κ z↔C.robinDet κ z=0:=by
  have zn:z≠0:=by intro e;rw [e,Complex.zero_re] at h;exact lt_irrefl _ h
  rw [←C.read_robin κ z h]
  exact (C.basis z h).robin_mode_iff_det_zero B zn κ

theorem response_solved {z:ℂ} (h:0<z.re) (D:C.dirichletDet z≠0):
    UnitWeylSolved P z (C.response z):=by
  have d:(C.basis z h).dirichletDet≠0:=by rwa [C.read_dirichlet]
  have R:=(C.basis z h).unit_response_solved d
  simpa only [PhysicalIncomingBasis.unitScalarResponse,C.read_dirichlet,C.read_numerator,response] using R

theorem response_analyticAt {z:ℂ} (h:0<z.re) (D:C.dirichletDet z≠0):
    AnalyticAt ℂ C.response z:=(C.numerator_analytic z h).div (C.dirichlet_analytic z h) D

theorem dirichlet_nonzero_offaxis (B:WeylBackground P) {z:ℂ} (h:0<z.re) (zi:z.im≠0):
    C.dirichletDet z≠0:=(C.dirichlet_free_iff B h).mp (B.dirichlet_free_offaxis h zi)

theorem robin_nonzero_offaxis (B:WeylBackground P) {z:ℂ} (h:0<z.re) (zi:z.im≠0) (κ:ℝ):
    C.robinDet κ z≠0:=by
  intro D
  exact zi (B.robin_growth_is_real h ((C.robin_mode_iff B h κ).mpr D))

theorem response_imaginary_sign (B:WeylBackground P) {z:ℂ} (h:0<z.re) (zi:z.im≠0):
    z.im*(C.response z).im<0:=
  (unit_solved_response_sign B h (C.response_solved h (C.dirichlet_nonzero_offaxis B h zi))).2 zi

theorem response_real_on_free_axis (B:WeylBackground P) {r:ℝ} (h:0<r) (D:C.dirichletDet (r:ℂ)≠0):
    (C.response (r:ℂ)).im=0:=
  (unit_solved_response_sign B h (C.response_solved h D)).1 (Complex.ofReal_im r)

theorem actual_weyl_band (B:WeylBackground P) {a b:ℝ}
    (a0:0≤a) (ab:a<b) (free:∀r∈Ioo a b,C.dirichletDet (r:ℂ)≠0):
    PhysicalWeylBand P a b C.response:=by
  refine ⟨a0,ab,?_,?_,?_⟩
  · intro r hr;exact C.response_analyticAt (a0.trans_lt hr.1) (free r hr)
  · intro r hr
    have D:=free r hr
    have A:=C.dirichlet_analytic (r:ℂ) (a0.trans_lt hr.1)
    have V:∀ᶠ z in 𝓝 (r:ℂ),C.dirichletDet z≠0:=A.continuousAt.eventually_ne D
    obtain ⟨eps,ep,inc⟩:=Metric.mem_nhds_iff.mp V
    exact ⟨eps,ep,fun z hz zp=>C.response_solved zp (inc hz)⟩
  · intro r hr;exact (C.dirichlet_free_iff B (a0.trans_lt hr.1)).mpr (free r hr)

theorem dirichlet_zeros_isolated (B:WeylBackground P):
    ∀z:ℂ,0<z.re→∀ᶠ y in 𝓝[≠]z,C.dirichletDet y≠0:=by
  apply growth_halfplane_isolated C.dirichlet_analytic (a:=1+Complex.I)
  · norm_num
  · apply C.dirichlet_nonzero_offaxis B <;> norm_num

theorem robin_zeros_isolated (B:WeylBackground P) (κ:ℝ):
    ∀z:ℂ,0<z.re→∀ᶠ y in 𝓝[≠]z,C.robinDet κ y≠0:=by
  apply growth_halfplane_isolated (C.robin_analytic κ) (a:=1+Complex.I)
  · norm_num
  · apply C.robin_nonzero_offaxis B <;> norm_num

theorem real_dirichlet_roots_finite (B:WeylBackground P) {ε:ℝ} (ep:0<ε):
    {r:ℝ|ε≤r∧C.dirichletDet (r:ℂ)=0}.Finite:=by
  obtain ⟨K,K0,cut⟩:=B.dirichlet_real_growth_cutoff
  exact real_growth_roots_finite_away_zero K0 ep (C.dirichlet_zeros_isolated B)
    (fun r rp h=>(C.dirichlet_free_iff B rp).mp (cut r rp h))

include C in
theorem real_robin_modes_finite (B:WeylBackground P) (κ:ℝ) {ε:ℝ} (ep:0<ε)
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 4)) atTop (𝓝 0)):
    {r:ℝ|ε≤r∧RealRobinMode P κ (r:ℂ)}.Finite:=by
  obtain ⟨K,K0,cut⟩:=B.robin_real_growth_cutoff κ bgQ
  have fin:=real_growth_roots_finite_away_zero K0 ep (C.robin_zeros_isolated B κ)
    (fun r rp h D=>cut r rp h ((C.robin_mode_iff B rp κ).mpr D))
  apply fin.subset
  intro r hr
  exact ⟨hr.1,(C.robin_mode_iff B (ep.trans_le hr.1) κ).mp hr.2⟩

end AnalyticIncomingSource

#print axioms AnalyticIncomingSource.actual_weyl_band
#print axioms AnalyticIncomingSource.real_dirichlet_roots_finite
#print axioms AnalyticIncomingSource.real_robin_modes_finite
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
