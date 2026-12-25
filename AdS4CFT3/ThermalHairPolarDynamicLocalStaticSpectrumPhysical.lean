import AdS4CFT3.ThermalHairPolarDynamicLocalCanonicalStaticPencil
import AdS4CFT3.ThermalHairPolarDynamicLocalGrowthGermFiniteness

/-!
# Physical growth spectrum uses actual local canonical source germs at zero

The true locally normalized canonical incoming basis
constructs analytic characteristic determinants through
z=0. A globally analytic physical incoming family may
use a different normalization; its Dirichlet determinant
and physical Robin modes have precisely the same local
zeros, by the already checked canonical source criterion.
Therefore the complete positive real spectra are finite
without separately assuming a static determinant extension
or equality of two different incoming normalizations.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
open Set Filter Complex UVScale
open scoped Topology
namespace LocalCanonicalStaticPencil
variable {P:PhysicalWeylProblem} (L:LocalCanonicalStaticPencil P)

def D (z:ℂ):ℂ:=L.m 0 z*L.α 1 z-L.m 1 z*L.α 0 z
def N (z:ℂ):ℂ:=L.m 0 z*L.β 1 z-L.m 1 z*L.β 0 z
def robin (κ:ℝ) (z:ℂ):ℂ:=(κ:ℂ)*L.D z-L.N z

theorem D_analytic:AnalyticAt ℂ L.D 0:=
  ((L.mAnalytic 0).mul (L.αAnalytic 1)).sub ((L.mAnalytic 1).mul (L.αAnalytic 0))
theorem N_analytic:AnalyticAt ℂ L.N 0:=
  ((L.mAnalytic 0).mul (L.βAnalytic 1)).sub ((L.mAnalytic 1).mul (L.βAnalytic 0))
theorem robin_analytic (κ:ℝ):AnalyticAt ℂ (L.robin κ) 0:=(analyticAt_const.mul L.D_analytic).sub L.N_analytic

theorem dirichlet_zero_matches_actual (C:AnalyticIncomingSource P) (B:WeylBackground P):
    ∀ᶠ z:ℂ in 𝓝 0,0<z.re→(C.dirichletDet z=0↔L.D z=0):=by
  filter_upwards [L.physical] with z ev zp
  obtain ⟨S,m,a,b⟩:=ev zp
  have zn:z≠0:=by intro e;rw [e,Complex.zero_re] at zp;exact lt_irrefl _ zp
  have eq:S.dirichletDet=L.D z:=by unfold PhysicalIncomingBasis.dirichletDet D;rw [m,m,a,a]
  have free:DirichletFree P z↔L.D z≠0:=by rw [←eq];exact S.dirichlet_free_iff B zn
  have Cfree:=C.dirichlet_free_iff B zp
  have neq:=not_congr (Cfree.symm.trans free)
  simpa only [not_not] using neq

theorem robin_zero_matches_actual (B:WeylBackground P) (κ:ℝ):
    ∀ᶠ z:ℂ in 𝓝 0,0<z.re→(RealRobinMode P κ z↔L.robin κ z=0):=by
  filter_upwards [L.physical] with z ev zp
  obtain ⟨S,m,a,b⟩:=ev zp
  have zn:z≠0:=by intro e;rw [e,Complex.zero_re] at zp;exact lt_irrefl _ zp
  have eq:S.dirichletDet=L.D z:=by unfold PhysicalIncomingBasis.dirichletDet D;rw [m,m,a,a]
  have num:S.scalarNumerator=L.N z:=by unfold PhysicalIncomingBasis.scalarNumerator N;rw [m,m,b,b]
  have R:=S.robin_mode_iff_det_zero B zn κ
  simpa only [PhysicalIncomingBasis.robinDet,eq,num,robin] using R

include L in
theorem finite_physical_growth_spectra (C:AnalyticIncomingSource P) (B:WeylBackground P) (κ:ℝ)
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 4)) atTop (𝓝 0)):
    {r:ℝ|0<r∧C.dirichletDet (r:ℂ)=0}.Finite ∧
    {r:ℝ|0<r∧RealRobinMode P κ (r:ℂ)}.Finite:=by
  have dlocal(x:ℝ)(xp:0≤x):∃e:ℂ→ℂ,AnalyticAt ℂ e (x:ℂ)∧
      (∀ᶠ z:ℂ in 𝓝 (x:ℂ),0<z.re→(C.dirichletDet z=0↔e z=0)):=by
    rcases xp.eq_or_lt with e|pos
    · subst x
      exact ⟨L.D,L.D_analytic,L.dirichlet_zero_matches_actual C B⟩
    · exact ⟨C.dirichletDet,C.dirichlet_analytic _ pos,Eventually.of_forall (fun _ _=>Iff.rfl)⟩
  have rlocal(x:ℝ)(xp:0≤x):∃e:ℂ→ℂ,AnalyticAt ℂ e (x:ℂ)∧
      (∀ᶠ z:ℂ in 𝓝 (x:ℂ),0<z.re→(C.robinDet κ z=0↔e z=0)):=by
    rcases xp.eq_or_lt with e|pos
    · subst x
      refine ⟨L.robin κ,L.robin_analytic κ,?_⟩
      filter_upwards [L.robin_zero_matches_actual B κ] with z h zp
      exact (C.robin_mode_iff B zp κ).symm.trans (h zp)
    · exact ⟨C.robinDet κ,C.robin_analytic κ _ pos,Eventually.of_forall (fun _ _=>Iff.rfl)⟩
  obtain ⟨D,D0,dcut⟩:=B.dirichlet_real_growth_cutoff
  obtain ⟨R,R0,rcut⟩:=B.robin_real_growth_cutoff κ bgQ
  have DF:=finite_real_growth_from_every_local_germ (f:=C.dirichletDet) D0
    (fun z zp zi=>C.dirichlet_nonzero_offaxis B zp zi) dlocal
    (fun r rp h=>(C.dirichlet_free_iff B rp).mp (dcut r rp h))
  have RF:=finite_real_growth_from_every_local_germ (f:=C.robinDet κ) R0
    (fun z zp zi=>C.robin_nonzero_offaxis B zp zi κ) rlocal
    (fun r rp h dr=>rcut r rp h ((C.robin_mode_iff B rp κ).mpr dr))
  exact ⟨DF,RF.subset (fun r hr=>⟨hr.1,(C.robin_mode_iff B hr.1 κ).mp hr.2⟩)⟩

end LocalCanonicalStaticPencil
#print axioms LocalCanonicalStaticPencil.finite_physical_growth_spectra
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
