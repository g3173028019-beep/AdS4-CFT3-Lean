import AdS4CFT3.ThermalHairPolarDynamicActualStaticSpectrumBound

/-!
# Complete real growth spectrum from local analytic physical incoming germs

One need not globally normalize a single holomorphic
incoming basis on the full complex growing half-plane
to prove spectral discreteness. Local analytic determinant
germs on neighborhoods of every nonnegative real growth
point suffice. Their zero sets are physical homogeneous
mode criteria. Off-axis flux forces every such analytic
germ to be nontrivial, and the exact real high-growth
cutoff makes the positive spectrum finite. This isolates
the genuine local-to-global spectral argument, invariant
under all incoming basis choices.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Set Filter Complex
open scoped Topology

theorem local_nonzero_growth_germ {f e:ℂ→ℂ} {a:ℝ} (a0:0≤a)
    (W:∀z:ℂ,0<z.re→z.im≠0→f z≠0)
    (agree:∀ᶠ z:ℂ in 𝓝 (a:ℂ),0<z.re→(f z=0↔e z=0)):
    ¬∀ᶠ z:ℂ in 𝓝 (a:ℂ),e z=0:=by
  intro H
  let probe:=fun t:ℝ=>(a:ℂ)+(t:ℂ)*(1+Complex.I)
  have cp:Continuous probe:=by dsimp [probe];fun_prop
  have L:Tendsto probe (𝓝[>] (0:ℝ)) (𝓝 (a:ℂ)):=by
    simpa [probe] using (cp.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t,⟨A,E⟩,tp⟩:=((L.eventually (agree.and H)).and
    (show ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),0<t from self_mem_nhdsWithin)).exists
  have rp:0<(probe t).re:=by
    dsimp [probe]
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.one_re,Complex.I_re,Complex.one_im,
      Complex.I_im,Complex.add_re,Complex.add_im,add_zero,zero_add,mul_one,Complex.ofReal_im,zero_mul,sub_zero]
    linarith
  have ip:(probe t).im≠0:=by
    dsimp [probe]
    simp [Complex.mul_im,tp.ne']
  exact W (probe t) rp ip ((A rp).mpr E)

theorem finite_real_growth_from_every_local_germ {f:ℂ→ℂ} {C:ℝ}
    (C0:0≤C) (W:∀z:ℂ,0<z.re→z.im≠0→f z≠0)
    (germs:∀a:ℝ,0≤a→∃e:ℂ→ℂ,AnalyticAt ℂ e (a:ℂ) ∧
      (∀ᶠ z:ℂ in 𝓝 (a:ℂ),0<z.re→(f z=0↔e z=0)))
    (cut:∀r:ℝ,0<r→C<r^2→f (r:ℂ)≠0):
    {r:ℝ|0<r∧f (r:ℂ)=0}.Finite:=by
  let F:=fun z:ℂ=>if 0<z.re then f z else 1
  have H(a:ℝ)(a0:0≤a):∀ᶠ z:ℂ in 𝓝[≠](a:ℂ),F z≠0:=by
    obtain ⟨e,E,agree⟩:=germs a a0
    have nz:=local_nonzero_growth_germ a0 W agree
    have iso:∀ᶠ z:ℂ in 𝓝[≠](a:ℂ),e z≠0:=by
      by_contra h
      have k:∃ᶠ z:ℂ in 𝓝[≠](a:ℂ),e z=0:=h
      exact nz (E.frequently_zero_iff_eventually_zero.mp k)
    filter_upwards [iso,agree.filter_mono nhdsWithin_le_nhds] with z en eq
    by_cases zp:0<z.re
    · simp only [F,if_pos zp]
      exact fun fz=>en ((eq zp).mp fz)
    · simp [F,zp]
  have J:∀z∈(fun r:ℝ=>(r:ℂ)) '' Icc 0 (C+1),∀ᶠ y in 𝓝[≠] z,F y≠0:=by
    rintro z ⟨r,hr,rfl⟩
    exact H r hr.1
  have fin:=real_growth_roots_finite_with_static_extension C0 J
    (fun r rp h=>by simpa [F,rp] using cut r rp h)
  exact fin.subset (fun r hr=>⟨hr.1,by simpa [F,hr.1] using hr.2⟩)

namespace UVScale

structure LocalPhysicalGrowthPencil (P:PhysicalWeylProblem) (x:ℝ) where
  m : Fin 2→ℂ→ℂ
  α : Fin 2→ℂ→ℂ
  β : Fin 2→ℂ→ℂ
  mAnalytic : ∀i,AnalyticAt ℂ (m i) (x:ℂ)
  αAnalytic : ∀i,AnalyticAt ℂ (α i) (x:ℂ)
  βAnalytic : ∀i,AnalyticAt ℂ (β i) (x:ℂ)
  physical : ∀ᶠ z:ℂ in 𝓝 (x:ℂ),0<z.re→∃S:PhysicalIncomingBasis P z,
    (∀i,S.m i=m i z)∧(∀i,S.α i=α i z)∧(∀i,S.β i=β i z)

namespace LocalPhysicalGrowthPencil
variable {P:PhysicalWeylProblem} {x:ℝ} (L:LocalPhysicalGrowthPencil P x)
def D(z:ℂ):ℂ:=L.m 0 z*L.α 1 z-L.m 1 z*L.α 0 z
def N(z:ℂ):ℂ:=L.m 0 z*L.β 1 z-L.m 1 z*L.β 0 z
def robin(κ:ℝ)(z:ℂ):ℂ:=(κ:ℂ)*L.D z-L.N z
theorem D_analytic:AnalyticAt ℂ L.D (x:ℂ):=
  ((L.mAnalytic 0).mul (L.αAnalytic 1)).sub ((L.mAnalytic 1).mul (L.αAnalytic 0))
theorem N_analytic:AnalyticAt ℂ L.N (x:ℂ):=
  ((L.mAnalytic 0).mul (L.βAnalytic 1)).sub ((L.mAnalytic 1).mul (L.βAnalytic 0))
theorem R_analytic (κ:ℝ):AnalyticAt ℂ (L.robin κ) (x:ℂ):=(analyticAt_const.mul L.D_analytic).sub L.N_analytic

theorem true_dirichlet_zero (B:WeylBackground P):
    ∀ᶠ z:ℂ in 𝓝 (x:ℂ),0<z.re→(¬DirichletFree P z↔L.D z=0):=by
  filter_upwards [L.physical] with z ev zp
  obtain ⟨S,m,a,b⟩:=ev zp
  have zn:z≠0:=by intro e;rw [e,Complex.zero_re] at zp;exact lt_irrefl _ zp
  have E:S.dirichletDet=L.D z:=by unfold PhysicalIncomingBasis.dirichletDet D;rw [m,m,a,a]
  have eq:DirichletFree P z↔L.D z≠0:=by rw [←E];exact S.dirichlet_free_iff B zn
  have neq:=not_congr eq
  simpa only [not_not] using neq

theorem true_robin_zero (B:WeylBackground P) (κ:ℝ):
    ∀ᶠ z:ℂ in 𝓝 (x:ℂ),0<z.re→(RealRobinMode P κ z↔L.robin κ z=0):=by
  filter_upwards [L.physical] with z ev zp
  obtain ⟨S,m,a,b⟩:=ev zp
  have zn:z≠0:=by intro e;rw [e,Complex.zero_re] at zp;exact lt_irrefl _ zp
  have E:S.dirichletDet=L.D z:=by unfold PhysicalIncomingBasis.dirichletDet D;rw [m,m,a,a]
  have U:S.scalarNumerator=L.N z:=by unfold PhysicalIncomingBasis.scalarNumerator N;rw [m,m,b,b]
  simpa only [PhysicalIncomingBasis.robinDet,E,U,robin] using S.robin_mode_iff_det_zero B zn κ

end LocalPhysicalGrowthPencil

theorem physical_dirichlet_growth_finite_from_local_pencils {P:PhysicalWeylProblem} (B:WeylBackground P)
    (pencil:∀x:ℝ,0≤x→Nonempty (LocalPhysicalGrowthPencil P x)):
    {r:ℝ|0<r∧¬DirichletFree P (r:ℂ)}.Finite:=by
  classical
  let f:=fun z:ℂ=>if DirichletFree P z then (1:ℂ) else 0
  obtain ⟨K,K0,cut⟩:=B.dirichlet_real_growth_cutoff
  have germs(x:ℝ)(xp:0≤x):∃e:ℂ→ℂ,AnalyticAt ℂ e (x:ℂ)∧
      (∀ᶠ z:ℂ in 𝓝 (x:ℂ),0<z.re→(f z=0↔e z=0)):=by
    obtain ⟨L⟩:=pencil x xp
    refine ⟨L.D,L.D_analytic,?_⟩
    filter_upwards [L.true_dirichlet_zero B] with z h zp
    by_cases free:DirichletFree P z <;> simp [f,free,←h zp]
  have H:=finite_real_growth_from_every_local_germ (f:=f) K0
    (fun z zp zi=>by
      have d : DirichletFree P z := B.dirichlet_free_offaxis zp zi
      change (if DirichletFree P z then (1:ℂ) else 0)≠0
      rw [if_pos (show DirichletFree P z from d)]
      exact one_ne_zero) germs
    (fun r rp h=>by
      have d : DirichletFree P (r:ℂ) := cut r rp h
      change (if DirichletFree P (r:ℂ) then (1:ℂ) else 0)≠0
      rw [if_pos (show DirichletFree P (r:ℂ) from d)]
      exact one_ne_zero)
  exact H.subset (fun r hr=>⟨hr.1,by simp [f,hr.2]⟩)

theorem physical_robin_growth_finite_from_local_pencils {P:PhysicalWeylProblem} (B:WeylBackground P)
    (pencil:∀x:ℝ,0≤x→Nonempty (LocalPhysicalGrowthPencil P x)) (κ:ℝ)
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 4)) atTop (𝓝 0)):
    {r:ℝ|0<r∧RealRobinMode P κ (r:ℂ)}.Finite:=by
  classical
  let f:=fun z:ℂ=>if RealRobinMode P κ z then (0:ℂ) else 1
  obtain ⟨K,K0,cut⟩:=B.robin_real_growth_cutoff κ bgQ
  have off(z:ℂ)(zp:0<z.re)(zi:z.im≠0):¬RealRobinMode P κ z:=fun W=>zi (B.robin_growth_is_real zp W)
  have germs(x:ℝ)(xp:0≤x):∃e:ℂ→ℂ,AnalyticAt ℂ e (x:ℂ)∧
      (∀ᶠ z:ℂ in 𝓝 (x:ℂ),0<z.re→(f z=0↔e z=0)):=by
    obtain ⟨L⟩:=pencil x xp
    refine ⟨L.robin κ,L.R_analytic κ,?_⟩
    filter_upwards [L.true_robin_zero B κ] with z h zp
    by_cases w:RealRobinMode P κ z <;> simp [f,w,←h zp]
  have H:=finite_real_growth_from_every_local_germ (f:=f) K0
    (fun z zp zi=>by simpa only [f,if_neg (off z zp zi)] using (one_ne_zero:(1:ℂ)≠0)) germs
    (fun r rp h=>by simpa only [f,if_neg (cut r rp h)] using (one_ne_zero:(1:ℂ)≠0))
  exact H.subset (fun r hr=>⟨hr.1,by simp [f,hr.2]⟩)

end UVScale
#print axioms UVScale.physical_dirichlet_growth_finite_from_local_pencils
#print axioms UVScale.physical_robin_growth_finite_from_local_pencils
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
