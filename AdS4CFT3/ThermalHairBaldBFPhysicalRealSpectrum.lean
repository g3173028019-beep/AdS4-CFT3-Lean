import AdS4CFT3.ThermalHairBaldBFOriginalModeCompleteness
import AdS4CFT3.ThermalHairBaldBFAngularThresholdOrdering

/-!
# Exact real growing scalar spectrum at the unit hyperbolic horizon

The mode predicate is defined by the original physical differential
rows, exact future optical factor and finite regular scalar and normal
tip data, the physical strong BF field and normal, and a nonzero
mixed-source-free solution. The positive-real spectrum is exactly the
single root (when it exists) of the explicitly constructed analytic
radial response at fixed positive λ. No metric perturbation and no
nonreal spectrum are included by this predicate.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Set Filter Real
open scoped Topology

structure RegularPhysicalMode (lam z μ κ : ℝ) where
  phi : ℝ→ℝ
  pi : ℝ→ℝ
  advanced : ℝ→ℝ
  normal : ℝ→ℝ
  tipValue : ℝ
  tipNormal : ℝ
  α₀ : ℝ
  β₀ : ℝ
  KG : PhysicalScalar lam z phi pi
  regularField : ∀r>1,phi r=clock z r*advanced r
  regularNormal : ∀r>1,pi r=r^2*clock z r*(RealWeyl.f 1 r*normal r+z*advanced r)
  horizonField : Tendsto advanced (𝓝[>]1) (𝓝 tipValue)
  horizonNormal : Tendsto normal (𝓝[>]1) (𝓝 tipNormal)
  BF : RealWeyl.StrongBF (fun r=>log (r/μ)) (canonicalY phi) (originalN phi pi) α₀ β₀
  nontrivial : ∃r>1,phi r≠0 ∨ pi r≠0
  robin : κ*α₀=β₀

theorem regular_physical_mode_iff_root {lam z μ κ : ℝ} (lp : 0<lam) (zp : 0<z) (mp : 0<μ):
    Nonempty (RegularPhysicalMode lam z μ κ) ↔ couplingRatio lam μ z=κ:=by
  constructor
  · rintro ⟨M⟩
    exact (physical_real_robin_mode_classification lp zp mp M.KG M.regularField M.regularNormal
      M.horizonField M.horizonNormal M.BF M.nontrivial M.robin).1
  · intro h
    have M:=complete_real_growth lp zp mp
    have r0:κ*α lam z=β lam z μ:=by
      rw [←ratio_matches_physical lp zp.le μ] at h
      have e:β lam z μ=κ*α lam z:=(div_eq_iff (α_positive lp zp.le).ne').mp h
      exact e.symm
    refine ⟨⟨scalarField lam z,scalarNormal lam z,regularScalar lam z,deriv (regularScalar lam z),
      2^z,deriv (regularScalar lam z) 1,α lam z,β lam z μ,
      ⟨fun r h=>(M.1 r h).1,fun r h=>(M.1 r h).2.1⟩,
      fun r h=>(M.1 r h).2.2.2.2.1,fun r h=>(M.1 r h).2.2.2.2.2,
      M.2.1,M.2.2.1,?_,?_,r0⟩⟩
    · refine ⟨?_,?_⟩
      · simpa [canonicalY,mul_comm (α lam z)] using M.2.2.2.1
      · exact M.2.2.2.2.1
    · exact ⟨2,by norm_num,Or.inl ((M.1 2 (by norm_num)).2.2.1.ne')⟩

theorem exact_positive_physical_spectrum {lam μ κ : ℝ} (lp : 0<lam) (mp : 0<μ):
    (∃! z : ℝ,0<z ∧ Nonempty (RegularPhysicalMode lam z μ κ)) ↔
      κ<couplingRatio lam μ 0:=by
  have E(z : ℝ): (0<z ∧ Nonempty (RegularPhysicalMode lam z μ κ)) ↔
      (0<z ∧ κ*α lam z=β lam z μ):=by
    constructor
    · rintro ⟨p,M⟩
      have e:couplingRatio lam μ z=κ:=(regular_physical_mode_iff_root lp p mp).mp M
      rw [←ratio_matches_physical lp p.le μ,div_eq_iff (α_positive lp p.le).ne'] at e
      exact ⟨p,e.symm⟩
    · rintro ⟨p,e⟩
      refine ⟨p,(regular_physical_mode_iff_root lp p mp).mpr ?_⟩
      rw [←ratio_matches_physical lp p.le μ,div_eq_iff (α_positive lp p.le).ne']
      exact e.symm
  rw [existsUnique_congr E,one_positive_robin_growth_iff lp mp]

theorem no_positive_physical_mode {lam μ κ : ℝ} (lp : 0<lam) (mp : 0<μ)
    (stable : couplingRatio lam μ 0≤κ):
    ∀z>0,IsEmpty (RegularPhysicalMode lam z μ κ):=by
  intro z zp
  constructor
  intro M
  exact not_lt_of_ge stable (physical_real_robin_mode_classification lp zp mp M.KG M.regularField M.regularNormal
    M.horizonField M.horizonNormal M.BF M.nontrivial M.robin).2

theorem physical_higher_harmonic_cannot_grow_faster {lam k μ κ z t : ℝ}
    (lp : 0<lam) (lk : lam<k) (mp : 0<μ) (zp : 0<z) (tp : 0<t)
    (M : RegularPhysicalMode lam z μ κ) (N : RegularPhysicalMode k t μ κ):
    t<z:=by
  have A:couplingRatio lam μ z=κ:=(regular_physical_mode_iff_root lp zp mp).mp ⟨M⟩
  have B:couplingRatio k μ t=κ:=(regular_physical_mode_iff_root (lp.trans lk) tp mp).mp ⟨N⟩
  rw [←ratio_matches_physical lp zp.le μ,div_eq_iff (α_positive lp zp.le).ne'] at A
  rw [←ratio_matches_physical (lp.trans lk) tp.le μ,div_eq_iff (α_positive (lp.trans lk) tp.le).ne'] at B
  exact lower_harmonic_grows_faster lp lk mp zp tp A.symm B.symm

#print axioms regular_physical_mode_iff_root
#print axioms exact_positive_physical_spectrum
#print axioms no_positive_physical_mode
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
