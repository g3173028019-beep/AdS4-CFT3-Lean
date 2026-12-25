import AdS4CFT3.ThermalHairBaldRealGeneralSimpleRobinPole

/-!
# Complete actual growing scalar retarded pole classification

In the open retarded half-plane of the warm nonextremal bald
background, the Dirichlet source is nonvanishing. Mixed drive zeros
are confined to the real positive growth axis and coincide with the
physical mode's exact static-threshold criterion. Thus below
criticality the single growing pole is simple with nonzero residue;
at or above criticality the mixed susceptibility is holomorphic
throughout Re z>0. The imaginary axis and metric sectors are not
included in this open-half-plane classification.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.RealGeneral
open Set Filter Real
open scoped Topology

variable {R lam : ℝ} {rp : 0<R} {hot : 1<3*R^2}

theorem ResponseFamily.open_robin_zero_iff (F : ResponseFamily R lam rp hot)
    (lp : 0<lam) (warm : 6≤4*lam+9*R^2) {μ κ : ℝ} {v : ℂ} (vp : 0<v.re):
    F.robinDrive μ κ v=0 ↔ v.im=0 ∧ F.ratio μ v.re=κ:=by
  constructor
  · intro h
    have off:v.im=0:=by by_contra n;exact F.off_axis_robin_nonzero μ κ vp n h
    have e:v=(v.re:ℂ):=by apply Complex.ext <;> simp [off]
    have j:F.robinDrive μ κ (v.re:ℂ)=0:=by simpa only [←e] using h
    exact ⟨off,(F.real_robin_drive_iff lp warm μ κ vp.le).mp j⟩
  · rintro ⟨off,h⟩
    have e:v=(v.re:ℂ):=by apply Complex.ext <;> simp [off]
    rw [e]
    exact (F.real_robin_drive_iff lp warm μ κ vp.le).mpr h

theorem ResponseFamily.unique_open_robin_zero (F : ResponseFamily R lam rp hot)
    (lp : 0<lam) (warm : 6≤4*lam+9*R^2) {μ κ : ℝ} (mp : 0<μ):
    (∃! v : ℂ,0<v.re ∧ F.robinDrive μ κ v=0) ↔ κ<F.ratio μ 0:=by
  constructor
  · rintro ⟨v,⟨vp,drive⟩,_⟩
    have h: F.ratio μ v.re=κ:=((F.open_robin_zero_iff lp warm vp).mp drive).2
    rw [←h]
    exact F.ratio_strictly_descends lp warm mp (show (0:ℝ)∈Ici 0 by simp) vp.le vp
  · intro h
    obtain ⟨z,⟨zp,e⟩,uniq⟩:=(unique_positive_real_root F lp warm mp).mpr h
    refine ⟨(z:ℂ),⟨by simpa,(F.real_robin_drive_iff lp warm μ κ zp.le).mpr e⟩,?_⟩
    intro v Hv
    obtain ⟨off,eq⟩:=(F.open_robin_zero_iff lp warm Hv.1).mp Hv.2
    have r:v.re=z:=uniq v.re ⟨Hv.1,eq⟩
    exact Complex.ext (by simpa using r) (by simpa using off)

theorem ResponseFamily.robin_drive_analytic (F : ResponseFamily R lam rp hot) (μ κ : ℝ) {v : ℂ}
    (vp : 0<v.re):AnalyticAt ℂ (F.robinDrive μ κ) v:=by
  obtain ⟨A,B⟩:=F.analytic v vp
  exact (analyticAt_const.fun_mul A).fun_sub (B.fun_add (analyticAt_const.fun_mul A))

theorem ResponseFamily.holomorphic_stable_mixed (F : ResponseFamily R lam rp hot)
    (lp : 0<lam) (warm : 6≤4*lam+9*R^2) {μ κ : ℝ} (mp : 0<μ)
    (stable : F.ratio μ 0≤κ) {v : ℂ} (vp : 0<v.re):
    AnalyticAt ℂ (F.susceptibility μ κ) v:=by
  have N:F.robinDrive μ κ v≠0:=by
    intro e
    have j:=((F.open_robin_zero_iff lp warm vp).mp e).2
    have h:=F.ratio_strictly_descends lp warm mp (show (0:ℝ)∈Ici 0 by simp) vp.le vp
    linarith
  exact (F.analytic v vp).1.div (F.robin_drive_analytic μ κ vp) N

theorem ResponseFamily.holomorphic_dirichlet_ratio (F : ResponseFamily R lam rp hot)
    (lp : 0<lam) (warm : 6≤4*lam+9*R^2) (μ : ℝ) {v : ℂ} (vp : 0<v.re):
    AnalyticAt ℂ (F.complexRatio μ) v:=F.complex_ratio_analytic lp warm μ vp

theorem ResponseFamily.genuine_single_growing_pole (F : ResponseFamily R lam rp hot)
    (lp : 0<lam) (warm : 6≤4*lam+9*R^2) {μ κ : ℝ} (mp : 0<μ)
    (unstable : κ<F.ratio μ 0):
    ∃ z : ℝ,0<z ∧
      F.robinDrive μ κ (z:ℂ)=0 ∧
      (∀v : ℂ,0<v.re → v≠(z:ℂ) → AnalyticAt ℂ (F.susceptibility μ κ) v) ∧
      Tendsto (fun v : ℂ=>(v-(z:ℂ))*F.susceptibility μ κ v) (𝓝[≠](z:ℂ))
        (𝓝 (-(deriv (F.complexRatio μ) (z:ℂ)))⁻¹) ∧
      (-(deriv (F.complexRatio μ) (z:ℂ)))⁻¹≠0:=by
  obtain ⟨z,⟨zp,h⟩,uniq⟩:=(unique_positive_real_root F lp warm mp).mpr unstable
  have root: F.robinDrive μ κ (z:ℂ)=0:=(F.real_robin_drive_iff lp warm μ κ zp.le).mpr h
  have res:=F.simple_pole_residue lp warm mp zp h
  refine ⟨z,zp,root,?_,res.1,res.2⟩
  intro v vp different
  have N:F.robinDrive μ κ v≠0:=by
    intro eq
    obtain ⟨off,j⟩:=(F.open_robin_zero_iff lp warm vp).mp eq
    have E:v.re=z:=uniq v.re ⟨vp,j⟩
    exact different (Complex.ext (by simpa using E) (by simpa using off))
  exact (F.analytic v vp).1.div (F.robin_drive_analytic μ κ vp) N

#print axioms ResponseFamily.unique_open_robin_zero
#print axioms ResponseFamily.holomorphic_stable_mixed
#print axioms ResponseFamily.genuine_single_growing_pole
end AdS4CFT3.Scalar.Thermal.BF.RealGeneral
