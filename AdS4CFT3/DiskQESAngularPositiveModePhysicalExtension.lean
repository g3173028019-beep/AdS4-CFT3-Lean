import AdS4CFT3.DiskQESAngularPositiveModeClosedExtension
import AdS4CFT3.DiskQESAngularPhaseMeasuredMode

/-!
# Genuine mixed physical response contract for a derived positive mode
The actual positive Fourier mode has a canonical continuous
zero extension to the closed chart, the same actual strong
equation and slopes at every interior point, and genuine
finite measured p/w energy. Its already derived actual
normalizable t³ coefficient implies the standard uniform
physical cubic height bound on the entire closed chart:
near the rim use the genuine limit, away from the rim use
compact boundedness. The completed weak correction's
individual real positive modes therefore meet the actual
MixedPhysicalModeResponse contract and can be combined
into genuine finite PhysicalFiniteGraph trials.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem closed_positive_mode_uniform_cubic {u : ℝ→ℝ} (U : radialC2 u)
    (L0 : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 0))
    (L1 : Tendsto u (𝓝[<] (1:ℝ)) (𝓝 0))
    {ℓ : ℝ} (N : Tendsto (fun t=>u t/t^3) (𝓝[>] (0:ℝ)) (𝓝 ℓ)):
    ∃K≥0,∀t∈Icc (0:ℝ) 1,|closedPositiveMode u t|≤K*t^3 := by
  let e:=closedPositiveMode u
  have C:=closed_positive_mode_continuous U L0 L1
  have L:abs ℓ<abs ℓ+1:=by linarith only [abs_nonneg ℓ]
  have E:∀ᶠt:ℝ in 𝓝[>] (0:ℝ),abs (u t/t^3)<abs ℓ+1:=N.abs.eventually (gt_mem_nhds L)
  obtain ⟨d,D,M⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp E
  have D0:0<d:=D
  let r:=min (d/2) (1/2)
  have R:0<r:=lt_min (by linarith only [D0]) (by norm_num)
  have RD:r<d:=(min_le_left _ _).trans_lt (by linarith only [D0])
  have R1:r<1:=(min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨K0,B⟩:=isCompact_Icc.exists_bound_of_continuousOn (C.continuousOn (s:=Icc (0:ℝ) 1))
  have K0N:0≤K0:=(norm_nonneg _).trans (B 0 ⟨le_rfl,zero_le_one⟩)
  let K:=max (abs ℓ+1) (K0/r^3)
  have K1:abs ℓ+1≤K:=le_max_left _ _
  have K2:K0/r^3≤K:=le_max_right _ _
  have KN:0≤K:=(by positivity : 0≤abs ℓ+1).trans K1
  refine ⟨K,KN,?_⟩
  intro t T
  by_cases Z:t=0
  · subst t
    simp [closedPositiveMode]
  by_cases J:t=1
  · subst t
    simp [closedPositiveMode,KN]
  have T0:t∈Ioo (0:ℝ) 1:=⟨lt_of_le_of_ne T.1 (Ne.symm Z),lt_of_le_of_ne T.2 J⟩
  by_cases X:t<r
  · have V:=M ⟨T0.1,X.trans RD⟩
    change abs (u t/t^3)<abs ℓ+1 at V
    rw [abs_div,abs_of_pos (pow_pos T0.1 _)] at V
    rw [closed_positive_mode_eq T0]
    exact ((div_le_iff₀ (pow_pos T0.1 _)).mp V.le).trans (mul_le_mul_of_nonneg_right K1 (pow_nonneg T.1 _))
  · have X0:r≤t:=le_of_not_gt X
    have H:|e t|≤K0:=by simpa only [Real.norm_eq_abs] using B t T
    have E0:K0≤K*t^3:=by
      have Y:K0≤K*r^3:=(div_le_iff₀ (pow_pos R _)).mp K2
      exact Y.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ R.le X0 _) KN)
    exact H.trans E0

theorem closed_positive_mode_measured_energy {q : ℕ} {u : ℝ→ℝ} (U : radialC2 u)
    (L0 : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 0))
    (L1 : Tendsto u (𝓝[<] (1:ℝ)) (𝓝 0))
    (R : IntegrableOn (fun t=>radialWeight t*(deriv u t)^2) (Ioo (0:ℝ) 1) volume)
    (A : IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(u t)^2) (Ioo (0:ℝ) 1) volume):
    Integrable (fullQuad (harmonicJetR q (deriv (closedPositiveMode u))) (harmonicJetA q (closedPositiveMode u))) diskMeasure := by
  let e:=closedPositiveMode u
  have C:Continuous e:=closed_positive_mode_continuous U L0 L1
  have I:Integrable (fun x:ℝ×ℝ=>(radialWeight x.1*(deriv u x.1)^2+(q:ℝ)^2*angularWeight x.1*(u x.1)^2)/2) diskMeasure:=by
    unfold diskMeasure
    exact ((R.add A).comp_fst (volume.restrict (Ioc (0:ℝ) (2*π)))).div_const 2
  have MR:Measurable (phaseModeR q 0 e):=by
    have D:=measurable_deriv e
    unfold phaseModeR;fun_prop
  have MA:Measurable (phaseModeA q 0 e):=by
    have D:=C.measurable
    unfold phaseModeA;fun_prop
  have M:Measurable (fullQuad (phaseModeR q 0 e) (phaseModeA q 0 e)):=by
    unfold fullQuad quadratic
    have P:Measurable radialWeight:=by unfold radialWeight ang;fun_prop
    have W:Measurable angularWeight:=by unfold angularWeight ang;fun_prop
    fun_prop
  have J:Integrable (fullQuad (phaseModeR q 0 e) (phaseModeA q 0 e)) diskMeasure:=by
    apply I.mono' M.aestronglyMeasurable
    filter_upwards [ae_actual_depth] with x T
    obtain ⟨L,K⟩:=phase_mode_quad_bound q 0 e T
    rw [Real.norm_of_nonneg L]
    unfold modeWeakPair at K
    have D0:deriv e x.1=deriv u x.1:=closed_positive_mode_deriv T
    have V:e x.1=u x.1:=closed_positive_mode_eq T
    rw [D0,V] at K
    convert K using 1 <;>ring
  apply J.congr
  exact ae_of_all _ fun x=>by
    unfold harmonicJetR harmonicJetA waveFlux wave phaseModeR phaseModeA
    simp
    ring

theorem actual_positive_mode_physical_extension {q : ℕ} {F u : ℝ→ℝ} (V : MixedModeResponse q F u)
    (L0 : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 0)) (L1 : Tendsto u (𝓝[<] (1:ℝ)) (𝓝 0))
    {ℓ : ℝ} (N : Tendsto (fun t=>u t/t^3) (𝓝[>] (0:ℝ)) (𝓝 ℓ))
    (R : IntegrableOn (fun t=>radialWeight t*(deriv u t)^2) (Ioo (0:ℝ) 1) volume)
    (A : IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(u t)^2) (Ioo (0:ℝ) 1) volume):
    MixedPhysicalModeResponse q F (closedPositiveMode u) := by
  have C:=closed_positive_mode_continuous V.jets L0 L1
  exact ⟨closed_positive_mode_response V,C.continuousOn,C.measurable,
    closed_positive_mode_uniform_cubic V.jets L0 L1 N,closed_positive_mode_measured_energy V.jets L0 L1 R A⟩

#print axioms actual_positive_mode_physical_extension
end AdS4CFT3.DiskQES.Angular
