import AdS4CFT3.HydroElectricRNShearUVPhysicalDirichlet
import AdS4CFT3.ThermalHairTensorModuliRetarded
/-!
# The actual retarded RN tensor function throughout the causal half-plane

The tensor Jost construction and the independent dual shear transfer
are specialized to the same explicit RN metric. The full boundary
source has no zero anywhere in the closed retarded Laplace half-plane
apart from its separate static normalization. The normalized stress
function is holomorphic in the open half-plane and its nonzero
oscillatory edge has an absorption fixed by the horizon flux. Its
height subtraction is kept explicit: changing the origin of the
height can shift a real local second-derivative term.
-/
noncomputable section
set_option maxHeartbeats 380000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
open AdS4CFT3.Scalar.Thermal

theorem speedD_cont {r:ℝ} (rp:0<r) (a:ℝ):ContinuousAt (speedD a) r:=by
  unfold speedD;fun_prop (disch:=positivity)

def rnAreal {a:ℝ} (hot:a<3):Shear.ArealData 1 (3-a) 1 (fun _=>1) (speed a) (time a):=by
  let B:=rnSeed hot
  have rect:EqOn (deriv (speed a)) (speedD a) (Ioi 0):=fun r h=>(speed_jet h a).deriv
  refine ⟨⟨B.radius,B.nonextreme,B.speed,B.positive,B.normal,continuousOn_const,tendsto_const_nhds,B.clock⟩,
    fun r h=>(speed_jet (zero_lt_one.trans h) a).differentiableAt,?_,?_⟩
  · intro r h
    apply (speedD_cont (zero_lt_one.trans h) a).continuousWithinAt.congr
    · exact fun x hx=>(speed_jet (zero_lt_one.trans (show (1:ℝ)<x from hx)) a).deriv
    · exact (speed_jet (zero_lt_one.trans (show (1:ℝ)<r from h)) a).deriv
  · have L:=(speedD_cont zero_lt_one a).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (1:ℝ)))
    rw [show speedD a 1=3-a by unfold speedD;ring] at L
    apply L.congr';filter_upwards [self_mem_nhdsWithin] with r h using ((speed_jet (zero_lt_one.trans (show (1:ℝ)<r from h)) a).deriv).symm

def rnEnd {a:ℝ} (hot:a<3):Shear.AdSEnd 1 (fun _=>1) (speed a):=by
  let A:=rnAreal hot
  refine ⟨zero_lt_one,A.optical.speed,A.optical.positive,continuousOn_const,?_,tendsto_const_nhds⟩
  have r:Tendsto (fun x:ℝ=>1/x) atTop (𝓝 0):=by simpa only [one_div] using (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have h:=((native_continuity a 0).1.tendsto 0).comp r
  rw [show Tensor.black a 0=1 by simp [Tensor.black] ] at h
  apply h.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with x xp
  change Tensor.black a (1/x)=speed a x/x^2
  rw [(speed_geometry xp a).1];field_simp [xp.ne']

def complexField {a:ℝ} (hot:a<3) (s:ℂ):ℝ→ℂ:=Jost.staticField s (time a) (Jost.selected (rnSeed hot) 1 s)
def complexFlux {a:ℝ} (hot:a<3) (s:ℂ):ℝ→ℂ:=Jost.momentum (Jost.principal (speed a)) (complexField hot s)
def causalRatio {a:ℝ} (hot:a<3) (r:ℝ) (s:ℂ):ℂ:=complexFlux hot s r/complexField hot s r
def heightStress {a:ℝ} (hot:a<3) (s:ℂ):ℂ:=TensorModuli.susceptibility (rnAreal hot) s

theorem actual_transfer {a:ℝ} (hot:a<3) {s:ℂ} (p:0≤s.re) (nz:s≠0) {r:ℝ} (hr:1<r):
    complexField hot s r=TensorModuli.incoming (rnAreal hot) s r:=
  TensorModuli.direct_matches_retarded (rnAreal hot) (fun _ _=>zero_le_one) p nz hr

theorem no_retarded_source_zero {a:ℝ} (hot:a<3) {s:ℂ} (p:0≤s.re) (nz:s≠0):
    TensorModuli.source (rnAreal hot) s≠0 ∧ ∀r,1<r→complexField hot s r≠0:=by
  refine ⟨(TensorModuli.tensor_readout (rnAreal hot) (rnEnd hot) (fun _ _=>zero_le_one) p nz).2.1,?_⟩
  intro r h;rw [actual_transfer hot p nz h]
  exact TensorModuli.nodeless_tensor (rnAreal hot) (fun _ _=>zero_le_one) p nz h

theorem retarded_analytic {a:ℝ} (hot:a<3) {s:ℂ} (p:0<s.re):
    AnalyticAt ℂ (heightStress hot) s ∧ ∀r,1<r→AnalyticAt ℂ (causalRatio hot r) s:=by
  have nz:s≠0:=fun h=>by simpa [h] using p
  refine ⟨TensorModuli.tensor_holomorphic (rnAreal hot) (rnEnd hot) (fun _ _=>zero_le_one) p,?_⟩
  intro r hr
  exact (Jost.momentum_selected_analytic (rnSeed hot) 1 p hr).div
    (Jost.static_selected_analytic (rnSeed hot) 1 p hr) ((no_retarded_source_zero hot p.le nz).2 r hr)

theorem retarded_edge {a:ℝ} (hot:a<3) {s:ℂ} (p:s.re=0) (sp:0<s.im):
    Tendsto (heightStress hot) (𝓝[Jost.retardedDomain]s) (𝓝 (heightStress hot s)) ∧
    (heightStress hot s).im=s.im/Complex.normSq (TensorModuli.source (rnAreal hot) s) ∧
    0<(heightStress hot s).im:=by
  have nz:s≠0:=fun h=>by simpa [h] using sp
  have d:=TensorModuli.canonical_absorption (rnAreal hot) (rnEnd hot) (fun _ _=>zero_le_one) p sp.ne'
  refine ⟨TensorModuli.boundary_continuous (rnAreal hot) (rnEnd hot) (fun _ _=>zero_le_one) (le_of_eq p.symm) nz,?_,
    TensorModuli.absorption_positive (rnAreal hot) (rnEnd hot) (fun _ _=>zero_le_one) p sp⟩
  change (TensorModuli.susceptibility (rnAreal hot) s).im=_
  simpa only [one_pow,one_mul] using d

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
