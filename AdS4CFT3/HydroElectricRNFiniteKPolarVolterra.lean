import AdS4CFT3.HydroElectricRNFiniteKPolarDeformation
import AdS4CFT3.HydroElectricRNFiniteKVolterraPatch
/-!
# Actual all-k polar incoming solution, without special-frequency divisions

The true polar potential has a regular rational exterior
denominator, uniformly separated from zero. Its actual ingoing
solution is constructed directly by the compact optical
Volterra problem. This does not use inversion of the axial
Darboux transform at the algebraically special frequency.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open AdS4CFT3.Scalar.Thermal

def loadP (a K c x:ℝ):ℂ:=(potential a K c (1-x):ℝ)

lemma load_continuous {a K c:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c):
    ContinuousOn (loadP a K c) (Icc 0 1):=by
  have M:MapsTo (fun x:ℝ=>1-x) (Icc 0 1) (Icc 0 1):=
    fun x X=>⟨sub_nonneg.mpr X.2,sub_le_self _ X.1⟩
  have N:∀u∈Icc 0 1,denom K c u≠0:=fun u U=>
    let p:=denom_positive ha hot.le K0 rt U;(p.1.trans_le p.2).ne'
  have F:Continuous (f a):=by unfold f;fun_prop
  have D:Continuous (denom K c):=by unfold denom;fun_prop
  have P:Continuous (fp a):=by unfold fp;fun_prop
  have C:ContinuousOn (potential a K c) (Icc 0 1):=
    ((continuousOn_const.sub (continuousOn_const.mul P.continuousOn)).div D.continuousOn N).add
    ((continuousOn_const.mul F.continuousOn).div (D.continuousOn.pow 2) (fun u U=>pow_ne_zero 2 (N u U)))
  exact Complex.continuous_ofReal.comp_continuousOn (C.comp (continuous_const.sub continuous_id).continuousOn M)

theorem patch_exists {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (rt:rootEq a K c) (causal:0≤s.re):
    ∃M:ℝ,Jost.Patch 0 1 (gmin a) M (w a s) (loadP a K c) (p a):=by
  have C:=load_continuous ha hot K0 rt
  obtain ⟨M,H⟩:=isCompact_Icc.bddAbove_image C.norm
  let M':=max M 0
  let A:=global_patch (K:=K) (c:=c) ha hot causal
  refine ⟨M',A.width,A.lower,le_max_right _ _,A.phase,C.mono Ioc_subset_Icc_self,
    A.principal,A.nonzero,A.order,?_,A.linear⟩
  intro x X
  exact (H ⟨x,⟨X.1.le,X.2⟩,rfl⟩).trans (le_max_left _ _)

def cap {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (rt:rootEq a K c) (causal:0≤s.re):ℝ:=
  Classical.choose (patch_exists ha hot K0 rt causal)

theorem patch {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (rt:rootEq a K c) (causal:0≤s.re):
    Jost.Patch 0 1 (gmin a) (cap ha hot K0 rt causal) (w a s) (loadP a K c) (p a):=
  Classical.choose_spec (patch_exists ha hot K0 rt causal)

def lightField {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (rt:rootEq a K c) (causal:0≤s.re) (H:ℂ):ℝ→ℂ:=
  Classical.choose ((patch ha hot K0 rt causal).exists_slab H)

theorem light_spec {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (rt:rootEq a K c) (causal:0≤s.re) (H:ℂ):
    Jost.Solves 0 1 (w a s) (loadP a K c) (p a) H (lightField ha hot K0 rt causal H):=
  Classical.choose_spec ((patch ha hot K0 rt causal).exists_slab H)

def lightSlope (a K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  Jost.inner 0 1 (w a s) (loadP a K c) Y x/(w a s x*(p a x:ℂ))

theorem light_jets {a K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c) (causal:0≤s.re)
    (A:Jost.Solves 0 1 (w a s) (loadP a K c) (p a) H Y) {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt Y (lightSlope a K c s Y x) x ∧ HasDerivAt (lightSlope a K c s Y)
      ((loadP a K c x*Y x+((fp a (1-x):ℂ)-2*s)*lightSlope a K c s Y x)/(p a x:ℂ)) x:=by
  let G:=patch ha hot K0 rt causal
  have X':x∈Ioc (0:ℝ) 1:=⟨X.1,X.2.le⟩
  constructor
  · apply ((G.integral_jet A.continuous X).const_add H).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds X.1 X.2] with u U
    exact A.equation u ⟨U.1.le,U.2.le⟩
  · have B:=G.inner_jet A.continuous X
    have p0:=p_nonzero ha hot X'
    have w0:=w_nonzero a s x
    apply (B.fun_div ((weightD ha hot X' s).fun_mul (pD a x).ofReal_comp)
      (mul_ne_zero w0 p0)).congr_deriv
    unfold lightSlope;push_cast;field_simp [p0,w0] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
