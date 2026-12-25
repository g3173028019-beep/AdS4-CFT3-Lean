import AdS4CFT3.TwistedFlavorPairMass
import AdS4CFT3.TwistedVacuumGram
import Mathlib.Analysis.Complex.RealDeriv
/-! # Positive radial curvature and control up to the physical walls
The exact four-channel radial curvature is minus the imaginary part of
the original logarithmic Bethe Jacobian, even when one cosine is negative.
The derivative tail follows from convexity alone and the true dilog tail. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Set Finset Filter MeasureTheory Chamber Chamber.Homotopy Independent RadialBethe
open scoped Topology
theorem window_pos (p:Region):lower p<upper p:=by unfold lower upper;linarith [p.total]
set_option maxHeartbeats 800000 in
theorem V_angle_cont (p:Region){s:ℝ}(hs:0≤s):Continuous (V p s):=by
  have one(g:ℝ→ℝ)(cg:Continuous g):Continuous (fun x=>radial (g x) (-s)):=by
    have maps:MapsTo (fun x:ℝ=>(s,g x)) (Set.univ:Set ℝ) {z:ℝ×ℝ|0≤z.1}:=fun _ _=>hs
    have cc:Continuous (fun x:ℝ=>(s,g x)):=continuous_const.prodMk cg
    exact continuousOn_univ.mp (ContinuousOn.comp (g:=fun z:ℝ×ℝ=>radial z.2 (-z.1)) (f:=fun x:ℝ=>(s,g x)) disk_cont cc.continuousOn maps)
  have c₁:=one (cPlus p) (by unfold cPlus;fun_prop)
  have c₂:=one (cMinus p) (by unfold cMinus;fun_prop)
  have c₃:=one (aMinus p) (by unfold aMinus;fun_prop)
  have c₄:=one (aPlus p) (by unfold aPlus;fun_prop)
  exact ((c₁.add c₂).sub c₃).sub c₄
theorem closed_angle {p:Region}{q:ℝ}{A:Set ℝ}(h:q∈Icc (lower p) (upper p))(C:IsClosed A)(a:∀z,allowed p z→z∈A):q∈A:=by
  have m:q∈closure (Ioo (lower p) (upper p)):=by rwa [closure_Ioo (window_pos p).ne]
  exact (C.closure_subset_iff.mpr (fun z hz=>a z hz)) m
theorem V_closed_nonneg {p:Region}{q s:ℝ}(h:q∈Icc (lower p) (upper p))(hs:0≤s):0≤V p s q:=
  closed_angle (A:={z|0≤V p s z}) h (isClosed_le continuous_const (V_angle_cont p hs)) (fun z hz=>(V_positive hz s).le)
def Vcurv (p:Region)(q s:ℝ):ℝ:= -(coeff p (sa s q)).im
def Vder (p:Region)(q s:ℝ):ℝ:=phK p s q-Real.pi
theorem curv_pos {p:Region}{q:ℝ}(h:allowed p q)(s:ℝ):0<Vcurv p q s:=dissipative (sa_window h s)
attribute [local irreducible] coeff in
theorem curv_cont {p:Region}{q:ℝ}(h:allowed p q):Continuous (Vcurv p q):=by
  have a:Continuous (fun t:ℝ=>sa t q):=Complex.continuous_ofReal.sub continuous_const
  have c:Continuous (fun t:ℝ=>coeff p (sa t q)):=continuous_iff_continuousAt.mpr (fun s=> 
    ContinuousAt.comp (g:=coeff p) (f:=fun x:ℝ=>sa x q) (cont_coeff (p:=p) (z:=sa s q) (sa_window h s)) a.continuousAt)
  exact (Complex.continuous_im.comp c).neg
theorem physical_hessian {p:Region}{q:ℝ}(h:allowed p q)(s:ℝ):HasDerivAt (Vder p q) (Vcurv p q s) s:=by
  let C:ℂ:=(q:ℂ)*Complex.I
  have d:HasDerivAt (fun z:ℂ=>logChi p (z-C)) (coeff p (sa s q)) (s:ℂ):=by
    simpa only [Function.comp_def,mul_one] using (log_deriv (sa_window h s)).comp (s:ℂ) ((hasDerivAt_id' (s:ℂ)).sub_const C)
  have e:HasDerivAt (fun t:ℝ=>(logChi p (sa t q)).im) (coeff p (sa s q)).im s:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt s d.comp_ofReal
  exact (e.neg.sub_const Real.pi).sub_const Real.pi
theorem Vder_neg {p:Region}{q:ℝ}(h:allowed p q)(s:ℝ):Vder p q s<0:=by
  have e:=Baryonic.chi_phase (sa_window h s);unfold Vder phK;linarith [e.1]
theorem derived_tail {p:Region}{q T:ℝ}(h:allowed p q)(H:1≤T):
    -Vder p q T≤(Real.exp 1*Vbound)*Real.exp (-T):=by
  have t:=radial_tangent h T (T-1);have pos:0≤T-1:=by linarith
  have E:(Real.exp 1*Vbound)*Real.exp (-T)=Vbound*Real.exp (-(T-1)):=by rw [show -(T-1)=1+ -T by ring,Real.exp_add];ring
  rw [E];apply le_trans _ ((le_abs_self _).trans (V_exp p q pos))
  change V p T q+(Vder p q T)*((T-1)-T)≤V p (T-1) q at t
  nlinarith [(V_positive h T).le]
theorem Vbound_nonneg:0≤Vbound:=by
  unfold Vbound;have z:0≤zetaTwo:=by unfold zetaTwo;exact tsum_nonneg fun n=>by positivity
  positivity
def err (T:ℝ):ℝ:=Vbound*(Real.exp 1*T^2+2*T+2)*Real.exp (-T)
theorem err_tends:Tendsto err atTop (𝓝 0):=by
  have e:=Real.tendsto_exp_neg_atTop_nhds_zero;have e1:=Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1;have e2:=Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have H:=(((e2.const_mul (Real.exp 1)).add (e1.const_mul 2)).add (e.const_mul 2)).const_mul Vbound
  simp only [pow_one,mul_zero,add_zero] at H;apply H.congr;intro t;unfold err;ring
#print axioms physical_hessian
#print axioms derived_tail
#print axioms V_closed_nonneg
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
