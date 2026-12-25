import AdS4CFT3.ThermalBFPolygamma
import AdS4CFT3.ThermalBFPoles

/-! A lower-frequency strip and a two-variable sign box for the genuinely
continued mixed BF response. A transverse Euclidean root gives an actual
simple pole of the retarded Green function on either side of the real axis. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology
noncomputable section

def bfTimeSlope (p:ℝ×ℝ):ℝ:=-(deriv Complex.digamma (bfZ p.1 p.2)).re/2
lemma bfEuclid_jet (k:ℝ){g:ℝ}(G: -1<g):HasDerivAt (bfEuclid k) (bfTimeSlope (k,g)) g:=by
  have P:0<(1+g)/2:=by linarith
  have D:HasDerivAt (fun t:ℝ=>(1+t)/2) (1/2:ℝ) g:=((hasDerivAt_id' g).const_add 1).div_const 2
  have J:=((bfH_jet P (k/2)).comp g D).const_sub ((Complex.digamma 1).re)
  change HasDerivAt (fun t:ℝ=>(Complex.digamma 1).re-bfH (k/2) ((1+t)/2)) _ g
  apply J.congr_deriv;unfold bfTimeSlope bfZ;ring
lemma bfTimeSlope_zero : bfTimeSlope (0,0)= -Real.pi^2/4:=by
  rw[bfTimeSlope,show bfZ 0 0=(1/2:ℂ) by norm_num [bfZ,vertical],trigamma_half_re];ring
lemma bfTimeSlope_cont:ContinuousAt bfTimeSlope (0,0):=by
  let z:=fun p:ℝ×ℝ=>bfZ p.1 p.2
  have V:Continuous z:=by unfold z bfZ vertical;fun_prop
  have A:0<(z (0,0)).re:=by norm_num [z,bfZ_re]
  have B:ContinuousAt (fun p=>deriv Complex.digamma (z p)) (0,0):=(dg_analytic A).deriv.continuousAt.comp (f:=z) V.continuousAt
  exact (Complex.continuous_re.continuousAt.comp B).neg.div_const 2
lemma bf_local_box:∃e:ℝ,0<e ∧ ∀k g:ℝ,|k|<e→|g|<e→ -1<g ∧ bfTimeSlope (k,g)<0:=by
  have P:bfTimeSlope (0,0)<0:=by rw[bfTimeSlope_zero];linarith [sq_pos_of_pos Real.pi_pos]
  have V:∀ᶠ p:ℝ×ℝ in 𝓝 (0,0),bfTimeSlope p<0:=bfTimeSlope_cont.tendsto.eventually_lt_const P
  have B:∀ᶠ p:ℝ×ℝ in 𝓝 (0,0),-1<p.2:=continuous_snd.continuousAt.tendsto.eventually_const_lt (by norm_num)
  obtain ⟨e,E,H⟩:=Metric.mem_nhds_iff.mp (B.and V)
  refine ⟨e,E,?_⟩;intro k g K G
  apply H (a:=(k,g));simpa only[Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff] using And.intro K G
lemma bf_analytic_strip (k μ:ℝ){w:ℂ}(W: -1<w.im):AnalyticAt ℂ (fun z=>bfScheme k z μ) w:=by
  have T:=upper_real_parts 0 k w
  have A:0<(aMode 0 k w).re:=by rw[T.1];linarith
  have B:0<(bMode 0 k w).re:=by rw[T.2];linarith
  have a:AnalyticAt ℂ (aMode 0 k) w:=by unfold aMode gaussA horizonExp;fun_prop
  have b:AnalyticAt ℂ (bMode 0 k) w:=by unfold bMode gaussB horizonExp;fun_prop
  exact (analyticAt_const.sub ((((dg_analytic A).comp (x:=w) (f:=aMode 0 k) a).add ((dg_analytic B).comp (x:=w) (f:=bMode 0 k) b)).div analyticAt_const (by norm_num))).add analyticAt_const
lemma bf_strip_pole {k g μ κ:ℝ}(G: -1<g)(S:bfTimeSlope (k,g)≠0)(H:bfEuclid k g+Real.log μ=κ):
    meromorphicOrderAt (bfMixed k κ μ) (imaginaryMode g)= -1:=by
  let f:=fun z:ℂ=>bfScheme k z μ;let x:=imaginaryMode g
  have A:AnalyticAt ℂ f x:=bf_analytic_strip k μ (by rwa[imaginary_im])
  have B:AnalyticAt ℂ (fun z=>(κ:ℂ)-f z) x:=analyticAt_const.sub A
  have F:(κ:ℂ)-f x=0:=by unfold f x;rw[bfScheme,bf_imaginary,←Complex.ofReal_add,H,sub_self]
  have J:deriv f x≠0:=by
    intro Z;have D:HasDerivAt f 0 x:=by simpa only[Z] using A.differentiableAt.hasDerivAt
    have L:HasDerivAt (fun w:ℂ=>I*w) I (g:ℂ):=by simpa only[mul_one] using ((hasDerivAt_id' (g:ℂ)).const_mul I)
    have C:=((D.comp (g:ℂ) L).real_of_complex (z:=g))
    have R:HasDerivAt (fun h:ℝ=>bfEuclid k h+Real.log μ) 0 g:=by
      change HasDerivAt (fun h:ℝ=>(bfScheme k (imaginaryMode h) μ).re) ((0:ℂ)*I).re g at C
      simpa only[bfScheme,bf_imaginary,Complex.add_re,Complex.ofReal_re,zero_mul,Complex.zero_re] using C
    exact S (((bfEuclid_jet k G).add_const (Real.log μ)).unique R)
  have N:deriv (fun z=>(κ:ℂ)-f z) x≠0:=(A.differentiableAt.hasDerivAt.const_sub (κ:ℂ)).deriv ▸ neg_ne_zero.mpr J
  change meromorphicOrderAt ((fun z:ℂ=>(κ:ℂ)-f z)⁻¹) x= -1
  rw[meromorphicOrderAt_inv,B.meromorphicOrderAt_eq,B.analyticOrderAt_eq_one_of_zero_deriv_ne_zero F N];rfl
#print axioms bf_strip_pole
end
end AdS4CFT3.Scalar.Thermal
