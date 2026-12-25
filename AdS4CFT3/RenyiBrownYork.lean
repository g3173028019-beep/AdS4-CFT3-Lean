import AdS4CFT3.RenyiFourCurvature
import AdS4CFT3.RenyiChemical
/-! # Canonical, renormalized Brown–York stress of charged hyperbolic AdS₄
Energy and pressure below are in units L²/(8πG). The Euclidean diagonal
stress is (−energy,pressure,pressure). Both counterterm contributions and
the derivative in K_ij=½√f ∂ᵣγ_ij are explicit. The pressure is not
deduced from tracelessness; it has its own cutoff limit. -/
noncomputable section
namespace AdS4CFT3.Renyi.BY
open Real Filter Set Four Graviton
open scoped Topology
def Kτ(M Q r:ℝ):=sqrt (f M Q r)*deriv (f M Q) r/(2*f M Q r)
def Kσ(M Q r:ℝ):=sqrt (f M Q r)*deriv (fun red:ℝ=>red^2) r/(2*r^2)
def Ktrace(M Q r:ℝ):=Kτ M Q r+2*Kσ M Q r
def E(M Q r:ℝ):= -r^3*(Ktrace M Q r-Kτ M Q r-2+1/r^2)
def P(M Q r:ℝ):=r^3*(Ktrace M Q r-Kσ M Q r-2)
lemma intrinsic_counterterm {r f h:ℝ}(hr:0<r)(hf:0<f)(hh:0<h)(i:I)(hi:i≠0):
    let g:=warped (r^2) 0 0 f 0 0 h
    ricci g i i/(g i).v-(∑j:I,ricci g j j/(g j).v)/2=(if i=1 then 1/r^2 else 0):=by
  dsimp only
  simp_rw [tensor _ _ _ _ _ _ _ (pow_ne_zero _ hr.ne') hf.ne' hh.ne',ite_true]
  fin_cases i <;> norm_num [Fin.sum_univ_four,warpRic,timeRic,warped,hr.ne',hf.ne',hh.ne'] at * <;> field_simp [hr.ne',hf.ne',hh.ne'] <;> ring
lemma extrinsic {M Q r:ℝ}(hr:0<r)(hf:0<f M Q r):
    Kτ M Q r=fp M Q r/(2*sqrt (f M Q r)) ∧ Kσ M Q r=sqrt (f M Q r)/r:=by
  have red:=sq_sqrt hf.le;have sp:=(sqrt_pos.mpr hf).ne'
  have dr:=((hasDerivAt_id' r).fun_pow 2).deriv
  constructor
  · rw [Kτ,(f_deriv _ _ hr.ne').deriv];field_simp [sp,hf.ne'];linear_combination (fp M Q r)*red
  · rw [Kσ,dr];field_simp [hr.ne'] <;> ring
def red(M Q u:ℝ):=sqrt (rad M Q u)
def Eu(M Q u:ℝ):=(8*M+(1+4*Q^2)*u)/(2-u^2+2*red M Q u)
def Pu(M Q u:ℝ):=(M+Q^2*u+u*((1+2*M*u+Q^2*u^2)/(1+red M Q u))^2)/red M Q u
lemma ecut {M Q r:ℝ}(hr:0<r)(hs:0<rad M Q (1/r))(hd:2-(1/r)^2+2*red M Q (1/r)≠0):E M Q r=Eu M Q (1/r):=by
  have hf:0<f M Q r:=by rw [rad_at_cut M Q hr];positivity
  have ss:sqrt (f M Q r)=r*red M Q (1/r):=by rw [rad_at_cut M Q hr,sqrt_mul (sq_nonneg _),sqrt_sq hr.le];rfl
  have hf':(red M Q (1/r))^2=rad M Q (1/r):=sq_sqrt hs.le
  unfold E Ktrace;rw [(extrinsic hr hf).2,ss];set t:=red M Q (1/r)
  change -r^3*(Kτ M Q r+2*(r*t/r)-Kτ M Q r-2+1/r^2)=(8*M+(1+4*Q^2)*(1/r))/(2-(1/r)^2+2*t)
  apply (eq_div_iff hd).2
  have ee:(2-(1/r)^2-2*t)*(2-(1/r)^2+2*t)=(1/r)^3*(8*M+(1+4*Q^2)*(1/r)):=by
    unfold rad at hf';linear_combination (norm:=ring_nf) -4*hf'
  rw [show r*t/r=t by field_simp [hr.ne'],show 1/r^2=(1/r)^2 by rw [div_pow,one_pow]]
  calc _=r^3*((2-(1/r)^2-2*t)*(2-(1/r)^2+2*t)):=by ring
       _=_:=by rw [ee];field_simp [hr.ne'] <;> ring
lemma pcut {M Q r:ℝ}(hr:0<r)(hs:0<rad M Q (1/r)):P M Q r=Pu M Q (1/r):=by
  have hf:0<f M Q r:=by rw [rad_at_cut M Q hr];positivity
  have ss:sqrt (f M Q r)=r*red M Q (1/r):=by rw [rad_at_cut M Q hr,sqrt_mul (sq_nonneg _),sqrt_sq hr.le];rfl
  have hf':(red M Q (1/r))^2=rad M Q (1/r):=sq_sqrt hs.le
  have z:0<red M Q (1/r):=sqrt_pos.mpr hs
  unfold P Ktrace;rw [(extrinsic hr hf).1,(extrinsic hr hf).2,ss]
  set t:=red M Q (1/r)
  have nz:t≠0:=z.ne'
  have plus:(1+t)≠0:=(by linarith:0<1+t).ne'
  have fragment:r^3*(1-t)^2=(1/r)*((1+2*M*(1/r)+Q^2*(1/r)^2)/(1+t))^2:=by
    have e:1-t=(1/r)^2*((1+2*M*(1/r)+Q^2*(1/r)^2)/(1+t)):=by
      field_simp [plus,hr.ne'];unfold rad at hf';field_simp [hr.ne'] at hf'
      linear_combination (norm:=ring_nf) -hf'
    rw [e];field_simp [hr.ne',plus] <;> ring
  change r^3*(fp M Q r/(2*(r*t))+2*(r*t/r)-r*t/r-2)=(M+Q^2*(1/r)+(1/r)*((1+2*M*(1/r)+Q^2*(1/r)^2)/(1+t))^2)/t
  rw [←fragment];unfold fp;field_simp [hr.ne',nz] <;> ring
lemma regularity(M Q:ℝ):Tendsto (fun r:ℝ=>rad M Q (1/r)) atTop (𝓝 1) ∧
    Tendsto (fun r:ℝ=>2-(1/r)^2+2*red M Q (1/r)) atTop (𝓝 4):=by
  have hi:Tendsto (fun r:ℝ=>1/r) atTop (𝓝 0):=by simpa [one_div] using (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have h1:Continuous (rad M Q):=by unfold rad;fun_prop
  have h2:Continuous (fun u:ℝ=>2-u^2+2*red M Q u):=by unfold red;fun_prop
  constructor
  · simpa [Function.comp_def,rad] using h1.continuousAt.tendsto.comp hi
  · convert h2.continuousAt.tendsto.comp hi using 2 <;> norm_num [red,rad]
set_option maxHeartbeats 650000 in
theorem renormalized(M Q:ℝ):Tendsto (E M Q) atTop (𝓝 (2*M)) ∧ Tendsto (P M Q) atTop (𝓝 M):=by
  have hi:Tendsto (fun r:ℝ=>1/r) atTop (𝓝 0):=by simpa [one_div] using (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have cc:Continuous (red M Q):=by unfold red rad;fun_prop
  have ce:ContinuousAt (Eu M Q) 0:=by unfold Eu red rad;fun_prop (disch:=norm_num)
  have cp:ContinuousAt (Pu M Q) 0:=by unfold Pu red rad;fun_prop (disch:=norm_num)
  have ez:Eu M Q 0=2*M:=by norm_num [Eu,red,rad];ring
  have pz:Pu M Q 0=M:=by norm_num [Pu,red,rad]
  have he:=ce.tendsto.comp hi;rw [ez] at he
  have hp:=cp.tendsto.comp hi;rw [pz] at hp
  have h:=regularity M Q
  constructor
  · apply he.congr';filter_upwards [eventually_gt_atTop (0:ℝ),h.1.eventually_const_lt zero_lt_one,h.2.eventually_ne (by norm_num:(4:ℝ)≠0)] with r hr hR hD
    exact (ecut hr hR hD).symm
  · apply hp.congr';filter_upwards [eventually_gt_atTop (0:ℝ),h.1.eventually_const_lt zero_lt_one] with r hr hR
    exact (pcut hr hR).symm
end AdS4CFT3.Renyi.BY
