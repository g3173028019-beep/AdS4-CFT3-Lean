import AdS4CFT3.HorizonFrobeniusEquation
import AdS4CFT3.HorizonPhysicalArcs
import Mathlib.Analysis.Complex.RealDeriv
/-! # Agreement of the analytic radial solution with genuine EF infall
Real restriction, not an assumed identification of two Green functions. -/
noncomputable section
open Real Complex Set Filter Metric
open scoped Topology ComplexConjugate
namespace AdS4CFT3.Planar.Hor.Frob
open Master Darboux
def Y(s K u:ℝ):=(z (s:ℂ) (K:ℂ) ((1-u:ℝ):ℂ)).re
def P(s K u:ℝ):= -(zp (s:ℂ) (K:ℂ) ((1-u:ℝ):ℂ)).re
def Q(s K u:ℝ):=(zpp (s:ℂ) (K:ℂ) ((1-u:ℝ):ℂ)).re
lemma rwin{s K:ℝ}(h:1≤s)(h2:s≤2)(ka:OddK.allowed K):Window (s:ℂ) (K:ℂ):=by
  have k4:‖K‖≤4:=by rw[Real.norm_eq_abs];apply abs_le.mpr;constructor <;> linarith [ka.1,ka.2]
  exact ⟨h,by simpa [Real.norm_of_nonneg (show 0≤s by linarith)] using h2,by simpa using k4⟩
lemma unorm{u:ℝ}(h:u∈Icc (0:ℝ) 1):‖((1-u:ℝ):ℂ)‖<9/8:=by rw[Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr h.2)];linarith [h.1]
lemma YD{s K u:ℝ}(w:Window (s:ℂ) (K:ℂ))(hu:u∈Icc (0:ℝ) 1):HasDerivAt (Y s K) (P s K u) u:=by
  have a:HasDerivAt (z (s:ℂ) (K:ℂ)) (zp (s:ℂ) (K:ℂ) ((1-u:ℝ):ℂ)) ((1-u:ℝ):ℂ):=((radial_holo 0 w).differentiableAt (isOpen_ball.mem_nhds (inner_mem (unorm hu)))).hasDerivAt
  apply (a.real_of_complex.comp u ((hasDerivAt_const u (1:ℝ)).fun_sub (hasDerivAt_id' u))).congr_deriv;unfold P;ring
lemma PD{s K u:ℝ}(w:Window (s:ℂ) (K:ℂ))(hu:u∈Icc (0:ℝ) 1):HasDerivAt (P s K) (Q s K u) u:=by
  have a:HasDerivAt (zp (s:ℂ) (K:ℂ)) (zpp (s:ℂ) (K:ℂ) ((1-u:ℝ):ℂ)) ((1-u:ℝ):ℂ):=((zp_holo w).differentiableAt (isOpen_ball.mem_nhds (inner_mem (unorm hu)))).hasDerivAt
  apply ((a.real_of_complex.comp u ((hasDerivAt_const u (1:ℝ)).fun_sub (hasDerivAt_id' u))).neg).congr_deriv;unfold Q;ring
lemma Yc{s K:ℝ}(w:Window (s:ℂ) (K:ℂ)):ContinuousOn (Y s K) (Icc (0:ℝ) 1):=fun _ h=>(YD w h).continuousAt.continuousWithinAt
lemma Pc{s K:ℝ}(w:Window (s:ℂ) (K:ℂ)):ContinuousOn (P s K) (Icc (0:ℝ) 1):=fun _ h=>(PD w h).continuousAt.continuousWithinAt
@[simp] lemma Yone(s K:ℝ):Y s K 1=1:=by simp[Y]
lemma odd{s K:ℝ}(w:Window (s:ℂ) (K:ℂ)):Odd K s (Y s K) (P s K) (Q s K):=by
  refine ⟨fun _ h=>YD w ⟨h.1,h.2.le⟩,fun _ h=>PD w ⟨h.1,h.2.le⟩,?_⟩;intro u h
  let t:=1-u
  have nz:((t:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (sub_pos.mpr h.2).ne'
  have e:=ode_nonzero w (unorm ⟨h.1,h.2.le⟩) nz
  have re:=congrArg Complex.re e
  simp only [←Complex.ofReal_ofNat,←Complex.ofReal_mul,←Complex.ofReal_add,←Complex.ofReal_sub,←Complex.ofReal_pow,Complex.add_re,Complex.sub_re,Complex.re_ofReal_mul,Complex.zero_re] at re
  unfold shear Q P Y ff;linear_combination (norm:=ring) re
def ev(s K u:ℝ):=even K s u (Y s K u) (P s K u)
def ep(s K u:ℝ):=one K s u (Y s K u) (P s K u)
def eb(s K u:ℝ):=two K s u (Q s K u)
lemma finite{s K:ℝ}(w:Window (s:ℂ) (K:ℂ)):Infall.FiniteEF K s (ev s K) (ep s K) (eb s K):=by
  have cy:=Yc w;have cp:=Pc w
  have v:ContinuousOn (ev s K) (Icc (0:ℝ) 1):=by unfold ev even den ff;fun_prop
  have p:ContinuousOn (ep s K) (Icc (0:ℝ) 1):=by unfold ep one den;fun_prop
  have ld:𝓝[<](1:ℝ)≤𝓝[Icc (0:ℝ) 1]1:=le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (SoundK.left_dom.mono fun _ h=>⟨h.1.le,h.2.le⟩))
  let m:=‖ev s K 1‖+‖ep s K 1‖+1
  refine ⟨Darboux.intertwiner (odd w),m,by dsimp [m];positivity,?_⟩
  have a:=((v 1 (by norm_num)).tendsto.mono_left ld).norm.eventually (gt_mem_nhds (show ‖ev s K 1‖<m by dsimp [m];linarith [abs_nonneg (ep s K 1)]))
  have b:=((p 1 (by norm_num)).tendsto.mono_left ld).norm.eventually (gt_mem_nhds (show ‖ep s K 1‖<m by dsimp [m];linarith [abs_nonneg (ev s K 1)]))
  filter_upwards[a,b] with u v p using ⟨v.le,p.le⟩
lemma conj_coeffs(s K:ℝ)(n:ℕ):conj (a (s:ℂ) (K:ℂ) n)=a (s:ℂ) (K:ℂ) n ∧ conj (prev (s:ℂ) (K:ℂ) n)=prev (s:ℂ) (K:ℂ) n:=by
  induction n with
  | zero=>simp
  | succ n ih=>norm_num [step,prevS,ca,cb,D,ih.1,ih.2,map_ofNat]
lemma real_mom(m:ℕ)(s K t:ℝ):((mom m (s:ℂ) (K:ℂ) (t:ℂ)).re:ℂ)=mom m (s:ℂ) (K:ℂ) (t:ℂ):=by
  apply Complex.conj_eq_iff_re.mp
  unfold mom;rw[Complex.conj_tsum];apply tsum_congr;intro n
  simp [term,(conj_coeffs s K n).1]
end AdS4CFT3.Planar.Hor.Frob
