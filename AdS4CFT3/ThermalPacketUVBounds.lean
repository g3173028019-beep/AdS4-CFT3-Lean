import AdS4CFT3.ThermalPacketChart

/-! Uniform control of the true UV normal derivative throughout a finite
frequency box. The rescaled Euler measure is smooth even when the naive
normal derivative develops its fractional boundary singularity. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def fluxCap (s:ℝ):ℝ:=∫w in Ioi (0:ℝ),‖betaRay ((abscissa s 0:ℂ)+(s:ℂ)) (1-(s:ℂ)) w‖
lemma fluxCap_nonneg (s:ℝ):0≤fluxCap s:=integral_nonneg fun _=>norm_nonneg _
lemma beta_first_major {A A0 B:ℂ}(L:A0.re≤A.re){w:ℝ}(W:0<w):
    ‖betaRay A B w‖≤‖betaRay A0 B w‖:=by
  have J:0<1+w:=by linarith
  have E:betaRay A B w=betaRay A0 B w*posPower (A-A0) (w/(1+w)):=by
    rw[posPower_quot _ W J];unfold betaRay
    rw[show A-1=(A0-1)+(A-A0) by ring,show -(A+B)= -(A0+B)+ -(A-A0) by ring,posPower_add,posPower_add];ring
  rw[E,norm_mul];apply mul_le_of_le_one_right (norm_nonneg _)
  rw[posPower_norm _ (div_pos W J)];apply Real.rpow_le_one (div_nonneg W.le J.le) ((div_le_one J).mpr (by linarith))
  simpa only[Complex.sub_re] using sub_nonneg.mpr L
lemma uv_moment_bound {s g:ℝ}(S:0<s)(U:s<1)(k:ℝ)(G:0≤g){u:ℝ}(V:0<u):
    ‖((u^(1-s):ℝ):ℂ)*packetMoment s 1 k g u‖≤fluxCap s:=by
  let A:=packetA s k g;let B:=packetB s k g;let X:ℂ:=(abscissa s 0:ℂ)+(s:ℂ);let Y:ℂ:=1-(s:ℂ)
  have X0:0<X.re:=by unfold X abscissa;simp only[Complex.add_re,Complex.ofReal_re];linarith
  have Y0:0<Y.re:=by unfold Y;simpa using sub_pos.mpr U
  have L:X.re≤(A+(s:ℂ)).re:=by simp only[X,A,Complex.add_re,Complex.ofReal_re,(packet_parts s k g).1];unfold abscissa;linarith
  have B0:0≤B.re:=by rw[show B.re=abscissa s g from (packet_parts _ _ _).2];unfold abscissa;linarith
  have E:=euler_flux_rescale A B s V
  change ((u^(1-s):ℝ):ℂ)*packetMoment s 1 k g u=∫w in Ioi (0:ℝ), betaRay (A+(s:ℂ)) Y w*posPower (-(B+(s:ℂ))) (1+u*w) at E
  rw[E];apply norm_integral_le_of_norm_le (betaRay_integrable X0 Y0).norm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w W
  rw[norm_mul];apply (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (beta_first_major (B:=Y) L W)
  have H:0<u*w:=mul_pos V W
  rw[posPower_norm _ (by linarith)];apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
  simp only[Complex.neg_re,Complex.add_re,Complex.ofReal_re];linarith

def uvMod (s k g u:ℝ):ℂ:=stripped (packetP g) (packetA s k g) (packetB s k g) s u
def uvModDu (s k g u:ℝ):ℂ:=posPower (packetP g) (1-u)*((-packetP g/(1-u))*packetMoment s 0 k g u - packetA s k g*packetMoment s 1 k g u)
def uvScale (s u:ℝ):ℂ:=((u^(1-s):ℝ):ℂ)
def uvModFlux (s k g u:ℝ):ℂ:=uvScale s u*uvModDu s k g u
def uvMaj (s k g:ℝ):ℝ:=2*‖packetP g‖*fieldCap s+‖packetA s k g‖*fluxCap s
lemma uvMod_deriv {s g u:ℝ}(S:0<s)(U:s<1)(k:ℝ)(G:0≤g)(V:u∈Ioo 0 1):
    HasDerivAt (uvMod s k g) (uvModDu s k g u) u:=by
  have X:0<abscissa s g:=by unfold abscissa;linarith
  have Q:=(euler_jets ((packet_parts s k g).1 ▸ X.le) ((packet_parts s k g).2 ▸ X) S V.1).1
  have D:HasDerivAt (fun v:ℝ=>1-v) (-1) u:=by convert (hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u) using 1 <;> first|rfl|norm_num
  have P:=(posPower_deriv (packetP g) (sub_pos.mpr V.2)).scomp u D
  apply (P.fun_mul Q).congr_deriv;unfold uvModDu packetMoment eulerMode
  rw[Complex.real_smul];dsimp only[Function.comp_apply];push_cast;ring
lemma uvMod_amp_bound {s g u:ℝ}(S:0<s)(U:s<1)(k:ℝ)(G:0≤g)(V:u∈Ioo 0 1):
    ‖uvMod s k g u‖≤fieldCap s:=by
  rw[uvMod,stripped,norm_mul];apply (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (euler_uniform S U k G V.1.le)
  rw[posPower_norm _ (sub_pos.mpr V.2)]
  have P:(packetP g).re=g/2:=by unfold packetP horizonExp imaginaryMode;simp [Complex.mul_re,Complex.mul_im,Complex.div_re]
  rw[P];exact Real.rpow_le_one (sub_nonneg.mpr V.2.le) (by linarith [V.1]) (by linarith)
lemma uvMod_flux_bound {s g u:ℝ}(S:0<s)(U:s<1)(k:ℝ)(G:0≤g)(V:u∈Ioo 0 (1/2:ℝ)):
    ‖uvModFlux s k g u‖≤uvMaj s k g:=by
  let A:=packetA s k g;let M:=packetMoment s 0 k g u;let N:=packetMoment s 1 k g u
  let P:=packetP g;let B:=posPower P (1-u);let d:=uvScale s u
  have H:0<1-u:=by linarith [V.2]
  have E:uvModFlux s k g u=B*(d*((-P/(1-u))*M)-A*(d*N)):=by unfold uvModFlux uvModDu A B d P M N;ring
  have D:‖d‖≤1:=by
    rw[show ‖d‖=u^(1-s) by simp [d,uvScale,abs_of_nonneg (Real.rpow_nonneg V.1.le _)]]
    exact Real.rpow_le_one V.1.le (by linarith [V.2]) (by linarith)
  have B0:‖B‖≤1:=by
    rw[posPower_norm _ H]
    have P0:P.re=g/2:=by unfold P packetP horizonExp imaginaryMode;simp [Complex.mul_re,Complex.mul_im,Complex.div_re]
    rw[P0];exact Real.rpow_le_one H.le (by linarith [V.1]) (by linarith)
  have P0:‖-P/(1-(u:ℂ))‖≤2*‖P‖:=by
    rw[norm_div,norm_neg,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_pos H]
    apply (div_le_iff₀ H).mpr;nlinarith [mul_nonneg (norm_nonneg P) (show 0≤1/2-u by linarith [V.2])]
  rw[E,norm_mul];apply (mul_le_of_le_one_left (norm_nonneg _) B0).trans
  apply (norm_sub_le _ _).trans;rw[norm_mul,norm_mul,norm_mul]
  exact add_le_add ((mul_le_of_le_one_left (by positivity) D).trans (mul_le_mul P0 (euler_uniform S U k G V.1.le) (norm_nonneg M) (by positivity))) (mul_le_mul_of_nonneg_left (uv_moment_bound S U k G V.1) (norm_nonneg A))

#print axioms uvMod_flux_bound
end
end AdS4CFT3.Scalar.Thermal
