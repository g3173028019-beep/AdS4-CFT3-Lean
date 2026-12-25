import AdS4CFT3.ThermalPolarWave
import AdS4CFT3.ThermalTipContact

/-! Genuine time-Laplace transform of the H² spherical eigenfunction,
computed through its physical angular integral and the two chiral rays. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology
noncomputable section

lemma abel_null_factor {t v:ℝ}(W:0<t+v ∧ 0<t-v)(xi:ℝ)(ω:ℂ):
    causalLine (1/2) (retKp xi ω) (v+t)*causalLine (1/2) (retKm xi ω) (t-v)=boostPhase ω t*abelWave xi t v:=by
  have X:=cone_factor W.1 W.2 1 xi ω;rw[show (1:ℝ)-1/2=1/2 by norm_num,conformal_pref] at X
  rw[add_comm v t,←X,coneMass_formula]
  have P:0<2*(Real.cosh t-Real.cosh v):=by have A:=coneMass_pos W.1 W.2;rw[coneMass_formula,mul_pos_iff_of_pos_left (Real.exp_pos v)] at A;exact A
  rw[Real.mul_rpow (Real.exp_pos v).le P.le,Complex.ofReal_mul]
  have J:testH xi v*Complex.ofReal ((Real.exp v)^(-(1/2):ℝ))=oscillate xi v:=by
    rw[←posPower_real _ (Real.exp_pos v)];unfold testH horoExp posPower oscillate;rw[Real.log_exp,←Complex.exp_add];congr 1;push_cast;ring
  unfold boostPhase abelWave;linear_combination Complex.exp (I*ω*(t:ℂ))*Complex.ofReal ((2*(Real.cosh t-Real.cosh v))^(-(1/2):ℝ))*J

lemma abel_time_slice (xi t:ℝ)(ω:ℂ):
    (∫v:ℝ,causalLine (1/2) (retKp xi ω) (v+t)*causalLine (1/2) (retKm xi ω) (t-v))=
      (Ioi (0:ℝ)).indicator (fun t=>(Real.pi:ℂ)*(boostPhase ω t*sphericalMode xi t)) t:=by
  have Z(v:ℝ)(h:¬(0<t+v ∧ 0<t-v)):causalLine (1/2) (retKp xi ω) (v+t)*causalLine (1/2) (retKm xi ω) (t-v)=0:=by
    rcases not_and_or.mp h with H|H
    · have A:v+t∉Ioi (0:ℝ):=by simpa [add_comm] using H
      rw[show causalLine (1/2) (retKp xi ω) (v+t)=0 from indicator_of_notMem A _,zero_mul]
    · rw[show causalLine (1/2) (retKm xi ω) (t-v)=0 from indicator_of_notMem H _,mul_zero]
  by_cases T:0<t
  · rw[indicator_of_mem (show t∈Ioi (0:ℝ) from T)]
    have E(v:ℝ):causalLine (1/2) (retKp xi ω) (v+t)*causalLine (1/2) (retKm xi ω) (t-v)=(Ioo (-t) t).indicator (fun v=>boostPhase ω t*abelWave xi t v) v:=by
      by_cases N:v∈Ioo (-t) t
      · rw[indicator_of_mem N];exact abel_null_factor (by constructor <;> linarith [N.1,N.2]) xi ω
      · rw[indicator_of_notMem N];apply Z;intro W;apply N;constructor <;> linarith [W.1,W.2]
    simp_rw[E,integral_indicator measurableSet_Ioo,integral_const_mul,abel_spherical T];ring
  · have E(v:ℝ):causalLine (1/2) (retKp xi ω) (v+t)*causalLine (1/2) (retKm xi ω) (t-v)=0:=Z v (by rintro ⟨H,K⟩;linarith)
    simp only[E,integral_zero,indicator_of_notMem (show t∉Ioi (0:ℝ) from T)]

/-- π times the actual time-Laplace transform of the independent spherical
mode is half the product of two causal beta factors at m=1/2. -/
theorem spherical_laplace {ω:ℂ}(hω:0≤ω.im)(xi:ℝ):
    (Real.pi:ℂ)*(∫t in Ioi (0:ℝ),boostPhase ω t*sphericalMode xi t)=(1/2:ℂ)*retLineValue (1/2) (retKp xi ω)*retLineValue (1/2) (retKm xi ω):=by
  obtain ⟨P,Q⟩:=ret_args_pos (by norm_num:0<(1/2:ℝ)) hω xi
  have F:=causal_line_integrable P (by norm_num);have G:=causal_line_integrable Q (by norm_num)
  have H:=lightcone_integral (causal_meas (1/2) (retKp xi ω)) ((causal_meas (1/2) (retKm xi ω)).comp measurable_neg) F G.comp_neg
  simp only[Function.comp_apply,neg_sub,integral_neg_eq_self] at H
  simp_rw[abel_time_slice,integral_indicator measurableSet_Ioi,integral_const_mul,causal_line_transform P (by norm_num),causal_line_transform Q (by norm_num)] at H
  exact H

#print axioms spherical_laplace
end
end AdS4CFT3.Scalar.Thermal
