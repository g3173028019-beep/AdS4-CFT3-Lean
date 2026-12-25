import AdS4CFT3.DiskQESAngularFiniteModeRimTrace

/-!
# A positive-frequency finite-energy radial mode has zero physical UV trace

The real classical interior mode has a genuine finite rim
limit by its radial weighted energy. For nonzero integer
frequency its finite angular energy controls
∫₀¹ t⁻² u(t)². A nonzero rim limit contradicts this actual
integral (the integral of t⁻² from a positive cutoff to
a fixed depth diverges). The proof uses the actual
conformal-rim coordinate and not a prescribed Dirichlet
condition for the corrected mode.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem inverse_sq_compact_integral {r s : ℝ} (R : 0<r) (RS : r<s):
    (∫t in r..s,1/t^2)=1/r-1/s := by
  have S:=R.trans RS
  have C:ContinuousOn (fun t:ℝ=>1/t^2) (uIcc r s):=by
    rw [uIcc_of_le RS.le]
    have P:ContinuousOn (fun t:ℝ=>t^2) (Icc r s):=continuous_id.continuousOn.pow 2
    exact continuousOn_const.div P (fun t T=>pow_ne_zero 2 (R.trans_le T.1).ne')
  have D:∀t∈uIcc r s,HasDerivAt (fun x:ℝ=>-(1/x)) (1/t^2) t:=by
    intro t T
    rw [uIcc_of_le RS.le] at T
    have N:0<t:=R.trans_le T.1
    apply (((hasDerivAt_const t (1:ℝ)).fun_div (hasDerivAt_id' t) N.ne').neg).congr_deriv
    field_simp [N.ne'] <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt D C.intervalIntegrable]
  ring

theorem finite_angular_energy_rim_limit_zero {q : ℕ} (Q : 0<q) {u : ℝ→ℝ} {a : ℝ}
    (U : radialC2 u) (L : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 a))
    (I : IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(u t)^2) (Ioo (0:ℝ) 1) volume):
    a=0 := by
  by_contra N
  have A:0<abs a:=abs_pos.mpr N
  have H0:abs a/2<abs a:=by linarith only [A]
  have T:∀ᶠt:ℝ in 𝓝[>] (0:ℝ),abs a/2<abs (u t):=
    L.abs.eventually (lt_mem_nhds H0)
  obtain ⟨d,D,K⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp T
  have D0:0<d:=D
  let s:=min (d/2) (1/2)
  have S:0<s:=lt_min (by linarith only [D0]) (by norm_num)
  have SD:s<d:=(min_le_left _ _).trans_lt (by linarith only [D0])
  have S1:s<1:=(min_le_right _ _).trans_lt (by norm_num)
  let c:=(q:ℝ)^2*(|a|/2)^2
  have C:0<c:=mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr Q)) (sq_pos_of_pos (by linarith only [A]))
  let V:=∫t in Ioo (0:ℝ) 1,(q:ℝ)^2*angularWeight t*(u t)^2
  have VN:0≤V:=setIntegral_nonneg measurableSet_Ioo fun t T=>by
    have W:0<angularWeight t:=one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))
    exact mul_nonneg (mul_nonneg (sq_nonneg _) W.le) (sq_nonneg _)
  have B:∀r∈Ioo (0:ℝ) s,c*(1/r-1/s)≤V:=by
    intro r R
    have M:Ioc r s⊆Ioo (0:ℝ) 1:=fun t T=>⟨R.1.trans T.1,T.2.trans_lt S1⟩
    have I0:IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(u t)^2) (Ioc r s) volume:=I.mono_set M
    have P:ContinuousOn (fun t:ℝ=>t^2) (Icc r s):=continuous_id.continuousOn.pow 2
    have C0:ContinuousOn (fun t:ℝ=>1/t^2) (Icc r s):=continuousOn_const.div
      P (fun t T=>pow_ne_zero 2 (R.1.trans_le T.1).ne')
    have CI:IntegrableOn (fun t=>c*(1/t^2)) (Ioc r s) volume:=
      ((C0.intervalIntegrable_of_Icc R.2.le).const_mul c).1
    have B0:(∫t in Ioc r s,c*(1/t^2))≤∫t in Ioc r s,(q:ℝ)^2*angularWeight t*(u t)^2:=by
      apply setIntegral_mono_on CI I0 measurableSet_Ioc
      intro t T
      have T0:=M T
      have V0:0<ang t:=ang_pos T0
      have V1:ang t≤1:=by unfold ang;nlinarith only [sq_nonneg t]
      have W:1/t^2≤angularWeight t:=by
        unfold angularWeight
        apply one_div_le_one_div_of_le (mul_pos (sq_pos_of_pos T0.1) V0)
        nlinarith only [mul_le_mul_of_nonneg_left V1 (sq_nonneg t)]
      have E: (|a|/2)^2≤(u t)^2:=by
        rw [←sq_abs (u t)]
        exact (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr (K ⟨T0.1,T.2.trans_lt SD⟩).le
      have X:=mul_le_mul W E (sq_nonneg _) (one_div_pos.mpr (mul_pos (sq_pos_of_pos T0.1) V0)).le
      unfold c
      calc
        _=(q:ℝ)^2*((1/t^2)*(|a|/2)^2):=by ring
        _≤(q:ℝ)^2*(angularWeight t*(u t)^2):=mul_le_mul_of_nonneg_left X (sq_nonneg _)
        _=_:=by ring
    have B1:(∫t in Ioc r s,(q:ℝ)^2*angularWeight t*(u t)^2)≤V:=by
      apply setIntegral_mono_set I
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t T
        exact mul_nonneg (mul_nonneg (sq_nonneg _) (one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))).le) (sq_nonneg _)
      · exact ae_of_all _ M
    have J:(∫t in Ioc r s,c*(1/t^2))=c*(1/r-1/s):=by
      rw [←intervalIntegral.integral_of_le R.2.le,intervalIntegral.integral_const_mul,inverse_sq_compact_integral R.1 R.2]
    exact J ▸ B0.trans B1
  let r:=1/(V/c+1/s+1)
  have P:0<V/c+1/s+1:=by positivity
  have R:0<r:=one_div_pos.mpr P
  have RS:r<s:=by
    apply (div_lt_iff₀ P).mpr
    have E:s*(1/s)=1:=by field_simp [S.ne']
    have M:0≤s*(V/c):=mul_nonneg S.le (div_nonneg VN C.le)
    nlinarith only [E,M,S]
  have X:=B r ⟨R,RS⟩
  have E:1/r=V/c+1/s+1:=by unfold r;rw [one_div_one_div]
  rw [E] at X
  have Y:c*(V/c)=V:=by field_simp [C.ne']
  nlinarith only [X,Y,C]

theorem finite_positive_mode_actual_rim_zero {q : ℕ} (Q : 0<q) {u : ℝ→ℝ}
    (U : radialC2 u)
    (R : IntegrableOn (fun t=>radialWeight t*(deriv u t)^2) (Ioo (0:ℝ) 1) volume)
    (A : IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(u t)^2) (Ioo (0:ℝ) 1) volume):
    Tendsto u (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨a,L⟩:=finite_radial_energy_actual_rim_limit U R
  rw [finite_angular_energy_rim_limit_zero Q U L A] at L
  exact L

#print axioms finite_positive_mode_actual_rim_zero
end AdS4CFT3.DiskQES.Angular
