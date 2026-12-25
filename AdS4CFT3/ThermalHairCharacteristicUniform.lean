import AdS4CFT3.ThermalHairCharacteristicBalance

/-!
# Sufficient geometric estimates for the compact-time domination

Bound rescaled BF coefficients and their errors, not the unrenormalized
quadratic current. A uniform bound on the regular ingoing velocity and
radial derivative suffices at the opposite end. These physical regularity
conditions imply the domination needed for arbitrary time-domain waves:
divergent pieces of the UV work need not be bounded separately.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

variable {R μ κ t0 t1 : ℝ} {D F U f : ℝ→ℝ} {H V : ℝ→ℝ→ℝ} {z : QBFTrace}
variable {α dα : ℝ→ℝ}

structure QCharUniformData (R μ t0 t1 : ℝ) (H V : ℝ→ℝ→ℝ) (α dα : ℝ→ℝ) : Prop where
  uv : ∃ K : ℝ, 0≤K ∧ ∀ᶠ r in atTop,∀ t∈Ioc t0 t1,
    let l:=qCutScaleLog μ r
    |qBFScaledX (H t) r/l|≤K ∧ |qBFScaledY (H t) r/l|≤K ∧
    |qBFScaledX (V t) r/l|≤K ∧ |l*(qBFScaledY (H t) r-α t)|≤K ∧
    |qBFScaledX (H t) r-α t*l|≤K ∧ |α t|≤K ∧ |dα t|≤K
  ir : ∃ K : ℝ,0≤K ∧ ∀ᶠ r in 𝓝[>]R,∀ t∈Ioc t0 t1,|deriv (H t) r|≤K ∧ |V t r|≤K

private lemma sub_abs_le (a b : ℝ) : |a-b|≤|a|+|b| := by simpa [sub_eq_add_neg] using abs_add_le a (-b)

lemma qChar_normalized_work_estimate {m x y w e k v j K J : ℝ}
    (M : |m|≤1) (X : |x|≤K) (Y : |y|≤K) (W : |w|≤K) (E : |e|≤K) (B : |k|≤K)
    (V : |v|≤K^2) (S : |j|≤J) :
    |m*w*(y-3*x/2)+w*e-w*k+v+j|≤(K+3*K/2)*K+2*K^2+K^2+J := by
  have K0:0≤K:=(abs_nonneg _).trans X
  have l : |y-3*x/2|≤K+3*K/2:=by
    apply (sub_abs_le _ _).trans
    rw [abs_div,abs_mul]; norm_num
    gcongr
  have a : |m*w*(y-3*x/2)|≤(K+3*K/2)*K:=by
    rw [abs_mul,abs_mul,mul_comm (K+3*K/2)]
    exact (mul_le_mul (mul_le_mul M W (abs_nonneg _) zero_le_one) l (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have b : |w*e|≤K^2:=by rw [abs_mul,pow_two]; gcongr
  have c : |w*k|≤K^2:=by rw [abs_mul,pow_two]; gcongr
  linarith only [abs_add_le (m*w*(y-3*x/2)+w*e-w*k+v) j,abs_add_le (m*w*(y-3*x/2)+w*e-w*k) v,
    sub_abs_le (m*w*(y-3*x/2)+w*e) (w*k),abs_add_le (m*w*(y-3*x/2)) (w*e),a,b,c,V,S]

lemma qChar_area_normalized {v : ℝ→ℝ} {r l : ℝ} (p : 0<r) (n : l≠0) :
    r^2*(v r)^2=(qBFScaledX v r/l)^2*(l^2/r) := by
  unfold qBFScaledX
  field_simp [p.ne',n]; linear_combination (norm:=ring_nf) -((v r)^2)*(qBFPowerSquare p)

theorem qChar_bounds_of_data (A : QBFStabilityReference R μ D F U f z) (N : QArealOpticalEnd R D F)
    (B : QCharUniformData R μ t0 t1 H V α dα) : QCharFluxBounds R μ κ t0 t1 D F H V α dα := by
  constructor
  · obtain ⟨K,K0,ub⟩:=B.uv
    refine ⟨fun _=>(K+3*K/2)*K+2*K^2+K^2+|κ| *K^2,intervalIntegrable_const,?_⟩
    have m:=A.scale
    have Z:=A.metricTrace.abs.eventually (Iio_mem_nhds (show |(0:ℝ)|<1 by norm_num))
    have L:=(bf_log_pow_over_r m 2).abs.eventually (Iio_mem_nhds (show |(0:ℝ)|<1 by norm_num))
    filter_upwards [ub,Z,L,eventually_gt_atTop (0:ℝ),(qBFLog_toTop m).eventually (eventually_ne_atTop 0)] with r h z1 l1 p n
    intro t ht
    obtain ⟨x,y,w,e,b,c,d⟩:=h t ht
    let l:=qCutScaleLog μ r
    have hV:|r^2*(V t r)^2|≤K^2:=by
      rw [qChar_area_normalized p (show l≠0 from n),abs_mul,abs_pow]
      apply (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) w 2) l1.le (abs_nonneg _) (sq_nonneg K)).trans_eq
      ring
    have hJ : |κ*α t*dα t|≤|κ| *K^2:=by rw [abs_mul,abs_mul,pow_two,←mul_assoc]; gcongr
    have hW:=qChar_normalized_work_estimate z1.le x y w e b hV hJ
    convert hW using 1
    congr 1
    unfold qCharUVWork
    linear_combination qChar_cut_split (u:=H t) (v:=V t) (D:=D) (F:=F) (α:=α t) p n
  · obtain ⟨K,k,ir⟩:=B.ir
    refine ⟨fun _=>(R+1)^2*K^2+(R+1)^2*K^2,intervalIntegrable_const,?_⟩
    have S:=N.tip_zero.abs.eventually (Iio_mem_nhds (show |(0:ℝ)|<1 by norm_num))
    have i:Tendsto (fun r : ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
    filter_upwards [ir,S,(i.eventually (Iio_mem_nhds (show R<R+1 by linarith))),self_mem_nhdsWithin] with r h s hi lo
    intro t ht
    obtain ⟨a,b⟩:=h t ht
    have rp:=N.radius.trans (show R<r from lo)
    have c:|r|^2≤(R+1)^2:=by rw [abs_of_pos rp]; gcongr
    unfold qCharOutward
    rw [qRadialMomentum_speed]
    apply (abs_add_le _ _).trans
    simp only [abs_mul,abs_pow]
    have x:=mul_le_mul (mul_le_mul (mul_le_mul c s.le (abs_nonneg _) (sq_nonneg _)) a
      (abs_nonneg _) (by positivity)) b (abs_nonneg _) (by positivity)
    have y:=mul_le_mul c (pow_le_pow_left₀ (abs_nonneg _) b 2) (sq_nonneg _) (sq_nonneg _)
    linarith only [x,y]

#print axioms qChar_bounds_of_data
end
end AdS4CFT3.Scalar.Thermal
