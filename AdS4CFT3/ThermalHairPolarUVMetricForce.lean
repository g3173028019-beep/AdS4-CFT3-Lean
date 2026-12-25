import AdS4CFT3.ThermalHairPolarUVMetricColumn
import AdS4CFT3.ThermalHairPolarUVTransient

/-!
# Integrable forcing in the leading gravitational normal data

Splitting off the conformal boundary source improves the H and C+H/2
residuals to O(r⁻⁷ᐟ⁴). The slower coefficient in the shift is retained
exactly as 2z C_source/(rσ), where σ=S/r², and is not dropped as an
unspecified small error.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Set Filter Hamilton
open scoped Topology

structure MetricForce (R : ℝ) (S : ℝ→ℝ) (z : ℂ) (y f : ℝ→Vec) : Prop where
  tail : ∃ c : ℝ,1<c ∧ R<c ∧ ∃ K : ℝ,0≤K ∧ ∀r,c≤r →
    ‖f r 0‖≤K/r^(7/4:ℝ) ∧ ‖f r 2‖≤K/r^(7/4:ℝ) ∧
    ‖f r 1-2*z*y r 2/((r:ℂ)*((S r:ℂ)/(r:ℂ)^2))‖≤K/r^(7/4:ℝ)

theorem true_metric_force {g γ R lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    (F : Rates D S φ) (Z : ∀r,R<r → 0<qOrbitSlope D S r) {z : ℂ} {w : ℝ→Vec}
    (W : ∀ r,R<r → HasDerivAt w (dyn g γ lam D S φ z r (w r)) r) :
    MetricForce R S z (coordinates w) (fun r=>remainder g γ lam D S φ z r (coordinates w r)) := by
  let y:=coordinates w;let E:=remainder g γ lam D S φ z
  have B:=true_bounded A F Z W
  obtain ⟨b₁,b1,rb₁,U,P,u,p,Ubd⟩:=B.tail
  obtain ⟨b₂,b2,rb₂,T,t,Tbd⟩:=(all_transients B).bound
  obtain ⟨M,m,b₃,rb₃,op⟩:=remainder_operator_bound (lam:=lam) A F z
  let L:=‖2*z^2+(lam:ℂ)+2‖+1
  have posL:0≤L:=by unfold L;positivity
  obtain ⟨a,cap⟩:=eventually_atTop.mp ((metric_column_limit (lam:=lam) A F z).norm.eventually
    (Iio_mem_nhds (lt_add_one ‖2*z^2+(lam:ℂ)+2‖)))
  let c:=max (max b₁ b₂) (max (b₃+1) a)
  have c1:b₁≤c:=(le_max_left ..).trans (le_max_left ..)
  have c2:b₂≤c:=(le_max_right ..).trans (le_max_left ..)
  have c3:b₃<c:=(lt_add_one _).trans_le ((le_max_left ..).trans (le_max_right ..))
  have c4:a≤c:=(le_max_right ..).trans (le_max_right ..)
  let K:=M*T+L*U
  have posK:0≤K:=add_nonneg (mul_nonneg m t) (mul_nonneg posL u)
  refine ⟨c,b1.trans_le c1,rb₁.trans_le c1,K,posK,?_⟩
  intro r rc
  have rp:=A.radius.trans (rb₁.trans_le (c1.trans rc));have r1:=b1.le.trans (c1.trans rc)
  have rn:=Complex.ofReal_ne_zero.mpr rp.ne'
  have L0:‖curvedColumn lam D S z r‖≤L:=(cap r (c4.trans rc)).le
  have N:‖E r (noSource (y r))‖≤M*T/r^(7/4:ℝ):=by
    calc
      _ ≤ M/r*‖noSource (y r)‖:=op r (c3.trans_le rc) _
      _ ≤ M/r*(T/r^(3/4:ℝ)):=mul_le_mul_of_nonneg_left (no_source_bound rp t _ (Tbd r (c2.trans rc))) (div_nonneg m rp.le)
      _ = _ := by rw [show (7/4:ℝ)=1+3/4 by norm_num,Real.rpow_add rp,Real.rpow_one];ring
  have n (i : Fin 5):‖E r (noSource (y r)) i‖≤M*T/r^(7/4:ℝ):=(norm_le_pi_norm _ i).trans N
  have EQ:=exact_source_column (lam:=lam) A (rb₁.trans_le (c1.trans rc)) (Z r (rb₁.trans_le (c1.trans rc))) z (y r 2)
  have Y:‖y r 2‖≤U:=(norm_le_pi_norm _ 2).trans (Ubd r (c1.trans rc)).1
  have H (i : Fin 5) (col : (r:ℂ)^2*E r (sourceOnly (y r 2)) i=curvedColumn lam D S z r*y r 2) :
      ‖E r (sourceOnly (y r 2)) i‖≤L*U/r^(7/4:ℝ):=by
    have x:=congrArg norm col
    simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp] at x
    have q:r^(7/4:ℝ)≤r^2:=by
      simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le r1 (by norm_num : (7/4:ℝ)≤2)
    apply (le_div_iff₀ (Real.rpow_pos_of_pos rp _)).mpr
    calc
      _ ≤ ‖E r (sourceOnly (y r 2)) i‖*r^2:=mul_le_mul_of_nonneg_left q (norm_nonneg _)
      _ = ‖curvedColumn lam D S z r‖*‖y r 2‖:=by rw [mul_comm];exact x
      _ ≤ L*U:=mul_le_mul L0 Y (norm_nonneg _) posL
  have split (i : Fin 5) : E r (y r) i=E r (noSource (y r)) i+E r (sourceOnly (y r 2)) i:=by
    exact congrFun (congrArg (E r) (split_source (y r)).symm |>.trans (map_add ..)) i
  have sum (i : Fin 5) (s : ‖E r (sourceOnly (y r 2)) i‖≤L*U/r^(7/4:ℝ)) : ‖E r (y r) i‖≤K/r^(7/4:ℝ):=by
    rw [split];exact (norm_add_le ..).trans ((add_le_add (n i) s).trans_eq (add_div ..).symm)
  refine ⟨sum 0 (H 0 EQ.1),sum 2 (H 2 EQ.2.2.1),?_⟩
  have T1:E r (sourceOnly (y r 2)) 1=2*z*y r 2/((r:ℂ)*((S r:ℂ)/(r:ℂ)^2)):=by
    have sn:=Complex.ofReal_ne_zero.mpr (A.speed r (rb₁.trans_le (c1.trans rc))).ne'
    have er:=EQ.2.1
    change _*E r (sourceOnly (y r 2)) 1=_ at er;field_simp [rn,sn] at er ⊢
    exact er
  change ‖E r (y r) 1-_‖≤_
  rw [split,T1,add_sub_cancel_right]
  exact (n 1).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg posL u)) (Real.rpow_nonneg rp.le _))

#print axioms true_metric_force
end AdS4CFT3.Scalar.Thermal.Polar.UV
