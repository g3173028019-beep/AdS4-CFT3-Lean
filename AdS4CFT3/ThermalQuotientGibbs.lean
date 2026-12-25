import AdS4CFT3.ThermalQuotientIsotherm
import AdS4CFT3.ThermalQuotientThermodynamics

/-! The critical source-dependent equilibrium free energy is a
two-sided |j|^(4/3) singularity. Both signs are realized by actual
nonlinear bulk fields, with a unique global radial minimum. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

def qSignedOrder (g j:ℝ):ℝ:=if 0≤j then qAtSource g j else -qAtSource g (-j)
def qGibbs (μ g j:ℝ):ℝ:=let a:=qSignedOrder g j;qDrivenEnergy μ (qCritical μ) g j (qRatioField a (g*a^2))
lemma qDrive_odd (μ κ g a:ℝ):qDrive μ κ g (-a)= -qDrive μ κ g a:=by rw[qDrive_formula,qDrive_formula,neg_sq];ring
lemma qRatio_odd (a t:ℝ):qRatioField (-a) t= -(qRatioField a t):=by funext x;unfold qRatioField;simp
lemma qDriveEnergy_flip (μ κ g j:ℝ)(h:ℝ→ℝ):qDrivenEnergy μ κ g (-j) (-h)=qDrivenEnergy μ κ g j h:=by rw[qDrivenEnergy,qDrivenEnergy,qEnergy_neg];simp
lemma qSigned_spec (μ:ℝ){g j:ℝ}(G:0<g)(J:|j|∈Ioo (0:ℝ) (qCriticalSource g (qAEnd g))):
    qSmall (g*(qSignedOrder g j)^2) ∧ qDrive μ (qCritical μ) g (qSignedOrder g j)=j ∧ 0<qSignedOrder g j*j:=by
  obtain ⟨A,E⟩:=qAtSource_spec G J
  have T:=qSmall_of_window (qAEnd_mem G (show qAtSource g |j|∈Icc 0 (qAEnd g) from ⟨A.1.le,A.2.le⟩))
  rw[qCriticalSource_drive μ] at E;by_cases H:0≤j
  · rw[abs_of_nonneg H] at T E A J;rw[qSignedOrder,if_pos H];exact ⟨T,E,mul_pos A.1 J.1⟩
  · have N:j<0:=lt_of_not_ge H;rw[abs_of_neg N] at T E A J;rw[qSignedOrder,if_neg H,neg_sq,qDrive_odd,E,neg_neg]
    exact ⟨T,rfl,mul_pos_of_neg_of_neg (neg_neg_of_pos A.1) N⟩
theorem critical_source_equilibrium (μ:ℝ){g j:ℝ}(G:0<g)(J:|j|∈Ioo (0:ℝ) (qCriticalSource g (qAEnd g))){v:ℝ→ℝ}(F:QAdmissible v):
    qGibbs μ g j≤qDrivenEnergy μ (qCritical μ) g j v ∧
    (qDrivenEnergy μ (qCritical μ) g j v=qGibbs μ g j ↔ EqOn v (qRatioField (qSignedOrder g j) (g*(qSignedOrder g j)^2)) (Icc 0 1)):=by
  obtain ⟨T,S,P⟩:=qSigned_spec μ G J
  have X:0<qSignedOrder g j*qDrive μ (qCritical μ) g (qSignedOrder g j):=by rw[S];exact P
  have U:=explicitly_broken_unique_minimum G T X F;dsimp only at U;rw[S] at U;exact U
lemma qGibbs_even (μ g j:ℝ):qGibbs μ g j=qGibbs μ g |j|:=by
  by_cases H:0≤j
  · rw[abs_of_nonneg H]
  · have N:j<0:=lt_of_not_ge H;rw[abs_of_neg N];unfold qGibbs
    rw[qSignedOrder,if_neg H,qSignedOrder,if_pos (neg_nonneg.mpr N.le)];dsimp only;rw[neg_sq,qRatio_odd]
    simpa only[neg_neg] using qDriveEnergy_flip μ (qCritical μ) g (-j) (qRatioField (qAtSource g (-j)) (g*qAtSource g (-j)^2))
lemma qGibbs_ratio (μ:ℝ){g j:ℝ}(G:0<g)(J:j∈Ioo (0:ℝ) (qCriticalSource g (qAEnd g))):
    let a:=qAtSource g j
    let t:=g*a^2
    qGibbs μ g j/j^(4/3:ℝ)= -(a/j^(1/3:ℝ))*(1/2+qQuarticPower 1 t/(4*qBranchCoeff t)):=by
  obtain ⟨A,E⟩:=qAtSource_spec G J
  have T:=qSmall_of_window (qAEnd_mem G (show qAtSource g j∈Icc 0 (qAEnd g) from ⟨A.1.le,A.2.le⟩))
  have B:=qCoeff_pos T
  have V:=qDriven_saddle_value (μ:=μ) (κ:=qCritical μ) T
  have D:=E;rw[qCriticalSource_drive μ] at D;rw[D] at V
  change qGibbs μ g j/j^(4/3:ℝ)=_
  rw[qGibbs,qSignedOrder,if_pos J.1.le,V,qPower_factor,show (4/3:ℝ)=1+1/3 by norm_num,Real.rpow_add J.1,Real.rpow_one]
  have X(a z b x y:ℝ)(A0:0<a)(P:0<x)(Y:0<y)(B:0<b)(S:g*a^3*b=x):
    (-x*a/2-g/4*(a^4*z))/(x*y) = -(a/y)*(1/2+z/(4*b)):=by subst x;field_simp[A0.ne',G.ne',Y.ne',B.ne'] <;> ring
  apply X _ _ _ _ _ A.1 J.1 (Real.rpow_pos_of_pos J.1 (1/3:ℝ)) B
  simpa only[qDrive_critical] using D
theorem critical_gibbs_germ (μ:ℝ){g:ℝ}(G:0<g):
    Tendsto (fun j:ℝ=>qGibbs μ g j/|j|^(4/3:ℝ)) (𝓝[≠]0) (𝓝 (-(3/4:ℝ)*((g*qQuarticOverlap)^(1/3:ℝ))⁻¹)):=by
  have J:=qCoeff_critical.comp (qSource_scaled_lim G);have Q:=qFourth_lim.comp (qSource_scaled_lim G)
  have L:= (critical_isotherm_amplitude G).neg.mul (tendsto_const_nhds (x:=(1/2:ℝ)) |>.add (Q.div (J.const_mul 4) (by positivity [qQuartic_positive])))
  have C:-(3/4:ℝ)*((g*qQuarticOverlap)^(1/3:ℝ))⁻¹= -((g*qQuarticOverlap)^(1/3:ℝ))⁻¹*(1/2+qQuarticOverlap/(4*qQuarticOverlap)):=by field_simp[qQuartic_positive.ne'] <;> ring
  rw[C];have P:Tendsto (fun j:ℝ=>qGibbs μ g j/j^(4/3:ℝ)) (𝓝[>]0) (𝓝 (-((g*qQuarticOverlap)^(1/3:ℝ))⁻¹*(1/2+qQuarticOverlap/(4*qQuarticOverlap)))):=by apply L.congr';filter_upwards[qSource_near G] with j H using (qGibbs_ratio μ G H).symm
  apply (P.comp (tendsto_abs_nhdsNE_zero (G:=ℝ))).congr';filter_upwards with j;dsimp;rw[←qGibbs_even μ g j]
#print axioms critical_source_equilibrium
#print axioms critical_gibbs_germ
end
end AdS4CFT3.Scalar.Thermal
