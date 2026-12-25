import AdS4CFT3.TwistedABJMActualPrincipalAdditiveCandidate
import AdS4CFT3.TwistedABJMActualAdmittanceSquareRootDensity
/-! # Improved sufficient fixed-label additive residual rate

For square-root shell density B_N≤B_*√N and fixed positive
physical d,σ, the true original additive inverse is O(N).
The true additive derivative variation is O(h√N), not the
multiplicative O(hN) rate. Thus h=H/(N√N) and additive residual
ε=E/(N²√N) suffice with explicit constants and fixed contraction
c<1. This preserves the actual original integer Bethe label,
constructs the physical active root, and uses global label
uniqueness in the strict strip. The residual accuracy remains
an explicit physical input, not established by continuum lore.
-/
noncomputable section
open scoped Classical NNReal Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Metric Set
variable {N k:ℕ}

def actualAdditiveDensityRadius(N:ℕ)(H:ℝ):ℝ:=H/((N:ℝ)*Real.sqrt N)
def actualAdditiveDensityResidual(N:ℕ)(E:ℝ):ℝ:=E/((N:ℝ)^2*Real.sqrt N)

theorem actual_additive_density_radius_bound(hN:0<N){H:ℝ}(H0:0≤H):
    actualAdditiveDensityRadius N H≤H:=by
  have N1:1≤(N:ℝ):=by exact_mod_cast (show 1≤N by omega)
  have r1:1≤Real.sqrt (N:ℝ):=(Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr
    (by norm_num;exact_mod_cast (show 1≤N by omega))
  unfold actualAdditiveDensityRadius
  exact div_le_self H0 (one_le_mul_of_one_le_of_one_le N1 r1)

theorem actual_principal_additive_inverse_density_bound(hN:0<N)(k:ℕ)
    {B B' σ:ℝ}(B0:0≤B)(B'0:0≤B')(σ0:0<σ)
    (BP:B'≤B*Real.sqrt N):
    actualPrincipalAdditiveInverseConstant N k B' σ≤actualUniformAdmittanceInverseFactor k B σ*(N:ℝ):=by
  have E:=actual_admittance_square_root_density_inverse_scale hN k B0 B'0 σ0 (ε:=0) (by norm_num) BP
  simpa [actualChiralAdmittanceResidualConstant,actualPrincipalAdditiveInverseConstant] using E

theorem actual_principal_additive_density_candidate(hN:0<N)(hk:0<k)
    (η:ℂ)(θ:Fin 4→ℝ)(n:CoeffIndex N→ℤ)(l:CoeffPoint N)
    {Hc Ec B B' σ d:ℝ}
    (H0:0≤Hc)(H16:Hc≤1/16)(E0:0≤Ec)
    (B0:0≤B)(B'0:0≤B')(σ0:0<σ)(d0:0<d)(d38:d≤3/8)
    (BP:B'≤B*Real.sqrt N)
    (P:actualCompactRadialClearance (actualPhysicalAngleFugacity θ) l (d+8*actualAdditiveDensityRadius N Hc))
    (W:actualLogWeylCenterMargin l (actualAdditiveDensityRadius N Hc))
    (Count:actualRadialRowShellPopulationBound l B')
    (Strip:∀w∈closedBall l (actualAdditiveDensityRadius N Hc),actualPrincipalCartanStrip θ w)
    (Sig:∀i j,actualFourSinOrientedMargin (actualPhysicalAngleFugacity θ) (actualLogChartRatio l (.inl i) (.inr j)) σ)
    (Err:‖actualPrincipalAdditiveResidual k η θ n l‖≤actualAdditiveDensityResidual N Ec)
    {c:ℝ≥0}(c1:c<1)
    (Q:actualUniformAdmittanceInverseFactor k B σ*(2*actualShellChangeSumBudget B 1 d)*Hc≤(c:ℝ))
    (R:actualUniformAdmittanceInverseFactor k B σ*Ec≤(1-(c:ℝ))*Hc):
    ∃y∈closedBall l (actualAdditiveDensityRadius N Hc),
      ActiveOriginalVacuum k (Complex.exp η) (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint y)∧
      actualPrincipalIntegerLabel k η θ y n∧
      ‖y-l‖≤actualUniformAdmittanceInverseFactor k B σ*Ec/((1-(c:ℝ))*((N:ℝ)*Real.sqrt N))∧
      ∀z,actualPrincipalCartanStrip θ z→actualPrincipalIntegerLabel k η θ z n→z=y:=by
  let h:=actualAdditiveDensityRadius N Hc
  let ε:=actualAdditiveDensityResidual N Ec
  let A:=actualPrincipalAdditiveInverseConstant N k B' σ
  let a:=actualUniformAdmittanceInverseFactor k B σ
  let T:=2*actualShellChangeSumBudget B' h d
  let r:=Real.sqrt (N:ℝ)
  let b:=2*actualShellChangeSumBudget B 1 d
  have N0:0<(N:ℝ):=by exact_mod_cast hN
  have r0:0<r:=Real.sqrt_pos_of_pos N0
  have den:0<1-Real.exp (-1):=sub_pos.mpr (by rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (by norm_num))
  have h0:0≤h:=by unfold h actualAdditiveDensityRadius;positivity
  have h16:h≤1/16:=(actual_additive_density_radius_bound hN H0).trans H16
  have ε0:0≤ε:=by unfold ε actualAdditiveDensityResidual;positivity
  have a0:0≤a:=by unfold a actualUniformAdmittanceInverseFactor actualShellAdmittanceSumBudget;positivity
  have T0:0≤T:=by unfold T actualShellChangeSumBudget;positivity
  have AB:A≤a*(N:ℝ):=actual_principal_additive_inverse_density_bound hN k B0 B'0 σ0 BP
  have TB:T≤b*h*r:=by
    have E:=actual_shell_change_population_scale d0 h0 BP
    calc
      _≤2*(h*actualShellChangeSumBudget B 1 d*r):=mul_le_mul_of_nonneg_left E (by norm_num)
      _=_:=by unfold b r;ring
  have Q':A*T≤(c:ℝ):=by
    calc
      _≤(a*(N:ℝ))*(b*h*r):=mul_le_mul AB TB T0 (mul_nonneg a0 N0.le)
      _=a*b*Hc:=by
        change (a*(N:ℝ))*(b*(Hc/((N:ℝ)*r))*r)=a*b*Hc
        field_simp [N0.ne',r0.ne'] <;>ring
      _≤_:=Q
  have E':A*ε≤a*Ec/((N:ℝ)*r):=by
    calc
      _≤(a*(N:ℝ))*ε:=mul_le_mul_of_nonneg_right AB ε0
      _=_:=by
        change (a*(N:ℝ))*(Ec/((N:ℝ)^2*r))=a*Ec/((N:ℝ)*r)
        field_simp [N0.ne',r0.ne'] <;>ring
  have D':A*ε≤(1-(c:ℝ))*h:=by
    calc
      _≤a*Ec/((N:ℝ)*r):=E'
      _≤((1-(c:ℝ))*Hc)/((N:ℝ)*r):=div_le_div_of_nonneg_right R (mul_nonneg N0.le r0.le)
      _=_:=by unfold h actualAdditiveDensityRadius r;ring
  obtain ⟨y,hy,V,L,F,U⟩:=actual_principal_additive_shell_candidate hk η θ n l h0 h16 d0 d38 B'0 σ0 ε0
    P W Count Strip Sig Err c1 Q' D'
  have cp:0<1-(c:ℝ):=sub_pos.mpr (by exact_mod_cast c1)
  refine ⟨y,hy,V,L,?_,U⟩
  calc
    _≤A*ε/(1-(c:ℝ)):=F
    _≤(a*Ec/((N:ℝ)*r))/(1-(c:ℝ)):=div_le_div_of_nonneg_right E' cp.le
    _=_:=by field_simp [N0.ne',r0.ne',cp.ne'] <;>ring

#print axioms actual_principal_additive_inverse_density_bound
#print axioms actual_principal_additive_density_candidate
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
