import AdS4CFT3.TwistedABJMActualAdmittanceSquareRootDensity
/-! # Rank-independent sufficient cubic residual and quadratic radius

As an exact finite-rank application of square-root shell counting,
let h_N=H/N² and ε_N=E/N³. Under fixed positive sine and compact
divisor clearance, the actual whole original residual preconditioner
is O(N). The true derivative variation is O(h_N N). Constants
a_*, b_* independent of N therefore suffice through
  a_* b_* H≤c<1, a_* E≤(1-c)H.
Actual regularity/spacing and physical oriented signs remain explicit.
The theorem realizes a nearby active physical vacuum whenever
the actual finite Bethe residual satisfies that cubic rate, without
any unexplained determinant/inverse condition or full-spectrum claim.
-/
noncomputable section
open scoped Classical NNReal Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Metric Set
variable {m k:ℕ}{τ:ℂ}{Y:Flavors}

def actualDensityCandidateRadius(N:ℕ)(H:ℝ):ℝ:=H/(N:ℝ)^2
def actualDensityCandidateResidual(N:ℕ)(E:ℝ):ℝ:=E/(N:ℝ)^3

theorem actual_density_candidate_radius_bound{N:ℕ}(hN:0<N){H:ℝ}(H0:0≤H):
    actualDensityCandidateRadius N H≤H:=by
  unfold actualDensityCandidateRadius
  have N1:1≤(N:ℝ):=by exact_mod_cast (show 1≤N by omega)
  exact div_le_self H0 (one_le_pow₀ N1)

theorem actual_density_candidate_residual_bound{N:ℕ}(hN:0<N){E:ℝ}(E0:0≤E):
    actualDensityCandidateResidual N E≤E:=by
  unfold actualDensityCandidateResidual
  have N1:1≤(N:ℝ):=by exact_mod_cast (show 1≤N by omega)
  exact div_le_self E0 (one_le_pow₀ N1)

theorem actual_density_candidate_radius_sqrt_bound{N:ℕ}(hN:0<N){H:ℝ}(H0:0≤H):
    actualDensityCandidateRadius N H*Real.sqrt N≤H:=by
  have N1:1≤(N:ℝ):=by exact_mod_cast (show 1≤N by omega)
  have r0:=Real.sqrt_nonneg (N:ℝ)
  have r1:1≤Real.sqrt (N:ℝ):=(Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr
    (by norm_num;exact_mod_cast (show 1≤N by omega))
  have rN:Real.sqrt (N:ℝ)≤(N:ℝ):=by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg N),mul_nonneg r0 (sub_nonneg.mpr r1)]
  have NN:(N:ℝ)≤(N:ℝ)^2:=by nlinarith
  unfold actualDensityCandidateRadius
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (rN.trans NN) H0

theorem actual_admittance_cubic_residual_candidate(hk:0<k)
    (U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)(l:CoeffPoint (m+1))
    {H E B B' σ d:ℝ}
    (H0:0≤H)(H16:H≤1/16)(E0:0≤E)(Ehalf:E≤1/2)
    (B0:0≤B)(B'0:0≤B')(σ0:0<σ)(d0:0<d)(d38:d≤3/8)
    (BP:B'≤B*Real.sqrt (m+1:ℕ))
    (P:actualCompactRadialClearance Y l (d+8*actualDensityCandidateRadius (m+1) H))
    (W:actualLogWeylCenterMargin l (actualDensityCandidateRadius (m+1) H))
    (Count:actualRadialRowShellPopulationBound l B')
    (Sig:∀i j,actualFourSinOrientedMargin Y (actualLogChartRatio l (.inl i) (.inr j)) σ)
    (Err:‖actualLogMultiplicativeResidual k τ Y l‖≤actualDensityCandidateResidual (m+1) E)
    (G:H*((k:ℝ)+2*actualShellSlopeSumBudget B d)≤1)
    {c:ℝ≥0}(c1:c<1)
    (Q:actualUniformAdmittanceInverseFactor k B σ*actualUniformAdmittanceDerivativeFactor k B d*H≤(c:ℝ))
    (R:actualUniformAdmittanceInverseFactor k B σ*E≤(1-(c:ℝ))*H):
    ∃y∈closedBall l (actualDensityCandidateRadius (m+1) H),
      ActiveOriginalVacuum k τ Y (actualExpCartanLogPoint y)∧
      ‖y-l‖≤actualUniformAdmittanceInverseFactor k B σ*E/((1-(c:ℝ))*((m+1:ℕ):ℝ)^2)∧
      ∀z∈closedBall l (actualDensityCandidateRadius (m+1) H),
        solutions k τ Y (lowerTuple (actualExpCartanLogPoint z))
          (upperTuple (actualExpCartanLogPoint z))→z=y:=by
  let N:ℝ:=((m+1:ℕ):ℝ)
  let h:=actualDensityCandidateRadius (m+1) H
  let ε:=actualDensityCandidateResidual (m+1) E
  let a:=actualUniformAdmittanceInverseFactor k B σ
  let b:=actualUniformAdmittanceDerivativeFactor k B d
  let A:=actualChiralAdmittanceResidualConstant (m+1) k B' σ ε
  let K:=2*(1+ε)*h*((k:ℝ)+2*actualShellSlopeSumBudget B' d)^2+2*(1+ε)*actualShellChangeSumBudget B' h d
  have N0:0<N:=by dsimp [N];positivity
  have den:0<1-Real.exp (-1):=sub_pos.mpr (by rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (by norm_num))
  have h0:0≤h:=by unfold h actualDensityCandidateRadius;positivity
  have h16:h≤1/16:=(actual_density_candidate_radius_bound (by omega:0<m+1) H0).trans H16
  have ε0:0≤ε:=by unfold ε actualDensityCandidateResidual;positivity
  have εhalf:ε≤1/2:=(actual_density_candidate_residual_bound (by omega:0<m+1) E0).trans Ehalf
  have ε1:ε<1:=by linarith
  have a0:0≤a:=by unfold a actualUniformAdmittanceInverseFactor actualShellAdmittanceSumBudget;positivity
  have K0:0≤K:=by unfold K actualShellChangeSumBudget;positivity
  have AB:A≤a*N:=actual_admittance_square_root_density_inverse_scale (by omega) k B0 B'0 σ0 εhalf BP
  have KB:K≤b*h*N:=actual_admittance_square_root_density_derivative_scale (by omega) k B0 B'0 d0 h0 ε0 εhalf BP
  have G':h*((k:ℝ)+2*actualShellSlopeSumBudget B' d)≤1:=by
    have F0:0≤(k:ℝ)+2*actualShellSlopeSumBudget B d:=by unfold actualShellSlopeSumBudget;positivity
    calc
      _≤h*((k:ℝ)+2*actualShellSlopeSumBudget B d)*Real.sqrt (m+1:ℕ):=
        actual_admittance_square_root_density_gronwall (by omega) k B0 d0 h0 BP
      _=(h*Real.sqrt (m+1:ℕ))*((k:ℝ)+2*actualShellSlopeSumBudget B d):=by ring
      _≤H*((k:ℝ)+2*actualShellSlopeSumBudget B d):=
        mul_le_mul_of_nonneg_right (actual_density_candidate_radius_sqrt_bound (by omega:0<m+1) H0) F0
      _≤1:=G
  have Q':A*K≤(c:ℝ):=by
    calc
      _≤(a*N)*(b*h*N):=mul_le_mul AB KB K0 (mul_nonneg a0 N0.le)
      _=a*b*H:=by
        change (a*N)*(b*(H/N^2)*N)=a*b*H
        field_simp [N0.ne'] <;> ring
      _≤_:=Q
  have E':A*ε≤(a*E)/N^2:=by
    calc
      _≤(a*N)*ε:=mul_le_mul_of_nonneg_right AB ε0
      _=_:=by
        change (a*N)*(E/N^3)=a*E/N^2
        field_simp [N0.ne'] <;>ring
  have R':A*ε≤(1-(c:ℝ))*h:=by
    calc
      _≤(a*E)/N^2:=E'
      _≤((1-(c:ℝ))*H)/N^2:=div_le_div_of_nonneg_right R (sq_nonneg _)
      _=_:=by unfold h actualDensityCandidateRadius;ring
  obtain ⟨y,hy,V,F,T⟩:=actual_chiral_admittance_shell_candidate hk U ny l h0 h16 d0 d38 σ0 ε0 ε1 B'0
    P W Count Sig Err G' c1 Q' R'
  have cp:0<1-(c:ℝ):=sub_pos.mpr (by exact_mod_cast c1)
  have C:‖y-l‖≤a*E/((1-(c:ℝ))*N^2):=by
    calc
      _≤A*ε/(1-(c:ℝ)):=F
      _≤(a*E/N^2)/(1-(c:ℝ)):=div_le_div_of_nonneg_right E' cp.le
      _=_:=by field_simp [N0.ne',cp.ne'] <;>ring
  exact ⟨y,hy,V,C,T⟩

#print axioms actual_admittance_cubic_residual_candidate
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
