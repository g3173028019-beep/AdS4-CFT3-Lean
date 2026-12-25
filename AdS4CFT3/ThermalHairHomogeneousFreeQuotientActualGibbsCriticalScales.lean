import AdS4CFT3.ThermalHairHomogeneousFreeQuotientChartThermalCrossSlope
import AdS4CFT3.ThermalHairHomogeneousFreeQuotientActualHessianDetScale

/-! # Exact physical Gibbs response coefficients at source-free hair

The actual canonical Hessian has Hαα=−2N a² p,
H_Sα=a q/(2π R√R) and determinant
D=2GN a² Z/(π vol R⁴), using the true BF source and Hawking
quotients. Maxwell reciprocity fixes the opposite cross entry.
These exact relations give the local physical susceptibilities
without differentiating a truncated near-critical free energy:
  −G_TT=−π vol R⁴ p/(G Z),
  a G_Tj=vol R³ q/(4G√R Z).
The heat stiffness H_SS is solved from the exact determinant,
and a² times the isothermal scalar susceptibility has a finite
nonzero critical limit. No nonzero-mode instability conclusion
is attached to these ordinary static ensemble responses.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter
open scoped Topology

def freeQuotientHeatStiffness (N vol G R Z p q:ℝ):ℝ:=
  -(2*G*N*Z/(Real.pi*vol*R^4)+q^2/(4*Real.pi^2*R^3))/(2*N*p)

theorem actual_free_quotient_heat_stiffness_readout
    (M:RealStaticStateResponse) {N vol G R Z p q a:ℝ}
    (Np:0<N) (vp:0<vol) (gp:0<G) (Rp:0<R) (an:a≠0) (pn:p≠0)
    (sym:M.hSα=M.hαS) (curv:M.hαα= -2*N*a^2*p)
    (cross:M.hSα=a*q/(2*Real.pi*R*Real.sqrt R))
    (det:M.stateDet=2*G*N*a^2*Z/(Real.pi*vol*R^4)):
    M.hSS=freeQuotientHeatStiffness N vol G R Z p q:=by
  have nn:M.hαα≠0:=by
    rw [curv]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Np.ne') (pow_ne_zero 2 an)) pn
  have E:M.hSS=(M.stateDet+M.hSα^2)/M.hαα:=by
    apply (eq_div_iff nn).mpr
    unfold RealStaticStateResponse.stateDet
    rw [←sym]
    ring
  rw [E,det,cross,curv]
  unfold freeQuotientHeatStiffness
  field_simp [Real.pi_ne_zero,vp.ne',Rp.ne',Np.ne',an,pn,(Real.sqrt_pos.mpr Rp).ne']
  rw [show (Real.sqrt R)^2=R from Real.sq_sqrt Rp.le]
  ring

theorem actual_free_quotient_gibbs_scaled_readouts
    (M:RealStaticStateResponse) {N vol G R Z p q a:ℝ}
    (N0:M.N=N) (Np:0<N) (vp:0<vol) (gp:0<G) (Rp:0<R) (an:a≠0) (Zn:Z≠0)
    (sn:M.σ≠0) (αn:M.αa≠0)
    (recip:M.σ*M.ta=M.N*(M.αa*M.jJ-M.αJ*M.ja))
    (curv:M.hαα= -2*N*a^2*p) (cross:M.hSα=a*q/(2*Real.pi*R*Real.sqrt R))
    (det:M.stateDet=2*G*N*a^2*Z/(Real.pi*vol*R^4)):
    -M.gibbsTT= -(Real.pi*vol*R^4*p)/(G*Z)∧
      a*M.gibbsTj=vol*R^3*q/(4*G*Real.sqrt R*Z)∧
      a^2*(-M.gibbsjj/N)=Real.pi*vol*R^4*M.hSS/(2*G*Z):=by
  have Nd: M.N≠0:=by rw [N0];exact Np.ne'
  have Dn:M.stateDet≠0:=by
    rw [det]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) gp.ne') Np.ne')
      (pow_ne_zero 2 an)) Zn) (mul_ne_zero (mul_ne_zero Real.pi_ne_zero vp.ne') (pow_ne_zero 4 Rp.ne'))
  have dn:M.det≠0:=by
    intro d
    apply Dn
    rw [show M.stateDet= -M.N*M.det/(M.σ*M.αa) from M.state_hessian_det sn αn,d,mul_zero,zero_div]
  obtain ⟨TT,Tj,jT,jj⟩:=M.gibbs_inverse_state_readouts sn Nd αn dn recip
  refine ⟨?_,?_,?_⟩
  · rw [TT,curv,det]
    field_simp [Real.pi_ne_zero,vp.ne',gp.ne',Rp.ne',Np.ne',an,Zn] <;> ring
  · rw [Tj,N0,cross,det]
    field_simp [Real.pi_ne_zero,vp.ne',gp.ne',Rp.ne',Np.ne',an,Zn,(Real.sqrt_pos.mpr Rp).ne'] <;> ring
  · rw [jj,N0,det]
    field_simp [Real.pi_ne_zero,vp.ne',gp.ne',Rp.ne',Np.ne',an,Zn] <;> ring

theorem free_quotient_heat_stiffness_bald_value
    {γ vol G B₄ L:ℝ} (gp:0<G) (vp:0<vol) (γp:0<γ) (Bp:0<B₄):
    freeQuotientHeatStiffness (γ*vol/(4*Real.pi*G)) vol G 1
      (2*(B₄-γ*(1+4*L)^2/4)) (-B₄) (γ*(1+4*L))=2*G/(Real.pi*vol):=by
  unfold freeQuotientHeatStiffness
  field_simp [Real.pi_ne_zero,gp.ne',vp.ne',Bp.ne',γp.ne'] <;> ring

#print axioms actual_free_quotient_heat_stiffness_readout
#print axioms actual_free_quotient_gibbs_scaled_readouts
#print axioms free_quotient_heat_stiffness_bald_value
end AdS4CFT3.Scalar.Thermal.Homogeneous
