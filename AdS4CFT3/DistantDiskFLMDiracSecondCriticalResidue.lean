import AdS4CFT3.DistantDiskFLMDiracCriticalSubtraction
import AdS4CFT3.DistantDiskFLMDiracBesselFirstBandFixedSource

/-!
# Second resonant Dirac mass: cubic local pole and universal logarithm

Approach m=3/2 through the already checked first higher band. The
Gamma recursion relates its coefficient to that at m−1. The new
pole is local cubic in momentum; after proportional subtraction the
remaining universal scale logarithm is −p³ log(p/q)/4.
This is the momentum-side resonant subtraction, not a separate proof
of the bulk logarithmic asymptotic at the second half-integer mass.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.DiracBessel

theorem first_band_step {p m : ℝ} (P : 0<p) (M : 1/2<m) (U : m<3/2) :
    standardCoefficient p m= -(p^2/(4*(m-1/2)^2))*standardCoefficient p (m-1) := by
  rw [first_band_gamma_ratio P M U,standard_gamma_ratio P (by linarith only [M]) (by linarith only [U])]
  have N : 0<m-1/2 := by linarith only [M]
  have A:=Gamma_add_one (show 1/2-m≠0 by linarith only [M])
  have B:=Gamma_add_one N.ne'
  rw [show 1/2-m+1=1/2-(m-1) by ring] at A
  rw [show m-1/2+1=1/2+m by ring] at B
  rw [A,B,show 1/2+(m-1)=m-1/2 by ring]
  have C : (2:ℝ)^(-2*(m-1))=4*2^(-2*m) := by
    rw [show -2*(m-1)=2+(-2*m) by ring,rpow_add zero_lt_two]; norm_num
  have D : p^(2*m)=p^2*p^(2*(m-1)) := by
    rw [show 2*m=2+2*(m-1) by ring,rpow_add P,rpow_two]
  rw [C,D]
  have G : Gamma (m-1/2)≠0 := (Gamma_pos_of_pos N).ne'
  rw [show 1/2-m= -(m-1/2) by ring]
  generalize hk : m-1/2=k at *
  field_simp [N.ne',G] <;> ring

theorem second_critical_prefactor_limit {p : ℝ} :
    Tendsto (fun ε:ℝ=> -(p^2/(4*(1-ε)^2))) (𝓝[>] (0:ℝ)) (𝓝 (-(p^2/4))) := by
  have C : ContinuousAt (fun ε:ℝ=> -(p^2/(4*(1-ε)^2))) 0 := by
    fun_prop (disch:=norm_num)
  simpa using C.continuousWithinAt.tendsto (s:=Ioi (0:ℝ))

theorem second_critical_residue {p : ℝ} (P : 0<p) :
    Tendsto (fun ε:ℝ=>ε*standardCoefficient p (3/2-ε)) (𝓝[>] (0:ℝ)) (𝓝 (p^3/8)) := by
  have H:=(second_critical_prefactor_limit (p:=p)).mul (local_pole_residue P)
  rw [show -(p^2/4)*(-p/2)=p^3/8 by ring] at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε E
  rw [first_band_step (m:=3/2-ε) P (by linarith only [E.2]) (by linarith only [E.1])]
  rw [show 3/2-ε-1=1/2-ε by ring,show 3/2-ε-1/2=1-ε by ring]; ring

theorem second_critical_subtraction {p q : ℝ} (P : 0<p) (Q : 0<q) :
    Tendsto (fun ε:ℝ=>standardCoefficient p (3/2-ε)-(p/q)^3*standardCoefficient q (3/2-ε))
      (𝓝[>] (0:ℝ)) (𝓝 (-(p^3/4)*log (p/q))) := by
  have H:=(second_critical_prefactor_limit (p:=p)).mul (momentum_subtraction P Q)
  rw [show -(p^2/4)*(p*log (p/q))= -(p^3/4)*log (p/q) by ring] at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε E
  have M : 1/2<3/2-ε:=by linarith only [E.2]
  have U : 3/2-ε<3/2:=by linarith only [E.1]
  rw [first_band_step P M U,first_band_step Q M U]
  rw [show 3/2-ε-1=1/2-ε by ring,show 3/2-ε-1/2=1-ε by ring]
  have N : 1-ε≠0:=by linarith only [E.2]
  field_simp [Q.ne',N] <;> ring

#print axioms second_critical_residue
#print axioms second_critical_subtraction
end AdS4CFT3.DistantDiskFLM.DiracBessel
