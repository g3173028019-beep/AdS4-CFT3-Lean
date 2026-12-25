import AdS4CFT3.ThermalPacketPartials
import AdS4CFT3.ThermalPacketAsymptotic

/-! The finite-band inverse spherical transform is an actual classical bulk
solution, not just a list of modes solving an ODE. The field equation is
independent of the Plancherel input needed to compute its nonzero norm. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

/-- Zonal Klein–Gordon in u=r_h²/R², with the H²-axis singularity cleared.
For hyperbolic radial coordinate r>0, divide by sinh² r to get the
Laplace–Beltrami expression. -/
def spacetimeKG (s:ℝ)(F:ℝ→ℝ→ℝ→ℂ)(t u r:ℝ):ℂ:=
  (Real.sinh r:ℂ)^2*(u:ℂ)*(1-u)*deriv (deriv (fun v=>F t v r)) u+
  (-(Real.sinh r:ℂ)^2*(1+u)/2)*deriv (fun v=>F t v r) u+
  (-(Real.sinh r:ℂ)^2/(4*(1-u)))*deriv (deriv (fun v=>F v u r)) t+
  ((Real.sinh r:ℂ)^2/4)*deriv (deriv (F t u)) r+
  ((Real.sinh r:ℂ)*(Real.cosh r:ℂ)/4)*deriv (F t u) r+
  (-(Real.sinh r:ℂ)^2*(thermalMass s:ℂ)/(4*u))*F t u r

private def ig (s u r:ℝ):Fin 6→ℂ:=![(Real.sinh r:ℂ)^2*(u:ℂ)*(1-u),-(Real.sinh r:ℂ)^2*(1+u)/2,
  -(Real.sinh r:ℂ)^2/(4*(1-u)),(Real.sinh r:ℂ)^2/4,(Real.sinh r:ℂ)*(Real.cosh r:ℂ)/4,-(Real.sinh r:ℂ)^2*(thermalMass s:ℂ)/(4*u)]
private def jn : Fin 6→ℕ×ℕ×ℕ:=![(0,2,0),(0,1,0),(2,0,0),(0,0,2),(0,0,1),(0,0,0)]
private def entry (s:ℝ)(p:ModePoint)(t u r:ℝ)(i:Fin 6):ℂ:=
  ig s u r i*modal s (jn i).1 (jn i).2.1 (jn i).2.2 p t u r
private lemma entry_zero (s k g t r:ℝ){u:ℝ}(V:u∈Ioo 0 1):
    ∑i:Fin 6,entry s (k,g) t u r i=0:=by
  have U:(u:ℂ)≠0:=Complex.ofReal_ne_zero.mpr V.1.ne'
  have H:1-(u:ℂ)≠0:=by exact_mod_cast (sub_pos.mpr V.2).ne'
  have I0:(imaginaryMode g)^2= -(g:ℂ)^2:=by rw[imaginaryMode,mul_pow,Complex.I_sq];ring
  have P:(u:ℂ)*(1-u)*fieldDuu s k g u-(1+(u:ℂ))/2*fieldDu s k g u+kgPotential s k g u*growField s k g u=0:=by
    unfold fieldDuu;field_simp[U,H] <;> ring
  rw[kgPotential,I0] at P
  have A:=spherical_equation k r
  simp [-Complex.ofReal_sinh,-Complex.ofReal_cosh,-Complex.ofReal_exp,-Complex.ofReal_mul,Fin.sum_univ_succ,entry,jn,ig,modal,timeJet,depthJet,angleJet]
  linear_combination (plWeight k:ℂ)*(Real.exp (g*t):ℂ)*(Real.sinh r:ℂ)^2*sphericalMode k r*P +
    ((plWeight k:ℂ)*(Real.exp (g*t):ℂ)*growField s k g u/4)*A

theorem physical_classical_KG {s κ a b u:ℝ}(S:0<s)(U:s<1)(W:Win s κ a b)(V:u∈Ioo 0 1)(t r:ℝ):
    spacetimeKG s (physicalPacket s κ b) t u r=0:=by
  have J(i:Fin 6):IntegrableOn (fun k=>entry s (label s κ k) t u r i) (Ioo 0 b):=
    (modal_integrable S U V t r (jn i).1 (jn i).2.1 (jn i).2.2).const_mul _
  have Q:(∫k in Ioo (0:ℝ) b,∑i:Fin 6,entry s (label s κ k) t u r i)=0:=by
    have H:=setIntegral_congr_fun (μ:=volume) (s:=Ioo (0:ℝ) b) measurableSet_Ioo (fun k _=>entry_zero s k (bandRate s κ k) t r V)
    simpa only[label,integral_zero] using H
  rw[integral_finsetSum _ (fun i _=>J i)] at Q
  unfold entry at Q;simp_rw[integral_const_mul] at Q
  change ∑i:Fin 6,ig s u r i*summed s κ b (jn i).1 (jn i).2.1 (jn i).2.2 t u r=0 at Q
  obtain ⟨D,D2⟩:=summed_du S U W V t r
  obtain ⟨_,T⟩:=summed_dt (κ:=κ) (b:=b) S U V t r
  obtain ⟨R,R2⟩:=summed_dr (κ:=κ) (b:=b) S U V t r
  rw[spacetimeKG,D2,D,T,R2,R,←summed_field]
  simpa [Fin.sum_univ_succ,ig,jn,add_assoc] using Q

/-- A single physical-space bulk solution of the classical PDE realizes the
sharp unstable growth exponent; no H² L² eigenvector at momentum zero is
postulated. Only the norm conclusions require scalar H² Parseval. -/
theorem unstable_classical_packet {s κ:ℝ}(P:H2RadialPlancherel)(S:0<s)(U:s<1)(K:κ<criticalRobin s):
    ∃b>0,(∀t u r:ℝ,u∈Ioo 0 1→spacetimeKG s (physicalPacket s κ b) t u r=0) ∧
      0<positionNormSq s κ b 0 ∧ Tendsto (fun t:ℝ=>Real.log (positionNormSq s κ b t)/t) atTop (𝓝 (2*bandRate s κ 0)):=by
  have G:=edge_positive S U K;obtain ⟨b,W⟩:=packet_window S U K (half_pos G) (half_lt_self G)
  refine ⟨b,W.2.1,fun t u r V=>physical_classical_KG S U W V t r,?_,physical_sharp_exponent P S U K W⟩
  rw[(physical_parseval P S U W (le_refl 0)).2];exact packSq_pos S U W (le_refl 0)

#print axioms unstable_classical_packet
end
end AdS4CFT3.Scalar.Thermal
