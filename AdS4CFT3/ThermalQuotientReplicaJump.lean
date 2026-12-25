import AdS4CFT3.ThermalQuotientThermalPhase
/-! Thermal replica response on the compact quotient. This is the Gibbs
replica relation for the actual cooling path, not a claim that an
arbitrary scale-dependent mixed boundary condition defines a vacuum-ball
replica in a conformal theory. Classical saddle free energies are the
holographic input for the canonical trace. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology BigOperators
noncomputable section
def qGibbsZ {ι:Type*}[Fintype ι](E:ι→ℝ)(β:ℝ):ℝ:=∑i,Real.exp (-(β*E i))
lemma qGibbsZ_pos {ι:Type*}[Fintype ι][Nonempty ι](E:ι→ℝ)(β:ℝ):0<qGibbsZ E β:=Finset.sum_pos (fun _ _=>Real.exp_pos _) Finset.univ_nonempty
theorem canonical_replica_trace {ι:Type*}[Fintype ι][Nonempty ι](E:ι→ℝ)(β n:ℝ):
    (∑i,(Real.exp (-(β*E i))/qGibbsZ E β)^n)=qGibbsZ E (n*β)/(qGibbsZ E β)^n:=by
  change _=(∑i,Real.exp (-((n*β)*E i)))/(qGibbsZ E β)^n
  rw[Finset.sum_div];apply Finset.sum_congr rfl;intro i _
  rw[Real.div_rpow (Real.exp_pos _).le (qGibbsZ_pos E β).le,←Real.exp_mul];congr 2;ring
def qRepCool (e:ℝ):ℝ:=2*e/(1+e)
lemma qRepCool_tau {e:ℝ}(H:0<e):2-qRepCool e=2/(1+e):=by unfold qRepCool;field_simp[show 1+e≠0 by positivity];ring
lemma qRepCool_limit:Tendsto qRepCool (𝓝[>]0) (𝓝[>]0):=by
  apply tendsto_nhdsWithin_iff.mpr;constructor
  · have C:ContinuousAt qRepCool 0:=by unfold qRepCool;fun_prop (disch:=norm_num)
    simpa[qRepCool] using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  · filter_upwards[self_mem_nhdsWithin] with e E;change 0<2*e/(1+e);positivity [show 0<e from E]
def qDeltaRenyi {g γ:ℝ}(G:0≤g)(Y:0<γ)(e:ℝ):ℝ:=2*Real.pi*((1+e)/e)*qThermFree g γ ((qThermAmplitude G Y (qRepCool e))^2)
def qDeltaLogTrace {g γ:ℝ}(G:0≤g)(Y:0<γ)(e:ℝ):ℝ:= -e*qDeltaRenyi G Y e
theorem replica_renyi_slope {g γ:ℝ}(G:0≤g)(Y:0<γ):
    Tendsto (fun e:ℝ=>qDeltaRenyi G Y e/e) (𝓝[>]0) (𝓝 (-8*Real.pi*qThermDrop g γ)):=by
  have E:=(thermal_free_energy_law G Y).comp qRepCool_limit
  have C:ContinuousAt (fun e:ℝ=>8*Real.pi/(1+e)) 0:=by fun_prop (disch:=norm_num)
  have J:Tendsto (fun e:ℝ=>8*Real.pi/(1+e)) (𝓝[>]0) (𝓝 (8*Real.pi)):=by simpa using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have D:8*Real.pi*(-qThermDrop g γ)= -8*Real.pi*qThermDrop g γ:=by ring
  rw[←D];apply (J.mul E).congr';filter_upwards[self_mem_nhdsWithin] with e P
  have H:0<e:=P;change 8*Real.pi/(1+e)*(qThermFree g γ ((qThermAmplitude G Y (qRepCool e))^2)/(qRepCool e)^2)=_
  unfold qDeltaRenyi qRepCool;field_simp[H.ne',show 1+e≠0 by positivity] <;> ring
/-- Twice the quadratic log-moment coefficient, the one-sided capacity
increment. No second derivative of an uncontrolled asymptotic is taken. -/
theorem replica_capacity_jump {g γ:ℝ}(G:0≤g)(Y:0<γ):
    Tendsto (fun e:ℝ=>2*qDeltaLogTrace G Y e/e^2) (𝓝[>]0) (𝓝 (16*Real.pi*qThermDrop g γ)):=by
  have E:=(replica_renyi_slope G Y).const_mul (-2:ℝ);have K:(-2:ℝ)*(-8*Real.pi*qThermDrop g γ)=16*Real.pi*qThermDrop g γ:=by ring
  rw[←K];apply E.congr';filter_upwards[self_mem_nhdsWithin] with e H
  have N:e≠0:=(show 0<e from H).ne';unfold qDeltaLogTrace;field_simp[N] <;> ring
/-- The same capacity increment from the difference of horizon entropy
slopes, using physical T=τ/(4π); T_c=1/(2π). -/
theorem area_capacity_jump {g γ:ℝ}(G:0≤g)(Y:0<γ):
    Tendsto (fun d:ℝ=>(1/(2*Real.pi))*qDeltaEntropy g γ ((qThermAmplitude G Y d)^2)/(-d/(4*Real.pi))) (𝓝[>]0) (𝓝 (16*Real.pi*qThermDrop g γ)):=by
  have E:=(thermal_entropy_law G Y).const_mul (-2:ℝ);have K:(-2:ℝ)*(-8*Real.pi*qThermDrop g γ)=16*Real.pi*qThermDrop g γ:=by ring
  rw[←K];apply E.congr';filter_upwards[self_mem_nhdsWithin] with d H;have N:d≠0:=(show 0<d from H).ne';field_simp[N,Real.pi_ne_zero] <;> ring
#print axioms replica_capacity_jump
#print axioms area_capacity_jump
end
end AdS4CFT3.Scalar.Thermal
