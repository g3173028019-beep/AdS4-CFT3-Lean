import AdS4CFT3.TwistedABJMActualGlobalRadialTransport
/-! A necessary continuum-scale relation for any sequence of ORIGINAL
regular vacua, including genuine mixed/wall sectors, when the actual
cross-near overlap is o(N²). It identifies the two scaled node radial
weighted empirical test moments without positing angle coherence.
The overlap hypothesis is kept explicit; no global pressure or
absolute/signed partition conclusion follows from this alone. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}{z:CoeffPoint N}

def actualGlobalScaledRadialDiscrepancy(z:CoeffPoint N)(f:ℝ→ℝ):ℝ:=
    ((∑i:Fin N,(actualGlobalLowerLogRadius z i/Real.sqrt N)*f (actualGlobalLowerLogRadius z i/Real.sqrt N))-
      (∑j:Fin N,(actualGlobalUpperLogRadius z j/Real.sqrt N)*f (actualGlobalUpperLogRadius z j/Real.sqrt N)))/(N:ℝ)

theorem actual_scaled_radial_discrepancy_eq (h:0<N)(z:CoeffPoint N)(f:ℝ→ℝ):
    actualGlobalScaledRadialDiscrepancy z f=
      actualGlobalRadialDiscrepancy z (fun x=>f (x/Real.sqrt N))/((N:ℝ)*Real.sqrt N):=by
  have p:(0:ℝ)<N:=by exact_mod_cast h
  have s:0<Real.sqrt N:=Real.sqrt_pos_of_pos p
  unfold actualGlobalScaledRadialDiscrepancy actualGlobalRadialDiscrepancy
  have E(x:ℝ):(x/Real.sqrt N)*f (x/Real.sqrt N)=x*f (x/Real.sqrt N)/Real.sqrt N:=by ring
  simp_rw [E]
  rw [←sum_div,←sum_div,←sub_div,div_div,mul_comm (Real.sqrt N) (N:ℝ)]

theorem actual_global_scaled_radial_transport (h:0<N)(T:‖τ‖=1)(U:∀a,‖Y a‖=1)
    (V:OriginalRegularVacuum k τ Y z)(f:ℝ→ℝ){L:ℝ}(L0:0≤L)(H:∀a b:ℝ,|f b-f a|≤L*|b-a|):
    (k:ℝ)*|actualGlobalScaledRadialDiscrepancy z f|≤4*L*actualGlobalRadialOverlap z/(N:ℝ)^2:=by
  have p:(0:ℝ)<N:=by exact_mod_cast h
  have s:0<Real.sqrt N:=Real.sqrt_pos_of_pos p
  have Q:(Real.sqrt N)*((N:ℝ)*Real.sqrt N)=(N:ℝ)^2:=by
    calc _=(N:ℝ)*(Real.sqrt N*Real.sqrt N):=by ring
         _=_:=by rw [Real.mul_self_sqrt p.le];ring
  let g(t:ℝ):ℝ:=f (t/Real.sqrt N)
  have G(a b:ℝ):|g b-g a|≤(L/Real.sqrt N)*|b-a|:=by
    calc
      _≤L*|b/Real.sqrt N-a/Real.sqrt N|:=H _ _
      _=_:=by rw [←sub_div,abs_div,abs_of_pos s];ring
  have E:=actual_global_radial_transport_bound T U V g (div_nonneg L0 s.le) G
  rw [actual_scaled_radial_discrepancy_eq h,abs_div,abs_of_pos (mul_pos p s)]
  change (k:ℝ)*(|actualGlobalRadialDiscrepancy z g|/((N:ℝ)*Real.sqrt N))≤_
  calc
    _=((k:ℝ)*|actualGlobalRadialDiscrepancy z g|)/((N:ℝ)*Real.sqrt N):=by ring
    _≤(4*(L/Real.sqrt N)*actualGlobalRadialOverlap z)/((N:ℝ)*Real.sqrt N):=div_le_div_of_nonneg_right E (mul_pos p s).le
    _=_:=by rw [show 4*(L/Real.sqrt N)*actualGlobalRadialOverlap z=(4*L*actualGlobalRadialOverlap z)/Real.sqrt N by ring,div_div,Q]

theorem actual_scaled_radial_transport_limit (k:ℕ)(hk:0<k)(τ:ℕ→ℂ)(Y:ℕ→Flavors)(z:(N:ℕ)→CoeffPoint N)
    (T:∀N,‖τ N‖=1)(U:∀N a,‖Y N a‖=1)(V:∀N,OriginalRegularVacuum k (τ N) (Y N) (z N))
    (f:ℝ→ℝ){L:ℝ}(L0:0≤L)(H:∀a b:ℝ,|f b-f a|≤L*|b-a|)
    (Overlap:Tendsto (fun N:ℕ=>actualGlobalRadialOverlap (z N)/(N:ℝ)^2) atTop (𝓝 0)):
    Tendsto (fun N:ℕ=>actualGlobalScaledRadialDiscrepancy (z N) f) atTop (𝓝 0):=by
  have K:0<(k:ℝ):=by exact_mod_cast hk
  have E:=Overlap.const_mul (4*L/(k:ℝ))
  rw [mul_zero] at E
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (.of_forall fun _=>abs_nonneg _) _ E
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N h
  have Q:=actual_global_scaled_radial_transport h (T N) (U N) (V N) f L0 H
  change |actualGlobalScaledRadialDiscrepancy (z N) f|≤(4*L/(k:ℝ))*(actualGlobalRadialOverlap (z N)/(N:ℝ)^2)
  calc
    _≤(4*L*actualGlobalRadialOverlap (z N)/(N:ℝ)^2)/(k:ℝ):=(le_div_iff₀ K).mpr (by rw [mul_comm];exact Q)
    _=_:=by ring

#print axioms actual_global_scaled_radial_transport
#print axioms actual_scaled_radial_transport_limit
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
