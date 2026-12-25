import AdS4CFT3.HydroElectricRNScalarRicciDerivatives
/-!
# Exact Ricci curvature of the expanding RN scalar representative

Expand ∂ₖΓᵏᵢⱼ−∂ⱼΓᵏᵢₖ+ΓᵏᵢⱼΓˡₖˡ−ΓᵏᵢˡΓˡⱼₖ for all spacetime
indices. The potentially Vaidya-like time dependence in the time-time
component cancels with the physical expansion terms and the RN
thermodynamic scaling identity. No null fluid is present.
-/
noncomputable section
set_option maxHeartbeats 690000
open Real Matrix
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Scalar.Exact
open AdS4CFT3.Graviton

def products (G:I→I→I→ℝ) (i j:I):ℝ:=
    (∑k,G k i j*(∑l,G l k l))-(∑k,∑l,G k i l*G l j k)

def ricci (m n w t r:ℝ) (i j:I):ℝ:=
    divG m n w t r i j-traceDerivative m n w t r i j+
    products (localG m n w t r) i j

def warpedRicci (r a w B P Z T:ℝ) (i j:I):ℝ:=
    if i=1 ∧ j=1 then B*Z/2-2*w^2+P*w+(B*P-T)/r else
    if pair i j 0 1 then -Z/2-(P+2*w)/r else
    if planar i j then -a^2*(B+r*P+4*w*r) else 0

theorem ricci_algebra {r:ℝ} (rp:0<r) (a w B P Z T:ℝ) (i j:I):
    divValue r a w B P Z i j-(if i=0 ∧ j=0 then -2/r^2 else 0)+
      products (symbol r a w B P T) i j=warpedRicci r a w B P Z T i j := by
  fin_cases i <;>fin_cases j <;>
    norm_num [divValue,products,symbol,warpedRicci,pair,planar,Fin.sum_univ_four] <;>
    field_simp [rp.ne'] <;>ring

theorem from_coordinate_connection {r:ℝ} (rp:0<r) (m n w t:ℝ) (i j:I):
    let M:=mass m w t;let N:=charge n w t
    ricci m n w t r i j=warpedRicci r (scale w t) w (black m n w t r)
      (lapseR M N r-2*w) (Q M N r) (w*chargeScale M N r) i j := by
  dsimp only;unfold ricci;rw [actual_symbol_divergence rp,actual_trace_derivative rp]
  exact ricci_algebra rp .. 

def equilibriumRicci (B S E:ℝ) (i j:I):ℝ:=
    if i=1 ∧ j=1 then B*(3+E^2/4) else if pair i j 0 1 then -(3+E^2/4)
    else if planar i j then S^2*(-3+E^2/4) else 0

theorem rho_curvature {r:ℝ} (rp:0<r) (m n:ℝ):
    Q m n r/2+lapseR m n r/r=3+(n/r^2)^2/4 ∧
    lapse m n r+r*lapseR m n r= r^2*(3-(n/r^2)^2/4) := by
  unfold Q lapseR lapse;constructor <;>field_simp [rp.ne'] <;>ring

theorem expansion_cancels {r:ℝ} (rp:0<r) (m n w a:ℝ) (i j:I):
    let B:=lapse m n r-2*w*r
    warpedRicci r a w B (lapseR m n r-2*w) (Q m n r) (w*chargeScale m n r) i j=
      equilibriumRicci B (a*r) (n/r^2) i j := by
  obtain ⟨E,S⟩:=rho_curvature rp m n
  have C:=scaling_cancellation rp.ne' m n
  dsimp only;unfold warpedRicci equilibriumRicci
  split_ifs
  · calc _=(lapse m n r-2*w*r)*(Q m n r/2+lapseR m n r/r):=by rw [←C];field_simp [rp.ne'];ring
         _=_:=by rw [E]
  · linear_combination (norm:=ring) -E
  · calc _= -a^2*(lapse m n r+r*lapseR m n r):=by ring
         _=_:=by rw [S];ring
  · rfl

/-- Complete non-perturbative, arbitrary-Hubble-rate Ricci tensor of
the coordinate-transformed solution, including every off-diagonal row. -/
theorem on_shell_curvature {r:ℝ} (rp:0<r) (m n w t:ℝ) (i j:I):
    ricci m n w t r i j=equilibriumRicci (black m n w t r)
      (scale w t*r) (charge n w t/r^2) i j := by
  rw [from_coordinate_connection rp];exact expansion_cancels rp .. 

end AdS4CFT3.Planar.Hydro.FluidGravity.Scalar.Exact
