import AdS4CFT3.DiskThermalEnergy
/-! Ball first-law equality at the actual vacuum hemisphere: Brown–York
energy and the local vacuum modular Hamiltonian kernel are normalized
independently of the RT first variation. The modular kernel is the
standard CFT vacuum-ball input. -/
noncomputable section
namespace AdS4CFT3.DiskThermal
open Real Set MeasureTheory Filter
open scoped Topology

def energySlope (L G:ℝ):ℝ:=L^2/(8*Real.pi*G)
def diskAreaEntropy (L G R m:ℝ):ℝ:=2*Real.pi*L^2/(4*G)*finiteArea (m*R^3)
def modular (R E:ℝ):ℝ:=2*Real.pi*(2*Real.pi*E)*
  (∫r in (0:ℝ)..R,r*(R^2-r^2)/(2*R))

theorem modular_exact {R:ℝ}(hR:0<R)(E:ℝ):
    modular R E=Real.pi^2*E*R^3/2:=by
  have c:Continuous (fun r:ℝ=>r*(R^2-r^2)/(2*R)):=by fun_prop
  have h:IntervalIntegrable (fun r:ℝ=>r*(R^2-r^2)/(2*R)) volume 0 R:=c.continuousOn.intervalIntegrable
  have f:ContinuousOn (fun r:ℝ=>(R^2*r^2/2-r^4/4)/(2*R)) (Icc 0 R):=by fun_prop
  have d(r:ℝ)(hr:r∈Ioo (0:ℝ) R):HasDerivAt (fun r:ℝ=>(R^2*r^2/2-r^4/4)/(2*R)) (r*(R^2-r^2)/(2*R)) r:=by
    convert (((((hasDerivAt_id' r).pow 2).const_mul (R^2)).div_const 2).fun_sub (((hasDerivAt_id' r).pow 4).div_const 4)).div_const (2*R) using 1
    norm_num <;>ring
  unfold modular
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le f d h]
  field_simp [hR.ne'];ring

theorem disk_first_variation (L G R:ℝ):
    HasDerivAt (diskAreaEntropy L G R) (Real.pi*L^2*R^3/(16*G)) 0:=by
  have h:=finiteArea_derivative
  have j:= (hasDerivAt_id' (0:ℝ)).mul_const (R^3)
  have j':HasDerivAt (fun m:ℝ=>m*R^3) (R^3) 0:=by simpa using j
  have hh:HasDerivAt finiteArea (1/8) ((fun m:ℝ=>m*R^3) 0):=by simpa using h
  have C:=hh.comp (0:ℝ) j'
  have C':HasDerivAt (fun m:ℝ=>finiteArea (m*R^3)) (1/8*R^3) 0:=C
  unfold diskAreaEntropy
  convert C'.const_mul (2*Real.pi*L^2/(4*G)) using 1 <;> ring

theorem disk_modular_match {L G R:ℝ}(hR:0<R):
    HasDerivAt (diskAreaEntropy L G R) (modular R (energySlope L G)) 0:=by
  have E:=disk_first_variation L G R
  apply E.congr_deriv
  rw [modular_exact hR]
  unfold energySlope
  field_simp [Real.pi_ne_zero]
  <;>ring

#print axioms modular_exact
#print axioms disk_first_variation
#print axioms disk_modular_match
end AdS4CFT3.DiskThermal
