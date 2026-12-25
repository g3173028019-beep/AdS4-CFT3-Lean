import AdS4CFT3.ThermalHairBaldPolarOvertonePolynomial
import AdS4CFT3.ThermalHairBaldPolarFundamentalAmplitude
import AdS4CFT3.ThermalHairBaldPolarBackward

/-!
# Genuine global master and reconstructed Einstein waves at every even overtone

The previous compact polynomial is evaluated at x=1/r and multiplied
by the exact elementary ingoing amplitude. Direct radial differentiation
gives the canonical momentum, including the derivative of that polynomial.
Its full second-order residual equals A/r² times the Gegenbauer residual,
so each quantized polynomial supplies an actual Einstein solution.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Overtone
open Set Filter Complex
open scoped Topology

def x (r : ℝ):ℂ :=(r:ℂ)⁻¹
def masterField (n : ℕ) (z : ℂ) (r : ℝ) :=amplitude z r*radial n z (x r)
def normalShape (z x a b : ℂ) :=z*x*a-(1-x^2)*b
def masterMomentum (n : ℕ) (z : ℂ) (r : ℝ) :=
  amplitude z r*normalShape z (x r) (radial n z (x r)) (radialD n z (x r))
def overtoneMetric (n : ℕ) (lam z : ℂ) :=reconstruct lam z (masterField n z) (masterMomentum n z)

theorem x_jet {r : ℝ} (rn : (r:ℂ)≠0) : HasDerivAt x (-(x r)^2) r := by
  have j:HasDerivAt (fun t : ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  apply (j.inv rn).congr_deriv;dsimp [x];ring

theorem compose_poly {r : ℝ} (er : 1<r) (n : ℕ) (z : ℂ) :
    HasDerivAt (fun t=>radial n z (x t)) (radialD n z (x r)*(-(x r)^2)) r ∧
    HasDerivAt (fun t=>radialD n z (x t)) (radialDD n z (x r)*(-(x r)^2)) r := by
  obtain ⟨a,b⟩:=complex_jets n z (x r)
  have g:=x_jet (nonzero_radius er)
  constructor
  · simpa only [Function.comp_def,smul_eq_mul,mul_comm] using a.scomp r g
  · simpa only [Function.comp_def,smul_eq_mul,mul_comm] using b.scomp r g

def shapeD (z q F V W : ℂ) :=
  z*((-q^2)*F+q*(V*(-q^2)))-(-(2*q*(-q^2))*V+(1-q^2)*(W*(-q^2)))

theorem normal_residual {r : ℂ} (rn : r≠0) (fnz : f r≠0) (lam z A F V W : ℂ) :
    let q:=r⁻¹
    (z*A/(r*f r))*normalShape z q F V+A*shapeD z q F V W-
      (z^2/f r+lam/r^2)*(A*F)=
       A/r^2*((1-q^2)*W-2*(z+1)*q*V-(lam+z*(z+1))*F) := by
  dsimp [normalShape,shapeD];field_simp [rn,fnz] <;> dsimp [f] <;> ring

theorem quantized_master (n : ℕ) {z lam : ℂ}
    (root : (z+2*n)*(z+2*n+1)+lam=0) : Propagates lam z (masterField n z) (masterMomentum n z) := by
  constructor
  · intro r er;obtain ⟨a,_⟩:=compose_poly er n z
    apply ((amplitude_jet z er).fun_mul a).congr_deriv
    dsimp only [masterMomentum,normalShape,x]
    field_simp [nonzero_radius er,speed_nonzero er] <;> dsimp [f] <;> ring
  · intro r er
    obtain ⟨a,b⟩:=compose_poly er n z;have xx:=x_jet (nonzero_radius er)
    have first:=((xx.fun_mul a).const_mul z)
    have second:=((hasDerivAt_const r (1:ℂ)).fun_sub (xx.fun_pow 2)).fun_mul b
    have sh:HasDerivAt (fun r=>normalShape z (x r) (radial n z (x r)) (radialD n z (x r)))
      (shapeD z (x r) (radial n z (x r)) (radialD n z (x r)) (radialDD n z (x r))) r:=by
      have e:(fun t=>normalShape z (x t) (radial n z (x t)) (radialD n z (x t)))=fun t=>z*(x t*radial n z (x t))-(1-x t^2)*radialD n z (x t):=by funext t;dsimp [normalShape];ring
      rw [e];apply (first.fun_sub second).congr_deriv;dsimp [shapeD];ring
    apply ((amplitude_jet z er).fun_mul sh).congr_deriv
    have Q:=normal_residual (nonzero_radius er) (speed_nonzero er) lam z (amplitude z r)
      (radial n z (x r)) (radialD n z (x r)) (radialDD n z (x r))
    dsimp only at Q
    have g:=Gegenbauer n root (x r)
    change _=0 at g
    rw [show ((r:ℂ)⁻¹)=x r by rfl,g,mul_zero,sub_eq_zero] at Q
    exact Q

theorem true_overtone (n : ℕ) {lam z : ℂ} (ln : lam+2≠0) (zn : z≠0)
    (root : (z+2*n)*(z+2*n+1)+lam=0) (γ : ℂ) (M : ℝ→ℂ) :
    Einstein M γ lam z (overtoneMetric n lam z) :=
  reconstructs_einstein ln zn (quantized_master n root) γ M

theorem master_infinity (n : ℕ) (z : ℂ) :
    Tendsto (masterField n z) atTop (𝓝 1) ∧ Tendsto (masterMomentum n z) atTop (𝓝 0) := by
  have t:Tendsto x atTop (𝓝 0):=Bald.inverse_radius
  obtain ⟨v,p⟩:=complex_jets n z 0
  obtain ⟨v0,p0⟩:=regular_zero n z
  have A:Tendsto (fun r=>radial n z (x r)) atTop (𝓝 1):=by rw [←v0];exact v.continuousAt.tendsto.comp t
  have B:Tendsto (fun r=>radialD n z (x r)) atTop (𝓝 0):=by rw [←p0];exact p.continuousAt.tendsto.comp t
  have N:=(((t.const_mul z).mul A).sub (((tendsto_const_nhds (x:=(1:ℂ))).sub (t.pow 2)).mul B))
  constructor
  · change Tendsto (fun r=>amplitude z r*radial n z (x r)) atTop (𝓝 1)
    simpa using (amplitude_infinity z).mul A
  · change Tendsto (fun r=>amplitude z r*normalShape z (x r) (radial n z (x r)) (radialD n z (x r))) atTop (𝓝 0)
    simpa [normalShape] using (amplitude_infinity z).mul N

#print axioms true_overtone
#print axioms master_infinity
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Overtone
