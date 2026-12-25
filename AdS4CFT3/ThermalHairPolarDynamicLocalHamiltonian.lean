import AdS4CFT3.ThermalHairPolarDynamicLocalCanonicalFlow
import AdS4CFT3.ThermalHairPolarDynamicLocalSymplecticJets

/-!
# The actual local canonical flow is an infinitesimal symplectic operator

Every canonical state has a unique original constrained cell.
For arbitrary canonical test vectors choose an affine original
first-jet representative with its actual physical velocity at the
cut. Exact constraint tangency and the off-shell correction give
zero derivative of the canonical bracket for these test paths.
This proves the Hamiltonian matrix identity for all canonical
vectors without assuming globally existing independent wave columns.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Set Filter Complex
open scoped Topology

def affinePhysical (r : ℝ) (w v : Cell) (t : ℝ):Cell:=
  fun i=>w i+((t-r:ℝ):ℂ)*v i

theorem affine_value (r : ℝ) (w v : Cell):affinePhysical r w v r=w:=by
  funext i;simp [affinePhysical]

theorem affine_jet (r : ℝ) (w v : Cell) (i : Fin 5):
    HasDerivAt (fun t=>affinePhysical r w v t i) (v i) r:=by
  have j:HasDerivAt (fun t : ℝ=>((t-r:ℝ):ℂ)) 1 r:=by simpa using ((hasDerivAt_id' r).sub_const r).ofReal_comp
  simpa [affinePhysical] using (j.mul_const (v i)).const_add (w i)

theorem standard_form_jet {a b : ℝ→PhaseCell} {A B : PhaseCell} {r : ℝ}
    (ja : HasDerivAt a A r) (jb : HasDerivAt b B r):
    HasDerivAt (fun t=>standardForm (a t) (b t))
      (standardForm A (b r)+standardForm (a r) B) r:=by
  have h (i : Fin 4):=hasDerivAt_pi.mp ja i
  have j (i : Fin 4):=hasDerivAt_pi.mp jb i
  apply ((((h 0).fun_mul (j 2)).fun_sub ((h 2).fun_mul (j 0))).fun_add
    (((h 1).fun_mul (j 3)).fun_sub ((h 3).fun_mul (j 1)))).congr_deriv
  dsimp [standardForm,alt];ring

def HamiltonianOperator (A : PhaseCell→PhaseCell):Prop:=
  ∀u v,standardForm (A u) v+standardForm u (A v)=0

variable {R : ℝ} {d s Z p b mass : ℝ→ℂ} {γ lam z : ℂ}

set_option maxHeartbeats 650000 in
theorem actual_local_hamiltonian_operator (G : PhysicalJets (lam:=lam) R d s Z p b γ)
    (B : ConstraintGeometry R d s Z p b mass γ) (S : SmoothBackground R d s Z p b)
    (gn : γ≠0) (ln : lam≠0) (l2 : lam+2≠0) (zn : z≠0) {r : ℝ} (hr : R<r) (dn : d r≠0):
    HamiltonianOperator (physicalCanonicalRHS d s Z p b mass γ lam z r):=by
  intro u v
  have rn:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (G.background.radius.trans hr).ne'
  have sn:=G.background.positiveSpeed r hr
  have tn:=G.chartTotal r hr
  have dt:=determinant_nonzero (r:=(r:ℂ)) (s:=s r) (Z:=Z r) (p:=p r) (b:=b r) dn gn ln l2 tn
  let w₀:=decodeCell r (d r) (s r) (Z r) (p r) (b r) γ lam z u
  let y₀:=decodeCell r (d r) (s r) (Z r) (p r) (b r) γ lam z v
  let w:=affinePhysical r w₀ (velocity r (d r) (s r) (Z r) (p r) (b r) (mass r) γ lam z w₀)
  let y:=affinePhysical r y₀ (velocity r (d r) (s r) (Z r) (p r) (b r) (mass r) γ lam z y₀)
  have wr:w r=w₀:=affine_value .. 
  have yr:y r=y₀:=affine_value ..
  have W:∀i,HasDerivAt (fun t=>w t i) (velocity r (d r) (s r) (Z r) (p r) (b r) (mass r) γ lam z (w r) i) r:=by
    intro i;rw [wr];exact affine_jet ..
  have Y:∀i,HasDerivAt (fun t=>y t i) (velocity r (d r) (s r) (Z r) (p r) (b r) (mass r) γ lam z (y r) i) r:=by
    intro i;rw [yr];exact affine_jet ..
  have D:diagonal r (d r) (s r) (Z r) (p r) (b r) γ lam z (w r)=0:=by
    rw [wr];exact decoded_constrained rn sn zn tn u
  have E:diagonal r (d r) (s r) (Z r) (p r) (b r) γ lam z (y r)=0:=by
    rw [yr];exact decoded_constrained rn sn zn tn v
  have wu:phaseCurve d s Z p b γ lam z w r=u:=by
    unfold phaseCurve;rw [wr];exact encoded_decoded_cell sn zn dt u
  have yv:phaseCurve d s Z p b γ lam z y r=v:=by
    unfold phaseCurve;rw [yr];exact encoded_decoded_cell sn zn dt v
  have Ajet:=canonical_local_flow G S hr W D gn ln l2 zn dn
  have Bjet:=canonical_local_flow G S hr Y E gn ln l2 zn dn
  have j:=standard_form_jet Ajet Bjet
  have k:=local_canonical_pair_zero_jet G B hr zn W Y D E
  have Z:HasDerivAt (fun t=>standardForm (phaseCurve d s Z p b γ lam z w t)
      (phaseCurve d s Z p b γ lam z y t)) 0 r:=k
  have eq:=j.unique Z
  rwa [wu,yv] at eq

#print axioms actual_local_hamiltonian_operator
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
