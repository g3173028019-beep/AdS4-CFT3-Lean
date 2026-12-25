import AdS4CFT3.ThermalHairPolarDynamicReducedPhysicalFlow
import AdS4CFT3.ThermalHairPolarDynamicShiftedSymplectic
import AdS4CFT3.ThermalHairPolarDynamicReducedRealOperator

/-!
# Local first-jet realization of the actual reduced Hamiltonian matrix

No global solution basis is imposed. As for the original canonical
chart, affine physical first jets span every pointwise reduced
phase. Their shifted symplectic bracket has zero derivative by
actual constraint propagation. Thus the affine spectral pencil
is a real Hamiltonian matrix at real reference frequency.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Filter Set Complex
open scoped Topology

variable {R:ℝ} {d s Z p b M:ℝ→ℂ} {γ lam z:ℂ}

theorem local_reduced_curve_restore (G:PhysicalJets (lam:=lam) R d s Z p b γ)
    {w:ℝ→Cell} {r:ℝ} (hr:R<r)
    (D:diagonal r (d r) (s r) (Z r) (p r) (b r) γ lam z (w r)=0) (zn:z≠0):
    reducedPhysical r (d r) (s r) (Z r) (p r) (b r) γ lam z (reducedCurve d s Z p lam z w r)=w r:=by
  have rn:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (G.background.radius.trans hr).ne'
  have sn:=G.background.positiveSpeed r hr
  have tn:=G.chartTotal r hr
  unfold reducedPhysical
  have e:liftQuadFrequency r (d r) (s r) (Z r) (p r) lam z (reducedCurve d s Z p lam z w r)=
      read r (s r) (p r) z (w r):=by
    dsimp [liftQuadFrequency,reducedCurve,normalShiftCurve,read]
    congr 1 <;> ring
  rw [e]
  exact restore_read rn sn zn (d r) (Z r) (p r) (b r) γ lam tn (w r) D

theorem local_reduced_normal_curve_jet (G:PhysicalJets (lam:=lam) R d s Z p b γ)
    (B:ConstraintGeometry R d s Z p b M γ)
    {w:ℝ→Cell} {r:ℝ} (hr:R<r)
    (W:∀i,HasDerivAt (fun t=>w t i) (velocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam z (w r) i) r)
    (D:diagonal r (d r) (s r) (Z r) (p r) (b r) γ lam z (w r)=0) (zn:z≠0)
    (en:ell r (d r) (s r) (Z r) lam≠0):
    HasDerivAt (fun t=>(reducedCurve d s Z p lam z w t).normal)
      (reducedNormalVelocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam z
        (reducedCurve d s Z p lam z w r)) r:=by
  have H:=normal_shift_curve_jet B hr (lam:=lam) en
  have X:=(local_coordinate_jets G hr W).1
  have P:=W 4
  have E:=local_reduced_curve_restore G hr D zn
  unfold reducedNormalVelocity
  rw [E]
  have J:=P.fun_sub ((H.fun_mul X).const_mul (z^2))
  convert J using 1 <;> first | (funext t;dsimp [reducedCurve,curve,read];ring) | (dsimp [curve,read,reducedCurve,normalShiftCurve] <;> ring)

set_option maxHeartbeats 800000 in
theorem reduced_local_canonical_flow (G:PhysicalJets (lam:=lam) R d s Z p b γ)
    (B:ConstraintGeometry R d s Z p b M γ) (S:SmoothBackground R d s Z p b)
    {w:ℝ→Cell} {r:ℝ} (hr:R<r)
    (W:∀i,HasDerivAt (fun t=>w t i) (velocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam z (w r) i) r)
    (D:diagonal r (d r) (s r) (Z r) (p r) (b r) γ lam z (w r)=0) (zn:z≠0)
    (en:ell r (d r) (s r) (Z r) lam≠0):
    HasDerivAt (reducedCanonicalCurve d s Z p b γ lam z w)
      (reducedRHS d s Z p b M γ lam z r (reducedCurve d s Z p lam z w r)) r:=by
  have J:=local_reduced_curve_restore G hr D zn
  let u:=reducedCurve d s Z p lam z w
  have X:HasDerivAt (fun t=>(u t).grav) (gravVelocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam z (w r)) r:=
    (local_coordinate_jets G hr W).1
  have Y:HasDerivAt (fun t=>(u t).scalar) (scalarVelocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam z (w r)) r:=
    (local_coordinate_jets G hr W).2
  have C:HasDerivAt (fun t=>(u t).area) (velocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam z (w r) 2) r:=W 2
  have N:=local_reduced_normal_curve_jet G B hr W D zn en
  unfold reducedRHS
  dsimp only
  rw [J]
  exact generic_reduced_encoding_jet G S hr X Y C N

theorem reduced_local_pair_zero_jet (G:PhysicalJets (lam:=lam) R d s Z p b γ)
    (B:ConstraintGeometry R d s Z p b M γ)
    {w y:ℝ→Cell} {r:ℝ} (hr:R<r) (zn:z≠0)
    (W:∀i,HasDerivAt (fun t=>w t i) (velocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam z (w r) i) r)
    (Y:∀i,HasDerivAt (fun t=>y t i) (velocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam z (y r) i) r)
    (D:diagonal r (d r) (s r) (Z r) (p r) (b r) γ lam z (w r)=0)
    (E:diagonal r (d r) (s r) (Z r) (p r) (b r) γ lam z (y r)=0)
    (en:∀t>R,ell t (d t) (s t) (Z t) lam≠0):
    HasDerivAt (fun t=>standardForm (reducedCanonicalCurve d s Z p b γ lam z w t)
      (reducedCanonicalCurve d s Z p b γ lam z y t)) 0 r:=by
  apply (local_canonical_pair_zero_jet G B hr zn W Y D E).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with t ht
  rw [reduced_curve_is_shifted_phase (G.chartTotal t ht) (en t ht),
       reduced_curve_is_shifted_phase (G.chartTotal t ht) (en t ht),frequency_shift_symplectic]
  rfl

set_option maxHeartbeats 850000 in
theorem actual_reduced_hamiltonian_operator (G:PhysicalJets (lam:=lam) R d s Z p b γ)
    (B:ConstraintGeometry R d s Z p b M γ) (S:SmoothBackground R d s Z p b)
    (gn:γ≠0) (ln:lam≠0) (l2:lam+2≠0) (zn:z≠0) {r:ℝ} (hr:R<r)
    (dn:d r≠0) (en:∀t>R,ell t (d t) (s t) (Z t) lam≠0):
    HamiltonianOperator (reducedOperator d s Z p b M γ lam z r):=by
  intro u v
  have rn:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (G.background.radius.trans hr).ne'
  have sn:=G.background.positiveSpeed r hr
  have tn:=G.chartTotal r hr
  have dt:=determinant_nonzero (b:=b r) dn gn ln l2 tn
  let U:=decode r (d r) (s r) (Z r) (p r) (b r) γ lam 0 u
  let V:=decode r (d r) (s r) (Z r) (p r) (b r) γ lam 0 v
  let w₀:=reducedPhysical r (d r) (s r) (Z r) (p r) (b r) γ lam z U
  let y₀:=reducedPhysical r (d r) (s r) (Z r) (p r) (b r) γ lam z V
  let w:=affinePhysical r w₀ (velocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam z w₀)
  let y:=affinePhysical r y₀ (velocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam z y₀)
  have wr:w r=w₀:=affine_value ..
  have yr:y r=y₀:=affine_value ..
  have W:∀i,HasDerivAt (fun t=>w t i) (velocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam z (w r) i) r:=by
    intro i;rw [wr];exact affine_jet ..
  have Y:∀i,HasDerivAt (fun t=>y t i) (velocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam z (y r) i) r:=by
    intro i;rw [yr];exact affine_jet ..
  have D:diagonal r (d r) (s r) (Z r) (p r) (b r) γ lam z (w r)=0:=by
    rw [wr];exact reduced_physical_constrained rn sn zn tn U
  have E:diagonal r (d r) (s r) (Z r) (p r) (b r) γ lam z (y r)=0:=by
    rw [yr];exact reduced_physical_constrained rn sn zn tn V
  have wu:reducedCurve d s Z p lam z w r=U:=by
    unfold reducedCurve
    rw [wr]
    exact reduced_quad_identity sn zn U
  have yv:reducedCurve d s Z p lam z y r=V:=by
    unfold reducedCurve
    rw [yr]
    exact reduced_quad_identity sn zn V
  have pw:reducedCanonicalCurve d s Z p b γ lam z w r=u:=by
    unfold reducedCanonicalCurve;rw [wu];exact encode_decode _ _ _ _ _ _ _ _ _ dt u
  have py:reducedCanonicalCurve d s Z p b γ lam z y r=v:=by
    unfold reducedCanonicalCurve;rw [yv];exact encode_decode _ _ _ _ _ _ _ _ _ dt v
  have A:=reduced_local_canonical_flow G B S hr W D zn (en r hr)
  have J:=reduced_local_canonical_flow G B S hr Y E zn (en r hr)
  rw [wu] at A;rw [yv] at J
  have C:=standard_form_jet A J
  have H:=reduced_local_pair_zero_jet G B hr zn W Y D E en
  have e:=C.unique H
  rwa [pw,py] at e

#print axioms actual_reduced_hamiltonian_operator
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
