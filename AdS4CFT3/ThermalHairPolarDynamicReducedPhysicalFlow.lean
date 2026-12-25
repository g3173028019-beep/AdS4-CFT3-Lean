import AdS4CFT3.ThermalHairPolarDynamicSpectralPencil
import AdS4CFT3.ThermalHairPolarDynamicCanonicalFlow
import AdS4CFT3.ThermalHairPolarDynamicConstraintPropagation

/-!
# True finite-hair spectral master phase from the actual radial fields

The frequency-adjusted momentum is constructed from the original
wave's exact scalar normal. Its derivative is computed from physical
Einstein–KG jets. The resulting four-component ODE is precisely the
affine spectral pencil, rather than an auxiliary system with imposed
quadratic spectral dependence.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart

variable {R:ℝ} {d s Z p b M:ℝ→ℂ} {γ lam z:ℂ}

def normalShiftCurve (d s Z p:ℝ→ℂ) (lam:ℂ) (r:ℝ):ℂ:=
  normalFreqShift r (d r) (s r) (Z r) (p r) lam

theorem normal_shift_curve_jet (G:ConstraintGeometry R d s Z p b M γ) {r:ℝ}
    (hr:R<r) (en:ell r (d r) (s r) (Z r) lam≠0):
    HasDerivAt (normalShiftCurve d s Z p lam)
      (normalShiftJet r (d r) (s r) (Z r) (p r) (b r) γ lam) r:=by
  have j:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have jd:=G.lapse r hr;have js:=G.speed r hr;have jZ:=G.redshift r hr
  have jp:=G.gradient r hr
  have E:HasDerivAt (fun t:ℝ=>ell t (d t) (s t) (Z t) lam)
      (ellJet r (d r) (s r) (Z r) (p r) γ lam) r:=by
    unfold ell
    apply (((j.fun_mul jZ).fun_sub (js.const_mul 2)).fun_add (jd.const_mul lam)).congr_deriv
    dsimp [ellJet];ring
  have P:=((jp.fun_mul (j.fun_pow 3)).const_mul 2).fun_div E en
  convert P using 1
  · funext t;dsimp [normalShiftCurve,normalFreqShift];ring
  · dsimp [normalShiftJet];field_simp [en] <;> ring

def reducedCurve (d s Z p:ℝ→ℂ) (lam z:ℂ) (w:ℝ→Cell) (r:ℝ):Quad:=
  let u:=read r (s r) (p r) z (w r)
  ⟨u.grav,u.scalar,u.area,u.normal-z^2*normalShiftCurve d s Z p lam r*u.grav⟩

theorem reduced_curve_restore (G:PhysicalJets (lam:=lam) R d s Z p b γ)
    {w:ℝ→Cell} (W:OnShell R d s Z p b M γ lam z w) (zn:z≠0) {r:ℝ} (hr:R<r):
    reducedPhysical r (d r) (s r) (Z r) (p r) (b r) γ lam z (reducedCurve d s Z p lam z w r)=w r:=by
  have H:=actual_chart_reconstruction G W zn hr
  unfold reducedPhysical
  have e:liftQuadFrequency r (d r) (s r) (Z r) (p r) lam z (reducedCurve d s Z p lam z w r)=
      read r (s r) (p r) z (w r):=by
    dsimp [liftQuadFrequency,reducedCurve,normalShiftCurve,read]
    congr 1 <;> ring
  rw [e]
  exact H

theorem reduced_normal_curve_jet (G:PhysicalJets (lam:=lam) R d s Z p b γ)
    (B:ConstraintGeometry R d s Z p b M γ)
    {w:ℝ→Cell} (W:OnShell R d s Z p b M γ lam z w) (zn:z≠0) {r:ℝ} (hr:R<r)
    (en:ell r (d r) (s r) (Z r) lam≠0):
    HasDerivAt (fun t=>(reducedCurve d s Z p lam z w t).normal)
      (reducedNormalVelocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam z
        (reducedCurve d s Z p lam z w r)) r:=by
  have H:=normal_shift_curve_jet B hr (lam:=lam) en
  have X:=actual_grav_jet G W zn hr
  have P:=W.wave r hr 4
  have E:=reduced_curve_restore G W zn hr
  unfold reducedNormalVelocity
  rw [E]
  have J:=P.fun_sub ((H.fun_mul X).const_mul (z^2))
  convert J using 1 <;> first | (funext t;dsimp [reducedCurve,curve,read];ring) | (dsimp [curve,read,reducedCurve,normalShiftCurve] <;> ring)

def reducedCanonicalCurve (d s Z p b:ℝ→ℂ) (γ lam z:ℂ) (w:ℝ→Cell) (r:ℝ):PhaseCell:=
  encode r (d r) (s r) (Z r) (p r) (b r) γ lam 0 (reducedCurve d s Z p lam z w r)

theorem reduced_curve_is_shifted_phase {w:ℝ→Cell} {r:ℝ}
    (Tn:total r (d r) (s r) (Z r) (p r) γ lam≠0)
    (en:ell r (d r) (s r) (Z r) lam≠0):
    reducedCanonicalCurve d s Z p b γ lam z w r=
      freqAdjustedPhase r (d r) (s r) (Z r) (p r) γ lam z (phaseCurve d s Z p b γ lam z w r):=by
  have e:liftQuadFrequency r (d r) (s r) (Z r) (p r) lam z (reducedCurve d s Z p lam z w r)=
      read r (s r) (p r) z (w r):=by
    dsimp [liftQuadFrequency,reducedCurve,normalShiftCurve,read]
    congr 1 <;> ring
  unfold reducedCanonicalCurve
  rw [←reduced_chart_momentum_exact Tn en]
  rw [e]
  rfl

theorem generic_reduced_encoding_jet (G:PhysicalJets (lam:=lam) R d s Z p b γ)
    (S:SmoothBackground R d s Z p b) {u:ℝ→Quad} {r:ℝ} (hr:R<r) {X Y C N:ℂ}
    (x:HasDerivAt (fun t=>(u t).grav) X r)
    (y:HasDerivAt (fun t=>(u t).scalar) Y r)
    (c:HasDerivAt (fun t=>(u t).area) C r)
    (n:HasDerivAt (fun t=>(u t).normal) N r):
    HasDerivAt (fun t:ℝ=>encode t (d t) (s t) (Z t) (p t) (b t) γ lam 0 (u t))
      (phasePack X Y
        (deriv (coeffA d s Z p b γ lam) r*(u r).area+coeffA d s Z p b γ lam r*C+
          deriv (coeffB d s Z p b γ lam 0) r*(u r).scalar+coeffB d s Z p b γ lam 0 r*Y+
          deriv (coeffC d s Z p γ lam) r*(u r).normal+coeffC d s Z p γ lam r*N)
        (deriv (coeffK d s Z p γ lam) r*(u r).normal+coeffK d s Z p γ lam r*N-
         (deriv (coeffD d s Z p b γ lam) r*(u r).area+coeffD d s Z p b γ lam r*C))) r:=by
  obtain ⟨a,b',c',d',k⟩:=coefficient_differentiable (z:=0) G S hr
  apply hasDerivAt_pi.mpr
  intro i
  have I:i=0 ∨ i=1 ∨ i=2 ∨ i=3:=by fin_cases i <;> simp
  rcases I with rfl|rfl|rfl|rfl
  · exact x
  · exact y
  · simp only [encode,phasePack_two,gravMomentum]
    change HasDerivAt (fun t=>coeffA d s Z p b γ lam t*(u t).area+
      coeffB d s Z p b γ lam 0 t*(u t).scalar+coeffC d s Z p γ lam t*(u t).normal) _ r
    have H:=((a.hasDerivAt.fun_mul c).fun_add (b'.hasDerivAt.fun_mul y)).fun_add (c'.hasDerivAt.fun_mul n)
    apply H.congr_deriv
    ring
  · simp only [encode,phasePack_three,scalarMomentum]
    change HasDerivAt (fun t=>coeffK d s Z p γ lam t*(u t).normal-coeffD d s Z p b γ lam t*(u t).area) _ r
    have H:=(k.hasDerivAt.fun_mul n).fun_sub (d'.hasDerivAt.fun_mul c)
    apply H.congr_deriv
    ring

theorem true_reduced_canonical_flow (G:PhysicalJets (lam:=lam) R d s Z p b γ)
    (B:ConstraintGeometry R d s Z p b M γ) (S:SmoothBackground R d s Z p b)
    {w:ℝ→Cell} (W:OnShell R d s Z p b M γ lam z w) (zn:z≠0) {r:ℝ} (hr:R<r)
    (en:ell r (d r) (s r) (Z r) lam≠0):
    HasDerivAt (reducedCanonicalCurve d s Z p b γ lam z w)
      (reducedRHS d s Z p b M γ lam z r (reducedCurve d s Z p lam z w r)) r:=by
  have J:=reduced_curve_restore G W zn hr
  let u:=reducedCurve d s Z p lam z w
  have X:HasDerivAt (fun t=>(u t).grav) (gravVelocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam z (w r)) r:=
    actual_grav_jet G W zn hr
  have Y:HasDerivAt (fun t=>(u t).scalar) (scalarVelocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam z (w r)) r:=
    actual_scalar_jet G W hr
  have C:HasDerivAt (fun t=>(u t).area) (velocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam z (w r) 2) r:=W.wave r hr 2
  have N:=reduced_normal_curve_jet G B W zn hr en
  unfold reducedRHS
  dsimp only
  rw [J]
  exact generic_reduced_encoding_jet G S hr X Y C N

theorem reduced_phase_spectral_flow (G:PhysicalJets (lam:=lam) R d s Z p b γ)
    (B:ConstraintGeometry R d s Z p b M γ) (S:SmoothBackground R d s Z p b)
    {w:ℝ→Cell} (W:OnShell R d s Z p b M γ lam z w) (zn:z≠0) {r:ℝ} (hr:R<r)
    (dn:d r≠0) (gn:γ≠0) (ln:lam≠0) (l2:lam+2≠0)
    (en:ell r (d r) (s r) (Z r) lam≠0):
    HasDerivAt (reducedCanonicalCurve d s Z p b γ lam z w)
      (reducedRHS d s Z p b M γ lam z r
        (decode r (d r) (s r) (Z r) (p r) (b r) γ lam 0
          (reducedCanonicalCurve d s Z p b γ lam z w r))) r:=by
  have D:=determinant_nonzero (b:=b r) dn gn ln l2 (G.chartTotal r hr)
  unfold reducedCanonicalCurve
  rw [decode_encode _ _ _ _ _ _ _ _ _ D]
  exact true_reduced_canonical_flow G B S W zn hr en

#print axioms reduced_curve_is_shifted_phase
#print axioms true_reduced_canonical_flow
#print axioms reduced_phase_spectral_flow
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
