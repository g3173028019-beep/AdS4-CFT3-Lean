import AdS4CFT3.ThermalHairPolarDynamicReducedPencilBlocks

/-!
# The actual finite-hair off-axis polar growing-mode criterion

Combining the real reference Hamiltonian, the affine spectral-pencil
calculation, and the on-shell derivative establishes the precise
PencilPath of every physical mode. A nonreal z² then contradicts
zero imaginary boundary flux whenever the background's exterior
chart is positive. The remaining boundary premise is addressed by
the original ingoing phase and the explicit BF end theorem, rather
than by assuming that all finite-hair spectra are stable.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Complex ComplexConjugate Filter Set
open scoped Topology

variable {R:ℝ} {d s Z p b M:ℝ→ℝ} {γ lam:ℝ} {z:ℂ}

def actualReducedPhase (d s Z p b:ℝ→ℝ) (γ lam:ℝ) (z:ℂ) (w:ℝ→Cell) (r:ℝ):Canonical:=
  canonicalRead (reducedCanonicalCurve (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ lam z w r)

theorem actual_reduced_pencil_path
    (G:PhysicalJets (lam:=(lam:ℂ)) R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ)
    (B:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) γ)
    (S:SmoothBackground R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b))
    {w:ℝ→Cell} (W:OnShell R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) γ lam z w)
    (gn:γ≠0) (ln:lam≠0) (l2:lam+2≠0) (zn:z≠0)
    (dn:∀r>R,d r≠0) (en:∀r>R,ell r (d r) (s r) (Z r) lam≠0):
    PencilPath R (referenceBlocks d s Z p b M γ lam) (physicalSpectralWeight d s Z p γ lam)
      (z^2-1) (actualReducedPhase d s Z p b γ lam z w):=by
  have g0:(γ:ℂ)≠0:=Complex.ofReal_ne_zero.mpr gn
  have l0:(lam:ℂ)≠0:=Complex.ofReal_ne_zero.mpr ln
  have l02:(lam:ℂ)+2≠0:=by exact_mod_cast l2
  let U:=reducedCanonicalCurve (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ lam z w
  let A:=fun t r=>reducedOperator (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) γ lam t r
  have J (r:ℝ) (hr:R<r):HasDerivAt U (A z r (U r)) r:=
    reduced_phase_spectral_flow G B S W zn hr (Complex.ofReal_ne_zero.mpr (dn r hr)) g0 l0 l02 (en r hr)
  have E (r:ℝ) (hr:R<r):
      canonicalRead (A z r (U r))=
        spectralVelocity (referenceBlocks d s Z p b M γ lam r) (physicalSpectralWeight d s Z p γ lam r)
          (z^2-1) (canonicalRead (U r)):=by
    let u:=decode r (d r) (s r) (Z r) (p r) (b r) γ lam 0 (U r)
    have H:=actual_reduced_hamiltonian_operator (z:=(1:ℂ)) G B S g0 l0 l02 one_ne_zero hr
      (Complex.ofReal_ne_zero.mpr (dn r hr)) en
    have R₁:=real_block_readout H (reduced_operator_real_basis (z:=1) G S hr) (U r)
    have eq1:canonicalRead (A 1 r (U r))=canonicalVelocity (referenceBlocks d s Z p b M γ lam r) (canonicalRead (U r)):=R₁
    have h:=reduced_rhs_spectral_difference (z:=z) (t:=1)
      (d:=realLift d) (s:=realLift s) (Z:=realLift Z) (p:=realLift p) (b:=realLift b) (mass:=realLift M)
      (G.background.radius.trans hr).ne'
      (G.background.positiveSpeed r hr) zn one_ne_zero (G.chartTotal r hr) (en r hr) u
    obtain ⟨x,y,a,c⟩:=h
    have ux:u.grav=U r 0:=rfl
    have uy:u.scalar=U r 1:=rfl
    have xe:A z r (U r) 0=A 1 r (U r) 0:=x
    have ye:A z r (U r) 1=A 1 r (U r) 1:=y
    have ae:A z r (U r) 2-A 1 r (U r) 2=(z^2-(1:ℂ)^2)*
        (weight11 r (d r) (s r) (Z r) (p r) γ lam*u.grav+
         weight12 r (d r) (s r) (Z r) (p r) γ lam*u.scalar):=a
    have ce:A z r (U r) 3-A 1 r (U r) 3=(z^2-(1:ℂ)^2)*
        (weight12 r (d r) (s r) (Z r) (p r) γ lam*u.grav+weight22 r (s r) γ*u.scalar):=c
    obtain ⟨a₁,c₁,b₁⟩:=weight_cast r (d r) (s r) (Z r) (p r) γ lam
    have p₀:=congrArg Canonical.p eq1
    have q₀:=congrArg Canonical.q eq1
    have x₀:=congrArg Canonical.x eq1
    have y₀:=congrArg Canonical.y eq1
    dsimp only [canonicalRead] at p₀ q₀ x₀ y₀
    dsimp only [canonicalRead,spectralVelocity,physicalSpectralWeight]
    rw [xe,ye,x₀,y₀]
    have pp:A z r (U r) 2=(canonicalVelocity (referenceBlocks d s Z p b M γ lam r) (canonicalRead (U r))).p+
      (z^2-1)*((weight11R r (d r) (s r) (Z r) (p r) γ lam:ℂ)*U r 0+
        (weight12R r (d r) (s r) (Z r) (p r) γ lam:ℂ)*U r 1):=by
      rw [a₁,c₁,ux,uy,one_pow,p₀] at ae
      dsimp only [canonicalRead]
      linear_combination ae
    have qq:A z r (U r) 3=(canonicalVelocity (referenceBlocks d s Z p b M γ lam r) (canonicalRead (U r))).q+
      (z^2-1)*((weight12R r (d r) (s r) (Z r) (p r) γ lam:ℂ)*U r 0+
        (weight22R r (s r) γ:ℂ)*U r 1):=by
      rw [c₁,b₁,ux,uy,one_pow,q₀] at ce
      dsimp only [canonicalRead]
      linear_combination ce
    rw [pp,qq] <;> rfl
  constructor
  · intro r hr
    have e:=congrArg Canonical.x (E r hr)
    change HasDerivAt (fun t=>(canonicalRead (U t)).x)
      (spectralVelocity (referenceBlocks d s Z p b M γ lam r) (physicalSpectralWeight d s Z p γ lam r) (z^2-1) (canonicalRead (U r))).x r
    rw [←e]
    exact hasDerivAt_pi.mp (J r hr) 0
  · intro r hr
    have e:=congrArg Canonical.y (E r hr)
    change HasDerivAt (fun t=>(canonicalRead (U t)).y)
      (spectralVelocity (referenceBlocks d s Z p b M γ lam r) (physicalSpectralWeight d s Z p γ lam r) (z^2-1) (canonicalRead (U r))).y r
    rw [←e]
    exact hasDerivAt_pi.mp (J r hr) 1
  · intro r hr
    have e:=congrArg Canonical.p (E r hr)
    change HasDerivAt (fun t=>(canonicalRead (U t)).p)
      (spectralVelocity (referenceBlocks d s Z p b M γ lam r) (physicalSpectralWeight d s Z p γ lam r) (z^2-1) (canonicalRead (U r))).p r
    rw [←e]
    exact hasDerivAt_pi.mp (J r hr) 2
  · intro r hr
    have e:=congrArg Canonical.q (E r hr)
    change HasDerivAt (fun t=>(canonicalRead (U t)).q)
      (spectralVelocity (referenceBlocks d s Z p b M γ lam r) (physicalSpectralWeight d s Z p γ lam r) (z^2-1) (canonicalRead (U r))).q r
    rw [←e]
    exact hasDerivAt_pi.mp (J r hr) 3

theorem actual_offaxis_nonzero_growth_exclusion
    (G:PhysicalJets (lam:=(lam:ℂ)) R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ)
    (B:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) γ)
    (S:SmoothBackground R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b))
    {w:ℝ→Cell} (W:OnShell R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) γ lam z w)
    (gp:0<γ) (lp:0<lam) (zr:0<z.re) (zi:z.im≠0)
    (dp:∀r>R,0<d r) (sp:∀r>R,0<s r) (ep:∀r>R,0<ellR r (d r) (s r) (Z r) lam)
    (ir:Tendsto (fun r=>imaginaryEnergy (actualReducedPhase d s Z p b γ lam z w r)) (𝓝[>]R) (𝓝 0))
    (uv:Tendsto (fun r=>imaginaryEnergy (actualReducedPhase d s Z p b γ lam z w r)) atTop (𝓝 0)):
    ∀r>R,w r=0:=by
  have l2:0<lam+2:=by linarith
  have zn:z≠0:=by intro e;rw [e,Complex.zero_re] at zr;exact (lt_irrefl 0 zr)
  have en (r:ℝ) (hr:R<r):ell r (d r) (s r) (Z r) lam≠0:=by
    have c:ell r (d r) (s r) (Z r) lam=(ellR r (d r) (s r) (Z r) lam:ℂ):=by
      dsimp [ell,ellR];push_cast;rfl
    rw [c];exact Complex.ofReal_ne_zero.mpr (ep r hr).ne'
  have P:=actual_reduced_pencil_path G B S W gp.ne' lp.ne' l2.ne' zn (fun r h=>(dp r h).ne') en
  have wt (r:ℝ) (hr:R<r):=physical_spectral_weight_schur (p:=p) (γ:=γ) (lam:=lam) r (G.background.radius.trans hr)
    (dp r hr) (sp r hr) gp lp (ep r hr)
  have K (r:ℝ) (hr:R<r):=reference_kinetic_positive (M:=M) (b:=b) r (G.background.radius.trans hr)
    (dp r hr) (sp r hr) gp lp (ep r hr) (G.chartTotal r hr)
  intro r hr
  obtain ⟨x,y,p',q'⟩:=pencil_offaxis_exclusion P (squared_growth_offaxis zr zi) wt K ir uv r hr
  let U:=reducedCanonicalCurve (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ lam z w r
  have e:U=0:=by
    funext i;fin_cases i
    · exact x
    · exact y
    · exact p'
    · exact q'
  let u:=reducedCurve (realLift d) (realLift s) (realLift Z) (realLift p) lam z w r
  have dt:=determinant_nonzero (b:=(b r:ℂ)) (Complex.ofReal_ne_zero.mpr (dp r hr).ne')
    (Complex.ofReal_ne_zero.mpr gp.ne') (Complex.ofReal_ne_zero.mpr lp.ne')
    (show (lam:ℂ)+2≠0 by exact_mod_cast l2.ne') (G.chartTotal r hr)
  have a:decode r (d r) (s r) (Z r) (p r) (b r) γ lam 0 U=u:=decode_encode _ _ _ _ _ _ _ _ _ dt u
  rw [e] at a
  have u0:u=⟨0,0,0,0⟩:=by
    rw [←a]
    dsimp [decode]
    simp
  have j:=reduced_curve_restore G W zn hr
  change reducedPhysical r (d r) (s r) (Z r) (p r) (b r) γ lam z u=w r at j
  rw [u0] at j
  rw [←j]
  funext i;fin_cases i <;> dsimp [reducedPhysical,liftQuadFrequency,restore,lapseRead,pack] <;> simp

#print axioms actual_reduced_pencil_path
#print axioms actual_offaxis_nonzero_growth_exclusion
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
