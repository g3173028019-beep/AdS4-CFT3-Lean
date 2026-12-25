import AdS4CFT3.ThermalHairPolarDynamicSpectralPencil
import AdS4CFT3.ThermalHairPolarDynamicRealHamiltonian

/-!
# Reality of the reduced spectral-pencil reference matrix

At the real reference frequency z=1, every coefficient of the reduced
master system is genuinely real. The same proof applies to all real
z. This uses the true background coefficient derivatives (including
the transformed normal derivative), not an assumed real potential.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Complex ComplexConjugate

def reducedOperator (d s Z p b M:ℝ→ℂ) (γ lam z:ℂ) (r:ℝ) (u:PhaseCell):PhaseCell:=
  reducedRHS d s Z p b M γ lam z r (decode r (d r) (s r) (Z r) (p r) (b r) γ lam 0 u)

theorem real_normal_shift_jet (r d s Z p b γ lam:ℝ):
    conj (normalShiftJet r d s Z p b γ lam)=normalShiftJet r d s Z p b γ lam:=by
  simp only [normalShiftJet,ellJet,lapseJet,redshiftJet,speedJet,scalarGradientJet,ell,
    map_mul,map_add,map_sub,map_div₀,map_pow,map_neg,map_ofNat,Complex.conj_ofReal]

theorem real_shifted_physical_cell (r d s Z p b γ lam z:ℝ) (u:Quad)
    (x:conj u.grav=u.grav) (y:conj u.scalar=u.scalar) (c:conj u.area=u.area) (n:conj u.normal=u.normal):
    ∀i,conj (reducedPhysical r d s Z p b γ lam z u i)=reducedPhysical r d s Z p b γ lam z u i:=by
  let v:=liftQuadFrequency r d s Z p lam z u
  have h:conj v.normal=v.normal:=by
    dsimp [v,liftQuadFrequency]
    simp only [normalFreqShift,ell,map_mul,map_add,map_sub,map_div₀,map_pow,map_neg,map_ofNat,
      Complex.conj_ofReal,n,x]
  exact restore_real_cell r d s Z p b γ lam z v x y c h

theorem reduced_operator_real_basis {R:ℝ} {d s Z p b M:ℝ→ℝ} {γ lam z:ℝ}
    (G:PhysicalJets (lam:=(lam:ℂ)) R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ)
    (S:SmoothBackground R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b))
    {r:ℝ} (hr:R<r) (i j:Fin 4):
    conj (entry (reducedOperator (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) γ lam z r) i j)=
      entry (reducedOperator (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) γ lam z r) i j:=by
  obtain ⟨A,B,C,D,K⟩:=actual_coefficient_reality d s Z p b γ lam 0
  obtain ⟨a,e,c,f,k⟩:=coefficient_differentiable (z:=0) G S hr
  have da:=conjugate_fixed_deriv a A
  have db:=conjugate_fixed_deriv e (by simpa using B)
  have dc:=conjugate_fixed_deriv c C
  have dd:=conjugate_fixed_deriv f D
  have dk:=conjugate_fixed_deriv k K
  have J (n:Fin 4):conj (basisPhase j n)=basisPhase j n:=by
    unfold basisPhase;split_ifs <;> simp
  let u:=decode r (d r) (s r) (Z r) (p r) (b r) γ lam 0 (basisPhase j)
  let w:=reducedPhysical r (d r) (s r) (Z r) (p r) (b r) γ lam z u
  obtain ⟨ux,uy,uc,un⟩:=decode_real_quad r (d r) (s r) (Z r) (p r) (b r) γ lam 0 _ J
  have W:∀i,conj (w i)=w i:=real_shifted_physical_cell r (d r) (s r) (Z r) (p r) (b r) γ lam z u ux uy uc un
  have V:=velocity_real_cell r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam z w W
  obtain ⟨X,Y⟩:=coordinate_velocity_real r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam z w W
  have H:conj (normalFreqShift r (d r) (s r) (Z r) (p r) lam)=
      normalFreqShift r (d r) (s r) (Z r) (p r) lam:=by
    simp only [normalFreqShift,ell,map_mul,map_sub,map_add,map_pow,map_div₀,map_ofNat,Complex.conj_ofReal]
  have ux':conj u.grav=u.grav:=ux
  have uy':conj u.scalar=u.scalar:=uy
  have uc':conj u.area=u.area:=uc
  have un':conj u.normal=u.normal:=un
  let x:=gravVelocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam z w
  let y:=scalarVelocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam z w
  let n:=velocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam z w 4-
    (z:ℂ)^2*(normalShiftJet r (d r) (s r) (Z r) (p r) (b r) γ lam*u.grav+
      normalFreqShift r (d r) (s r) (Z r) (p r) lam*x)
  have X':conj x=x:=X
  have Y':conj y=y:=Y
  have N:conj n=n:=by
    have j:=real_normal_shift_jet r (d r) (s r) (Z r) (p r) (b r) γ lam
    dsimp only [n]
    simp only [map_mul,map_add,map_sub,map_pow,Complex.conj_ofReal,V,j,ux',H,X']
  let A₀:=coeffA (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ lam
  let B₀:=coeffB (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ lam 0
  let C₀:=coeffC (realLift d) (realLift s) (realLift Z) (realLift p) γ lam
  let D₀:=coeffD (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ lam
  let K₀:=coeffK (realLift d) (realLift s) (realLift Z) (realLift p) γ lam
  let gv:=deriv A₀ r*u.area+A₀ r*velocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam z w 2+
    deriv B₀ r*u.scalar+B₀ r*y+deriv C₀ r*u.normal+C₀ r*n
  let sv:=deriv K₀ r*u.normal+K₀ r*n-(deriv D₀ r*u.area+D₀ r*velocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam z w 2)
  have gfix:conj gv=gv:=by
    dsimp only [gv]
    simp only [map_add,map_mul,uc',uy',un',V,Y',N]
    have a:conj (deriv A₀ r)=deriv A₀ r:=da
    have b:conj (deriv B₀ r)=deriv B₀ r:=db
    have c:conj (deriv C₀ r)=deriv C₀ r:=dc
    have a':conj (A₀ r)=A₀ r:=A r
    have b':conj (B₀ r)=B₀ r:=by simpa [B₀] using B r
    have c':conj (C₀ r)=C₀ r:=C r
    rw [a,b,c,a',b',c']
  have sfix:conj sv=sv:=by
    dsimp only [sv]
    simp only [map_add,map_sub,map_mul,un',uc',V,N]
    have d':conj (deriv D₀ r)=deriv D₀ r:=dd
    have k':conj (deriv K₀ r)=deriv K₀ r:=dk
    have d'':conj (D₀ r)=D₀ r:=D r
    have k'':conj (K₀ r)=K₀ r:=K r
    rw [d',k',d'',k'']
  change conj (phasePack x y gv sv i)=phasePack x y gv sv i
  fin_cases i
  · exact X'
  · exact Y'
  · exact gfix
  · exact sfix

#print axioms reduced_operator_real_basis
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
