import AdS4CFT3.ThermalHairPolarDynamicHamiltonianBlocks

/-!
# Reality of the actual finite-hair Hamiltonian matrix

On a real background and at real Laplace growth exponent, every
chart coefficient and physical momentum derivative is real in
the complex original-field notation. The extracted kinetic,
drift, and potential blocks therefore define a real canonical
matrix even when the perturbation itself is complex. This closes
the reality premise of the dynamical energy criterion.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Set Filter Complex ComplexConjugate
open scoped Topology

def realLift (f : ℝ→ℝ) (r : ℝ):ℂ:=f r

theorem conjugate_fixed_deriv {f : ℝ→ℂ} {r : ℝ} (D : DifferentiableAt ℝ f r)
    (E : ∀t,conj (f t)=f t):
    conj (deriv f r)=deriv f r:=by
  have J:HasDerivAt (fun t=>conj (f t)) (conj (deriv f r)) r:=by
    exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r D.hasDerivAt
  have Q:HasDerivAt f (conj (deriv f r)) r:=J.congr_of_eventuallyEq
    (Eventually.of_forall fun t=>(E t).symm)
  exact Q.deriv.symm

theorem actual_coefficient_reality (d s Z p b : ℝ→ℝ) (γ lam z : ℝ):
    (∀r,conj (coeffA (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ lam r)=
       coeffA (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ lam r) ∧
    (∀r,conj (coeffB (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ lam z r)=
       coeffB (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ lam z r) ∧
    (∀r,conj (coeffC (realLift d) (realLift s) (realLift Z) (realLift p) γ lam r)=
       coeffC (realLift d) (realLift s) (realLift Z) (realLift p) γ lam r) ∧
    (∀r,conj (coeffD (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ lam r)=
       coeffD (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ lam r) ∧
    (∀r,conj (coeffK (realLift d) (realLift s) (realLift Z) (realLift p) γ lam r)=
       coeffK (realLift d) (realLift s) (realLift Z) (realLift p) γ lam r):=by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    intro r
    simp only [coeffA,coeffB,coeffC,coeffD,coeffK,formA,formB,formC,formD,formK,realLift,total,ell,
      map_mul,map_add,map_div₀,map_neg,map_sub,map_pow,map_ofNat,Complex.conj_ofReal]

/-! The component maps preserve the real subspace, without expanding
the five-cell reconstruction inside every differentiated coefficient. -/
theorem decode_real_quad (r d s Z p b γ lam z : ℝ) (v : PhaseCell)
    (h : ∀i,conj (v i)=v i):
    let u:=decode r d s Z p b γ lam z v
    conj u.grav=u.grav ∧ conj u.scalar=u.scalar ∧ conj u.area=u.area ∧ conj u.normal=u.normal:=by
  dsimp only [decode]
  refine ⟨h 0,h 1,?_,?_⟩
  all_goals
    simp only [determinant,formA,formB,formC,formD,formK,total,ell,
      map_mul,map_add,map_div₀,map_neg,map_sub,map_pow,map_ofNat,Complex.conj_ofReal,h]

theorem restore_real_cell (r d s Z p b γ lam z : ℝ) (u : Quad)
    (g:conj u.grav=u.grav) (v:conj u.scalar=u.scalar) (c:conj u.area=u.area)
    (n:conj u.normal=u.normal) (i : Fin 5):
    conj (restore r d s Z p b γ lam z u i)=restore r d s Z p b γ lam z u i:=by
  fin_cases i
  · change conj (lapseRead r d s Z p b γ lam z u)=lapseRead r d s Z p b γ lam z u
    simp only [lapseRead,hx,hc,hv,hp,total,ell,map_mul,map_add,map_div₀,map_neg,map_sub,
      map_pow,map_ofNat,Complex.conj_ofReal,g,v,c,n]
  · change conj (2*(z:ℂ)*((r:ℂ)*u.area-u.grav)/(s:ℂ))=2*(z:ℂ)*((r:ℂ)*u.area-u.grav)/(s:ℂ)
    simp only [map_mul,map_div₀,map_sub,map_ofNat,Complex.conj_ofReal,g,c]
  · exact c
  · change conj (u.scalar+(r:ℂ)*(p:ℂ)*u.area)=u.scalar+(r:ℂ)*(p:ℂ)*u.area
    simp only [map_add,map_mul,Complex.conj_ofReal,v,c]
  · exact n

theorem velocity_real_cell (r d s Z p b M γ lam z : ℝ) (w : Cell)
    (h:∀i,conj (w i)=w i) (i : Fin 5):
    conj (velocity r d s Z p b M γ lam z w i)=velocity r d s Z p b M γ lam z w i:=by
  have o:conj (offSlope r d s Z p γ lam z w)=offSlope r d s Z p γ lam z w:=by
    simp only [offSlope,map_mul,map_add,map_div₀,map_neg,map_sub,map_pow,map_ofNat,map_one,Complex.conj_ofReal,h]
  let cp:=offSlope r d s Z p γ lam z w
  let a:ℂ:=(z:ℂ)*w 1/s+2*cp+4*(γ:ℂ)*(p:ℂ)*w 3-(Z:ℂ)*w 0/s
  let j:ℂ:=((z:ℂ)*(w 0+2*w 2)-(Z:ℂ)*w 1)/s
  let v:ℂ:=w 4/((r:ℂ)^2*(s:ℂ))
  let n:ℂ:=((z:ℂ)^2*(r:ℂ)^2/s+(d:ℂ)*((lam:ℂ)+(r:ℂ)^2*(M:ℂ))+4*(γ:ℂ)*(r:ℂ)^2*(s:ℂ)*(p:ℂ)^2)*w 3-(r:ℂ)^2*((p:ℂ)*(Z:ℂ)-(d:ℂ)*(b:ℂ))*w 0
  fin_cases i
  · change conj a=a
    simp only [a,cp,map_mul,map_add,map_div₀,map_sub,map_ofNat,Complex.conj_ofReal,h,o]
  · change conj j=j
    simp only [j,map_mul,map_add,map_div₀,map_sub,map_ofNat,Complex.conj_ofReal,h]
  · exact o
  · change conj v=v
    simp only [v,map_mul,map_div₀,map_pow,Complex.conj_ofReal,h]
  · change conj n=n
    simp only [n,map_mul,map_add,map_div₀,map_sub,map_pow,map_ofNat,Complex.conj_ofReal,h]

theorem coordinate_velocity_real (r d s Z p b M γ lam z : ℝ) (w : Cell)
    (h:∀i,conj (w i)=w i):
    conj (gravVelocity r d s Z p b M γ lam z w)=gravVelocity r d s Z p b M γ lam z w ∧
    conj (scalarVelocity r d s Z p b M γ lam z w)=scalarVelocity r d s Z p b M γ lam z w:=by
  have V:=velocity_real_cell r d s Z p b M γ lam z w h
  constructor
  all_goals
    simp only [gravVelocity,scalarVelocity,speedJet,scalarGradientJet,map_mul,map_add,map_div₀,
      map_neg,map_sub,map_pow,map_ofNat,map_one,Complex.conj_ofReal,h,V]

theorem actual_operator_real_basis {R : ℝ} {d s Z p b mass : ℝ→ℝ} {γ lam z : ℝ}
    (G : PhysicalJets (lam:=(lam:ℂ)) R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ)
    (S : SmoothBackground R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b))
    {r : ℝ} (hr : R<r) (i j : Fin 4):
    conj (entry (physicalCanonicalRHS (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b)
      (realLift mass) γ lam z r) i j)=
      entry (physicalCanonicalRHS (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b)
      (realLift mass) γ lam z r) i j:=by
  obtain ⟨A,B,C,D,K⟩:=actual_coefficient_reality d s Z p b γ lam z
  obtain ⟨a,b',c,e,k⟩:=coefficient_differentiable (z:=(z:ℂ)) G S hr
  have da:=conjugate_fixed_deriv a A
  have db:=conjugate_fixed_deriv b' B
  have dc:=conjugate_fixed_deriv c C
  have dd:=conjugate_fixed_deriv e D
  have dk:=conjugate_fixed_deriv k K
  have J (n : Fin 4):conj (basisPhase j n)=basisPhase j n:=by
    unfold basisPhase;split_ifs <;> simp
  let u:=decode r (d r) (s r) (Z r) (p r) (b r) γ lam z (basisPhase j)
  let w:=restore r (d r) (s r) (Z r) (p r) (b r) γ lam z u
  obtain ⟨ug,uv,uc,up⟩:=decode_real_quad r (d r) (s r) (Z r) (p r) (b r) γ lam z _ J
  have W : ∀n,conj (w n)=w n:=restore_real_cell r (d r) (s r) (Z r) (p r) (b r) γ lam z u ug uv uc up
  have V := velocity_real_cell r (d r) (s r) (Z r) (p r) (b r) (mass r) γ lam z w W
  obtain ⟨X,Y⟩:=coordinate_velocity_real r (d r) (s r) (Z r) (p r) (b r) (mass r) γ lam z w W
  let gv:=gravMomentumVelocity (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift mass) γ lam z r w
  let sv:=scalarMomentumVelocity (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift mass) γ lam z r w
  have gfix:conj gv=gv:=by
    change conj (gravMomentumVelocity _ _ _ _ _ _ _ _ _ _ _)=_
    unfold gv gravMomentumVelocity
    dsimp only [read]
    simp only [map_mul,map_add,map_div₀,map_neg,map_sub,map_pow,map_ofNat,Complex.conj_ofReal,
      da,db,dc,A,B,C,realLift,W,V,Y]
  have sfix:conj sv=sv:=by
    unfold sv scalarMomentumVelocity
    dsimp only [read]
    simp only [map_mul,map_add,map_div₀,map_neg,map_sub,map_pow,map_ofNat,Complex.conj_ofReal,
      dd,dk,D,K,realLift,W,V]
  change conj (phasePack (gravVelocity r (d r) (s r) (Z r) (p r) (b r) (mass r) γ lam z w)
    (scalarVelocity r (d r) (s r) (Z r) (p r) (b r) (mass r) γ lam z w) gv sv i)=_
  fin_cases i
  · exact X
  · exact Y
  · exact gfix
  · exact sfix

#print axioms actual_coefficient_reality
#print axioms actual_operator_real_basis
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
