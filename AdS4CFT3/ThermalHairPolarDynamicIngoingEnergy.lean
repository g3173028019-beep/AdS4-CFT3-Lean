import AdS4CFT3.ThermalHairPolarDynamicActualBlocks
import AdS4CFT3.ThermalHairPolarADMFlux

/-!
# Vanishing physical ingoing canonical energy at a growing-mode horizon

The original static-coordinate lapse and shift may be singular; the
geometric master variables are not. Direct substitution of the actual
advanced-coordinate lift yields X,W,C,P as the common ingoing phase
times finite expressions. A vanishing phase (positive growth rate)
therefore makes every canonical component tend to zero when the
physical chart denominator remains nonzero. Both bounded D-arboux
coefficients and any finite symmetric energy shift preserve this.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Filter Set Complex ComplexConjugate
open scoped Topology

def regularQuad (r s p z:ℂ) (a:Advanced):Quad:=
  ⟨r*a.size-(a.lapse+s^2*a.shift)/(2*z),a.matter-r*p*a.size,
    a.size,r^2*(s*a.normal+z*a.matter)⟩

def scaleQuad (h:ℂ) (u:Quad):Quad:=⟨h*u.grav,h*u.scalar,h*u.area,h*u.normal⟩

theorem ingoing_geometric_quad {s z:ℂ} (sn:s≠0) (zn:z≠0) (r p h:ℂ) (a:Advanced):
    read r s p z (stationary r s z h a)=scaleQuad h (regularQuad r s p z a):=by
  dsimp [read,stationary,pack,regularQuad,scaleQuad]
  congr 1 <;> field_simp [sn,zn] <;> ring

theorem encode_scale (r d s Z p b γ lam z h:ℂ) (u:Quad):
    encode r d s Z p b γ lam z (scaleQuad h u)=fun i=>h*encode r d s Z p b γ lam z u i:=by
  funext i;fin_cases i <;> dsimp [encode,phasePack,scaleQuad,gravMomentum,scalarMomentum] <;> ring

structure IngoingDataLimits (R:ℝ) (a:ℝ→Advanced) (A:Advanced):Prop where
  size : Tendsto (fun r=>(a r).size) (𝓝[>]R) (𝓝 A.size)
  matter : Tendsto (fun r=>(a r).matter) (𝓝[>]R) (𝓝 A.matter)
  shift : Tendsto (fun r=>(a r).shift) (𝓝[>]R) (𝓝 A.shift)
  normal : Tendsto (fun r=>(a r).normal) (𝓝[>]R) (𝓝 A.normal)
  lapse : Tendsto (fun r=>(a r).lapse) (𝓝[>]R) (𝓝 A.lapse)

theorem regular_quad_limits {R:ℝ} {s p:ℝ→ℂ} {a:ℝ→Advanced} {A:Advanced} {p₀ z:ℂ}
    (S:Tendsto s (𝓝[>]R) (𝓝 0)) (P:Tendsto p (𝓝[>]R) (𝓝 p₀))
    (B:IngoingDataLimits R a A):
    Tendsto (fun r:ℝ=>(regularQuad r (s r) (p r) z (a r)).grav) (𝓝[>]R)
      (𝓝 ((regularQuad R 0 p₀ z A).grav)) ∧
    Tendsto (fun r:ℝ=>(regularQuad r (s r) (p r) z (a r)).scalar) (𝓝[>]R)
      (𝓝 ((regularQuad R 0 p₀ z A).scalar)) ∧
    Tendsto (fun r:ℝ=>(regularQuad r (s r) (p r) z (a r)).area) (𝓝[>]R)
      (𝓝 A.size) ∧
    Tendsto (fun r:ℝ=>(regularQuad r (s r) (p r) z (a r)).normal) (𝓝[>]R)
      (𝓝 ((regularQuad R 0 p₀ z A).normal)):=by
  have rlim:Tendsto (fun r:ℝ=>(r:ℂ)) (𝓝[>]R) (𝓝 (R:ℂ)):=
    (Complex.continuous_ofReal.tendsto R).mono_left nhdsWithin_le_nhds
  unfold regularQuad
  exact ⟨(rlim.mul B.size).sub ((B.lapse.add ((S.pow 2).mul B.shift)).div_const (2*z)),
    B.matter.sub ((rlim.mul P).mul B.size),B.size,
    (rlim.pow 2).mul ((S.mul B.normal).add (B.matter.const_mul z))⟩

set_option maxHeartbeats 1600000 in
theorem horizon_frame_coeff_limits {R:ℝ} {d s Z p b:ℝ→ℂ} {D k p₀ B γ lam z:ℂ}
    (dz:Tendsto d (𝓝[>]R) (𝓝 D)) (sz:Tendsto s (𝓝[>]R) (𝓝 0))
    (Zz:Tendsto Z (𝓝[>]R) (𝓝 k)) (pz:Tendsto p (𝓝[>]R) (𝓝 p₀))
    (bz:Tendsto b (𝓝[>]R) (𝓝 B)) (tn:total R D 0 k p₀ γ lam≠0):
    Tendsto (fun r:ℝ=>formA r (d r) (s r) (Z r) (p r) (b r) γ lam) (𝓝[>]R)
      (𝓝 (formA R D 0 k p₀ B γ lam)) ∧
    Tendsto (fun r:ℝ=>formB r (d r) (s r) (Z r) (p r) (b r) γ lam z) (𝓝[>]R)
      (𝓝 (formB R D 0 k p₀ B γ lam z)) ∧
    Tendsto (fun r:ℝ=>formC r (d r) (s r) (Z r) (p r) γ lam) (𝓝[>]R)
      (𝓝 (formC R D 0 k p₀ γ lam)) ∧
    Tendsto (fun r:ℝ=>formD r (d r) (s r) (Z r) (p r) (b r) γ lam) (𝓝[>]R)
      (𝓝 (formD R D 0 k p₀ B γ lam)) ∧
    Tendsto (fun r:ℝ=>formK r (d r) (s r) (Z r) (p r) γ lam) (𝓝[>]R)
      (𝓝 (formK R D 0 k p₀ γ lam)):=by
  have h:Tendsto (fun r:ℝ=>(r:ℂ)) (𝓝[>]R) (𝓝 (R:ℂ)):=
    (Complex.continuous_ofReal.tendsto R).mono_left nhdsWithin_le_nhds
  have E:Tendsto (fun r:ℝ=>ell r (d r) (s r) (Z r) lam) (𝓝[>]R)
      (𝓝 (ell R D 0 k lam)):=by
    unfold ell
    exact ((h.mul Zz).sub (sz.const_mul 2)).add (dz.const_mul lam)
  have T:Tendsto (fun r:ℝ=>total r (d r) (s r) (Z r) (p r) γ lam) (𝓝[>]R)
      (𝓝 (total R D 0 k p₀ γ lam)):=by
    unfold total
    have j:=E.add ((((h.pow 2).mul (pz.pow 2)).mul sz).const_mul (2*γ))
    convert j using 1 <;> first | (funext r;ring) | ring
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold formA
    have n1:=(((Zz.mul (pz.pow 2)).mul (h.pow 3)).const_mul (2*γ))
    have n2:=((((bz.mul dz).mul pz).mul (h.pow 3)).const_mul (2*γ))
    have n3:=dz.const_mul lam
    have n4:=dz.const_mul 2
    have n5:=(((pz.pow 2).mul (h.pow 2)).mul sz).const_mul (4*γ)
    have n:= ((dz.const_mul lam).mul ((((n1.sub n2).add n3).add n4).add n5)).div T tn
    convert n using 1 <;> first | (funext r;dsimp only [Pi.div_def];ring) | ring
  · unfold formB
    have a:=(((Zz.mul dz).mul pz).mul h).const_mul lam
    have b:=(((bz.mul (dz.pow 2)).mul h)).const_mul lam
    have c:=((dz.mul pz).mul sz).const_mul (2*lam)
    have e:=(pz.mul (h.pow 2)).const_mul (2*z^2)
    have n:=((h.const_mul (2*γ)).mul (((a.sub b).add c).add e)).div T tn
    convert n using 1 <;> first | (funext r;dsimp only [Pi.div_def];ring) | ring
  · unfold formC
    have n:=((dz.mul pz).const_mul (2*γ*lam)).div T tn
    convert n using 1 <;> first | (funext r;dsimp only [Pi.div_def];ring) | ring
  · unfold formD
    have a:=((Zz.pow 2).mul pz).mul (h.pow 2)
    have b:=(((Zz.mul bz).mul dz).mul (h.pow 2))
    have c:=(((Zz.mul dz).mul pz).mul h).const_mul lam
    have e:=((bz.mul (dz.pow 2)).mul h).const_mul lam
    have f:=(((bz.mul dz).mul h).mul sz).const_mul 2
    have g:=((dz.mul pz).mul sz).const_mul lam
    have i:=((dz.mul pz).mul sz).const_mul 2
    have j:=(pz.mul (sz.pow 2)).const_mul 4
    have n:=(((h.pow 2).const_mul (-2*γ)).mul (((((((a.sub b).add c).sub e).add f).add g).sub i).sub j)).div T tn
    convert n using 1 <;> first | (funext r;dsimp only [Pi.div_def];ring) | ring
  · exact (E.const_mul (2*γ)).div T tn

theorem actual_ingoing_phase_zero {R:ℝ} {d s Z p b phase:ℝ→ℂ} {D k p₀ B γ lam z:ℂ}
    (dz:Tendsto d (𝓝[>]R) (𝓝 D)) (sz:Tendsto s (𝓝[>]R) (𝓝 0))
    (Zz:Tendsto Z (𝓝[>]R) (𝓝 k)) (pz:Tendsto p (𝓝[>]R) (𝓝 p₀))
    (bz:Tendsto b (𝓝[>]R) (𝓝 B)) (tn:total R D 0 k p₀ γ lam≠0)
    (sn:∀ᶠ r in 𝓝[>]R,s r≠0) (zn:z≠0) (P:Tendsto phase (𝓝[>]R) (𝓝 0))
    {a:ℝ→Advanced} {A:Advanced} (J:IngoingDataLimits R a A) {w:ℝ→Cell}
    (W:∀ᶠ r in 𝓝[>]R,w r=stationary r (s r) z (phase r) (a r)):
    ∀i,Tendsto (fun r=>phaseCurve d s Z p b γ lam z w r i) (𝓝[>]R) (𝓝 0):=by
  let u:=fun r:ℝ=>regularQuad r (s r) (p r) z (a r)
  let U:=regularQuad R 0 p₀ z A
  obtain ⟨X,Y,C,N⟩:=regular_quad_limits sz pz J
  obtain ⟨aA,aB,aC,aD,aK⟩:=horizon_frame_coeff_limits (z:=z) dz sz Zz pz bz tn
  have H(i:Fin 4):Tendsto (fun r:ℝ=>encode r (d r) (s r) (Z r) (p r) (b r) γ lam z (u r) i)
      (𝓝[>]R) (𝓝 (encode R D 0 k p₀ B γ lam z U i)):=by
    fin_cases i
    · exact X
    · exact Y
    · exact ((aA.mul C).add (aB.mul Y)).add (aC.mul N)
    · exact (aK.mul N).sub (aD.mul C)
  intro i
  apply (show Tendsto (fun r:ℝ=>phase r*encode r (d r) (s r) (Z r) (p r) (b r) γ lam z (u r) i)
      (𝓝[>]R) (𝓝 0) by simpa using P.mul (H i)).congr'
  filter_upwards [W,sn] with r eq sr
  rw [phaseCurve,eq,encodeCell,ingoing_geometric_quad sr zn,encode_scale]

#print axioms actual_ingoing_phase_zero
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
