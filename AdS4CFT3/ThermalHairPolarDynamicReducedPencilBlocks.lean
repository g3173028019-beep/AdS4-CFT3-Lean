import AdS4CFT3.ThermalHairPolarDynamicReducedLocalFlow
import AdS4CFT3.ThermalHairPolarDynamicActualKinetic
import AdS4CFT3.ThermalHairPolarDynamicOffaxisPencil

/-!
# Actual spectral-pencil block path and positive spectral weight

The real reference matrix is the actual reduced matrix at z=1.
Its upper-right kinetic block is unchanged by the symmetric shift.
The remaining z²−1 dependence is exactly the computed symmetric
positive weight. Therefore the abstract off-axis energy theorem
is applicable to the original physical polar wave once the endpoint
traces of its imaginary energy are supplied.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Complex ComplexConjugate Filter Set
open scoped Topology

variable {R:ℝ} {d s Z p b M:ℝ→ℝ} {γ lam:ℝ}

def referenceBlocks (d s Z p b M:ℝ→ℝ) (γ lam:ℝ) (r:ℝ):RealBlocks:=
  realBlocks (reducedOperator (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) γ lam 1 r)

def physicalSpectralWeight (d s Z p:ℝ→ℝ) (γ lam:ℝ) (r:ℝ):SpectralWeight:=
  ⟨weight11R r (d r) (s r) (Z r) (p r) γ lam,
   weight12R r (d r) (s r) (Z r) (p r) γ lam,
   weight22R r (s r) γ⟩

theorem physical_spectral_weight_schur (r:ℝ) (rp:0<r) (dp:0<d r) (sp:0<s r)
    (gp:0<γ) (lp:0<lam) (ep:0<ellR r (d r) (s r) (Z r) lam):
    let W:=physicalSpectralWeight d s Z p γ lam r
    0<W.a ∧ 0<W.b-W.c^2/W.a:=by
  have l2:0<lam+2:=by linarith
  have J:0<γ*lam*(p r)^2*r^2+lam+2:=by positivity
  have A:0<weight11R r (d r) (s r) (Z r) (p r) γ lam:=by unfold weight11R;positivity
  refine ⟨A,?_⟩
  dsimp [physicalSpectralWeight]
  have h:weight22R r (s r) γ-(weight12R r (d r) (s r) (Z r) (p r) γ lam)^2/
      weight11R r (d r) (s r) (Z r) (p r) γ lam=
      2*γ*r^2*(lam+2)/(s r*(γ*lam*(p r)^2*r^2+lam+2)):=by
    dsimp [weight11R,weight12R,weight22R]
    field_simp [dp.ne',sp.ne',lp.ne',ep.ne',J.ne'] <;> ring
  rw [h];positivity

theorem reduced_momentum_columns {r d s Z p b M γ lam z:ℂ}
    (rn:r≠0) (dn:d≠0) (sn:s≠0) (gn:γ≠0) (ln:lam≠0) (l2:lam+2≠0) (zn:z≠0)
    (tn:total r d s Z p γ lam≠0) (U V:ℂ):
    let u:=decode r d s Z p b γ lam 0 (phasePack 0 0 U V)
    let w:=reducedPhysical r d s Z p b γ lam z u
    gravVelocity r d s Z p b M γ lam z w=k11 r d s Z lam*U+k12 r d s Z p lam*V ∧
    scalarVelocity r d s Z p b M γ lam z w=k12 r d s Z p lam*U+k22 r s p γ lam*V:=by
  let u:=decode r d s Z p b γ lam 0 (phasePack 0 0 U V)
  have x:u.grav=0:=rfl
  have e:decode r d s Z p b γ lam z (phasePack 0 0 U V)=u:=by
    dsimp only [u,decode,phasePack_zero,phasePack_one,phasePack_two,phasePack_three]
    simp only [mul_zero,sub_zero]
  have h:liftQuadFrequency r d s Z p lam z u=u:=by
    calc
      liftQuadFrequency r d s Z p lam z u=⟨u.grav,u.scalar,u.area,u.normal⟩:=by
        dsimp [liftQuadFrequency];rw [x,mul_zero,add_zero]
      _=u:=by cases u;rfl
  dsimp only
  change gravVelocity r d s Z p b M γ lam z (reducedPhysical r d s Z p b γ lam z u)=_ ∧
    scalarVelocity r d s Z p b M γ lam z (reducedPhysical r d s Z p b γ lam z u)=_
  unfold reducedPhysical
  rw [h]
  have J:=momentum_column_coordinates (b:=b) (M:=M) rn dn sn gn ln l2 zn tn U V
  rw [e] at J
  exact J

theorem reference_kinetic_entries (r:ℝ) (rn:r≠0) (dn:d r≠0) (sn:s r≠0)
    (gn:γ≠0) (ln:lam≠0) (l2:lam+2≠0) (tn:total r (d r) (s r) (Z r) (p r) γ lam≠0):
    let A:=referenceBlocks d s Z p b M γ lam r
    A.k11=k11R r (d r) (s r) (Z r) lam ∧
    A.k12=k12R r (d r) (s r) (Z r) (p r) lam ∧
    A.k22=k22R r (s r) (p r) γ lam:=by
  have l02:(lam:ℂ)+2≠0:=by exact_mod_cast l2
  have h (U V:ℂ):=reduced_momentum_columns (r:=(r:ℂ)) (d:=(d r:ℂ)) (s:=(s r:ℂ)) (Z:=(Z r:ℂ))
    (p:=(p r:ℂ)) (b:=(b r:ℂ)) (M:=(M r:ℂ)) (lam:=(lam:ℂ)) (γ:=(γ:ℂ)) (z:=1)
    (Complex.ofReal_ne_zero.mpr rn) (Complex.ofReal_ne_zero.mpr dn) (Complex.ofReal_ne_zero.mpr sn)
    (Complex.ofReal_ne_zero.mpr gn) (Complex.ofReal_ne_zero.mpr ln) l02 one_ne_zero tn U V
  have e:basisPhase 2=phasePack 0 0 1 0:=by funext i;fin_cases i <;> rfl
  have f:basisPhase 3=phasePack 0 0 0 1:=by funext i;fin_cases i <;> rfl
  have k:=cast_kinetic r (d r) (s r) (Z r) (p r) γ lam
  dsimp only [referenceBlocks,realBlocks,entry]
  rw [e,f]
  have x:=congrArg Complex.re (h 1 0).1
  have y:=congrArg Complex.re (h 0 1).1
  have q:=congrArg Complex.re (h 0 1).2
  simp only [mul_one,mul_zero,zero_add,add_zero,k.1,k.2.1,k.2.2,Complex.ofReal_re] at x y q
  exact ⟨x,y,q⟩

theorem reference_kinetic_positive (r:ℝ) (rp:0<r) (dp:0<d r) (sp:0<s r)
    (gp:0<γ) (lp:0<lam) (ep:0<ellR r (d r) (s r) (Z r) lam)
    (tn:total r (d r) (s r) (Z r) (p r) γ lam≠0):
    let A:=referenceBlocks d s Z p b M γ lam r
    0<A.k11 ∧ 0<A.k22-A.k12^2/A.k11:=by
  have l2:0<lam+2:=by linarith
  obtain ⟨a,c,e⟩:=reference_kinetic_entries (M:=M) (b:=b) r rp.ne' dp.ne' sp.ne' gp.ne' lp.ne' l2.ne' tn
  dsimp only
  rw [a,c,e]
  have A:0<k11R r (d r) (s r) (Z r) lam:=by unfold k11R;positivity
  refine ⟨A,?_⟩
  rw [cross_completed r (d r) (s r) (Z r) (p r) lam dp.ne' sp.ne' lp.ne' l2.ne' ep.ne']
  have h:(-k11R r (d r) (s r) (Z r) lam*momentumShift r (d r) (s r) (Z r) (p r) lam)^2/
      k11R r (d r) (s r) (Z r) lam=
      k11R r (d r) (s r) (Z r) lam*(momentumShift r (d r) (s r) (Z r) (p r) lam)^2:=by field_simp [A.ne']
  rw [h,scalar_square_remainder r (d r) (s r) (Z r) (p r) γ lam rp.ne' dp.ne' sp.ne' gp.ne' lp.ne' l2.ne' ep.ne']
  positivity

#print axioms physical_spectral_weight_schur
#print axioms reference_kinetic_entries
#print axioms reference_kinetic_positive
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
