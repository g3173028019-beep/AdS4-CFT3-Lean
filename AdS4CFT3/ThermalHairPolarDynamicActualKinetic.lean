import AdS4CFT3.ThermalHairPolarDynamicActualBlocks

/-! # Exact extracted kinetic block
The momentum columns of the physical canonical matrix coincide
with the explicit positive two-by-two kinetic expression.
This identifies the actual (not imposed) Schur positivity in
the S-deformed energy argument.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Complex

theorem momentum_column_coordinates {r d s Z p b γ lam z M : ℂ}
    (rn:r≠0) (dn:d≠0) (sn:s≠0) (gn:γ≠0) (ln:lam≠0) (l2:lam+2≠0) (zn:z≠0)
    (tn:total r d s Z p γ lam≠0) (U V : ℂ):
    let u:=decode r d s Z p b γ lam z (phasePack 0 0 U V)
    let w:=restore r d s Z p b γ lam z u
    gravVelocity r d s Z p b M γ lam z w=k11 r d s Z lam*U+k12 r d s Z p lam*V ∧
    scalarVelocity r d s Z p b M γ lam z w=k12 r d s Z p lam*U+k22 r s p γ lam*V:=by
  dsimp only
  let u:=decode r d s Z p b γ lam z (phasePack 0 0 U V)
  have uq:u.grav=0:=rfl
  have uv:u.scalar=0:=rfl
  have dt:=determinant_nonzero (r:=r) (s:=s) (Z:=Z) (p:=p) (b:=b) dn gn ln l2 tn
  have e:=encode_decode r d s Z p b γ lam z dt (phasePack 0 0 U V)
  have gu:gravMomentum r d s Z p b γ lam z u=U:=congrFun e 2
  have sv:scalarMomentum r d s Z p b γ lam u=V:=congrFun e 3
  have m:momentumOnly u=u:=by
    calc
      momentumOnly u = ⟨u.grav,u.scalar,u.area,u.normal⟩ := by rw [uq,uv];rfl
      _=u := by cases u;rfl
  change gravVelocity r d s Z p b M γ lam z (restore r d s Z p b γ lam z u)=_ ∧
    scalarVelocity r d s Z p b M γ lam z (restore r d s Z p b γ lam z u)=_
  have g:=grav_momentum_velocity (b:=b) rn dn sn ln l2 zn tn M u
  have v:=kinetic_second_identity (b:=b) rn dn sn gn ln l2 zn tn M u
  rw [m,gu,sv] at g v
  exact ⟨g,v⟩

variable {d s Z p b mass : ℝ→ℝ} {γ lam z : ℝ}

theorem actual_kinetic_entries (r : ℝ)
    (rn:r≠0) (dn:d r≠0) (sn:s r≠0) (gn:γ≠0) (ln:lam≠0) (l2:lam+2≠0) (zn:z≠0)
    (tn:total r (d r) (s r) (Z r) (p r) γ lam≠0):
    let A:=actualBlocks d s Z p b mass γ lam z r
    A.k11=k11R r (d r) (s r) (Z r) lam ∧
    A.k12=k12R r (d r) (s r) (Z r) (p r) lam ∧
    A.k22=k22R r (s r) (p r) γ lam:=by
  have l02:(lam:ℂ)+2≠0:=by exact_mod_cast l2
  have g (U V : ℂ):=
    momentum_column_coordinates (r:=(r:ℂ)) (d:=(d r:ℂ)) (s:=(s r:ℂ)) (Z:=(Z r:ℂ))
      (p:=(p r:ℂ)) (b:=(b r:ℂ)) (M:=(mass r:ℂ)) (lam:=(lam:ℂ)) (γ:=(γ:ℂ)) (z:=(z:ℂ))
      (Complex.ofReal_ne_zero.mpr rn) (Complex.ofReal_ne_zero.mpr dn) (Complex.ofReal_ne_zero.mpr sn)
      (Complex.ofReal_ne_zero.mpr gn) (Complex.ofReal_ne_zero.mpr ln) l02
      (Complex.ofReal_ne_zero.mpr zn) tn U V
  have e:basisPhase 2=phasePack 0 0 1 0:=by funext i;fin_cases i <;> rfl
  have f:basisPhase 3=phasePack 0 0 0 1:=by funext i;fin_cases i <;> rfl
  have k:=cast_kinetic r (d r) (s r) (Z r) (p r) γ lam
  dsimp only [actualBlocks,realBlocks,entry]
  rw [e,f]
  have x:=congrArg Complex.re (g 1 0).1
  have y:=congrArg Complex.re (g 0 1).1
  have q:=congrArg Complex.re (g 0 1).2
  simp only [mul_one,mul_zero,zero_add,add_zero,k.1,k.2.1,k.2.2,Complex.ofReal_re] at x y q
  exact ⟨x,y,q⟩

theorem actual_kinetic_schur_positive (r : ℝ)
    (rp:0<r) (dp:0<d r) (sp:0<s r) (gp:0<γ) (lp:0<lam)
    (ep:0<ellR r (d r) (s r) (Z r) lam) (zn:z≠0)
    (tn:total r (d r) (s r) (Z r) (p r) γ lam≠0):
    let A:=actualBlocks d s Z p b mass γ lam z r
    0<A.k11 ∧ 0<A.k22-A.k12^2/A.k11:=by
  have l2:0<lam+2:=by linarith
  obtain ⟨a,b',c⟩:=actual_kinetic_entries (mass:=mass) r rp.ne' dp.ne' sp.ne' gp.ne' lp.ne' l2.ne' zn tn
  dsimp only
  rw [a,b',c]
  have h:0<k11R r (d r) (s r) (Z r) lam:=by unfold k11R;positivity
  refine ⟨h,?_⟩
  rw [cross_completed r (d r) (s r) (Z r) (p r) lam dp.ne' sp.ne' lp.ne' l2.ne' ep.ne']
  have e:(-k11R r (d r) (s r) (Z r) lam*momentumShift r (d r) (s r) (Z r) (p r) lam)^2 /
      k11R r (d r) (s r) (Z r) lam=
      k11R r (d r) (s r) (Z r) lam*(momentumShift r (d r) (s r) (Z r) (p r) lam)^2:=by
    field_simp [h.ne'] <;> ring
  rw [e,scalar_square_remainder r (d r) (s r) (Z r) (p r) γ lam rp.ne' dp.ne' sp.ne' gp.ne' lp.ne' l2.ne' ep.ne']
  positivity

#print axioms actual_kinetic_entries
#print axioms actual_kinetic_schur_positive
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
