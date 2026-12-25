import AdS4CFT3.ThermalHairPolarAdjointCurrent

/-!
# Exactly one nonredundant polar constraint at every nonexceptional frequency

The shift coefficient alone may vanish at imaginary frequency, even though the
full constraint hyperplane never disappears. If all five components vanished,
its scalar momentum slot would imply γφ′=0. The H and J slots would then
force the C slot to equal −2zSD(λ+2), strictly nonzero. This also covers
negative γ, zero local scalar slope and the static problem separately.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Hamilton

theorem covector_nonzero {r d s Z lam : ℝ} (rp : 0<r) (dp : 0<d) (sp : 0<s)
    (ep : 0<Z) (lp : 0<lam) (p V γ : ℝ) (z : ℂ) :
    covector r d s Z p V γ lam z≠0 := by
  intro h
  have H:=congrFun h 0;have J:=congrFun h 1;have C:=congrFun h 2;have P:=congrFun h 4
  dsimp [covector,row0,row1,row2,row4] at H J C P
  have rn:=Complex.ofReal_ne_zero.mpr rp.ne'
  have dn:=Complex.ofReal_ne_zero.mpr dp.ne'
  have sn:=Complex.ofReal_ne_zero.mpr sp.ne'
  have en:=Complex.ofReal_ne_zero.mpr ep.ne'
  have ln:=Complex.ofReal_ne_zero.mpr lp.ne'
  have ls:(lam:ℂ)+2≠0:=by exact_mod_cast (show lam+2≠0 by linarith)
  by_cases zero:z=0
  · subst z;exact (by simpa [sn,dn,en,ln] using J : False)
  have h0 : ((r:ℂ)*(Z:ℂ)+(lam:ℂ)*(d:ℂ)+(-2)*(s:ℂ))+
      2*(γ:ℂ)*((r:ℂ)*(r:ℂ))*((p:ℂ)*(p:ℂ))*(s:ℂ)=0 :=
    (mul_eq_zero.mp H).resolve_left (mul_ne_zero zero sn)
  have j0 : (lam:ℂ)*(d:ℂ)*(Z:ℂ)/2+2*(r:ℂ)*(z*z)=0:=(mul_eq_zero.mp J).resolve_left sn
  have c0:= (mul_eq_zero.mp C).resolve_left zero
  have hgp:(γ:ℂ)*(p:ℂ)=0:=by
    by_cases g:(γ:ℂ)=0
    · simp [g]
    by_contra b
    have pn:(p:ℂ)≠0:=by intro w;simp [w] at b
    exact (by simp [g,zero,sn,pn] at P : False)
  have first:(r:ℂ)*(Z:ℂ)+(lam:ℂ)*(d:ℂ)-2*(s:ℂ)=0:=by
    linear_combination h0-2*(r:ℂ)^2*(p:ℂ)*(s:ℂ)*hgp
  have impossible : 2*(s:ℂ)*(d:ℂ)*((lam:ℂ)+2)=0:=by
    linear_combination (r:ℂ)*(Z:ℂ)*first-2*(r:ℂ)*j0-c0
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) sn) dn) ls) impossible

def initialForm (b : Vec) : Vec→ₗ[ℂ]ℂ where
  toFun := contracted b
  map_add' x y:=by dsimp [contracted];ring
  map_smul' c w:=by dsimp [contracted];ring

theorem initialForm_surjective {b : Vec} (h : b≠0) : Function.Surjective (initialForm b) := by
  obtain ⟨i,w⟩ : ∃i,b i≠0 := by
    by_contra! h0
    exact h (funext h0)
  intro c
  refine ⟨Pi.single i (c/(b i)),?_⟩
  fin_cases i <;> simp_all [initialForm,contracted,Pi.single_apply] <;> field_simp

theorem four_polar_initial_amplitudes {r d s Z lam : ℝ} (rp : 0<r) (dp : 0<d) (sp : 0<s)
    (ep : 0<Z) (lp : 0<lam) (p V γ : ℝ) (z : ℂ) :
    Module.finrank ℂ (LinearMap.ker (initialForm (covector r d s Z p V γ lam z)))=4 := by
  let A:=initialForm (covector r d s Z p V γ lam z)
  have h:=A.finrank_range_add_finrank_ker
  have onto:=initialForm_surjective (covector_nonzero rp dp sp ep lp p V γ z)
  have range : LinearMap.range A=⊤:=LinearMap.range_eq_top.mpr onto
  change Module.finrank ℂ (LinearMap.ker A)=4
  rw [range] at h
  have q:1+Module.finrank ℂ (LinearMap.ker A)=5:=by simpa [Vec,Module.finrank_pi] using h
  omega

#print axioms four_polar_initial_amplitudes
end AdS4CFT3.Scalar.Thermal.Polar.Hamilton
