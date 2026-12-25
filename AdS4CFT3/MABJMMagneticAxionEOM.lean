import AdS4CFT3.MABJMMagneticPeriodReal
/-! Constant axion field equations for purely magnetic horizons:
the exact complex potential and full period kinetic matrix (not
only its diagonal real restriction) are even under simultaneous
axion reversal. The denominator is nonzero at physical real
sections, so the actual differentiable energy has zero first
variation in every imaginary direction. -/
noncomputable section
namespace AdS4CFT3.MABJM.Magnetic
open Real Complex Matrix
open scoped BigOperators

def axLine (x a s:ℝ):ℂ:=(x:ℂ)+Complex.I*(a*s:ℝ)

theorem axLine_zero (x a:ℝ):axLine x a 0=(x:ℂ):=by simp [axLine]
theorem axLine_reverse (x a s:ℝ):axLine x a (-s)=star (axLine x a s):=by
  simp [axLine]

theorem disk_real_domain {x:ℝ}(hx:0<x):|diskFromXi x|<1:=by
  have h:0<1+x:=by positivity
  unfold diskFromXi
  exact abs_lt.mpr ⟨(lt_div_iff₀ h).mpr (by linarith),(div_lt_iff₀ h).mpr (by linarith)⟩

theorem section_curve_diff (x y z a b c:ℝ)(i:Fin 4):
    DifferentiableAt ℝ (fun s=>complexSections (axLine x a s) (axLine y b s) (axLine z c s) i) 0:=by
  fin_cases i <;> unfold complexSections axLine <;> simp <;>fun_prop

theorem root_curve_diff (x y z a b c:ℝ):
    DifferentiableAt ℝ (fun s=>complexRoot (axLine x a s) (axLine y b s) (axLine z c s)) 0:=by unfold complexRoot axLine;fun_prop

theorem real_section_pos {x y z:ℝ}(hx:|x|<1)(hy:|y|<1)(hz:|z|<1)(i:Fin 4):
    0<realPhysicalSections x y z i:=by
  have x1:=abs_lt.mp hx;have y1:=abs_lt.mp hy;have z1:=abs_lt.mp hz
  have a:0<1-x:=by linarith [x1.2]
  have b:0<1+x:=by linarith [x1.1]
  have c:0<1-y:=by linarith [y1.2]
  have d:0<1+y:=by linarith [y1.1]
  have e:0<1-z:=by linarith [z1.2]
  have f:0<1+z:=by linarith [z1.1]
  fin_cases i <;> simp [realPhysicalSections] <;>positivity

theorem real_root_pos {x y z:ℝ}(hx:|x|<1)(hy:|y|<1)(hz:|z|<1):
    0<realPhysicalRoot x y z:=by
  unfold realPhysicalRoot
  positivity [disk_pos hx,disk_pos hy,disk_pos hz]

theorem section_curve_nz {x y z:ℝ}(hx:|x|<1)(hy:|y|<1)(hz:|z|<1)(a b c:ℝ)(i:Fin 4):
    complexSections (axLine x a 0) (axLine y b 0) (axLine z c 0) i≠0:=by
  rw [axLine_zero,axLine_zero,axLine_zero,sections_real]
  exact_mod_cast (real_section_pos hx hy hz i).ne'

theorem hess_curve_diff {x y z:ℝ}(hx:|x|<1)(hy:|y|<1)(hz:|z|<1)(a b c:ℝ)(i j:Fin 4):
    DifferentiableAt ℝ (fun s=>complexHess (axLine x a s) (axLine y b s) (axLine z c s) i j) 0:=by
  have A:=root_curve_diff x y z a b c
  have B:=section_curve_diff x y z a b c i
  have C:=section_curve_diff x y z a b c j
  have bi:=section_curve_nz hx hy hz a b c i
  have bj:=section_curve_nz hx hy hz a b c j
  by_cases e:i=j
  · simp only [complexHess,e,ite_true]
    fun_prop (disch:=exact mul_ne_zero (by norm_num) (pow_ne_zero _ bj))
  · simp only [complexHess,e,ite_false]
    fun_prop (disch:=exact mul_ne_zero (mul_ne_zero (by norm_num) bi) bj)

theorem contraction_curve_diff {x y z:ℝ}(hx:|x|<1)(hy:|y|<1)(hz:|z|<1)(a b c:ℝ)(i:Fin 4):
    DifferentiableAt ℝ (fun s=>complexContraction (axLine x a s) (axLine y b s) (axLine z c s) i) 0:=by
  unfold complexContraction
  apply DifferentiableAt.fun_sum
  intro j hj
  have A:=hess_curve_diff hx hy hz a b c i j
  have B:=section_curve_diff x y z a b c j
  fun_prop

theorem denominator_curve_nz {x y z:ℝ}(hx:|x|<1)(hy:|y|<1)(hz:|z|<1)(a b c:ℝ):
    (∑ k:Fin 4,complexContraction (axLine x a 0) (axLine y b 0) (axLine z c 0) k*
      complexSections (axLine x a 0) (axLine y b 0) (axLine z c 0) k)≠0:=by
  simp_rw [axLine_zero,contraction_real,sections_real,contracted_eq _ _ (fun i=>(real_section_pos hx hy hz i).ne')]
  have e:∀k:Fin 4,(-realPhysicalRoot x y z/realPhysicalSections x y z k:ℝ)*realPhysicalSections x y z k= -realPhysicalRoot x y z:=by
    intro k;field_simp [(real_section_pos hx hy hz k).ne']
  norm_cast
  simp_rw [e]
  simp [real_root_pos hx hy hz |>.ne']

theorem period_curve_diff {x y z:ℝ}(hx:|x|<1)(hy:|y|<1)(hz:|z|<1)(a b c:ℝ)(i j:Fin 4):
    DifferentiableAt ℝ (fun s=>complexPeriod (axLine x a s) (axLine y b s) (axLine z c s) i j) 0:=by
  have H:=hess_curve_diff hx hy hz a b c i j
  have A:=contraction_curve_diff hx hy hz a b c i
  have B:=contraction_curve_diff hx hy hz a b c j
  have D:DifferentiableAt ℝ (fun s=>∑ k:Fin 4,complexContraction (axLine x a s) (axLine y b s) (axLine z c s) k*
      complexSections (axLine x a s) (axLine y b s) (axLine z c s) k) 0:=by
    apply DifferentiableAt.fun_sum
    intro k hk
    exact (contraction_curve_diff hx hy hz a b c k).mul (section_curve_diff x y z a b c k)
  have S:DifferentiableAt ℝ (fun s=>star (complexHess (axLine x a s) (axLine y b s) (axLine z c s) i j)) 0:=
    ((Complex.conjCLE:ℂ→L[ℝ]ℂ).differentiableAt.comp 0 H)
  unfold complexPeriod
  fun_prop (disch:=exact denominator_curve_nz hx hy hz a b c)

def axMagNorm (x y z a b c:ℝ)(m:Fin 4→ℝ)(s:ℝ):ℝ:=
    ∑ i:Fin 4,∑ j:Fin 4,-(complexPeriod (axLine x a s) (axLine y b s) (axLine z c s) i j).im*m i*m j

theorem axMagNorm_even (x y z a b c:ℝ)(m:Fin 4→ℝ)(s:ℝ):
    axMagNorm x y z a b c m (-s)=axMagNorm x y z a b c m s:=by
  unfold axMagNorm
  simp_rw [axLine_reverse,period_im_even]

theorem axMagNorm_diff {x y z:ℝ}(hx:|x|<1)(hy:|y|<1)(hz:|z|<1)(a b c:ℝ)(m:Fin 4→ℝ):
    DifferentiableAt ℝ (axMagNorm x y z a b c m) 0:=by
  unfold axMagNorm
  apply DifferentiableAt.fun_sum
  intro i hi
  apply DifferentiableAt.fun_sum
  intro j hj
  have P:=period_curve_diff hx hy hz a b c i j
  fun_prop

theorem even_derivative_zero {f:ℝ→ℝ}(h:DifferentiableAt ℝ f 0)(e:∀s,f (-s)=f s):
    HasDerivAt f 0 0:=by
  have d:=h.hasDerivAt
  have q:deriv (fun s:ℝ=>f (-s)) 0= -deriv f 0:=by rw [deriv_comp_neg,neg_zero]
  rw [show (fun s:ℝ=>f (-s))=f from funext e] at q
  have e0:deriv f 0=0:=by linarith
  rwa [e0] at d

theorem axMagNorm_stationary {x y z:ℝ}(hx:|x|<1)(hy:|y|<1)(hz:|z|<1)(a b c:ℝ)(m:Fin 4→ℝ):
    HasDerivAt (axMagNorm x y z a b c m) 0 0:=
  even_derivative_zero (axMagNorm_diff hx hy hz a b c m) (axMagNorm_even x y z a b c m)

theorem potential_axion_even (x y z a b c X s:ℝ):
    complexPotential x y z (a*(-s)) (b*(-s)) (c*(-s)) X=
      complexPotential x y z (a*s) (b*s) (c*s) X:=by
  unfold complexPotential complexNum complexDen norm2
  ring_nf

theorem potential_axion_stationary {x y z X:ℝ}(hx:|x|<1)(hy:|y|<1)(hz:|z|<1)(hX:X≠1)(a b c:ℝ):
    HasDerivAt (fun s=>complexPotential x y z (a*s) (b*s) (c*s) X) 0 0:=by
  apply even_derivative_zero
  · have e:(complexDen x y z (a*0) (b*0) (c*0) X)≠0:=by
      unfold complexDen norm2
      norm_num
      exact ⟨⟨⟨sub_ne_zero.mpr hX.symm,(disk_pos hx).ne'⟩,(disk_pos hy).ne'⟩,(disk_pos hz).ne'⟩
    unfold complexPotential
    have A:DifferentiableAt ℝ (fun s=>complexNum x y z (a*s) (b*s) (c*s) X) 0:=by unfold complexNum norm2;fun_prop
    have B:DifferentiableAt ℝ (fun s=>complexDen x y z (a*s) (b*s) (c*s) X) 0:=by unfold complexDen norm2;fun_prop
    exact A.div B e
  · exact potential_axion_even x y z a b c X

theorem all_axions_EOM {x y z X:ℝ}(hx:|x|<1)(hy:|y|<1)(hz:|z|<1)(hX:X≠1)
    (g H a b c:ℝ)(m:Fin 4→ℝ):
    HasDerivAt (fun s=>g^2*complexPotential x y z (a*s) (b*s) (c*s) X+
      axMagNorm x y z a b c m s/(2*H^2)) 0 0:=by
  convert ((potential_axion_stationary hx hy hz hX a b c).const_mul (g^2)).fun_add
    ((axMagNorm_stationary hx hy hz a b c m).div_const (2*H^2)) using 1
  simp

#print axioms all_axions_EOM
end AdS4CFT3.MABJM.Magnetic
