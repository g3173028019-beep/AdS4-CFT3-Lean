import AdS4CFT3.HydroElectricRNHomogeneousEFComplete
/-!
# The homogeneous static momentum integration constant

The nonzero-frequency constraint B′=4u²L does not hold by
itself at s=0. The true static radial Einstein equation gives
B′/u²−4L=constant. Shifting L by one fourth of this constant
reduces to the homogeneous optical Dirichlet problem. This
constructs the entire extra static momentum direction without
division by s or pretending that the s→0 selected response
uniquely fixes momentum.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.Homogeneous

/-- A constant A_z shift leaves the static field strength and
hence the directly contracted Maxwell and Einstein tensors
unchanged. It nevertheless shifts the UV potential datum. -/
def gaugeShift (e:Fields) (C:ℂ):Fields:={e with L:=e.L-C}

lemma static_field_shift (e d:Fields) (C:ℂ) (i j:Fin 4):
    fieldPert 0 (gaugeShift e C) d i j=fieldPert 0 e d i j:=by
  fin_cases i <;>fin_cases j <;> simp [fieldPert,gaugePartial,gaugeShift,gauge,wave]

lemma static_variation_shift (x:ℂ) (e d dd:Fields) (C:ℂ):
    variation x 0 (gaugeShift e C) d dd=variation x 0 e d dd:=by
  rfl

lemma static_residual_shift (b:Background) (e d dd:Fields) (C:ℂ) (i j:Fin 4):
    residual b 0 (gaugeShift e C) d dd i j=residual b 0 e d dd i j:=by
  unfold residual
  rw [static_variation_shift]
  have D:fieldPert 0 (gaugeShift e C) d=fieldPert 0 e d:=by
    funext i j;exact static_field_shift e d C i j
  rw [D]

lemma static_density_shift (a f:ℂ) (e d:Fields) (C:ℂ) (i j:Fin 4):
    densityPert a f 0 (gaugeShift e C) d i j=densityPert a f 0 e d i j:=by
  rw [density_components,density_components]
  simp [gaugeShift]

/-- In the true homogeneous static radial Einstein equation,
the missing momentum quantity is genuinely constant, for
arbitrary strong fields with actual first/second derivatives. -/
theorem static_momentum_constant {a:ℝ} {B Bd Bdd L Ld:ℝ→ℂ}
    (apos:0<a)
    (DB:∀u∈Ioo (0:ℝ) 1,HasDerivAt Bd (Bdd u) u)
    (DL:∀u∈Ioo (0:ℝ) 1,HasDerivAt L (Ld u) u)
    (E:∀u∈Ioo (0:ℝ) 1,
      residual (homogeneousBackground a u) 0 ⟨B u,0,L u⟩
        ⟨Bd u,0,Ld u⟩ ⟨Bdd u,0,0⟩ 1 2=0):
    ∃C:ℂ,∀u∈Ioo (0:ℝ) 1,Bd u/(u:ℂ)^2-4*L u=C:=by
  let J:=fun u:ℝ=>Bd u/(u:ℂ)^2-4*L u
  have d:∀u∈Ioo (0:ℝ) 1,HasDerivAt J 0 u:=by
    intro u U
    have x:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
    have n:(u:ℂ)≠0:=ofReal_ne_zero.mpr U.1.ne'
    have R:=E u U
    rw [residual_uz _ _ _ _ _ (ofReal_ne_zero.mpr apos.ne') n] at R
    change Bd u/(u:ℂ)-Bdd u/2+2*Ld u*(u:ℂ)^2=0 at R
    apply (((DB u U).fun_div (x.pow 2) (pow_ne_zero 2 n)).fun_sub ((DL u U).const_mul 4)).congr_deriv
    norm_num
    field_simp [n] at R ⊢
    linear_combination (norm:=ring) -2*R
  let m:ℝ:=1/2
  have M:m∈Ioo (0:ℝ) 1:=by norm_num [m]
  refine ⟨J m,?_⟩
  intro u U
  apply isOpen_Ioo.is_const_of_deriv_eq_zero (s:=Ioo (0:ℝ) 1)
    (convex_Ioo 0 1).isPreconnected _ _ U M
  · intro x X;exact (d x X).differentiableAt.differentiableWithinAt
  · intro x X;exact (d x X).deriv

/-- Each independent static momentum constant C and arbitrary
UV sources B₀,L₀ gives a true homogeneous RN vector solution.
The physical L field is the unique optical solution at source
L₀+C, minus the constant C. Its momentum first integral is
B′=4u²(L+C), so C is not spuriously set to zero. -/
theorem actual_static_homogeneous_vector {a:ℝ} (apos:0<a) (hot:a<3)
    (B0 L0 C:ℂ):
    ∃Y D:ℝ→ℂ,RegularEF a 0 0 0 Y D∧Y 0=L0+C∧
      let L:=fun u=>Y u-C
      L 0=L0∧vectorB Y B0 0=B0∧
      (∀u∈Ioo (0:ℝ) 1,vectorBd Y u=4*(u:ℂ)^2*(L u+C))∧
      (∀u∈Ioo (0:ℝ) 1,∀i j:Fin 4,
        residual (homogeneousBackground a u) 0 (gaugeShift (vectorField Y B0 u) C)
          (vectorSlope Y D u) (vectorSecond a 0 Y D u) i j=0)∧
      (∀u∈Ioo (0:ℝ) 1,∀j:Fin 4,∃Jd:ℂ,
        HasDerivAt (fun x=>densityPert (a:ℂ) (f a x:ℂ) 0
          (gaugeShift (vectorField Y B0 x) C) (vectorSlope Y D x) 1 j) Jd u∧Jd=0):=by
  obtain ⟨Y,D,A,Y0,Bsrc,E,M⟩:=actual_homogeneous_EF_vector apos hot
    (show (0:ℂ).re≥0 by norm_num) B0 (L0+C)
  refine ⟨Y,D,A,Y0,?_,Bsrc,?_,?_,?_⟩
  · rw [Y0];ring
  · intro u U
    unfold vectorBd
    ring
  · intro u U i j
    rw [static_residual_shift]
    exact (E u U i j).2.2
  · intro u U j
    obtain ⟨Jd,P,Q⟩:=M u U j
    refine ⟨Jd,?_,by simpa only [zero_mul,zero_add] using Q⟩
    apply P.congr_of_eventuallyEq
    filter_upwards [] with x
    rw [static_density_shift]
    rfl

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.Homogeneous
