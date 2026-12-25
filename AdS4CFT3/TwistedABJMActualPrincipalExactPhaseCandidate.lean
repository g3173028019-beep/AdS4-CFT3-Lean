import AdS4CFT3.TwistedABJMActualPrincipalTriangularPhaseCapacity
import AdS4CFT3.TwistedABJMActualPrincipalVacuumActivity
import AdS4CFT3.TwistedABJMActualPrincipalLabelRange
/-! # Actual arbitrary-rank Weyl-distinct phase-exact candidate

For every positive physical k and N and every balanced strictly
positive set of physical principal angles, at genuine source
η=0 the explicit triangular capacity family gives a candidate
whose entire original imaginary Bethe integer residual is
exactly zero. The chosen affine angular meshes are injective in
each node; their true exponential roots are Weyl-distinct and
all original matter divisors regular. The true original log
Jacobian is nonzero.

These are genuine finite microscopic candidate configurations.
They are not claimed to be full Bethe vacua, since the original
real rows still need to vanish. In particular no asymptotic
N^-5/2 bound for the remaining real residual is asserted.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Matrix
variable {N k:ℕ}

theorem actual_triangular_lower_angle_injective(hk:0<k){mix:ℝ}(M:0<mix):
    Function.Injective (fun i:Fin N=>actualTriangularPhaseAngles k mix (.inl i)):=by
  intro i j E
  change actualTriangularPhaseAngles k mix (.inl i)=actualTriangularPhaseAngles k mix (.inl j) at E
  have H:actualTriangularPhaseAngles k mix (.inl i)-actualTriangularPhaseAngles k mix (.inl j)=
      (2*Real.pi/(k:ℝ))*mix*((i.val:ℝ)-j.val):=by
    unfold actualTriangularPhaseAngles
    simp only [Sum.elim_inl]
    ring
  rw [E,sub_self] at H
  have P:0<(2*Real.pi/(k:ℝ))*mix:=by positivity
  have R:((i.val:ℝ)-j.val)=0:=(mul_eq_zero.mp H.symm).resolve_left P.ne'
  exact Fin.ext (by exact_mod_cast sub_eq_zero.mp R)

theorem actual_triangular_upper_angle_injective(hk:0<k){mix:ℝ}(M:0<mix):
    Function.Injective (fun j:Fin N=>actualTriangularPhaseAngles k mix (.inr j)):=by
  intro i j E
  change actualTriangularPhaseAngles k mix (.inr i)=actualTriangularPhaseAngles k mix (.inr j) at E
  have H:actualTriangularPhaseAngles k mix (.inr i)-actualTriangularPhaseAngles k mix (.inr j)=
      (2*Real.pi/(k:ℝ))*mix*((j.val:ℝ)-i.val):=by
    unfold actualTriangularPhaseAngles
    simp only [Sum.elim_inr]
    ring
  rw [E,sub_self] at H
  have P:0<(2*Real.pi/(k:ℝ))*mix:=by positivity
  have R:((j.val:ℝ)-i.val)=0:=(mul_eq_zero.mp H.symm).resolve_left P.ne'
  exact Fin.ext (by exact_mod_cast (sub_eq_zero.mp R).symm)

theorem actual_small_log_phase_exp_collision(z w:ℂ)
    (B:|z.im-w.im|<2*Real.pi)(E:Complex.exp z=Complex.exp w):z.im=w.im:=by
  obtain ⟨m,M⟩:=Complex.exp_eq_exp_iff_exists_int.mp E
  have V:=congrArg Complex.im M
  simp only [Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.intCast_im,Complex.intCast_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,
    zero_add,add_zero,mul_one] at V
  norm_num at V
  have Q:=abs_lt.mp B
  have p:0<2*Real.pi:=by positivity
  have L:-(1:ℝ)<(m:ℝ):=lt_of_mul_lt_mul_right (show -(1:ℝ)*(2*Real.pi)<(m:ℝ)*(2*Real.pi) by linarith [Q.1]) p.le
  have U:(m:ℝ)<1:=lt_of_mul_lt_mul_right (show (m:ℝ)*(2*Real.pi)<1*(2*Real.pi) by linarith [Q.2]) p.le
  have L':(-1:ℤ)<m:=by exact_mod_cast L
  have U':m<(1:ℤ):=by exact_mod_cast U
  have Z:m=0:=by omega
  rw [Z,Int.cast_zero,zero_mul,add_zero] at M
  rw [M]

theorem actual_fixed_angular_distinct_exp_from_injective(θ:Fin 4→ℝ)(φ:ActualAngularPoint N)(x:ActualRadialPoint N)
    (i0:Fin N)(P:∀a,0<θ a∧θ a<Real.pi)(S:actualPhysicalFixedAngularStrip θ φ)
    (L:Function.Injective (fun i:Fin N=>φ (.inl i)))(U:Function.Injective (fun j:Fin N=>φ (.inr j))):
    actualLogChartDistinct (actualFixedAngularCartanLogPoint x φ):=by
  let w:=actualFixedAngularCartanLogPoint x φ
  have W:actualPrincipalCartanStrip θ w:=actual_fixed_angular_cartan_in_strip θ φ x S
  have A(u:CoeffIndex N):(w u).im=φ u:=by simp [w,actualFixedAngularCartanLogPoint,actualFixedAngleLogPoint,Complex.mul_im]
  constructor
  · intro i j E
    change Complex.exp (w (.inl i))=Complex.exp (w (.inl j)) at E
    have P1:=actual_principal_pair_angle_bounded θ w P W i i0
    have P2:=actual_principal_pair_angle_bounded θ w P W j i0
    have H:|(w (.inl i)).im-(w (.inl j)).im|<2*Real.pi:=abs_lt.mpr ⟨by linarith [P2.1,P1.2],by linarith [P2.2,P1.1]⟩
    have R:=actual_small_log_phase_exp_collision _ _ H E
    rw [A,A] at R
    exact L R
  · intro i j E
    change Complex.exp (w (.inr i))=Complex.exp (w (.inr j)) at E
    have P1:=actual_principal_pair_angle_bounded θ w P W i0 i
    have P2:=actual_principal_pair_angle_bounded θ w P W i0 j
    have H:|(w (.inr i)).im-(w (.inr j)).im|<2*Real.pi:=abs_lt.mpr ⟨by linarith [P1.1,P2.2],by linarith [P1.2,P2.1]⟩
    have R:=actual_small_log_phase_exp_collision _ _ H E
    rw [A,A] at R
    exact U R

set_option maxHeartbeats 500000 in
theorem actual_triangular_exact_phase_candidate(hk:0<k)(i0:Fin N)(θ:Fin 4→ℝ)
    (P:∀a,0<θ a∧θ a<Real.pi)(Bal:(∑a:Fin 4,θ a)=2*Real.pi):
    ∃mix:ℝ,0<mix∧mix≤1/2∧∃x:ActualRadialPoint N,x (.inl i0)=0∧
      actualPhysicalPhaseBalanced k 0 θ (actualTriangularPhaseAngles k mix) (actualTriangularPhaseLabels N) x∧
      actualPrincipalCartanStrip θ (actualFixedAngularCartanLogPoint x (actualTriangularPhaseAngles k mix))∧
      actualLogChartDistinct (actualFixedAngularCartanLogPoint x (actualTriangularPhaseAngles k mix))∧
      actualLogChartRegular (actualPhysicalAngleFugacity θ) (actualFixedAngularCartanLogPoint x (actualTriangularPhaseAngles k mix))∧
      (originalLogJacobian (k:ℂ) (actualPhysicalAngleFugacity θ)
        (lowerTuple (actualExpCartanLogPoint (actualFixedAngularCartanLogPoint x (actualTriangularPhaseAngles k mix))))
        (upperTuple (actualExpCartanLogPoint (actualFixedAngularCartanLogPoint x (actualTriangularPhaseAngles k mix))))).det≠0:=by
  have hN:0<N:=i0.isLt.pos
  obtain ⟨mix,L,U,S,Q⟩:=actual_triangular_phase_capacity_exists (N:=N) hk hN θ P
  let φ:=actualTriangularPhaseAngles (N:=N) k mix
  let n:=actualTriangularPhaseLabels N
  obtain ⟨x,X,H⟩:=(actual_physical_phase_capacity_iff_exact_radial_solution k 0 θ φ n i0 Bal S).mp
    ⟨actualTriangularPhaseCapacity mix,Q⟩
  let w:=actualFixedAngularCartanLogPoint x φ
  have W:actualPrincipalCartanStrip θ w:=actual_fixed_angular_cartan_in_strip θ φ x S
  have D:actualLogChartDistinct w:=actual_fixed_angular_distinct_exp_from_injective θ φ x i0 P S
    (actual_triangular_lower_angle_injective hk L) (actual_triangular_upper_angle_injective hk L)
  exact ⟨mix,L,U,x,X,H,W,D,actual_principal_strip_original_regular θ w W,
    actual_principal_strip_original_log_det_nonzero hk θ w W⟩

#print axioms actual_triangular_exact_phase_candidate
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
