import AdS4CFT3.TwistedABJMActualAllGenusNormalizedLogFactors
import AdS4CFT3.TwistedABJMActualHandleLogFactorStability
/-! # True arbitrary-genus integer-flux log-weight correction

The exact original Ramond weight uses an unsquared gauge determinant
to genus exponent g−1 and each of four actual flavor products
to integer exponent e_a=1−g−n_a. The existing relative-factor bounds give
  gauge log change ≤ det-log change+3N² q_W;
  each Ramond flavor log change ≤ N²h+(3/2)N² q_C.
Hence true physical weight log-modulus correction is bounded
by |g−1| times the first and Σ_a|1−g−n_a| times the second.
No restriction to universal genus three, half-integral flux,
or positive powers is made. Fixed integral twist balance is needed
for gauge/Weyl invariance of the actual orbital weight, not for
this representative modulus estimate itself.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

def physicalFluxExponentMagnitude(g:ℕ)(n:Fin 4→ℤ):ℝ:=
  ∑a:Fin 4,|1-(g:ℝ)-(n a:ℝ)|

theorem physical_flux_exponent_magnitude_nonnegative(g:ℕ)(n:Fin 4→ℤ):
    0≤physicalFluxExponentMagnitude g n:=
  sum_nonneg (fun _ _=>abs_nonneg _)

theorem actual_flavor_divisor_log_difference(ny:∀a,Y a≠0)
    (l w:CoeffPoint N)(R:actualLogChartRegular Y l)(W:actualLogChartRegular Y w){q:ℝ}
    (qhalf:q≤1/2)(Q:actualNormalizedChiralRelativeErrors Y l w q)(a:Fin 4):
    |actualFlavorDivisorLogSum Y w a-actualFlavorDivisorLogSum Y l a|≤(3/2:ℝ)*(N:ℝ)^2*q:=by
  have E(i j:Fin N):
      |Real.log ‖normalizedMatterFactor Y (actualLogChartRatio w (.inl i) (.inr j)) a‖-
        Real.log ‖normalizedMatterFactor Y (actualLogChartRatio l (.inl i) (.inr j)) a‖|≤(3/2:ℝ)*q:=by
    have TR:regular Y (actualLogChartRatio l (.inl i) (.inr j)):=by rw [actual_log_chart_ratio_eq];exact R.2.2 i j
    have SR:regular Y (actualLogChartRatio w (.inl i) (.inr j)):=by rw [actual_log_chart_ratio_eq];exact W.2.2 i j
    exact complex_log_norm_relative_error_bound (actual_normalized_matter_factor_nonzero Y _ ny SR a)
      (actual_normalized_matter_factor_nonzero Y _ ny TR a) qhalf (Q i j a)
  unfold actualFlavorDivisorLogSum
  simp_rw [←sum_sub_distrib]
  have F(i:Fin N):|∑j:Fin N,(Real.log ‖normalizedMatterFactor Y (actualLogChartRatio w (.inl i) (.inr j)) a‖-
        Real.log ‖normalizedMatterFactor Y (actualLogChartRatio l (.inl i) (.inr j)) a‖)|≤(N:ℝ)*((3/2:ℝ)*q):=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _=>E i j).trans_eq (by simp))
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _=>F i).trans_eq (by simp;ring))

theorem actual_relative_radial_log_sum_change(l w:CoeffPoint N){h:ℝ}(H:‖w-l‖≤h):
    |actualRelativeRadialLogSum w-actualRelativeRadialLogSum l|≤2*(N:ℝ)*h:=by
  unfold actualRelativeRadialLogSum
  have E:=actual_cartan_radial_log_difference_bound l w H
  rw [show ((∑j:Fin N,(w (.inr j)).re)-(∑i:Fin N,(w (.inl i)).re))-
      ((∑j:Fin N,(l (.inr j)).re)-(∑i:Fin N,(l (.inl i)).re))=
    -(((∑i:Fin N,(w (.inl i)).re)-(∑j:Fin N,(w (.inr j)).re))-
      ((∑i:Fin N,(l (.inl i)).re)-(∑j:Fin N,(l (.inr j)).re))) by ring,abs_neg]
  exact E

theorem actual_ramond_flavor_log_change_bound(ny:∀a,Y a≠0)
    (l w:CoeffPoint N)(R:actualLogChartRegular Y l)(W:actualLogChartRegular Y w)
    {h qC:ℝ}(H:‖w-l‖≤h)(qhalf:qC≤1/2)(QC:actualNormalizedChiralRelativeErrors Y l w qC)
    (a:Fin 4):
    |((N:ℝ)/2*actualRelativeRadialLogSum w-actualFlavorDivisorLogSum Y w a)-
      ((N:ℝ)/2*actualRelativeRadialLogSum l-actualFlavorDivisorLogSum Y l a)|≤
      (N:ℝ)^2*h+(3/2:ℝ)*(N:ℝ)^2*qC:=by
  rw [show (N:ℝ)/2*actualRelativeRadialLogSum w-actualFlavorDivisorLogSum Y w a-
      ((N:ℝ)/2*actualRelativeRadialLogSum l-actualFlavorDivisorLogSum Y l a)=
      (N:ℝ)/2*(actualRelativeRadialLogSum w-actualRelativeRadialLogSum l)-
        (actualFlavorDivisorLogSum Y w a-actualFlavorDivisorLogSum Y l a) by ring]
  calc
    _≤|(N:ℝ)/2*(actualRelativeRadialLogSum w-actualRelativeRadialLogSum l)|+
      |actualFlavorDivisorLogSum Y w a-actualFlavorDivisorLogSum Y l a|:=abs_sub _ _
    _≤(N:ℝ)/2*(2*(N:ℝ)*h)+(3/2:ℝ)*(N:ℝ)^2*qC:=by
      rw [abs_mul,abs_of_nonneg (show 0≤(N:ℝ)/2 by positivity)]
      exact add_le_add (mul_le_mul_of_nonneg_left (actual_relative_radial_log_sum_change l w H)
        (by positivity)) (actual_flavor_divisor_log_difference ny l w R W qhalf QC a)
    _=_:=by ring

theorem actual_all_genus_log_weight_correction_bound(g:ℕ)(n:Fin 4→ℤ)
    (U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)(HL:PhysicalHalfLift Y H)
    (l w:CoeffPoint N)(R:actualLogChartRegular Y l)(W:actualLogChartRegular Y w)
    (X:actualLogChartDistinct l)(X':actualLogChartDistinct w)
    (Jl:(originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint l))).det≠0)
    (Jw:(originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint w)) (upperTuple (actualExpCartanLogPoint w))).det≠0)
    {h qC qW:ℝ}(D:‖w-l‖≤h)(qCh:qC≤1/2)(qWh:qW≤1/2)
    (QC:actualNormalizedChiralRelativeErrors Y l w qC)
    (QL:actualVectorRelativeErrors (lowerTuple (actualExpCartanLogPoint l)) (lowerTuple (actualExpCartanLogPoint w)) qW)
    (QU:actualVectorRelativeErrors (upperTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint w)) qW):
    |Real.log ‖rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint w)‖-
      Real.log ‖rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint l)‖|≤
      |(g:ℝ)-1| *(|Real.log ‖(originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint w)) (upperTuple (actualExpCartanLogPoint w))).det‖-
        Real.log ‖(originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint l))).det‖|+
          3*(N:ℝ)^2*qW)+
      physicalFluxExponentMagnitude g n*((N:ℝ)^2*h+(3/2:ℝ)*(N:ℝ)^2*qC):=by
  rw [actual_all_genus_weight_log_modulus g n U ny HL w W X' Jw,
    actual_all_genus_weight_log_modulus g n U ny HL l R X Jl]
  let J₁:=Real.log ‖(originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint w)) (upperTuple (actualExpCartanLogPoint w))).det‖
  let J₀:=Real.log ‖(originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint l))).det‖
  let L₁:=actualVectorLogSum (lowerTuple (actualExpCartanLogPoint w))
  let L₀:=actualVectorLogSum (lowerTuple (actualExpCartanLogPoint l))
  let U₁:=actualVectorLogSum (upperTuple (actualExpCartanLogPoint w))
  let U₀:=actualVectorLogSum (upperTuple (actualExpCartanLogPoint l))
  let M₁(a:Fin 4):ℝ:=(N:ℝ)/2*actualRelativeRadialLogSum w-actualFlavorDivisorLogSum Y w a
  let M₀(a:Fin 4):ℝ:=(N:ℝ)/2*actualRelativeRadialLogSum l-actualFlavorDivisorLogSum Y l a
  let e(a:Fin 4):ℝ:=1-(g:ℝ)-(n a:ℝ)
  let t:ℝ:=(g:ℝ)-1
  change |t*(J₁-L₁-U₁)+∑a:Fin 4,e a*M₁ a-
    (t*(J₀-L₀-U₀)+∑a:Fin 4,e a*M₀ a)|≤
      |t| *(|J₁-J₀|+3*(N:ℝ)^2*qW)+physicalFluxExponentMagnitude g n*((N:ℝ)^2*h+(3/2:ℝ)*(N:ℝ)^2*qC)
  rw [show t*(J₁-L₁-U₁)+∑a:Fin 4,e a*M₁ a-
    (t*(J₀-L₀-U₀)+∑a:Fin 4,e a*M₀ a)=
      t*((J₁-J₀)-(L₁-L₀)-(U₁-U₀))+
        ((∑a:Fin 4,e a*M₁ a)-(∑a:Fin 4,e a*M₀ a)) by ring,
    ←sum_sub_distrib]
  simp_rw [←mul_sub]
  have CL:|L₁-L₀|≤(3/2:ℝ)*(N:ℝ)^2*qW:=actual_vector_log_difference_bound _ _ X.1 X'.1 R.1 W.1 qWh QL
  have CU:|U₁-U₀|≤(3/2:ℝ)*(N:ℝ)^2*qW:=actual_vector_log_difference_bound _ _ X.2 X'.2 R.2.1 W.2.1 qWh QU
  have CG:|(J₁-J₀)-(L₁-L₀)-(U₁-U₀)|≤|J₁-J₀|+3*(N:ℝ)^2*qW:=by
    have E:=abs_sub ((J₁-J₀)-(L₁-L₀)) (U₁-U₀)
    have F:=abs_sub (J₁-J₀) (L₁-L₀)
    linarith
  have CM(a:Fin 4):|M₁ a-M₀ a|≤(N:ℝ)^2*h+(3/2:ℝ)*(N:ℝ)^2*qC:=
    actual_ramond_flavor_log_change_bound ny l w R W D qCh QC a
  have CB:|∑a:Fin 4,e a*(M₁ a-M₀ a)|≤physicalFluxExponentMagnitude g n*((N:ℝ)^2*h+(3/2:ℝ)*(N:ℝ)^2*qC):=by
    calc
      _≤∑a:Fin 4,|e a*(M₁ a-M₀ a)|:=abs_sum_le_sum_abs _ _
      _≤∑a:Fin 4,|e a| *((N:ℝ)^2*h+(3/2:ℝ)*(N:ℝ)^2*qC):=by
        apply sum_le_sum
        intro a _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (CM a) (abs_nonneg _)
      _=_:=by rw [←sum_mul];rfl
  calc
    _≤|t*((J₁-J₀)-(L₁-L₀)-(U₁-U₀))|+|∑a:Fin 4,e a*(M₁ a-M₀ a)|:=abs_add_le _ _
    _≤_:=by rw [abs_mul];exact add_le_add (mul_le_mul_of_nonneg_left CG (abs_nonneg _)) CB

#print axioms actual_all_genus_log_weight_correction_bound
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
