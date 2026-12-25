import AdS4CFT3.D4FluxFiniteRankRadialSize

/-! # Direct N-brane size measurement with the physical radial product measure

Integrate the collective observable ∑rᵢ² against the actual
Slater density, keeping all off-diagonal permutations until Fubini.
Integrability is proved separately for the size-inserted orbital;
it is not inferred from normalizability alone. Thus the finite
determinant contraction equals an actual positive cone integral,
and yields the mean N²+2M. In the original symmetric gauge
coordinates the Haar Vandermonde cancels the denominator of the
Slater quotient away from collisions (this file works directly on
fermionized radii). -/
noncomputable section
namespace AdS4CFT3.D4FluxManyM2RadiusMeasurement
open MeasureTheory Set
open D4FluxHalfBPSSlaterSpectrum (V Perm sign slater)
open D4FluxHalfBPSFermiSea (Occupation GNO fill boxes)
open D4FluxHalfBPSRadialLaguerre (wave coeff)
open D4FluxHalfBPSLaguerreMeasure (weighted moment)
open D4FluxHalfBPSManyParticleNorm (density μ μN summand measured)
open D4FluxFiniteRankRadialSize (orbital one total)
def extra (n m:ℕ) (r:ℝ):ℝ:=r^3*wave n r*wave m r
theorem weighted_integrable (n m:ℕ):IntegrableOn (fun x=>x*weighted n m x) (Ioi 0):=by
  simp_rw [D4FluxHalfBPSRadiusTransitions.expand]
  apply integrable_finsetSum;intro j _
  apply integrable_finsetSum;intro i _
  exact (D4FluxHalfBPSLaguerreMeasure.exists_moment (j+1+i)).const_mul _
theorem extra_integrable (n m:ℕ):Integrable (extra n m) μ :=by
  have H:=(integrableOn_Ioi_comp_rpow_iff (fun x=>x*weighted n m x) (by norm_num:(2:ℝ)≠0)).2
    (weighted_integrable n m)
  have C:=H.const_mul (1/2:ℝ)
  change Integrable _ μ at C
  convert C using 1;funext r
  norm_num [extra,smul_eq_mul,Real.rpow_two,D4FluxHalfBPSLaguerreMeasure.square_substitution];ring
def localDensity (n m:ℕ) (inserted:Bool):ℝ→ℝ:=if inserted then extra n m else density n m
theorem exists_local (n m:ℕ) (h:Bool):Integrable (localDensity n m h) μ:=by
  cases h;exact D4FluxHalfBPSManyParticleNorm.integrable_density _ _;exact extra_integrable _ _
theorem integrate_local (n m:ℕ) (h:Bool):
    (∫x,localDensity n m h x ∂μ)=orbital n m h :=by
  cases h
  · rfl
  · simp only [localDensity,orbital,ite_true,D4FluxHalfBPSRadiusTransitions.physical,extra,μ];ring
def insertion {N:ℕ} (u:Occupation N) (s t:Perm N) (i:Fin N) (x:V N):ℝ:=
  (sign s*sign t)*∏j,localDensity (u.val (s j)) (u.val (t j)) (decide (j=i)) (x j)
theorem exists_insertion {N:ℕ} (u:Occupation N) (s t:Perm N) (i:Fin N):
    Integrable (insertion u s t i) (μN N):=by
  apply Integrable.const_mul
  exact MeasureTheory.Integrable.fintype_prod_dep (fun j=>exists_local (u.val (s j)) (u.val (t j)) (decide (j=i)))
theorem integrate_insertion {N:ℕ} (u:Occupation N) (s t:Perm N) (i:Fin N):
    (∫x,insertion u s t i x ∂(μN N))=sign s*sign t*one u s t i :=by
  change (∫x:V N,(sign s*sign t)*(∏j,localDensity (u.val (s j)) (u.val (t j)) (decide (j=i)) (x j))
    ∂(Measure.pi (fun _:Fin N=>μ)))=_
  rw [integral_const_mul,integral_fintype_prod_eq_prod
    (fun j:Fin N=>localDensity (u.val (s j)) (u.val (t j)) (decide (j=i)))]
  simp only [one,integrate_local]
theorem pointwise {N:ℕ} (u:Occupation N) (s t:Perm N) (i:Fin N) (x:V N):
    (x i)^2*summand u u s t x=insertion u s t i x :=by
  classical
  have H (j:Fin N):localDensity (u.val (s j)) (u.val (t j)) (decide (j=i)) (x j)=
      (if j=i then (x i)^2 else 1)*density (u.val (s j)) (u.val (t j)) (x j):=by
    by_cases E:j=i
    · subst j;simp [localDensity,extra,density];ring
    · simp [E,localDensity]
  simp only [insertion,summand,H,Finset.prod_mul_distrib];simp;ring
def integralRaw {N:ℕ} (u:Occupation N):ℝ:=
  ∫x:V N,(∑i,(x i)^2)*((∏j,x j)*slater u.val x*slater u.val x) ∂(μN N)
theorem actual {N:ℕ} (u:Occupation N):integralRaw u=total u :=by
  have P (x:V N):(∑i,(x i)^2)*((∏j,x j)*slater u.val x*slater u.val x)=
      ∑s:Perm N,∑t:Perm N,∑i:Fin N,insertion u s t i x:=by
    rw [D4FluxHalfBPSManyParticleNorm.product_expansion]
    simp_rw [Finset.mul_sum,Finset.sum_mul,pointwise]
  simp_rw [integralRaw,P]
  rw [integral_finsetSum _ (fun s _=>integrable_finsetSum _ (fun t _=>
    integrable_finsetSum _ (fun i _=>exists_insertion u s t i)))]
  simp_rw [integral_finsetSum _ (fun t _=>integrable_finsetSum _ (fun i _=>exists_insertion u _ t i)),
    integral_finsetSum _ (fun i _=>exists_insertion u _ _ i),integrate_insertion]
  rfl
theorem mean {N:ℕ} (m:GNO N):
    integralRaw (fill m)/measured (fill m) (fill m)=(N:ℝ)^2+2*boxes m :=by
  rw [actual,D4FluxFiniteRankRadialSize.physical_charge]
end AdS4CFT3.D4FluxManyM2RadiusMeasurement
#print axioms AdS4CFT3.D4FluxManyM2RadiusMeasurement.mean
