import AdS4CFT3.HydroElectricRNFiniteKExtremalOuterWave
/-!
# Leading singular coefficient from a true derivative asymptotic

A real primitive whose derivative is asymptotic to the derivative
of x^(−p), p>0, has the same leading coefficient, independently
of its finite integration constant. This endpoint estimate is
proved with actual one-sided monotonic comparisons, not by a
formal replacement of the derivative under an improper integral.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremeOuter

lemma power_inverse_derivative {p x:ℝ} (X:0<x):
    HasDerivAt (fun x:ℝ=>x^(-p)) (-p*x^(-p-1)) x:=
  Real.hasDerivAt_rpow_const (Or.inl X.ne')

/-- If the derivative of a primitive has the given exact leading
coefficient in the exterior, its weighted limit at a double-zero
tip follows by comparison with the exact singular power. -/
theorem primitive_leading {p a:ℝ} {J dJ:ℝ→ℝ}
    (P:0<p) (D:∀x∈Ioo 0 1,HasDerivAt J (dJ x) x)
    (L:Tendsto (fun x=>dJ x/(-p*x^(-p-1))) (𝓝[>](0:ℝ)) (𝓝 a)):
    Tendsto (fun x=>x^p*J x) (𝓝[>](0:ℝ)) (𝓝 a):=by
  apply Metric.tendsto_nhds.mpr
  intro η η0
  have E:= (Metric.tendsto_nhds.mp L) (η/2) (by positivity)
  have N:=mem_nhdsGT_iff_exists_Ioo_subset.mp E
  obtain ⟨r,r0,R⟩:=N
  change 0<r at r0
  let δ:=min (r/2) (1/2)
  have δ0:0<δ:=by dsimp [δ];positivity
  have δ1:δ<1:=(min_le_right _ _).trans_lt (by norm_num)
  have δr:δ<r:=(min_le_left _ _).trans_lt (by linarith)
  have bound:∀x∈Ioc 0 δ,|dJ x/(-p*x^(-p-1))-a|<η/2:=by
    intro x X
    simpa [Real.dist_eq] using R ⟨X.1,X.2.trans_lt δr⟩
  let F:=fun x:ℝ=>J x-(a-η/2)*x^(-p)
  let G:=fun x:ℝ=>J x-(a+η/2)*x^(-p)
  have FM:AntitoneOn F (Ioc 0 δ):=by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 δ)
    · intro x X
      exact ((D x ⟨X.1,X.2.trans_lt δ1⟩).fun_sub
        ((power_inverse_derivative X.1).const_mul (a-η/2))).continuousAt.continuousWithinAt
    · intro x X
      have h:=interior_subset X
      exact ((D x ⟨h.1,h.2.trans_lt δ1⟩).fun_sub
        ((power_inverse_derivative h.1).const_mul (a-η/2))).differentiableAt.differentiableWithinAt
    · intro x X
      have h:=interior_subset X
      rw [show deriv F x=_ from ((D x ⟨h.1,h.2.trans_lt δ1⟩).fun_sub
        ((power_inverse_derivative h.1).const_mul (a-η/2))).deriv]
      have b: -p*x^(-p-1)<0:=mul_neg_of_neg_of_pos (neg_lt_zero.mpr P) (Real.rpow_pos_of_pos h.1 _)
      have e:= (abs_lt.mp (bound x h)).1
      have j: a-η/2<dJ x/(-p*x^(-p-1)):=by linarith
      have m: dJ x<(a-η/2)*(-p*x^(-p-1)):=(lt_div_iff_of_neg b).mp j
      linarith
  have GM:MonotoneOn G (Ioc 0 δ):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 δ)
    · intro x X
      exact ((D x ⟨X.1,X.2.trans_lt δ1⟩).fun_sub
        ((power_inverse_derivative X.1).const_mul (a+η/2))).continuousAt.continuousWithinAt
    · intro x X
      have h:=interior_subset X
      exact ((D x ⟨h.1,h.2.trans_lt δ1⟩).fun_sub
        ((power_inverse_derivative h.1).const_mul (a+η/2))).differentiableAt.differentiableWithinAt
    · intro x X
      have h:=interior_subset X
      rw [show deriv G x=_ from ((D x ⟨h.1,h.2.trans_lt δ1⟩).fun_sub
        ((power_inverse_derivative h.1).const_mul (a+η/2))).deriv]
      have b: -p*x^(-p-1)<0:=mul_neg_of_neg_of_pos (neg_lt_zero.mpr P) (Real.rpow_pos_of_pos h.1 _)
      have e:= (abs_lt.mp (bound x h)).2
      have j:dJ x/(-p*x^(-p-1))<a+η/2:=by linarith
      have m:(a+η/2)*(-p*x^(-p-1))<dJ x:=(div_lt_iff_of_neg b).mp j
      linarith
  have tF:= (rpow_tip P).mul_const (F δ)
  have tG:= (rpow_tip P).mul_const (G δ)
  simp only [zero_mul] at tF tG
  have pF:∀ᶠ x:ℝ in 𝓝[>](0:ℝ),-η/2<x^p*F δ:=tF (Ioi_mem_nhds (show -η/2<0 by linarith))
  have pG:∀ᶠ x:ℝ in 𝓝[>](0:ℝ),x^p*G δ<η/2:=tG (Iio_mem_nhds (show 0<η/2 by positivity))
  filter_upwards [pF,pG,Ioo_mem_nhdsGT δ0] with x f g X
  have hF:=FM ⟨X.1,X.2.le⟩ ⟨δ0,le_rfl⟩ X.2.le
  have hG:=GM ⟨X.1,X.2.le⟩ ⟨δ0,le_rfl⟩ X.2.le
  have I: x^p*x^(-p)=1:=by rw [←Real.rpow_add X.1,add_neg_cancel,Real.rpow_zero]
  have x0:=Real.rpow_pos_of_pos X.1 p
  have bF:=mul_le_mul_of_nonneg_left hF x0.le
  have bG:=mul_le_mul_of_nonneg_left hG x0.le
  have eF:x^p*F x=x^p*J x-(a-η/2):=by
    unfold F;rw [mul_sub,←mul_assoc,mul_comm (x^p) (a-η/2),mul_assoc,I,mul_one]
  have eG:x^p*G x=x^p*J x-(a+η/2):=by
    unfold G;rw [mul_sub,←mul_assoc,mul_comm (x^p) (a+η/2),mul_assoc,I,mul_one]
  rw [eF] at bF;rw [eG] at bG
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith,by linarith⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremeOuter
