import AdS4CFT3.ThermalCuspOuter

/-! The cutoff-free stable relative Gaussian determinant of the hyperbolic
thermal scalar for 3/4<s<1. The single explicit linear subtraction is
sufficient; the infinite Matsubara sum and full H² integral truly converge.
No background-dependent determinant constant or real local linear term is
claimed to be physical. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def fullStable (s δ:ℝ):ℝ:=1/(4*Real.pi)*∑'n:ℤ,∫k in Ioi (0:ℝ),stableInt s δ n k
def innerInt (s b δ:ℝ)(n:ℤ):ℝ→ℝ:=if n=0 then (Ioo (0:ℝ) b).indicator (stableInt s δ 0) else 0
lemma local_piece {s δ:ℝ}(S:0<s)(U:s<1)(D:0≤δ)(b:ℝ)(n:ℤ):
    Integrable (innerInt s b δ n) ∧ (∫k in Ioi (0:ℝ),innerInt s b δ n k)=(if n=0 then ∫k in Ioo (0:ℝ) b,stableInt s δ 0 k else 0):=by
  unfold innerInt;by_cases E:n=0
  · rw[if_pos E,if_pos E];refine ⟨(stableInt_integrable S U D b 0).integrable_indicator measurableSet_Ioo,?_⟩
    rw[setIntegral_indicator measurableSet_Ioo,inter_eq_right.mpr Ioo_subset_Ioi_self]
  · simp only[if_neg E,Pi.zero_apply,integral_zero,integrable_zero,and_self]
lemma split_stableInt (s b δ:ℝ)(n:ℤ){k:ℝ}(K:0<k):
    stableInt s δ n k=innerInt s b δ n k+outsideInt s b δ n k:=by
  by_cases N:n=0
  · subst n;unfold innerInt outsideInt;rw[if_pos rfl]
    by_cases E:k<b
    · rw[Set.indicator_of_mem (show k∈Ioo 0 b from ⟨K,E⟩),if_neg (by simp [not_le.mpr E]),add_zero]
    · rw[Set.indicator_of_notMem (show k∉Ioo 0 b from fun h=>E h.2),if_pos (Or.inr (not_lt.mp E)),zero_add]
  · unfold innerInt outsideInt;rw[if_neg N,if_pos (Or.inl N)];exact (zero_add _).symm
lemma split_stableMode {s δ:ℝ}(S:0<s)(U:s<1)(D:0≤δ)(b:ℝ)(n:ℤ)(O:IntegrableOn (outsideInt s b δ n) (Ioi (0:ℝ))):
    IntegrableOn (stableInt s δ n) (Ioi (0:ℝ)) ∧ (∫k in Ioi (0:ℝ),stableInt s δ n k)=
      (if n=0 then ∫k in Ioo (0:ℝ) b,stableInt s δ 0 k else 0)+outsideMode s b δ n:=by
  have I:=local_piece S U D b n
  have E:stableInt s δ n =ᵐ[volume.restrict (Ioi (0:ℝ))] (fun k=>innerInt s b δ n k+outsideInt s b δ n k):=
    ae_restrict_mem measurableSet_Ioi |>.mono fun k K=>split_stableInt _ _ _ _ K
  refine ⟨(I.1.integrableOn.add O).congr E.symm,?_⟩
  rw[integral_congr_ae E,integral_add I.1.integrableOn O,I.2];rfl
lemma stableInt_nonpos {s δ k:ℝ}(S:0<s)(U:s<1)(D:0≤δ)(n:ℤ)(K:0<k):stableInt s δ n k≤0:=by
  let e:=thermalHess s (criticalRobin s) n k;have E:0<e:=(staticGap_pos S U K).trans_le (bare_gap_le S U n k)
  rw[stableInt,stable_hess_add,show (thermalHess s (criticalRobin s) n k+δ)/thermalHess s (criticalRobin s) n k=1+δ/e by change (e+δ)/e=_;field_simp[E.ne']]
  apply mul_nonpos_of_nonneg_of_nonpos (plWeight_pos K).le;change Real.log (1+δ/e)-δ/e≤0
  have J:=Real.log_le_sub_one_of_pos (show 0<1+δ/e by positivity);linarith

/-- Absolute summability and uniform O(δ²) control on precisely the
discarded complement of the singular physical patch, including its full
unbounded momentum and Matsubara tails. -/
theorem cutoff_removal {s b:ℝ}(S:0<s)(U:s<1)(B:0<b)(P:1<uvExponent s):
    ∃C:ℝ,0≤C ∧ ∀δ≥0,(∀n:ℤ,IntegrableOn (stableInt s δ n) (Ioi (0:ℝ))) ∧
      Summable (fun n:ℤ=>∫k in Ioi (0:ℝ),‖stableInt s δ n k‖) ∧ ‖fullStable s δ-stableMode s b δ 0‖≤δ^2*C:=by
  obtain ⟨A,A0,H⟩:=outer_absolute S U B P
  let β:=1/(4*Real.pi);have BP:0<β:=by unfold β;positivity
  refine ⟨β*A,mul_nonneg BP.le A0,?_⟩;intro δ D
  obtain ⟨O,ON,Q⟩:=H δ D;let v:=∫k in Ioo (0:ℝ) b,stableInt s δ 0 k
  have F(n:ℤ):=split_stableMode S U D b n (O n)
  have V:HasSum (fun n:ℤ=>if n=0 then v else 0) v:=hasSum_ite_eq _ _
  have Y:HasSum (fun n:ℤ=>∫k in Ioi (0:ℝ),stableInt s δ n k) (v+∑' n:ℤ,outsideMode s b δ n):=(V.add ON.of_norm.hasSum).congr_fun (fun n=>(F n).2)
  refine ⟨fun n=>(F n).1,?_,?_⟩
  · apply Y.summable.neg.congr;intro n;rw[←integral_neg];apply setIntegral_congr_fun measurableSet_Ioi;intro k K
    dsimp only;rw[Real.norm_eq_abs,abs_of_nonpos (stableInt_nonpos S U D n (show 0<k from K))]
  · rw[fullStable,Y.tsum_eq];change ‖β*(v+∑' n:ℤ,outsideMode s b δ n)-β*v‖≤_
    rw[show β*(v+∑'n:ℤ,outsideMode s b δ n)-β*v=β*∑'n:ℤ,outsideMode s b δ n by ring,norm_mul,Real.norm_eq_abs β,abs_of_pos BP]
    apply (mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm ON).trans Q) BP.le).trans_eq;ring

lemma quadratic_vs_cusp {f:ℝ→ℝ}{C:ℝ}(H:∀δ:ℝ,0<δ→‖f δ‖≤δ^2*C):
    Tendsto (fun δ:ℝ=>f δ/δ^(3/2:ℝ)) (𝓝[>]0) (𝓝 0):=by
  have P:Tendsto (fun δ:ℝ=>C*Real.sqrt δ) (𝓝[>]0) (𝓝 0):=by
    simpa only[Real.sqrt_zero,mul_zero] using (Real.continuous_sqrt.continuousAt.continuousWithinAt.tendsto (s:=Ioi (0:ℝ)) (x:=0)).const_mul C
  apply squeeze_zero_norm' _ P;filter_upwards [self_mem_nhdsWithin] with δ V;have D:0<δ:=V;let y:=Real.sqrt δ;have Y:0<y:=Real.sqrt_pos.mpr D;have E:y^2=δ:=Real.sq_sqrt D.le
  rw[norm_div,Real.norm_eq_abs (δ^(3/2:ℝ)),abs_of_pos (Real.rpow_pos_of_pos D _),←sqrt_cube D.le]
  apply (div_le_div_of_nonneg_right (H _ D) (pow_nonneg Y.le 3)).trans_eq
  change δ^2*C/y^3=C*y;rw[←E];field_simp[Y.ne'] <;> ring

/-- No momentum or Matsubara cutoff remains. For 3/4<s<1 a single
analytic linear counterterm suffices on the stable side. The stable
real and unstable imaginary coefficients have been integrated separately. -/
theorem uncut_thermal_cusp {s ref:ℝ}(W:3/4<s)(U:s<1)(R:criticalRobin s<ref):
    (∀δ≥0,(∀n:ℤ,IntegrableOn (stableInt s δ n) (Ioi (0:ℝ))) ∧
      Summable (fun n:ℤ=>∫k in Ioi (0:ℝ),‖stableInt s δ n k‖)) ∧
    Tendsto (fun δ:ℝ=>fullStable s δ/δ^(3/2:ℝ)) (𝓝[>]0) (𝓝 (-indexAmplitude s)) ∧
    Tendsto (fun δ:ℝ=>phaseTrace s (criticalRobin s-δ) ref/δ^(3/2:ℝ)) (𝓝[>]0) (𝓝 (indexAmplitude s)):=by
  have S:0<s:=by linarith
  have P:1<uvExponent s:=by unfold uvExponent;linarith
  obtain ⟨C,_,H⟩:=cutoff_removal S U zero_lt_one P
  have J:=quadratic_vs_cusp (f:=fun δ=>fullStable s δ-stableMode s 1 δ 0) (C:=C) (fun δ D=>(H δ D.le).2.2)
  refine ⟨fun δ D=>⟨(H δ D).1,(H δ D).2.1⟩,?_,(thermal_index_onset S U R).2⟩
  have A:=J.add (stable_zero_cusp S U zero_lt_one);rw[zero_add] at A;apply A.congr;intro δ;change (_-_)/_+_/_=_;ring
#print axioms uncut_thermal_cusp
end
end AdS4CFT3.Scalar.Thermal
