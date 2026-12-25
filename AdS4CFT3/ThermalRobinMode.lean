import AdS4CFT3.ThermalRobinSimple

/-! Fixed-momentum thermal stability, uniqueness and simplicity of *every*
upper-half-plane Robin pole. The modal threshold is the true static
ingoing KG response and is not a putative static-mode ansatz. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology ComplexConjugate
noncomputable section

lemma imaginary_re (γ:ℝ):(imaginaryMode γ).re=0:=by simp [imaginaryMode,Complex.mul_re]
lemma imaginary_of_re_zero {ω:ℂ}(R:ω.re=0):ω=imaginaryMode ω.im:=Complex.ext (R.trans (imaginary_re _).symm) (imaginary_im _).symm
lemma mode_upper_slope {s γ:ℝ}(S:0<s)(U:s<1)(xi:ℝ)(Y:0<γ):
    (deriv (green s xi) (imaginaryMode γ)).re=0 ∧ 0<(deriv (green s xi) (imaginaryMode γ)).im:=by
  let c:=imaginaryMode γ;let κ:=euclidRobin s xi γ;let f:=fun z:ℂ=>green s xi z-(κ:ℂ)
  have W:0<c.im:=by rwa[imaginary_im]
  have Z:green s xi c=(κ:ℂ):=euclid_product _ _ _
  have A:=green_UHP S xi W
  have D:HasDerivAt f (deriv (green s xi) c) c:=A.differentiableAt.hasDerivAt.sub_const _
  rw[←D.deriv]
  apply right_germ_slope (A.sub analyticAt_const) (imaginary_re _) (sub_eq_zero.mpr Z)
  · intro E;apply nonconstant_den S U κ xi W;filter_upwards [E] with z e
    exact sub_eq_zero.mpr ((sub_eq_zero.mp e).symm)
  · have O:∀ᶠ z:ℂ in 𝓝 c,0<z.im:=Complex.continuous_im.continuousAt.tendsto.eventually_const_lt W
    filter_upwards [O] with z h R;change 0≤(green s xi z-(κ:ℂ)).im
    rw[Complex.sub_im,Complex.ofReal_im,sub_zero]
    rcases R.eq_or_lt with E|E
    · rw[imaginary_of_re_zero E.symm,euclid_product];simp
    · exact (retarded_quadrant S U h E).le

/-- The imaginary-axis transfer is strictly decreasing, including at
nonzero spatial momentum and away from the onset frequency. -/
theorem mode_euclid_deriv_neg {s γ:ℝ}(S:0<s)(U:s<1)(xi:ℝ)(Y:0<γ):
    deriv (euclidRobin s xi) γ<0:=by
  let c:=imaginaryMode γ;let d:=deriv (green s xi) c
  have W:0<c.im:=by rwa[imaginary_im]
  have A:HasDerivAt (green s xi) d c:=(green_UHP S xi W).differentiableAt.hasDerivAt
  have D:HasDerivAt (fun w:ℂ=>I*w) I (γ:ℂ):=by simpa only[id_eq,mul_one] using ((hasDerivAt_id (γ:ℂ)).const_mul I)
  have G:HasDerivAt (fun w:ℂ=>green s xi (I*w)) (d*I) (γ:ℂ):=(show HasDerivAt (green s xi) d (I*(γ:ℂ)) from A).comp (γ:ℂ) D
  have R:HasDerivAt (fun w:ℝ=>(green s xi (imaginaryMode w)).re) (d*I).re γ:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ G.comp_ofReal
  have E:(fun w:ℝ=>(green s xi (imaginaryMode w)).re)=euclidRobin s xi:=funext fun w=>by rw[euclid_product,Complex.ofReal_re]
  rw[E] at R;rw[R.deriv,Complex.mul_I_re];exact neg_neg_of_pos (mode_upper_slope S U xi Y).2
theorem mode_euclid_strict {s:ℝ}(S:0<s)(U:s<1)(xi:ℝ):StrictAntiOn (euclidRobin s xi) (Ici 0):=by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · intro x X;exact (euclid_cont S U xi X).continuousWithinAt
  · intro x X;rw[interior_Ici] at X;exact mode_euclid_deriv_neg S U xi X

lemma mode_root_iff {s κ γ xi:ℝ}(S:0<s)(U:s<1)(Y:0<γ):
    robinDen s κ xi (imaginaryMode γ)=0 ↔ euclidRobin s xi γ=κ:=by
  rw[robinDen_zero_iff S U ((imaginary_im γ).symm ▸ Y),euclid_product,Complex.ofReal_inj]

theorem all_growing_simple {s κ xi:ℝ}{ω:ℂ}(S:0<s)(U:s<1)(W:0<ω.im)(K:robinDen s κ xi ω=0):
    meromorphicOrderAt (mixedThermalGreen s κ xi) ω= -1:=by
  let f:=fun z:ℂ=>(κ:ℂ)-green s xi z;have A:=green_UHP S xi W
  have EA:AnalyticAt ℂ f ω:=analyticAt_const.sub A
  have F:f ω=0:=sub_eq_zero.mpr ((robinDen_zero_iff S U W).mp K).symm
  have T:ω=imaginaryMode ω.im:=imaginary_of_re_zero (real_robin_pure_imaginary S U W K)
  have P:0<(deriv (green s xi) ω).im:=by simpa only[←T] using (mode_upper_slope S U xi W).2
  have D:HasDerivAt f (-(deriv (green s xi) ω)) ω:=A.differentiableAt.hasDerivAt.const_sub _
  have N:deriv f ω≠0:=by rw[D.deriv,neg_ne_zero];intro E;rw[E,Complex.zero_im] at P;exact lt_irrefl _ P
  change meromorphicOrderAt (f⁻¹) ω= -1
  rw[meromorphicOrderAt_inv,EA.meromorphicOrderAt_eq,EA.analyticOrderAt_eq_one_of_zero_deriv_ne_zero F N];rfl
lemma thermal_pole_iff_root {s κ xi:ℝ}{ω:ℂ}(S:0<s)(U:s<1)(W:0<ω.im):
    meromorphicOrderAt (mixedThermalGreen s κ xi) ω<0 ↔ robinDen s κ xi ω=0:=by
  refine ⟨?_,growing_pole S U W⟩;intro P;by_contra N
  have H:=mt (robinDen_zero_iff S U W).mpr N
  have A:AnalyticAt ℂ (mixedThermalGreen s κ xi) ω:=(analyticAt_const.sub (green_UHP S xi W)).inv (sub_ne_zero.mpr (Ne.symm H))
  exact (not_lt_of_ge A.meromorphicOrderAt_nonneg) P

/-- Necessary and sufficient modal threshold, with no off-axis exceptions. -/
theorem fixed_momentum_threshold {s κ xi:ℝ}(S:0<s)(U:s<1):
    (∃ω:ℂ,0<ω.im ∧ meromorphicOrderAt (mixedThermalGreen s κ xi) ω<0) ↔ κ<euclidRobin s xi 0:=by
  constructor
  · rintro ⟨ω,W,K⟩;have H:=(thermal_pole_iff_root S U W).mp K
    have T:=imaginary_of_re_zero (real_robin_pure_imaginary S U W H)
    have E:euclidRobin s xi ω.im=κ:=(mode_root_iff S U W).mp (T ▸ H)
    exact E ▸ mode_euclid_strict S U xi (show (0:ℝ)∈Ici (0:ℝ) from le_refl (0:ℝ)) W.le W
  · intro K;obtain ⟨γ,Y,H⟩:=imaginary_robin_mode S U K
    exact ⟨imaginaryMode γ,(imaginary_im _).symm ▸ Y,growing_pole S U ((imaginary_im _).symm ▸ Y) H⟩

/-- Below its static threshold each fixed momentum has precisely one
growing retarded pole in the *entire* UHP, not just on the imaginary axis. -/
theorem unique_modal_pole {s κ xi:ℝ}(S:0<s)(U:s<1)(K:κ<euclidRobin s xi 0):
    ∃!ω:ℂ,0<ω.im ∧ meromorphicOrderAt (mixedThermalGreen s κ xi) ω<0:=by
  obtain ⟨γ,Y,H⟩:=imaginary_robin_mode S U K
  have W:0<(imaginaryMode γ).im:=by rwa[imaginary_im]
  refine ⟨imaginaryMode γ,⟨W,growing_pole S U W H⟩,?_⟩;rintro ω ⟨V,P⟩
  have E:=(thermal_pole_iff_root S U V).mp P
  have T:=imaginary_of_re_zero (real_robin_pure_imaginary S U V E)
  have Z:euclidRobin s xi ω.im=κ:=(mode_root_iff S U V).mp (T ▸ E)
  have L:ω.im=γ:=(mode_euclid_strict S U xi).injOn V.le Y.le (Z.trans ((mode_root_iff S U Y).mp H).symm)
  exact T.trans (congrArg imaginaryMode L)

#print axioms fixed_momentum_threshold
#print axioms unique_modal_pole
#print axioms all_growing_simple
end
end AdS4CFT3.Scalar.Thermal
