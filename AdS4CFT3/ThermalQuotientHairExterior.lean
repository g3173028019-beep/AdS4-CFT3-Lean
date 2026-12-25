import AdS4CFT3.ThermalQuotientHairTemperature

/-! The isothermal hairy solutions have no further zero of the blackening
factor, jointly in all exterior radii for sufficiently small amplitude.
The exact scalar source is nonzero for a≠0. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

lemma qHairK_small (g γ:ℝ):∀ᶠ a:ℝ in 𝓝 0,|a^2| *‖qKSection g γ (qHairParam g γ a)‖<1:=by
  have H:=(qSection_smooth g γ (qBaseY g γ)).2.2.continuousAt.norm.tendsto.comp (qHairParam_limit g γ)
  have S:Tendsto (fun a:ℝ=>|a^2|) (𝓝 0) (𝓝 0):=by
    have C:Continuous (fun a:ℝ=>|a^2|):=by fun_prop
    simpa using (C.continuousAt (x:=0)).tendsto
  have C:=S.mul H
  exact (show Tendsto (fun a:ℝ=>|a^2| *‖qKSection g γ (qHairParam g γ a)‖) (𝓝 0) (𝓝 0) by simpa[Function.comp_def] using C).eventually (Iio_mem_nhds zero_lt_one)
theorem globally_regular_hair_exterior (g γ:ℝ):∀ᶠ a:ℝ in 𝓝 0,∀u∈Ioo (0:ℝ) 1,
    let R:=qHairR g γ a;let v:=qHairSolution g γ a;let m:=qAreaMass g γ (qShapeShift R) v
    0<qBlack (R/sqrt u) (qVacMass R+R^3*m u):=by
  filter_upwards[qHair_eventual g γ,hair_cone_exact g γ,qHairK_small g γ] with a Y C B u U
  let R:=qHairR g γ a;let v:=qHairSolution g γ a;let w:=qHairParam g γ a;let e:QInterval:=⟨u,Ioo_subset_Icc_self U⟩
  let t:=qHairT g γ a;let m:=qAreaMass g γ t v u
  have H:=qHair_Kmetric g γ a Y U
  have E:|a^2*qKSection g γ w e|<1:=by rw[abs_mul];exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((qKSection g γ w).norm_coe_le_norm e) (abs_nonneg _)) B
  have K:0<1+a^2*qKSection g γ w e:=by linarith[(abs_lt.mp E).1]
  have P:0<qP u:=mul_pos (sub_pos.mpr U.2) (Real.rpow_pos_of_pos U.1 _)
  change qAreaP t u-2*u*m=(1+a^2*qKSection g γ w e)*qP u at H
  have M:0<qAreaP t u-2*u*m:=H.symm ▸ mul_pos K P
  have A:0<R:=C.1;have V:0<sqrt u:=Real.sqrt_pos.mpr U.1;have T:qShapeShift R=t:=C.2.1
  have Q:=qSchwarzschild_weight A U.1;change sqrt u*qBlack (R/sqrt u) (qVacMass R)/R^2=qAreaP (qShapeShift R) u at Q;rw[T] at Q
  have D:qBlack (R/sqrt u) (qVacMass R+R^3*m)=qBlack (R/sqrt u) (qVacMass R)-2*R^2*sqrt u*m:=by unfold qBlack;field_simp[A.ne',V.ne'] <;> ring
  have J:sqrt u*qBlack (R/sqrt u) (qVacMass R+R^3*m)/R^2=qAreaP t u-2*u*m:=by
    rw[D,←Q];field_simp[A.ne'];linear_combination (-2*R^2*m)*(Real.sq_sqrt U.1.le)
  change 0<qBlack (R/sqrt u) (qVacMass R+R^3*qAreaMass g γ (qShapeShift R) v u)
  rw[T];change 0<qBlack (R/sqrt u) (qVacMass R+R^3*m)
  rw[←J] at M;exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right (pow_pos A 2)).mp M) V.le
theorem hair_nontrivial {a:ℝ}(A:a≠0)(z:QProfile):¬(∀u∈Ioo (0:ℝ) 1,qHairField a z u=0):=by
  intro Z;have C:=(qHairH_reg a z).hcont 0 (left_mem_Icc.mpr zero_le_one)
  rw[ContinuousWithinAt,nhdsWithin_Icc_eq_nhdsGE zero_lt_one,qHairH_zero] at C
  have L:Tendsto (qHairH a z) (𝓝[>]0) (𝓝 a):=C.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have H:qHairH a z=ᶠ[𝓝[>](0:ℝ)] (fun _=>0):=by
    filter_upwards[Ioo_mem_nhdsGT zero_lt_one] with u U;exact (mul_eq_zero.mp (Z u U)).resolve_left (qStatic_pos U.1).ne'
  exact A (tendsto_nhds_unique L (tendsto_const_nhds.congr' H.symm))
#print axioms globally_regular_hair_exterior
#print axioms hair_nontrivial
end
end AdS4CFT3.Scalar.Thermal
