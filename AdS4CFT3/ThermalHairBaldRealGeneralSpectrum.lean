import AdS4CFT3.ThermalHairBaldRealGeneralPhysicalMode
import Mathlib.Topology.Order.IntermediateValue

/-!
# Complete actual nonnegative-real spectrum at general warm radius

For every R>0 with 3R²>1, every λ>0 with 4λ+9R²≥6, and real
κ in any positive BF subtraction scale, the scalar spectrum has the
exact criticality classification: above the genuine static response
no nonnegative-real mode; at it only a genuine static mode; below
it exactly one positive real exponent and no static mode. The
construction is nonperturbative in R and z and does not rely on the
unit-radius hypergeometric identity.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.RealGeneral
open Set Filter Real
open scoped Topology

variable {R lam μ κ : ℝ} {rp : 0<R} {hot : 1<3*R^2}

theorem unique_positive_real_root (F : ResponseFamily R lam rp hot)
    (lp : 0<lam) (warm : 6≤4*lam+9*R^2) (mp : 0<μ):
    (∃! z : ℝ,0<z ∧ F.ratio μ z=κ) ↔ κ<F.ratio μ 0:=by
  have mono:=F.ratio_strictly_descends lp warm mp
  constructor
  · rintro ⟨z,⟨zp,e⟩,_⟩
    rw [←e]
    exact mono (show (0:ℝ)∈Ici 0 by simp) zp.le zp
  · intro h
    have t:=F.ratio_tends_atBot lp warm mp
    obtain ⟨b,bp,k⟩:=((eventually_gt_atTop (0:ℝ)).and (t.eventually (eventually_lt_atBot κ))).exists
    have C:ContinuousOn (F.ratio μ) (Icc 0 b):=(F.ratio_continuous lp warm μ).mono Icc_subset_Ici_self
    obtain ⟨z,zp,e⟩:=intermediate_value_Icc' bp.le C ⟨k.le,h.le⟩
    have p:0<z:=by
      by_contra! a
      have E:z=0:=le_antisymm a zp.1
      subst z;exact h.ne e.symm
    refine ⟨z,⟨p,e⟩,?_⟩
    intro w hw;exact mono.injOn hw.1.le p.le (hw.2.trans e.symm)

theorem exact_static_criticality (F : ResponseFamily R lam rp hot)
    (lp : 0<lam) (warm : 6≤4*lam+9*R^2) (mp : 0<μ):
    Nonempty (RegularMode R lam 0 μ κ) ↔ κ=F.ratio μ 0:=
  (regular_mode_iff_ratio F lp warm mp le_rfl).trans eq_comm

theorem exact_positive_real_spectrum (F : ResponseFamily R lam rp hot)
    (lp : 0<lam) (warm : 6≤4*lam+9*R^2) (mp : 0<μ):
    (∃! z : ℝ,0<z ∧ Nonempty (RegularMode R lam z μ κ)) ↔ κ<F.ratio μ 0:=by
  have E(z : ℝ):(0<z ∧ Nonempty (RegularMode R lam z μ κ)) ↔ (0<z ∧ F.ratio μ z=κ):=by
    constructor
    · rintro ⟨p,M⟩
      exact ⟨p,(regular_mode_iff_ratio F lp warm mp p.le).mp M⟩
    · rintro ⟨p,e⟩
      exact ⟨p,(regular_mode_iff_ratio F lp warm mp p.le).mpr e⟩
  rw [existsUnique_congr E,unique_positive_real_root F lp warm mp]

theorem above_static_threshold_no_real_modes (F : ResponseFamily R lam rp hot)
    (lp : 0<lam) (warm : 6≤4*lam+9*R^2) (mp : 0<μ)
    (H : F.ratio μ 0<κ):
    ∀z≥0,IsEmpty (RegularMode R lam z μ κ):=by
  intro z zp
  constructor
  intro M
  have j: F.ratio μ z=κ:=(regular_mode_iff_ratio F lp warm mp zp).mp ⟨M⟩
  have A:AntitoneOn (F.ratio μ) (Ici 0):=(F.ratio_strictly_descends lp warm mp).antitoneOn
  have n:=A (show (0:ℝ)∈Ici 0 by simp) zp zp
  linarith

theorem threshold_only_static (F : ResponseFamily R lam rp hot)
    (lp : 0<lam) (warm : 6≤4*lam+9*R^2) (mp : 0<μ):
    Nonempty (RegularMode R lam 0 μ (F.ratio μ 0)) ∧
      ∀z>0,IsEmpty (RegularMode R lam z μ (F.ratio μ 0)):=by
  refine ⟨(exact_static_criticality F lp warm mp).mpr rfl,?_⟩
  intro z zp
  constructor
  intro M
  have j: F.ratio μ z=F.ratio μ 0:=(regular_mode_iff_ratio F lp warm mp zp.le).mp ⟨M⟩
  have A:=F.ratio_strictly_descends lp warm mp (show (0:ℝ)∈Ici 0 by simp) zp.le zp
  exact A.ne j

theorem below_threshold_only_one_positive (F : ResponseFamily R lam rp hot)
    (lp : 0<lam) (warm : 6≤4*lam+9*R^2) (mp : 0<μ)
    (H : κ<F.ratio μ 0):
    IsEmpty (RegularMode R lam 0 μ κ) ∧
      ∃! z : ℝ,0<z ∧ Nonempty (RegularMode R lam z μ κ):=by
  refine ⟨⟨fun M=>H.ne ((exact_static_criticality F lp warm mp).mp ⟨M⟩)⟩,
    (exact_positive_real_spectrum F lp warm mp).mpr H⟩

#print axioms exact_static_criticality
#print axioms exact_positive_real_spectrum
#print axioms above_static_threshold_no_real_modes
#print axioms threshold_only_static
end AdS4CFT3.Scalar.Thermal.BF.RealGeneral
