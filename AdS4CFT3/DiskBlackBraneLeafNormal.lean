import AdS4CFT3.DiskBlackBraneVerticalProjection
import AdS4CFT3.DiskBlackBraneOpticalSubcalibration

/-!
# Genuine disk unit normal and its planar radial divergence

The outward/upward components in optical coordinates are B/Q and −s/Q
for s=dρ/dz<0. Extending them vertically does not require differentiating
the whole family with respect to its boundary radius. Along one actual
disk the derivative of ρ nᵣ equals −ρ κ(z) n_z, an exact consequence
of the fixed-depth Euler equation. The formula determines the entire
off-disk divergence from the optical warp alone.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

def normalR (M z s : ℝ) := opticalStretch M z/depthRoot M z s
def normalZ (M z s : ℝ) := -s/depthRoot M z s
def leafNormalR (M R ρ : ℝ) :=
  let z := properAltitude M R ρ
  normalR M z (transverseSlope M R z)
def leafNormalZ (M R ρ : ℝ) :=
  let z := properAltitude M R ρ
  normalZ M z (transverseSlope M R z)

theorem meridional_unit_normal {M z s : ℝ} (ext : M*z^3<1) :
    (normalZ M z s)^2+(normalR M z s)^2=1 := by
  unfold normalZ normalR; field_simp [(depthRoot_pos ext s).ne']
  linarith only [depthRoot_square ext s,opticalStretch_sq ext]

theorem leaf_unit_normal {M R ρ : ℝ} (hM : 0≤M) (hr : 0<R) (hρ : ρ∈Ioo (0:ℝ) R) :
    (leafNormalZ M R ρ)^2+(leafNormalR M R ρ)^2=1 :=
  meridional_unit_normal (depth_branch_exterior hM hr (Ioo_subset_Ioc_self (properAltitude_inside hM hr hρ)))

theorem leafNormalZ_pos {M R ρ : ℝ} (hM : 0≤M) (hr : 0<R) (hρ : ρ∈Ioo (0:ℝ) R) :
    0<leafNormalZ M R ρ := by
  have H := properAltitude_inside hM hr hρ
  exact div_pos (neg_pos.mpr (transverseSlope_neg hM hr H))
    (depthRoot_pos (depth_branch_exterior hM hr (Ioo_subset_Ioc_self H)) _)

private theorem cancel_normal {B Q g z ρ s : ℝ} (B0 : B≠0) (Q0 : Q≠0) (z0 : z≠0) (r0 : ρ≠0)
    (sq : Q^2=B^2+s^2) :
    s*B/Q+ρ*((g/(2*B)*Q-B*((g+2*s*((B^2+s^2)/ρ+2*s*(B^2+s^2)/(z*B^2)+s*g/(2*B^2)))/(2*Q)))/Q^2)=
      s*(-ρ*(-2/(z*B))*(-s/Q)) := by
  field_simp [B0,Q0,z0,r0]
  linear_combination (norm := ring_nf) (2*B^2*s*z+g*z*ρ+4*s^2*ρ)*sq

theorem radial_normal_pulled {M R z : ℝ} (hM : 0≤M) (hr : 0<R) (hz : z∈Ioo (0:ℝ) (capDepth M R)) :
    HasDerivAt (fun y=>transverseExtent M R y*normalR M y (transverseSlope M R y))
      (transverseSlope M R z*(-transverseExtent M R z*warpSlope M z*normalZ M z (transverseSlope M R z))) z := by
  let ρ := transverseExtent M R z
  let s := transverseSlope M R z
  have E := depth_branch_exterior hM hr (Ioo_subset_Ioc_self hz)
  have J := physical_depth_euler hM hr hz
  have D := fixedDepth_dimension_derivative hM hr hz
  have A := opticalStretch_d E
  have Q := ((radialMetric_d E).fun_add (J.fun_pow 2)).sqrt (add_pos_of_pos_of_nonneg (radialMetric_pos E) (sq_nonneg _)).ne'
  have G := D.fun_mul (A.fun_div Q (depthRoot_pos E s).ne')
  apply G.congr_deriv
  let B := opticalStretch M z
  let T := depthRoot M z s
  let g := radialMetricPrime M z
  have b2 : B^2=radialMetric M z := opticalStretch_sq E
  have t2 : T^2=B^2+s^2 := (depthRoot_square E s).trans (congrArg (·+s^2) b2.symm)
  have K := cancel_normal (B:=B) (Q:=T) (s:=s) (g:=g) (opticalStretch_pos E).ne' (depthRoot_pos E s).ne'
    hz.1.ne' (transverseExtent_pos hM hr hz).ne' t2
  change s*(B/T)+ρ*((g/(2*B)*T-B*((g+((2:ℕ):ℝ)*s^(2-1)*depthAccel M z ρ s)/(2*T)))/T^2)=s*(-ρ*(-2/(z*B))*(-s/T))
  unfold depthAccel; rw [←b2]
  norm_num only [Nat.reduceSub,pow_one,Nat.cast_ofNat]
  convert K using 1 <;> ring

theorem leafNormal_radial_divergence {M R ρ : ℝ} (hM : 0≤M) (hr : 0<R) (hρ : ρ∈Ioo (0:ℝ) R) :
    HasDerivAt (fun x=>x*leafNormalR M R x) (-ρ*warpSlope M (properAltitude M R ρ)*leafNormalZ M R ρ) ρ := by
  have H := properAltitude_inside hM hr hρ
  have D := (radial_normal_pulled hM hr H).comp ρ (properAltitude_d hM hr hρ)
  apply (D.congr_of_eventuallyEq ?_).congr_deriv
  · rw [(properAltitude_spec hM hr (Ioo_subset_Icc_self hρ)).2]
    change _*(_*_*leafNormalZ M R ρ)*_=_
    field_simp [(transverseSlope_neg hM hr H).ne]
  · filter_upwards [Ioo_mem_nhds hρ.1 hρ.2] with x hx
    change _=transverseExtent M R (properAltitude M R x)*leafNormalR M R x
    rw [(properAltitude_spec hM hr (Ioo_subset_Icc_self hx)).2]

def reducedDivergence (M R ρ z : ℝ) :=
  opticalDensity M z*leafNormalZ M R ρ*(warpSlope M z-warpSlope M (properAltitude M R ρ))

theorem off_leaf_divergence_sign {M R ρ z : ℝ} (hM : 0≤M) (hr : 0<R) (hρ : ρ∈Ioo (0:ℝ) R)
    (hz : 0<z) (ext : M*z^3<1) : (0<reducedDivergence M R ρ z ↔ properAltitude M R ρ<z) ∧
      (reducedDivergence M R ρ z<0 ↔ z<properAltitude M R ρ) := by
  let u := properAltitude M R ρ
  have U := properAltitude_inside hM hr hρ
  have eu := depth_branch_exterior hM hr (Ioo_subset_Ioc_self U)
  have W := mul_pos (opticalDensity_pos hz ext) (leafNormalZ_pos hM hr hρ)
  unfold reducedDivergence
  have neg (d : ℝ) : opticalDensity M z*leafNormalZ M R ρ*d<0 ↔ d<0 := by
    constructor
    · intro H; by_contra! q; exact H.not_ge (mul_nonneg W.le q)
    · exact mul_neg_of_pos_of_neg W
  rw [mul_pos_iff_of_pos_left W,neg,sub_pos,sub_neg]
  rcases lt_trichotomy z u with l|e|g
  · have L := warpSlope_lt hM hz l eu; exact ⟨⟨fun f=>False.elim (L.not_gt f),fun f=>False.elim (l.not_gt f)⟩,iff_of_true L l⟩
  · change z=properAltitude M R ρ at e; simp [e]
  · have L := warpSlope_lt hM U.1 g ext; exact ⟨iff_of_true L g,⟨fun f=>False.elim (L.not_gt f),fun f=>False.elim (g.not_gt f)⟩⟩

#print axioms leafNormal_radial_divergence
#print axioms off_leaf_divergence_sign
end AdS4CFT3.DiskThermal.BlackBrane
