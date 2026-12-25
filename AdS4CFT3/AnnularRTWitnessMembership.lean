import AdS4CFT3.AnnularRTRevolvedTopologies
import AdS4CFT3.AnnularRTSharpRoundTrial
import AdS4CFT3.AnnularRTAdmissibleRoundFit

/-!
# Fixed-circle upper witnesses are honest finite polar atlases

The charted-competitor infimum has actual admissible comparison families
on both sides. The connected sheet uses the fitted embedded catenoid and
the disconnected family uses hemispheres of radius √(r²+δ²). Pole
points have zero raw area and are the unmarked axis endpoints in every
ordinary slice.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

def clippedMeridian (a r R δ : ℝ) : MeridianCurve :=
  ⟨zeta a,fittedLog a r R δ,tVelocity a,fun s=>fitSlope a r R δ*waistSpeed a s⟩

def fittedSheet {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (r R δ : ℝ)
    (L : exactAngle a r δ∈Ioo (0:ℝ) (π/2)) (H : exactAngle a R δ∈Ioo (0:ℝ) (π/2)) : RevolvedStrip where
  c := clippedMeridian a r R δ
  lo := exactAngle a r δ
  hi := π-exactAngle a R δ
  ordered := by linarith only [L.2,H.2]
  tangent := fun s=>⟨tVelocity_is_derivative a s,fitted_log_d A r R δ s⟩
  rateT := continuous_const.mul continuous_cos
  rateU := continuous_const.mul (waistSpeed_cont A)
  height := fun s S=>Ioo_subset_Ioc_self (zeta_interior A ⟨L.1.trans_le S.1,by linarith only [H.1,S.2]⟩)
  offAxis := fun s S=>(zeta_interior A ⟨L.1.trans S.1,by linarith only [H.1,S.2]⟩).2

private theorem end_extensional {p q : FiberEnd} (x : p.height=q.height) (y : p.scale=q.scale) : p=q := by
  cases p; cases q; simp_all

theorem connected_has_fixed_atlas {a r R : ℝ} (A : a∈Ioo (0:ℝ) 1) (rp : 0<r) (sep : r<R) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∃m:FinitePolarAtlas (circularRim r δ) (circularRim R δ) 1,
      m.area=2*π*fixedConnected a r R δ := by
  have G := (source_gap_tends A rp (rp.trans sep)).eventually_const_lt (mul_pos (by norm_num : (0:ℝ)<2) (halfWidth_positive A))
  filter_upwards [exact_angle_spec rp A.1,exact_angle_spec (rp.trans sep) A.1,G,fixed_family_area_eq A rp (rp.trans sep)] with δ L H gap area
  let f := fittedSheet A r R δ L.1 H.1
  have left : f.start=circularRim r δ := by
    apply end_extensional L.2
    change fittedLog a r R δ (exactAngle a r δ)=(circularRim r δ).scale
    simp [fittedLog]
  have right : f.stop=circularRim R δ := by
    have Z : zeta a (π-exactAngle a R δ)=(circularRim R δ).height := by simpa only [zeta,sin_pi_sub] using H.2
    have U : fittedLog a r R δ (π-exactAngle a R δ)=(circularRim R δ).scale := by
      change (circularRim r δ).scale+(2*cutoffWidth r R δ/sourceGap a r R δ)*sourceGap a r R δ=_
      rw [div_mul_cancel₀ _ gap.ne']; unfold cutoffWidth; ring
    exact end_extensional Z U
  rw [←left,←right]; refine ⟨annulusAtlas f,?_⟩
  rw [annulus_atlas_area,area]; rfl

def capMeridian (p : FiberEnd) : MeridianCurve := ⟨fun s=>1-s,fun _=>p.scale,fun _=> -1,fun _=>0⟩
def singleCap (p : FiberEnd) (I : p.height∈Ioo (0:ℝ) 1) : RevolvedStrip where
  c := capMeridian p
  lo := 0
  hi := 1-p.height
  ordered := (sub_pos.mpr I.2).le
  tangent := by
    intro s
    change HasDerivAt (fun x:ℝ=>1-x) (-1) s ∧ HasDerivAt (fun _:ℝ=>p.scale) 0 s
    exact ⟨(hasDerivAt_id' s).const_sub 1,hasDerivAt_const s _⟩
  rateT := continuous_const
  rateU := continuous_const
  height := by intro s S; change 1-s∈Ioc (0:ℝ) 1; constructor <;> linarith only [I.1,S.1,S.2]
  offAxis := by intro s S; change 1-s<1; linarith only [S.1]

theorem single_cap_end (p : FiberEnd) (I : p.height∈Ioo (0:ℝ) 1) :
    (singleCap p I).start.height=1 ∧ (singleCap p I).stop=p := by
  cases p with | mk t u => simp [RevolvedStrip.start,RevolvedStrip.stop,singleCap,capMeridian]

theorem single_cap_mass (p : FiberEnd) (I : p.height∈Ioo (0:ℝ) 1) : (singleCap p I).mass=1/p.height-1 := by
  let b := 1-p.height
  have B : (0:ℝ)≤b := (sub_pos.mpr I.2).le
  have P (s : ℝ) (S : s∈uIcc 0 b) : 0<1-s := by
    rw [uIcc_of_le B] at S; dsimp [b] at S; linarith only [I.1,S.2]
  have D (s : ℝ) (S : s∈uIcc 0 b) : HasDerivAt (fun t:ℝ=>1/(1-t)) (1/(1-s)^2) s := by
    apply ((hasDerivAt_const s (1:ℝ)).fun_div ((hasDerivAt_id' s).const_sub 1) (P s S).ne').congr_deriv
    ring
  have C : IntervalIntegrable (fun t:ℝ=>1/(1-t)^2) volume 0 b :=
    (continuousOn_const.div ((continuous_const.sub continuous_id).continuousOn.pow 2)
      (fun s S=>pow_ne_zero 2 (P s S).ne')).intervalIntegrable
  have e (s : ℝ) : (capMeridian p).cost s=1/(1-s)^2 := by simp [MeridianCurve.cost,capMeridian,meridianLength]
  change (∫s in (0:ℝ)..b,(capMeridian p).cost s)=_
  simp_rw [e]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt D C]; simp [b]

theorem disconnected_has_fixed_atlas {r R δ : ℝ} (rp : 0<r) (Rp : 0<R) (D : 0<δ) :
    ∃m:FinitePolarAtlas (circularRim r δ) (circularRim R δ) 2,m.area=2*π*fixedDisconnected r R δ := by
  let m := singleCap (circularRim r δ) (circular_rim_height rp D)
  let n := singleCap (circularRim R δ) (circular_rim_height Rp D)
  obtain ⟨a,L⟩ := single_cap_end (circularRim r δ) (circular_rim_height rp D)
  obtain ⟨b,H⟩ := single_cap_end (circularRim R δ) (circular_rim_height Rp D)
  change m.stop=circularRim r δ at L; change n.stop=circularRim R δ at H
  rw [←L,←H]; refine ⟨capsAtlas m n a b,?_⟩; rw [caps_atlas_area]
  have hi (x : ℝ) (p : 0<x) : δ≤sphereRadius x δ :=
    ((lt_sqrt D.le).mpr (by linarith only [sq_pos_of_pos p])).le
  have F := disconnected_finite_exact D (hi r rp) (hi R Rp)
  dsimp only [m,n]; rw [single_cap_mass,single_cap_mass]
  change _*((1/(δ/sphereRadius r δ)-1)+(1/(δ/sphereRadius R δ)-1))=_*disconnectedPhysical _ _ _
  simp only [one_div_div,add_div] at F ⊢; congr 1; linarith only [F]

#print axioms connected_has_fixed_atlas
#print axioms disconnected_has_fixed_atlas
end AdS4CFT3.AnnularRT
