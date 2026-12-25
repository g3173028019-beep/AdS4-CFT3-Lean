import AdS4CFT3.DiskQESCovariantConeConvolution

/-!
# Strong two-normal HRT equation for every continuous rim datum

The weighted normal currents of the actual angular convolution are
the corresponding averages of the elementary kernel currents.
Differentiating them on compact interior sub-bands leaves the average
of their pointwise zero sum. This solves the interior boundary-value
equation without a Fourier-series smoothness assumption.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.ConeKernel
open Covariant

def rSlope (t φ : ℝ) := radial t φ*t^2/lat t^2
def aSlope (t φ : ℝ) := angular t φ*t^2*lat t^2
def extension (b : ℝ→ℝ) := average bulk b

theorem lat_cont : Continuous lat := by unfold lat; fun_prop
theorem den_cont : Continuous (fun z:ℝ×ℝ=>denom z.1 z.2) := by
  unfold denom; exact continuous_const.sub ((lat_cont.comp continuous_fst).mul (continuous_cos.comp continuous_snd))

def atPoint (F : ℝ→ℝ→ℝ) (t φ : ℝ) := ContinuousAt (fun q:ℝ×ℝ=>F q.1 q.2) (t,φ)

theorem kernel_atPoint {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) :
    atPoint bulk t φ ∧ atPoint radial t φ ∧ atPoint angular t φ ∧ atPoint radialDiv t φ ∧
    atPoint angularDiv t φ ∧ atPoint rSlope t φ ∧ atPoint aSlope t φ := by
  have x : ContinuousAt (fun z:ℝ×ℝ=>z.1) (t,φ) := continuousAt_fst
  have a : ContinuousAt (fun z:ℝ×ℝ=>lat z.1) (t,φ) := (lat_cont.comp continuous_fst).continuousAt
  have d:=den_cont.continuousAt (x:=(t,φ))
  have c : ContinuousAt (fun z:ℝ×ℝ=>cos z.2) (t,φ) := (continuous_cos.comp continuous_snd).continuousAt
  have s : ContinuousAt (fun z:ℝ×ℝ=>sin z.2) (t,φ) := (continuous_sin.comp continuous_snd).continuousAt
  have n (k:ℕ) := pow_ne_zero k (denom_pos T φ).ne'
  have m:=mul_ne_zero (lat_data T).1.ne' (n 3)
  have j : atPoint radial t φ := (((a.pow 2).const_mul 3).div (d.pow 2) (n 2)).sub
    (((((x.pow 2).const_mul 2).mul a).mul c).div (d.pow 3) (n 3))
  have k : atPoint angular t φ := (((x.const_mul (-2)).mul s).div (a.mul (d.pow 3)) m)
  have v : atPoint radialDiv t φ := ((((x.const_mul (-6)).div (d.pow 2) (n 2)).sub
    ((((x.const_mul 10).mul a).mul c).div (d.pow 3) (n 3)))).add
    ((((x.pow 3).const_mul 2).mul c).div (a.mul (d.pow 3)) m) |>.add
      ((((x.pow 3).const_mul 6).mul (c.pow 2)).div (d.pow 4) (n 4))
  have g : atPoint angularDiv t φ := (((x.const_mul (-2)).mul c).div (a.mul (d.pow 3)) m).add
    (((x.const_mul 6).mul (s.pow 2)).div (d.pow 4) (n 4))
  refine ⟨(x.pow 3).div (d.pow 2) (n 2),j,k,v,g,?_,?_⟩
  · exact (ContinuousAt.mul j (x.pow 2)).div (a.pow 2) (pow_ne_zero 2 (lat_data T).1.ne')
  · exact (ContinuousAt.mul k (x.pow 2)).mul (a.pow 2)

theorem kernel_regular : Regular bulk ∧ Regular radial ∧ Regular angular ∧ Regular radialDiv ∧
    Regular angularDiv ∧ Regular rSlope ∧ Regular aSlope := by
  exact ⟨fun _ T φ=>(kernel_atPoint T φ).1,fun _ T φ=>(kernel_atPoint T φ).2.1,
    fun _ T φ=>(kernel_atPoint T φ).2.2.1,fun _ T φ=>(kernel_atPoint T φ).2.2.2.1,
    fun _ T φ=>(kernel_atPoint T φ).2.2.2.2.1,fun _ T φ=>(kernel_atPoint T φ).2.2.2.2.2.1,
    fun _ T φ=>(kernel_atPoint T φ).2.2.2.2.2.2⟩

theorem weighted_slopes {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) :
    radialWeight t*rSlope t φ=radial t φ ∧ angularWeight t*aSlope t φ=angular t φ := by
  change ((1-t^2)/t^2)*_= _ ∧ (1/(t^2*(1-t^2)))*_=_
  rw [←(lat_data T).2.2]; unfold rSlope aSlope
  constructor <;> field_simp [T.1.ne',(lat_data T).1.ne']

theorem kernel_jets {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) :
    HasDerivAt (fun x=>bulk x φ) (rSlope t φ) t ∧ HasDerivAt (bulk t) (aSlope t φ) φ := by
  have D:=denom_radial T φ; have E:=denom_angular t φ; have n:=pow_ne_zero 2 (denom_pos T φ).ne'
  have P:=((hasDerivAt_id' t).fun_pow 3).fun_div (D.fun_pow 2) n
  have Q:=(hasDerivAt_const φ (t^3)).fun_div (E.fun_pow 2) n
  have W:=true_currents T φ; have C:=weighted_slopes T φ
  have rp : radialWeight t≠0 := (div_pos (Renyi.Disk.gap T.1.le T.2) (sq_pos_of_pos T.1)).ne'
  have ap : angularWeight t≠0 := (one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (Renyi.Disk.gap T.1.le T.2))).ne'
  refine ⟨P.congr_deriv ?_, Q.congr_deriv ?_⟩
  · rw [←P.deriv]; exact mul_left_cancel₀ rp (W.1.trans C.1.symm)
  · rw [←Q.deriv]; exact mul_left_cancel₀ ap (W.2.trans C.2.symm)

theorem average_factor {F J : ℝ→ℝ→ℝ} {t c : ℝ} (id : ∀θ,c*F t θ=J t θ) (b : ℝ→ℝ) (φ : ℝ) :
    c*average F b t φ=average J b t φ := by
  unfold average; rw [←mul_div_assoc,←intervalIntegral.integral_const_mul]
  congr 1; apply intervalIntegral.integral_congr; intro x _
  change c*(F t (φ-x)*b x)=J t (φ-x)*b x
  rw [←id]; ring

theorem extension_currents {b : ℝ→ℝ} (C : Continuous b) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) :
    radialCurrent (extension b) φ t=average radial b t φ ∧ angleCurrent (extension b) t φ=average angular b t φ := by
  obtain ⟨K,_,_,_,_,R,A⟩:=kernel_regular
  have J:=(average_radial K R (fun _ H y=>(kernel_jets H y).1) C T φ).deriv
  have V:=(average_angle K A (fun _ H y=>(kernel_jets H y).2) C T φ).deriv
  unfold radialCurrent angleCurrent extension; rw [J,V]
  exact ⟨average_factor (fun y=>(weighted_slopes T y).1) b φ,average_factor (fun y=>(weighted_slopes T y).2) b φ⟩

theorem extension_extremal {b : ℝ→ℝ} (C : Continuous b) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) :
    transverseEuler (extension b) t φ=0 := by
  obtain ⟨_,R,A,RD,AD,_,_⟩:=kernel_regular
  have V : HasDerivAt (radialCurrent (extension b) φ) (average radialDiv b t φ) t := by
    apply (average_radial R RD (fun _ U y=>radial_jet U y) C T φ).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with u U using (extension_currents C U φ).1
  have J : angleCurrent (extension b) t=average angular b t := funext (fun y=>(extension_currents C T y).2)
  have W:=average_angle A AD (fun _ U y=>angular_jet U y) C T φ
  unfold transverseEuler; rw [V.deriv,J,W.deriv]; unfold average
  rw [←add_div,←intervalIntegral.integral_add ((integrand_continuous RD T C φ).intervalIntegrable ..)
    ((integrand_continuous AD T C φ).intervalIntegrable ..)]
  have Z (y : ℝ) : radialDiv t (φ-y)*b y+angularDiv t (φ-y)*b y=0 := by rw [←add_mul,flux_cancel T,zero_mul]
  simp_rw [Z]; simp

#print axioms extension_currents
#print axioms extension_extremal
end AdS4CFT3.DiskQES.ConeKernel
