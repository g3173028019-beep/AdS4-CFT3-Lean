import AdS4CFT3.ThermalHairPolarIngoingContraction

/-!
# Shrinking a true horizon chart without losing uniform inverse bounds

The inverse constants come from a fixed parent interval and are preserved
by restriction. A simple smallness argument then chooses one subinterval
working simultaneously for all complex input traces C,V. The slope/shift
state is a genuine Banach fixed point of the unscaled physical equations.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Ingoing
open Set Filter
open scoped Topology

variable {R b t l k : ℝ} {w m : ℝ→ℂ} {p : ℝ→ℝ} {mH : ℂ}

def InverseData.shrink (A : InverseData R b l k w p m mH) (rt : R<t) (tb : t≤b) :
    InverseData R t l k w p m mH where
  slab:=
    let sub:Ioc R t⊆Ioc R b:=fun _ q=>⟨q.1,q.2.trans tb⟩
    ⟨rt,A.slab.lower,A.slab.cap,A.slab.phase.mono sub,A.slab.load.mono sub,A.slab.principal.mono sub,
      fun x e=>A.slab.nonzero x (sub e),A.slab.order.mono sub,fun x e=>A.slab.bounded x (sub e),
      fun x e=>A.slab.linear x (sub e)⟩
  simple:=A.simple
  normalTrace:=A.normalTrace
  weighted x e:=A.weighted x ⟨e.1,e.2.trans_le tb⟩
  loadTrace:=A.loadTrace
  inversion:=A.inversion

def cutPath (tb : t≤b) (f : Jost.Path R b) : Jost.Path R t :=
  ⟨fun x=>f ⟨x.val,⟨x.property.1,x.property.2.trans tb⟩⟩,f.continuous.comp (continuous_subtype_val.subtype_mk _)⟩

def cutCoeffs (tb : t≤b) (A : Coefficients R b) : Coefficients R t := fun i j=>cutPath tb (A i j)

lemma cut_bound (tb : t≤b) (f : Jost.Path R b) : ‖cutPath tb f‖≤‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  exact fun x=>f.norm_coe_le_norm _

lemma row_bound (tb : t≤b) (A : Coefficients R b) (i : Fin 3) (j : Fin 2) :
    ‖cutCoeffs tb A i j‖≤‖A‖ := (cut_bound tb _).trans ((norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i))

lemma speed_cut_bound (rt : R≤t) (tb : t≤b) {L : ℝ} (lp : 0≤L) {S : Jost.Path R b}
    (H : ∀ x : Icc R b,‖S x‖≤L*(x.val-R)) : ‖cutPath tb S‖≤L*(t-R) := by
  apply (ContinuousMap.norm_le _ (mul_nonneg lp (sub_nonneg.mpr rt))).mpr
  intro x
  exact (H ⟨x,⟨x.2.1,x.2.2.trans tb⟩⟩).trans (mul_le_mul_of_nonneg_left (sub_le_sub_right x.2.2 _) lp)

lemma short_width {η : ℝ} (rb : R<b) (non : 0≤η) :
    ∃ t : ℝ,R<t ∧ t≤b ∧ η*(t-R)≤1/2 := by
  let δ:=min (b-R) ((1/2)/(η+1))
  have pos:0<δ:=lt_min (sub_pos.mpr rb) (div_pos (by norm_num) (by positivity))
  have small:η*δ≤1/2:=calc
    η*δ ≤ η*((1/2)/(η+1)):=mul_le_mul_of_nonneg_left (min_le_right ..) non
    _ ≤ (η+1)*((1/2)/(η+1)):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by field_simp [show (η+1)≠0 by positivity]
  exact ⟨R+δ,by linarith,by linarith [show δ≤b-R from min_le_left ..],by simpa using small⟩

variable {l₁ k₁ l₂ k₂ : ℝ} {w₁ m₁ w₂ m₂ : ℝ→ℂ} {p₁ p₂ : ℝ→ℝ} {h₁ h₂ : ℂ}

theorem exists_short_fixed (U : InverseData R b l₁ k₁ w₁ p₁ m₁ h₁) (Y : InverseData R b l₂ k₂ w₂ p₂ m₂ h₂)
    {S : Jost.Path R b} {L : ℝ} (lp : 0≤L) (speed : ∀ x : Icc R b,‖S x‖≤L*(x.val-R))
    (A B : Coefficients R b) :
    ∃ t : ℝ,∃ hr : R<t,∃ hb : t≤b,∀ C V : ℂ,∃! q : Trial R t,
      coupledStep (U.shrink hr hb) (Y.shrink hr hb) C V (cutPath hb S) (cutCoeffs hb A) (cutCoeffs hb B) q=q := by
  let K:=max ‖A‖ ‖B‖
  let N:=jointCap l₁ l₂ h₁ h₂
  have kp:0≤K:=(norm_nonneg A).trans (le_max_left ..)
  have np:0≤N:=zero_le_one.trans (le_max_left ..)
  obtain ⟨t,hr,hb,cap⟩:=short_width U.slab.width (η:=N*(2*K*(1+L))) (by positivity)
  refine ⟨t,hr,hb,fun C V=>unique_ingoing_fixed (U.shrink hr hb) (Y.shrink hr hb) kp lp C V
    (speed_cut_bound hr.le hb lp speed) (fun i j=>(row_bound hb A i j).trans (le_max_left ..))
    (fun i j=>(row_bound hb B i j).trans (le_max_right ..)) ?_⟩
  exact (mul_assoc N (2*K*(1+L)) (t-R)) ▸ cap

#print axioms exists_short_fixed
end AdS4CFT3.Scalar.Thermal.Polar.Ingoing
