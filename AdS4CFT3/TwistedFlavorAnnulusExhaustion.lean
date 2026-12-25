import AdS4CFT3.TwistedFlavorMarkedAnnulusLaw
import AdS4CFT3.TwistedFlavorSelectedCutoffBudget
/-! # Exhaustion of the full selected disk measure
The rank tends to infinity first on a fixed annulus. The original
uniform Weyl and exterior budgets allow that annulus to exhaust all
positive separations. A single dilogarithmic integrable majorant
also covers both saturated portions of the limiting voltage profile.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set MeasureTheory Filter Chamber Chamber.Homotopy Independent Baryonic FlavorCertificate RadialBethe
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

def cutSet (m:ℕ) : Set ℝ := Ioc (innerCut m) (outerCut m)
theorem cutSet_subset (m:ℕ):cutSet m⊆Ioi 0:=fun _ h=>(innerCut_pos m).trans h.1
theorem cutSet_mono : Monotone cutSet:=by
  intro i j ij t ht;exact ⟨(innerCut_antitone ij).trans_lt ht.1,ht.2.trans (outerCut_monotone ij)⟩
theorem cutSet_union : (⋃m:ℕ,cutSet m)=Set.Ioi (0:ℝ):=by
  ext t;constructor
  · intro h;obtain ⟨m,hm⟩:=mem_iUnion.mp h;exact cutSet_subset m hm
  · intro (h:0<t);obtain ⟨m,lo,hi⟩:=(cofinal_cut (T:=t) h).exists
    exact mem_iUnion.mpr ⟨m,lo,hi⟩

def fullDiagMass (p:Region) (η v:ℝ) := ∫s:ℝ in Ioi 0,mixedDisk p η ((v,v),s)
def fullSelectedDisk (p:Region) (η k:ℝ):=
  let D:=sortedD p η
  2*weightedSquareProfile D k (fun x=>fullDiagMass p η (phaseLevel D k x))

theorem tangent_integrable (p:Region) (η v:ℝ) : IntegrableOn (fun s:ℝ=>mixedDisk p η ((v,v),s)) (Ioi 0):=by
  have cc:Continuous (fun s:ℝ=>((v,v),s)):=continuous_const.prodMk continuous_id
  have C:=ContinuousOn.comp (g:=mixedDisk p η) (f:=fun s:ℝ=>((v,v),s)) (mixed_disk_on_positive p η)
    cc.continuousOn (show MapsTo (fun s:ℝ=>((v,v),s)) (Ioi 0) {z:(ℝ×ℝ)×ℝ|0<z.2} from fun _ hs=>hs)
  obtain ⟨B,_,b⟩:=mixed_disk_abs p η
  apply (majorant_integrable.const_mul B).mono' (C.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with s hs
  exact b v v s hs

theorem finite_mass_exhausts (p:Region) (η v:ℝ) :
    Tendsto (fun m:ℕ=>∫s in innerCut m..outerCut m,mixedDisk p η ((v,v),s))
      atTop (𝓝 (fullDiagMass p η v)) := by
  have ci:IntegrableOn (fun s:ℝ=>mixedDisk p η ((v,v),s)) (⋃m,cutSet m):=by
    rw [cutSet_union];exact tangent_integrable p η v
  have res:=tendsto_setIntegral_of_monotone (fun m=>show MeasurableSet (cutSet m) from measurableSet_Ioc) cutSet_mono ci
  rw [cutSet_union] at res
  simpa only [intervalIntegral.integral_of_le (innerCut_le_outer _),cutSet,fullDiagMass] using res

theorem band_integral_majorized {p:Region} {η C:ℝ} (cp:0≤C)
    (b:∀x y:ℝ,∀s>0,|mixedDisk p η ((x,y),s)|≤C*logMajorant s)
    (v:ℝ) {W:Set ℝ} (me:MeasurableSet W) (sub:W⊆Ioi 0) :
    |∫s in W,mixedDisk p η ((v,v),s)|≤C*(Real.pi^2/6) := by
  have iw:IntegrableOn (fun s=>C*logMajorant s) W:=IntegrableOn.mono_set (majorant_integrable.const_mul C) sub
  have p0 : 0≤ᵐ[volume.restrict (Ioi 0)] (fun s=>C*logMajorant s):=by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    exact mul_nonneg cp ((abs_nonneg _).trans (all_angles_log_dominated 0 ht))
  rw [←Real.norm_eq_abs]
  apply (MeasureTheory.norm_integral_le_of_norm_le iw ?_).trans
  · have hi:=setIntegral_mono_set (majorant_integrable.const_mul C) p0 (Filter.Eventually.of_forall sub)
    simpa only [integral_const_mul,majorant_radial_mass] using hi
  · filter_upwards [ae_restrict_mem me] with s hs;exact b v v s (sub hs)

theorem marked_continuum_exhausts {k:ℕ} (hk:0<k) {p:Region} {η:ℝ}
    (ha:0<p.α) (hb:0<p.β) (h:Independent.allowed p η) :
    let D:=sortedD p η
    Tendsto (fun m=>2*weightedSquareProfile D k (diagPrimitive D k (innerCut m) (outerCut m) (mixedDisk p η)))
      atTop (𝓝 (fullSelectedDisk p η k)) := by
  let D:=sortedD p η;let r:=rhoLevel D k;let z:=phaseLevel D k
  let V:=fun m:ℕ=>diagPrimitive D k (innerCut m) (outerCut m) (mixedDisk p η)
  have H:=sorted_pos h;have ord:=sorted_order p η;have kp:0<(k:ℝ):=by exact_mod_cast hk
  have sr:=sq_integrable H ord kp
  obtain ⟨C,cp,b⟩:=mixed_disk_abs p η
  let B:=C*(Real.pi^2/6)
  have vb(m:ℕ)(x:ℝ):|V m x|≤B:=by
    change |∫s in innerCut m..outerCut m,mixedDisk p η ((z x,z x),s)|≤B
    rw [intervalIntegral.integral_of_le (innerCut_le_outer m)]
    exact band_integral_majorized cp.le b _ measurableSet_Ioc (cutSet_subset m)
  have vl(m:ℕ):Continuous (V m):=primitive_continuous H ord kp (innerCut_le_outer m)
    (mixed_disk_window p η D (innerCut_pos m))
  have sg(m:ℕ):AEStronglyMeasurable (fun x=>V m x*(r x)^2):=
    (vl m).aestronglyMeasurable.mul sr.aestronglyMeasurable
  have dct:=tendsto_integral_of_dominated_convergence (fun x=>B*(r x)^2) sg (sr.const_mul B)
    (fun m=>Filter.Eventually.of_forall (fun x=>by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (r x))]
      exact mul_le_mul_of_nonneg_right (vb m x) (sq_nonneg _)))
    (ae_of_all _ (fun x=>(finite_mass_exhausts p η (z x)).mul_const ((r x)^2)))
  exact dct.const_mul 2

theorem genuine_full_selected_disk {k:ℕ} (hk:0<k) {p:Region} {η:ℝ}
    (ha:0<p.α) (hb:0<p.β) (h:Independent.allowed p η)
    (w:∀n,Point n) (S:∀n,State p (levelTime k hk) η (w n)) :
    Tendsto (fun n=>selectedDiskSum p (w n)) atTop (𝓝 (fullSelectedDisk p η k)) := by
  let D:=sortedD p η;let U:=fullSelectedDisk p η k
  let W:=fun m=>2*weightedSquareProfile D k (diagPrimitive D k (innerCut m) (outerCut m) (mixedDisk p η))
  let A:=fun m n=>markedBand η (innerCut m) (outerCut m) (w n) (mixedDisk p η)
  have cont:Tendsto W atTop (𝓝 U):=marked_continuum_exhausts hk ha hb h
  apply Metric.tendsto_nhds.mpr;intro ε ep
  have e:0<ε/3:=by linarith
  obtain ⟨m,tail,cf⟩:=((selected_uniform_annulus_tail hk ha hb h w S e).and (Metric.tendsto_nhds.mp cont _ e)).exists
  have band:Tendsto (A m) atTop (𝓝 (W m)):=genuine_marked_annulus_law hk ha hb h (innerCut_pos m) (innerCut_le_outer m) w S
    (mixed_disk_window p η D (innerCut_pos m))
  filter_upwards [tail,Metric.tendsto_nhds.mp band _ e] with n small mid
  change |selectedDiskSum p (w n)-A m n|<ε/3 at small
  rw [Real.dist_eq] at mid cf ⊢
  linarith only [abs_sub_le (selectedDiskSum p (w n)) (A m n) U,abs_sub_le (A m n) (W m) U,small,mid,cf]

#print axioms marked_continuum_exhausts
#print axioms genuine_full_selected_disk
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
