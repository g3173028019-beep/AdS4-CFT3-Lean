import AdS4CFT3.DiskQESAngularCompactPhysicalCurrentData
import AdS4CFT3.DiskQESAngularGreenFTC

/-!
# True compact nonradial divergence identity for every physical periodic trial
For the supplied compact current pair, apply the actual
one-dimensional product FTC on each physical radial and
angular slice. Radial boundary currents vanish at both
support endpoints; angular boundary products cancel
by the actual common periodicity. Genuine Fubini and
support restriction then produce the physical full-disk
weak identity for every actual finite periodic trial,
not merely for a radial or a finite Fourier trial.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem compact_current_radial_green_slice {a b : ℝ} {J K g : ℝ→ℝ→ℝ}
    (S : CompactPhysicalCurrentData a b J K) (G : PhysicalFiniteGraph g) (φ : ℝ):
    (∫t in a..b,compactCurrentRadialProductWork J g (t,φ))=0 := by
  have T (t:ℝ) (X:t∈Icc a b):t∈Ioo (0:ℝ) 1:=⟨S.rimPos.trans_le X.1,X.2.trans_lt S.axisLt⟩
  have J0:∀t∈Icc a b,HasDerivAt (fun t=>J t φ) (compactCurrentRadialDiv J (t,φ)) t:=
    fun t _=>(S.radialDifferentiable t φ).hasDerivAt
  have G0:∀t∈Icc a b,HasDerivAt (fun t=>g t φ) (graphRadial g t φ) t:=
    fun t X=>(G.jets.p0 t (T t X) φ).hasDerivAt
  have C:ContinuousOn (fun t=>compactCurrentRadialDiv J (t,φ)) (Icc a b):=
    (S.radialDivContinuous.comp (continuous_id.prodMk continuous_const)).continuousOn
  have D:ContinuousOn (fun t=>graphRadial g t φ) (Icc a b):=
    fun t X=>(G.jets.pt t (T t X) φ).continuousAt.continuousWithinAt
  have L:=compact_product_green_FTC S.order.le J0 G0 C D
  have A0:J a φ=0:=S.radialSupport a (fun X=>lt_irrefl a X.1) φ
  have A1:J b φ=0:=S.radialSupport b (fun X=>lt_irrefl b X.2) φ
  rw [A0,A1,zero_mul,zero_mul,sub_zero] at L
  exact L

theorem compact_current_angular_green_slice {a b : ℝ} {J K g : ℝ→ℝ→ℝ}
    (S : CompactPhysicalCurrentData a b J K) (G : PhysicalFiniteGraph g) (P : CirclePeriodicGraph g)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    (∫φ in (0:ℝ)..2*π,compactCurrentAngularProductWork K g (t,φ))=0 := by
  have J0:∀φ∈Icc (0:ℝ) (2*π),HasDerivAt (K t) (compactCurrentAngularDiv K (t,φ)) φ:=
    fun φ _=>(S.angularDifferentiable t φ).hasDerivAt
  have G0:∀φ∈Icc (0:ℝ) (2*π),HasDerivAt (g t) (graphAngular g t φ) φ:=
    fun φ _=>(G.jets.q0 t T φ).hasDerivAt
  have C:ContinuousOn (fun φ=>compactCurrentAngularDiv K (t,φ)) (Icc (0:ℝ) (2*π)):=
    (S.angularDivContinuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  have D:ContinuousOn (graphAngular g t) (Icc (0:ℝ) (2*π)):=
    fun φ _=>(G.jets.qφ t T φ).continuousAt.continuousWithinAt
  have L:=compact_product_green_FTC (show (0:ℝ)≤2*π by positivity) J0 G0 C D
  have A:K t (2*π)=K t 0:=by simpa only [zero_add] using S.angularPeriodic t 0
  have B:g t (2*π)=g t 0:=by simpa only [zero_add] using P t 0
  rw [A,B,sub_self] at L
  exact L

theorem compact_current_radial_green_full {a b : ℝ} {J K g : ℝ→ℝ→ℝ}
    (S : CompactPhysicalCurrentData a b J K) (G : PhysicalFiniteGraph g):
    (∫x,compactCurrentRadialProductWork J g x ∂diskMeasure)=0 := by
  have V:∀x:ℝ×ℝ,x∉compactGreenStrip a b→compactCurrentRadialProductWork J g x=0:=by
    intro x X
    have T:x.1∉Ioo a b:=fun L=>X ⟨Ioo_subset_Ioc_self L,mem_univ _⟩
    unfold compactCurrentRadialProductWork compactCurrentRadialWeakWork
    rw [S.radialDivSupport x T,S.radialSupport x.1 T x.2,zero_mul,zero_mul,add_zero]
  rw [compact_supported_full_integral_eq_strip S.rimPos S.axisLt V]
  have I:= (compact_current_radial_product_work_integrable S G).mono_measure
    (compact_green_measure_le S.rimPos S.axisLt)
  unfold compactGreenMeasure at I ⊢
  rw [integral_prod_symm _ I]
  have E:(fun φ:ℝ=>∫t in Ioc a b,compactCurrentRadialProductWork J g (t,φ))=fun _=>0:=by
    funext φ
    rw [←intervalIntegral.integral_of_le S.order.le]
    exact compact_current_radial_green_slice S G φ
  rw [E,integral_zero]

theorem compact_current_angular_green_full {a b : ℝ} {J K g : ℝ→ℝ→ℝ}
    (S : CompactPhysicalCurrentData a b J K) (G : PhysicalFiniteGraph g) (P : CirclePeriodicGraph g):
    (∫x,compactCurrentAngularProductWork K g x ∂diskMeasure)=0 := by
  have V:∀x:ℝ×ℝ,x∉compactGreenStrip a b→compactCurrentAngularProductWork K g x=0:=by
    intro x X
    have T:x.1∉Ioo a b:=fun L=>X ⟨Ioo_subset_Ioc_self L,mem_univ _⟩
    unfold compactCurrentAngularProductWork compactCurrentAngularWeakWork
    rw [S.angularDivSupport x T,S.angularSupport x.1 T x.2,zero_mul,zero_mul,add_zero]
  rw [compact_supported_full_integral_eq_strip S.rimPos S.axisLt V]
  have I:= (compact_current_angular_product_work_integrable S G).mono_measure
    (compact_green_measure_le S.rimPos S.axisLt)
  unfold compactGreenMeasure at I ⊢
  rw [integral_prod _ I]
  have E:(fun t:ℝ=>∫φ in Ioc (0:ℝ) (2*π),compactCurrentAngularProductWork K g (t,φ))=ᵐ[
      volume.restrict (Ioc a b)] fun _=>0:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t T
    rw [←intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*π)]
    exact compact_current_angular_green_slice S G P ⟨S.rimPos.trans T.1,T.2.trans_lt S.axisLt⟩
  rw [integral_congr_ae E,integral_zero]

theorem actual_compact_current_all_periodic_green {a b : ℝ} {J K g : ℝ→ℝ→ℝ}
    (S : CompactPhysicalCurrentData a b J K) (G : PhysicalFiniteGraph g) (P : CirclePeriodicGraph g):
    (∫x,(compactCurrentRadialWeakWork J g x+compactCurrentAngularWeakWork K g x) ∂diskMeasure)+
      (∫x,(compactCurrentRadialDiv J x+compactCurrentAngularDiv K x)*measuredGraphHeight g x ∂diskMeasure)=0 := by
  have R:=compact_current_radial_green_full S G
  have A:=compact_current_angular_green_full S G P
  have IR:=compact_current_radial_work_integrable S G
  have IA:=compact_current_angular_work_integrable S G
  have JR:=compact_current_radial_source_work_integrable S G
  have JA:=compact_current_angular_source_work_integrable S G
  unfold compactCurrentRadialProductWork at R
  unfold compactCurrentAngularProductWork at A
  rw [integral_add JR IR] at R
  rw [integral_add JA IA] at A
  rw [integral_add IR IA]
  simp only [add_mul]
  rw [integral_add JR JA]
  linarith only [R,A]

#print axioms actual_compact_current_all_periodic_green
end AdS4CFT3.DiskQES.Angular
