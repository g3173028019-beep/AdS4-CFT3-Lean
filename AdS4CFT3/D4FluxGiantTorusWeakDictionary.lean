import AdS4CFT3.D4FluxCylinderScalarPDE
import AdS4CFT3.D4FluxDiagonalMonopoleDressing
import AdS4CFT3.D4FluxM2TorusNoether
import AdS4CFT3.D4FluxStringEndpointSections

/-! # Weak ABJM stretched strings versus a classical M2 giant torus

The one-site monopole plus a neutral pair gives a reproducible *finite-M*
comparison, not an assertion of an exact duality. The diagonal zero-mode
Hamiltonian is computed from the rotating classical field. Each independent
transverse quantum has its actual lowest cylinder frequency. Standard
radial-quantization inputs: positive-charge matter carries R=1/2,
independent quanta add at quadratic order, and one unit of F-string winding
is 1/k in the M-theory fiber. The classical rotating membrane on a closed
calibrated meridian has S=wJ and E=S+J/2 from its DBI+WZ action.
For s independent pairs the weak energy exceeds that classical value by
exactly s; only the relative difference vanishes as M tends to infinity.
No interacting BPS protection, or backreacted many-string solution, is assumed.
Berenstein–Park, arXiv:0906.3817, (4.7)–(4.9), (6.19)–(6.24). -/
noncomputable section
namespace AdS4CFT3.D4FluxGiantTorusWeakDictionary
open Complex Real Filter
open D4CollectiveCSDiagonalVacua (V)
open D4CollectiveHiggsGram (radius)
open D4FluxRotatingGauss (field momentum Gauss)
open D4VacuumCFTSphereFrequency (area)
open D4FluxEdgeHiggsCancellation (oneFlavor)
open D4FluxMagneticLaplacian (jmag)
def seed (k:ℝ) (M:ℕ):V:=oneFlavor (Real.sqrt (k*(M:ℝ)):ℝ)
def zeroHamiltonian (x:V) (t:ℝ):ℝ:=area*(radius (momentum (field x t))+radius (field x t)/4)
theorem gauss {k:ℝ} (hk:0<k) (M:ℕ) (t:ℝ):Gauss k (seed k M) M M t := by
  apply (D4FluxRotatingGauss.bridge hk.ne' ..).mpr
  refine ⟨?_,rfl⟩;unfold seed;rw [D4FluxEdgeHiggsCancellation.radius_flavor,Complex.normSq_ofReal,
    ←sq,Real.sq_sqrt (by positivity)];simp
theorem kinetic (x:V) : radius (momentum x)=radius x/4 := by
  change radius (fun i=>(I/2)*x i)=_
  rw [D4CollectiveHiggsGram.homogeneous_radius]
  norm_num [Complex.normSq_apply,div_eq_mul_inv];ring
theorem zero_energy (x:V) (t:ℝ):zeroHamiltonian x t=radius x/2 := by
  have e:=D4FluxRotatingGauss.physical_current x t
  rw [D4FluxRotatingGauss.matter_current] at e
  rw [zeroHamiltonian,kinetic,e];field_simp [D4VacuumCFTSphereFrequency.area_pos.ne'];ring
theorem rotated_energy {k:ℝ} (hk:0<k) (M:ℕ) (t:ℝ):
    zeroHamiltonian (seed k M) t=k*(M:ℝ)/2 := by
  have v:=((D4FluxRotatingGauss.bridge hk.ne' ..).mp (gauss hk M t)).1
  rw [zero_energy,v];simp
def Eletter (M:ℕ):ℝ:=jmag (M:ℤ) 0+1/2
theorem ground (M:ℕ):Eletter M=((M:ℝ)+1)/2 := by simp [Eletter,jmag];ring
def weak (k:ℝ) (M s:ℕ) (t:ℝ):ℝ:=zeroHamiltonian (seed k M) t+2*s*Eletter M
def hopf (k:ℝ) (M:ℕ):ℝ:=k*M
def winding (k:ℝ) (s:ℕ):ℝ:=(s:ℝ)/k
def bulkSpin (k:ℝ) (M s:ℕ):ℝ:=winding k s*hopf k M
def membrane (k:ℝ) (M s:ℕ):ℝ:=bulkSpin k M s+hopf k M/2
def matterR (k:ℝ) (M s:ℕ):ℝ:=(hopf k M+2*s)/2
theorem spin_match {k:ℝ} (hk:k≠0) (M s:ℕ) : bulkSpin k M s=(s:ℝ)*M := by
  unfold bulkSpin winding hopf;field_simp
theorem ebps {k:ℝ} (hk:0<k) (M s:ℕ) (t:ℝ) :
    weak k M s t=matterR k M s+bulkSpin k M s := by
  rw [weak,rotated_energy hk,ground,spin_match hk.ne'];unfold matterR hopf;ring
theorem mismatch {k:ℝ} (hk:0<k) (M s:ℕ) (t:ℝ) :
    weak k M s t-membrane k M s=(s:ℝ) := by
  rw [ebps hk];unfold matterR membrane;ring
theorem finite_disagreement {k:ℝ} (hk:0<k) (M s:ℕ) (t:ℝ) :
    weak k M s t=membrane k M s ↔ s=0 := by
  rw [←sub_eq_zero,mismatch hk,Nat.cast_eq_zero]
theorem relative {k:ℝ} (hk:0<k) {M:ℕ} (hp:0<M) (s:ℕ) (t:ℝ) :
    weak k M s t/membrane k M s=1+(2*s/(k+2*s))/(M:ℝ) := by
  rw [show weak k M s t=membrane k M s+s by linarith [mismatch hk M s t],membrane,spin_match hk.ne',hopf]
  have M0:0<(M:ℝ):=by exact_mod_cast hp
  have d:0<(s:ℝ)*M+k*M/2:=by positivity
  field_simp [d.ne',M0.ne',(by positivity:k+2*s≠0)];ring
theorem large_flux {k:ℝ} (hk:0<k) (s:ℕ) (t:ℝ) :
    Tendsto (fun M:ℕ=>weak k M s t/membrane k M s) atTop (nhds 1) := by
  have p:=tendsto_const_div_atTop_nhds_zero_nat ((2*(s:ℝ))/(k+2*s))
  apply (show Tendsto (fun M:ℕ=>1+(2*(s:ℝ)/(k+2*s))/(M:ℝ)) atTop (nhds 1) from by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add p).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with M hm
  exact (relative hk hm s t).symm
end AdS4CFT3.D4FluxGiantTorusWeakDictionary
#print axioms AdS4CFT3.D4FluxGiantTorusWeakDictionary.mismatch
#print axioms AdS4CFT3.D4FluxGiantTorusWeakDictionary.large_flux
