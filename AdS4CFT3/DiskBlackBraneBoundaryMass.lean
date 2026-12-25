import AdS4CFT3.DiskBlackBraneRunningMass
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Continuous physical mass read from the UV of a tip shot

Uniform endpoint control on compact subhorizon tip ranges gives a
well-defined UV mass and a continuous shooting map q ↦ M∞(q).
Lipschitz extension is used only to read the limit of the physical
open trajectory. Its value is independent of the extension.
-/
noncomputable section
open Real Set Metric Filter
open scoped Topology NNReal
namespace AdS4CFT3.DiskThermal.BlackBrane

def orbitMass (q x : ℝ) := runningMass (capOrbit q) x
def boundaryMass (q : ℝ) := limUnder (𝓝[<] (1:ℝ)) (orbitMass q)

theorem massSlopeCap_pos {Q : ℝ} (H : Q<1) : 0<massSlopeCap Q :=
  mul_pos (exp_pos _) (rateCap_pos H)

theorem SlabShot.mass_matches {a q : ℝ} {A : ℝ→ℝ×ℝ} (S : SlabShot a q A) {x : ℝ} (h : x∈Icc (0:ℝ) (1-a)) :
    orbitMass q x=runningMass A x := by unfold orbitMass runningMass; rw [S.orbit_eq h]

theorem orbit_increments {q Q : ℝ} (hq : q∈Icc (0:ℝ) Q) (H : Q<1) {x y : ℝ}
    (hx : x∈Ico (0:ℝ) 1) (hy : y∈Ico (0:ℝ) 1) (hxy : x≤y) :
    0≤orbitMass q y-orbitMass q x ∧ orbitMass q y-orbitMass q x≤massSlopeCap Q*(y-x) := by
  let a := 1-y
  have S := chooseShot_spec (a:=a) (sub_pos.mpr hy.2) (by unfold a; linarith [hy.1])
    (show q∈Icc (0:ℝ) 1 from ⟨hq.1,hq.2.trans H.le⟩)
  have xmem : x∈Icc (0:ℝ) (1-a) := ⟨hx.1,by unfold a; linarith⟩
  have ymem : y∈Icc (0:ℝ) (1-a) := ⟨hy.1,by unfold a; linarith⟩
  rw [S.mass_matches xmem,S.mass_matches ymem]
  have ctl := S.mass_control hq.2 H
  exact ⟨sub_nonneg.mpr (ctl.1 xmem ymem hxy),ctl.2.2 x xmem y ymem hxy⟩

theorem orbit_mass_le {q Q : ℝ} (hq : q∈Icc (0:ℝ) Q) (H : Q<1) {x : ℝ} (hx : x∈Ico (0:ℝ) 1) :
    orbitMass q x≤q*exp (rateCap Q) := by
  have S := chooseShot_spec (a:=1-x) (sub_pos.mpr hx.2) (by linarith [hx.1])
    (show q∈Icc (0:ℝ) 1 from ⟨hq.1,hq.2.trans H.le⟩)
  have xmem : x∈Icc (0:ℝ) (1-(1-x)) := ⟨hx.1,by simp⟩
  rw [S.mass_matches xmem]; exact (S.mass_control hq.2 H).2.1 x xmem

theorem orbit_mass_lip {q Q : ℝ} (hq : q∈Icc (0:ℝ) Q) (H : Q<1) :
    LipschitzOnWith ⟨massSlopeCap Q,(massSlopeCap_pos H).le⟩ (orbitMass q) (Ico (0:ℝ) 1) := by
  have sub {x y : ℝ} (hx : x∈Ico (0:ℝ) 1) (hy : y∈Ico (0:ℝ) 1) (xy : x≤y) :
      dist (orbitMass q y) (orbitMass q x)≤massSlopeCap Q*dist y x := by
    obtain ⟨lo,hi⟩ := orbit_increments hq H hx hy xy
    simpa only [Real.dist_eq,abs_of_nonneg lo,abs_of_nonneg (sub_nonneg.mpr xy)] using hi
  apply LipschitzOnWith.of_dist_le_mul; intro x hx y hy
  change dist (orbitMass q x) (orbitMass q y)≤massSlopeCap Q*dist x y
  rcases le_total y x with g|g
  · exact sub hy hx g
  · simpa only [dist_comm (orbitMass q y) (orbitMass q x),dist_comm y x] using sub hx hy g

theorem orbit_mass_completion {q Q : ℝ} (hq : q∈Icc (0:ℝ) Q) (H : Q<1) :
    Tendsto (orbitMass q) (𝓝[<] (1:ℝ)) (𝓝 (boundaryMass q)) ∧
    ∀ x∈Ico (0:ℝ) 1, dist (boundaryMass q) (orbitMass q x)≤massSlopeCap Q*(1-x) := by
  obtain ⟨f,L,E⟩ := (orbit_mass_lip hq H).extend_real
  have hf := L.continuous.continuousAt (x:=1)
  have T : Tendsto (orbitMass q) (𝓝[<] (1:ℝ)) (𝓝 (f 1)) := by
    apply (hf.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1)] with x hx
    exact (E (show x∈Ico (0:ℝ) 1 from ⟨hx.1.le,hx.2⟩)).symm
  have eq : boundaryMass q=f 1 := T.limUnder_eq
  rw [eq]; refine ⟨T,?_⟩
  intro x hx; rw [E hx]
  have d : dist (f 1) (f x)≤massSlopeCap Q*dist (1:ℝ) x := L.dist_le_mul 1 x
  simpa only [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.2.le)] using d

theorem boundaryMass_bounds {q Q : ℝ} (hq : q∈Icc (0:ℝ) Q) (H : Q<1) {x : ℝ} (hx : x∈Ico (0:ℝ) 1) :
    orbitMass q x≤boundaryMass q ∧ boundaryMass q≤q*exp (rateCap Q) := by
  have T := (orbit_mass_completion hq H).1
  constructor
  · apply ge_of_tendsto T
    filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy
    exact sub_nonneg.mp (orbit_increments hq H hx ⟨hx.1.trans hy.1.le,hy.2⟩ hy.1.le).1
  · apply le_of_tendsto T
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1)] with y hy
    exact orbit_mass_le hq H ⟨hy.1.le,hy.2⟩

theorem boundaryMass_ge_tip {q : ℝ} (h : q∈Ico (0:ℝ) 1) : q≤boundaryMass q := by
  have v := (boundaryMass_bounds (q:=q) (Q:=q) ⟨h.1,le_rfl⟩ h.2 (x:=0) ⟨le_rfl,zero_lt_one⟩).1
  simpa only [orbitMass,runningMass,orbit_tip ⟨h.1,h.2.le⟩,sub_zero,one_pow,div_one] using v

theorem boundaryMass_zero : boundaryMass 0=0 := by
  have U := (boundaryMass_bounds (q:=0) (Q:=0) ⟨le_rfl,le_rfl⟩ zero_lt_one (x:=0) ⟨le_rfl,zero_lt_one⟩).2
  exact le_antisymm (by simpa using U) (boundaryMass_ge_tip ⟨le_rfl,zero_lt_one⟩)

theorem boundaryMass_continuous {Q : ℝ} (hQ : Q<1) : ContinuousOn boundaryMass (Icc 0 Q) := by
  have T : TendstoUniformlyOn (fun x q=>orbitMass q x) boundaryMass (𝓝[<] (1:ℝ)) (Icc 0 Q) := by
    apply Metric.tendstoUniformlyOn_iff.mpr; intro e ep
    have L : Tendsto (fun x:ℝ=>massSlopeCap Q*(1-x)) (𝓝[<] 1) (𝓝 0) := by
      have cf : Continuous (fun x:ℝ=>massSlopeCap Q*(1-x)) := by fun_prop
      simpa only [sub_self,mul_zero] using (cf.tendsto (1:ℝ)).mono_left (nhdsWithin_le_nhds (s:=Iio 1))
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1),L.eventually_lt_const ep] with x hx H
    exact fun q hq=>((orbit_mass_completion hq hQ).2 x ⟨hx.1.le,hx.2⟩).trans_lt H
  apply T.continuousOn
  apply Eventually.frequently
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1)] with x hx
  exact (((orbit_section_cont ⟨hx.1.le,hx.2⟩).fst.div_const ((1-x)^3)).mono (Icc_subset_Icc_right hQ.le))

#print axioms orbit_mass_completion
#print axioms boundaryMass_continuous
end AdS4CFT3.DiskThermal.BlackBrane
