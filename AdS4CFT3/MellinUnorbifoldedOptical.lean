import AdS4CFT3.MellinOddKKRadial
import AdS4CFT3.MellinKKPhaseLIPS
/-! # Unorbifolded R⁴|R⁴ OPE double discontinuity equals bulk phase volume

The adjacent even/odd twists are squared-log and log-free square-root
cuts, respectively. Each is divided by its own energy power. The external
OPE normalization is the *actual neighboring even* GFFT a₂₂ for both,
not an invented odd elastic operator. Comparing paired two-unit energy
bins to the k=2 lattice keeps the state-density spacing convention fixed.
All smooth angular tests are allowed (indeed all continuous ones). -/
namespace AdS4CFT3.MellinUnorbifoldedOptical
open Filter Real Finset MellinOddKKR4 MellinOddKKPhase MellinEvenKKR4Physical
open MellinKKPhaseAbsolute MellinKKPhaseGrowth
open scoped Topology
noncomputable section
def oddDD (m:ℕ)(f:C(ℝ,ℝ)):ℝ:=∑b∈range (m+1),2*ope m b^2/freeΓ (o b) (o m)*f (xO m b)
def evenDD (m:ℕ)(f:C(ℝ,ℝ)):ℝ:=∑b∈range (m+1),
    4*π^2*(treeΓ b (ch b) (ch m) 1^2/(8*freeΓ (ch b) (ch m)))*f (MellinKKPhaseFold.q m b)
def odd (m:ℕ)(f:C(ℝ,ℝ)):ℝ:=oddDD m f/(freeΓ (ch 0) (ch m)*(o m)^23)
def even (m:ℕ)(f:C(ℝ,ℝ)):ℝ:=evenDD m f/(freeΓ (ch 0) (ch m)*(ch m)^23)
theorem oddrow (m:ℕ)(f:C(ℝ,ℝ)):oddDD m f=π^2/2*(C₄ 1)^2*
    (π^2*((vO m)^2/gO m:ℚ))*sumO m f:=by
  unfold oddDD sumO;rw [mul_sum];apply sum_congr rfl;intro b hb
  rw [MellinOddKKR4.each m b (by have :=mem_range.mp hb;omega)];push_cast;ring
theorem evenrow (m:ℕ)(f:C(ℝ,ℝ)):even m f=π^2/2*(second m 1/ch m^23)*
    MellinKKPhasePhysical.cut 1 m f:=by
  have h:=MellinEvenKKR4Physical.positive (1:ℝ) (by norm_num) m
  unfold even evenDD second MellinKKPhasePhysical.cut
  rw [show (∑b∈range (m+1),4*π^2*(treeΓ b (ch b) (ch m) 1^2/(8*freeΓ (ch b) (ch m)))*f (MellinKKPhaseFold.q m b))=
      4*π^2*(∑b∈range (m+1),treeΓ b (ch b) (ch m) 1^2/(8*freeΓ (ch b) (ch m))*f (MellinKKPhaseFold.q m b)) by
    rw [mul_sum];apply sum_congr rfl;intro b _;ring]
  field_simp [h.ne'] <;>ring
theorem oddtotal (m:ℕ)(f:C(ℝ,ℝ)):oddDD m f=π^2/2*(8*coefficient 1 m)*MellinOddKKRadial.ratio m*
    (sumO m f/massO m):=by
  rw [oddrow,physical];push_cast
  have h:=MellinOddKKRadial.weights m;push_cast at h
  field_simp [(MellinOddKKPhase.positive m).ne']
  linear_combination ((C₄ 1)^2*sumO m f)*h
theorem odd_scaled (m:ℕ)(f:C(ℝ,ℝ)):odd m f=
    π^2/2*(second m 1/ch m^23)*MellinOddKKRadial.ratio m*
    (ch m/o m)^23*(sumO m f/massO m):=by
  unfold odd second;rw [oddtotal,div_pow]
  field_simp [(MellinKKPhaseAbsolute.pos m).ne'] <;>ring
theorem energy:Tendsto (fun m=>ch m/o m) atTop (𝓝 1):=by
  have e (m:ℕ):ch m/o m=MellinOddKKRadial.r 1 (3/2) m:=by
    unfold ch o MellinOddKKRadial.r
    field_simp [show 2*(m:ℝ)+3≠0 by positivity,show (m:ℝ)+3/2≠0 by positivity] <;>ring
  simp only [e];exact MellinOddKKRadial.linear_ratio 1 (3/2) (by norm_num)
def halfcut (f:C(ℝ,ℝ)):ℝ:=(π^2/2)*(π*(C₄ 1)^2/144)*MellinKKPhaseDictionary.sphere f
theorem even_limit (f:C(ℝ,ℝ)):Tendsto (fun m=>even m f) atTop (𝓝 (halfcut f)):=by
  simp only [evenrow]
  have w:Tendsto (fun m=>MellinKKPhasePhysical.cut 1 m f) atTop (𝓝 (MellinKKPhaseDictionary.sphere f)):=by
    simp_rw [MellinKKPhasePhysical.reduction 1 (by norm_num),MellinKKPhaseDictionary.density_eq]
    exact MellinKKPhaseLimit.phase_space f
  exact ((tendsto_const_nhds (x:=π^2/2)).mul (total 1)).mul w
theorem odd_limit (f:C(ℝ,ℝ)):Tendsto (fun m=>odd m f) atTop (𝓝 (halfcut f)):=by
  simp only [odd_scaled]
  have h:=(((((tendsto_const_nhds (x:=π^2/2)).mul (total 1)).mul MellinOddKKRadial.matched).mul
    (energy.pow 23)).mul (MellinOddKKPhase.average f))
  simpa only [one_pow,mul_one,halfcut] using h
def volume7 (R:ℝ):ℝ:=R^7*Gravity.unitLensVolume 1
theorem unquotiented (R:ℝ):volume7 R=2*MellinKKPhaseLIPS.vol7 R:=by
  unfold volume7 MellinKKPhaseLIPS.vol7
  rw [Gravity.unitLensVolume_eq 1 (by decide),Gravity.unitLensVolume_eq 2 (by decide)];norm_num;ring
/-- All k=1 projected directions and the absolute normalization, with
the unquotiented geometric volume and the physical dDisc prefactor. -/
theorem optical (L R z flux e:ℝ)(hL:0<L)(hR:0<R)(hz:z≠0)(he:0<e)
    (fr:FreundRubin.EinsteinBlocks L R z flux)(f:C(ℝ,ℝ)):
    Tendsto (fun m=>even m f+odd m f) atTop
    (𝓝 (π^2/2*(-16*C₄ 1)^2*
      (volume7 R*MellinKKPhaseLIPS.PS11 e f/(MellinKKPhaseLIPS.PS4 e*(L*e)^7)))):=by
  rw [unquotiented,FreundRubin.sphere_radius_eq_twice_ads L R z flux hL hR hz fr]
  have u:=MellinKKPhaseLIPS.flat he hL f
  have e₁:(2*MellinKKPhaseLIPS.vol7 (2*L)*MellinKKPhaseLIPS.PS11 e f/(MellinKKPhaseLIPS.PS4 e*(L*e)^7))=
      2*(π/36864*MellinKKPhaseDictionary.sphere f):=by rw [←u];ring
  rw [e₁,show π^2/2*(-16*C₄ 1)^2*(2*(π/36864*MellinKKPhaseDictionary.sphere f))=halfcut f+halfcut f by unfold halfcut;ring]
  exact (even_limit f).add (odd_limit f)
theorem first_shell:freeΓ (o 0) (o 0)=8/7 ∧ ope 0 0= -1814400*π^2*C₄ 1 ∧
    oddDD 0 1=5761082880000*π^4*(C₄ 1)^2:=by
  have g:og 0 0=8/7:=by decide +kernel
  have v:ov 0 0= -3628800:=by decide +kernel
  have g':freeΓ (o 0) (o 0)=8/7:=by rw [gnorm _ _ (by omega),g];norm_num
  have v':ope 0 0= -1814400*π^2*C₄ 1:=by rw [onorm _ _ (by omega),v];push_cast;ring
  refine ⟨g',v',?_⟩;simp [oddDD,g',v'];ring
#print axioms first_shell
#print axioms optical
end
end AdS4CFT3.MellinUnorbifoldedOptical
