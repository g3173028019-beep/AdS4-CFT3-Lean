import AdS4CFT3.HydroNonlinearRNCharacteristicMap

/-!
# An exact nonlinear compression wave and its first gradient singularity

In the open subluminal strip the lab sound speed is an affine Burgers
wave. Its inverse relativistic sound boost supplies a real boundary
fluid rapidity; the exponential horizon lift supplies the RN pressure,
charge and entropy densities. We verify the *three spacetime Ward
divergences* and area-flux conservation before steepening. At finite
time the central state stays finite but its actual rapidity slope
diverges with an explicit coefficient. This is not a construction of
the post-fold viscous continuation.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 530000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal

def affineSpeed (m k t x : ℝ) := (m+k*x)/(1+k*t)
def affineWave (c m k t x : ℝ) := signalRapidity c (affineSpeed m k t x)
def spatialSlope (m k t x : ℝ) := k/(1+k*t)/(1-(affineSpeed m k t x)^2)

theorem affine_speed_gradient {t : ℝ} (m k x : ℝ) (D : 1+k*t≠0) :
    HasGradient (affineSpeed m k) t x (-affineSpeed m k t x*(k/(1+k*t)),k/(1+k*t)) := by
  refine ⟨?_,?_⟩
  · apply ((hasDerivAt_const t (m+k*x)).fun_div (((hasDerivAt_id' t).const_mul k).const_add 1) D).congr_deriv
    unfold affineSpeed; simp; field_simp [D] <;> ring
  · apply ((((hasDerivAt_id' x).const_mul k).const_add m).div_const (1+k*t)).congr_deriv
    simp

theorem affine_wave_gradient {c m k t x : ℝ} (D : 1+k*t≠0) (W : |affineSpeed m k t x|<1) :
    HasGradient (affineWave c m k) t x
      (-affineSpeed m k t x*spatialSlope m k t x,spatialSlope m k t x) := by
  have S:=affine_speed_gradient m k x D
  have A:=(artanh_gradient W).sub_const (Real.artanh c)
  have ht:=A.comp t S.1
  have hx:=A.comp x S.2
  exact ⟨ht.congr_deriv (by unfold spatialSlope; ring),hx.congr_deriv (by unfold spatialSlope; ring)⟩

theorem affine_RN_solution {r c t x m k : ℝ} (rp : 0<r) (cs : c^2=1/2) (Q y₀ : ℝ)
    (D : 1+k*t≠0) (W : |affineSpeed m k t x|<1) :
    let Y:=affineWave c m k
    let P:=applyField (wavePressure Q r y₀ c) Y
    let N:=applyField (waveDensity Q r y₀ c) Y
    let S:=applyField (waveArea r y₀ c) Y
    divergence (lift2 energyLab P Y) (lift2 momentumLab P Y) t x=0 ∧
    divergence (lift2 momentumLab P Y) (lift2 stressLab P Y) t x=0 ∧
    divergence (lift2 densityLab N Y) (lift2 currentLab N Y) t x=0 ∧
    divergence (lift2 densityLab S Y) (lift2 currentLab S Y) t x=0 := by
  dsimp only; have G:=affine_wave_gradient (c:=c) D W
  have b:|c|<1 := by apply abs_lt.mpr; constructor <;> nlinarith [cs]
  have u:=inverse_signal_speed b W
  have w:(-affineSpeed m k t x*spatialSlope m k t x)+
      velocity c (affineWave c m k t x)*spatialSlope m k t x=0 := by
    unfold affineWave; rw [u]; ring
  obtain ⟨e,p,n⟩:=(simple_wave_ward_iff rp cs Q y₀ G).mpr w
  exact ⟨e,p,n,simple_wave_area cs y₀ G w⟩

def foldTime (k : ℝ) := -1/k

theorem central_regular {k u : ℝ} (neg : k<0) (pos : 0<u) :
    0<foldTime k ∧ 1+k*(foldTime k-u)=(-k)*u ∧ 0<1+k*(foldTime k-u) := by
  have e:1+k*(foldTime k-u)=(-k)*u := by unfold foldTime; field_simp [neg.ne]; ring
  rw [e]; exact ⟨div_pos_of_neg_of_neg (by norm_num) neg,rfl,mul_pos (neg_pos.mpr neg) pos⟩

theorem central_speed {m k t : ℝ} (D : 1+k*t≠0) : affineSpeed m k t (m*t)=m := by
  unfold affineSpeed; field_simp [D]

theorem central_steepening {m k u : ℝ} (neg : k<0) (W : |m|<1) (pos : 0<u) (c : ℝ) :
    let t:=foldTime k-u
    affineWave c m k t (m*t)=signalRapidity c m ∧
    deriv (affineWave c m k t) (m*t)= -1/((1-m^2)*u) := by
  obtain ⟨_,d,p⟩:=central_regular neg pos
  let t:=foldTime k-u
  have V:=central_speed (m:=m) p.ne'
  have G:=affine_wave_gradient (c:=c) p.ne' (by rwa [V] : |affineSpeed m k t (m*t)|<1)
  refine ⟨congrArg (signalRapidity c) V,?_⟩
  rw [G.2.deriv]; unfold spatialSlope; rw [V]
  have a:=abs_lt.mp W
  have den:1-m^2≠0 := by have b:=mul_pos (sub_pos.mpr a.2) (show 0<1+m by linarith only [a.1]); nlinarith
  change k/(1+k*(foldTime k-u))/(1-m^2)=_
  rw [d]; field_simp [den,pos.ne',neg.ne]

theorem central_gradient_blowup {m k : ℝ} (neg : k<0) (W : |m|<1) (c : ℝ) :
    Tendsto (fun u=>deriv (affineWave c m k (foldTime k-u)) (m*(foldTime k-u))) (𝓝[>] 0) atBot := by
  have a:=abs_lt.mp W
  have den:0<1-m^2 := by
    have d:=mul_pos (sub_pos.mpr a.2) (show 0<1+m by linarith only [a.1]); nlinarith
  have lim: Tendsto (fun u:ℝ=>u⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have T:=lim.const_mul_atTop_of_neg (show -1/(1-m^2)<0 by exact div_neg_of_neg_of_pos (by norm_num) den)
  apply T.congr'; filter_upwards [self_mem_nhdsWithin] with u hu
  rw [(central_steepening neg W hu c).2]; field_simp [den.ne',show u≠0 from (show 0<u from hu).ne']

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal
