import AdS4CFT3.ThermalHairPolarUVPhysicalRates

/-!
# Separating the curved boundary metric source on a full frequency disk

The crude M/r estimate is not integrable after differentiating rH.
The conformal-metric source column of both the H and angular Euler rows
is in fact exactly quadratic in 1/r. Its lapse and curvature coefficients
are uniformly bounded on a finite frequency disk. Removing it leaves
only transient variables and the sharper r^{-7/4} source. This yields
the genuine subleading shear, not just the leading boundary metric.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Real
open scoped Topology

def isoSource (m : ℂ) : Cell:=pack 0 0 m 0 0
def noVolume (v : Cell) : Cell:=pack (v 0) (v 1) 0 (v 3) (v 4)
def curva (q : Geo) :=(4:ℂ)/(q 2*q 3)
def curvb (q : Geo) (lam : ℂ) :=2*q 1*(lam+2)/q 3
def curved (q : Geo) (lam z : ℂ) :=curva q*z^2+curvb q lam

theorem split_volume (v : Cell) : noVolume v+isoSource (v 2)=v:=by funext i;fin_cases i <;> simp [noVolume,isoSource,pack]

theorem physical_volume_column (q : Geo) (γ lam z m : ℂ) :
    let F:=residual q γ lam z (isoSource m)
    F 0=(q 0)^2*curved q lam z*m ∧ F 2=(q 0)^2*curved q lam z*m ∧
    F 1=2*z*q 0/q 2*m ∧ F 3=0 ∧ F 4=0 := by
  dsimp [residual,curved,curva,curvb,euler,eulerC,jordan,unJordan,damp,isoSource,pack]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> simp only [div_eq_mul_inv,mul_inv_rev] <;> ring

theorem curved_common {q : ℝ→Geo} (Q : Tendsto q atTop (𝓝 ads)) (lam : ℂ) (T : ℝ) :
    ∃K : ℝ,0≤K ∧ ∀ᶠ r in atTop,∀z : ℂ,‖z‖≤T → ‖curved (q r) lam z‖≤K:=by
  have a:ContinuousAt curva ads:=by unfold curva;fun_prop (disch:=norm_num [ads])
  have b:ContinuousAt (fun x=>curvb x lam) ads:=by unfold curvb;fun_prop (disch:=norm_num [ads])
  let A:=‖curva ads‖+1;let B:=‖curvb ads lam‖+1
  have ha:=((a.tendsto.comp Q).norm).eventually (Iio_mem_nhds (lt_add_one ‖curva ads‖))
  have hb:=((b.tendsto.comp Q).norm).eventually (Iio_mem_nhds (lt_add_one ‖curvb ads lam‖))
  refine ⟨A*T^2+B,by dsimp [A,B];positivity,?_⟩
  filter_upwards [ha,hb] with r h1 h2;intro z e
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_pow]
  exact add_le_add (mul_le_mul h1.le (pow_le_pow_left₀ (norm_nonneg z) e _) (sq_nonneg ‖z‖) (by dsimp [A];positivity)) h2.le

variable {Ω : Set ℂ} {c M L : ℝ} {q : ℝ→Geo} {γ lam : ℂ} {y : ℂ→ℝ→Cell}

theorem WindowFlow.all_fast (F : WindowFlow Ω c M L q γ lam y) {z : ℂ} (hz : z∈Ω) {r : ℝ} (h : c≤r) :
    ‖noVolume (y z r)‖≤transientScale c M*L/r^(3/4:ℝ) := by
  have t:=F.uniform_decay hz h;have k:=F.error_nonneg;have rp:=zero_lt_one.trans (F.cutoff.trans_le h)
  have l:0≤L:=(norm_nonneg _).trans (F.initial z hz)
  have n:0≤transientScale c M*L/r^(3/4:ℝ):=by unfold transientScale;positivity
  apply (pi_norm_le_iff_of_nonneg n).mpr;intro i;fin_cases i
  · exact t.2 0 (by decide)
  · exact t.2 1 (by decide)
  · simpa [noVolume,pack] using n
  · exact t.2 3 (by decide)
  · exact t.2 4 (by decide)

theorem WindowFlow.harmonic_metric_force (F : WindowFlow Ω c M L q γ lam y) (Q : Tendsto q atTop (𝓝 ads))
    (x0 : ∀ᶠ r : ℝ in atTop,q r 0=(r:ℂ)⁻¹) (T : ℝ) (domain : ∀z∈Ω,‖z‖≤T) :
    ∃A : ℝ,0≤A ∧ ∀ᶠ r in atTop,∀z∈Ω,let e:=residual (q r) γ lam z (y z r)
      ‖e 0‖≤A/r^(7/4:ℝ) ∧ ‖e 2‖≤A/r^(7/4:ℝ) := by
  obtain ⟨B,b,bd⟩:=curved_common Q lam T
  let mc:=M*transientScale c M
  let A:=(mc+2*B)*|L|
  have m:=F.error_nonneg
  have mc0:0≤mc:=by dsimp [mc,transientScale];positivity
  refine ⟨A,mul_nonneg (by positivity) (abs_nonneg _),?_⟩
  filter_upwards [x0,bd,eventually_ge_atTop c] with r x qBound h
  intro z hz;have rp:=zero_lt_one.trans (F.cutoff.trans_le h);have r1:=F.cutoff.le.trans h
  have l:0≤L:=(norm_nonneg _).trans (F.initial z hz)
  have fast:‖residual (q r) γ lam z (noVolume (y z r))‖≤mc*L/r^(7/4:ℝ):=by
    apply (F.remainder z hz r h _).trans ((mul_le_mul_of_nonneg_left (F.all_fast hz h) (div_nonneg m rp.le)).trans_eq ?_)
    rw [show (7/4:ℝ)=1+3/4 by norm_num,Real.rpow_add rp,Real.rpow_one];dsimp [mc];ring
  have slow:‖(q r 0)^2*curved (q r) lam z*y z r 2‖≤2*B*L/r^(7/4:ℝ):=by
    have ys:‖y z r 2‖≤2*L:=(norm_le_pi_norm _ _).trans (F.uniform_decay hz h).1
    rw [x,norm_mul,norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
    have ij:r^(7/4:ℝ)≤r^2:=by simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le r1 (by norm_num : (7/4:ℝ)≤2)
    calc _ ≤ (r⁻¹^2)*B*(2*L):=mul_le_mul (mul_le_mul_of_nonneg_left (qBound z (domain z hz)) (sq_nonneg _)) ys (norm_nonneg _) (mul_nonneg (sq_nonneg _) b)
         _ = 2*B*L/r^2:=by ring
         _ ≤ _:=div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos rp _) ij
  have E:=physical_volume_column (q r) γ lam z (y z r 2)
  have S:residual (q r) γ lam z (y z r)=residual (q r) γ lam z (noVolume (y z r))+residual (q r) γ lam z (isoSource (y z r 2)):=by
    let J:=resLinear (q r) γ lam z
    change J (y z r)=J (noVolume (y z r))+J (isoSource (y z r 2))
    exact (congrArg J (split_volume (y z r))).symm.trans (map_add ..)
  have get (i : Fin 5) (wi : residual (q r) γ lam z (isoSource (y z r 2)) i=(q r 0)^2*curved (q r) lam z*y z r 2) : ‖residual (q r) γ lam z (y z r) i‖≤A/r^(7/4:ℝ):=by
    rw [S,Pi.add_apply,wi];apply (norm_add_le ..).trans
    apply (add_le_add ((norm_le_pi_norm _ i).trans fast) slow).trans_eq;dsimp [A];rw [abs_of_nonneg l];ring
  exact ⟨get 0 E.1,get 2 E.2.1⟩

#print axioms WindowFlow.harmonic_metric_force
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
