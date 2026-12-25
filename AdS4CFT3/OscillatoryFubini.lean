import AdS4CFT3.OscillatoryGaussian

/-! # Finite-rank ABJM: Fourier exchange for two arbitrary determinant permutations
All position integrals have the symmetric positive Gaussian cut-off. The
absolute Fubini majorant factors into an L¹ Gaussian and L¹ sech Fourier weights.
-/
noncomputable section
namespace AdS4CFT3.Oscillatory
open MeasureTheory Filter AdS4CFT3.QuantumGas
open scoped Topology ComplexConjugate
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev DVec (n : ℕ) := Vec n × Vec n
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
def dualSingle {n : ℕ} (x : Vec n) : ℂ := ∏ i, (fourierWeight (x i):ℂ)
def dualW {n : ℕ} (w : DVec n) : ℂ := dualSingle w.1 * dualSingle w.2
def posSingle {n : ℕ} (a ε : ℝ) (x : Vec n) : ℂ := ∏ i, wave a ε (x i)
def posW {n : ℕ} (a ε : ℝ) (z : DVec n) : ℂ := posSingle a ε z.1 * conj (posSingle a ε z.2)
def link {n : ℕ} (σ : Perm n) (z : DVec n) (i : Fin n) : ℝ := z.1 i - z.2 (σ i)
def links {n : ℕ} (σ : Perm n) (z : DVec n) : ℂ := ∏ i, (boltz (link σ z i):ℂ)
def phase {n : ℕ} (σ τ : Perm n) (z w : DVec n) : ℂ :=
  (∏ i, char (link σ z i) (w.1 i))*(∏ i, char (link τ z i) (w.2 i))
def plusFreq {n : ℕ} (w : DVec n) (i : Fin n) : ℝ := w.1 i+w.2 i
def minusFreq {n : ℕ} (σ τ : Perm n) (w : DVec n) (i : Fin n) : ℝ :=
  w.1 (σ.symm i)+w.2 (τ.symm i)
def regTerm {n : ℕ} (a ε : ℝ) (σ τ : Perm n) : ℂ :=
  ∫ z : DVec n, posW a ε z * (links σ z*links τ z)

private theorem boltz_cont : Continuous boltz := by
  unfold boltz;fun_prop (disch := intros;positivity)
@[fun_prop] theorem fourierWeight_cont : Continuous fourierWeight :=
  boltz_cont.comp (continuous_const.mul continuous_id)
@[fun_prop] theorem char_cont : Continuous (fun z : ℝ×ℝ => char z.1 z.2) := by
  unfold char;fun_prop
@[fun_prop] theorem wave_cont (a ε : ℝ) : Continuous (wave a ε) := by unfold wave;fun_prop
@[fun_prop] theorem dualW_cont {n : ℕ} : Continuous (@dualW n) := by
  unfold dualW dualSingle;fun_prop
@[fun_prop] theorem posW_cont {n : ℕ} (a ε : ℝ) : Continuous (@posW n a ε) := by
  unfold posW posSingle;fun_prop
@[fun_prop] theorem phase_cont {n : ℕ} (σ τ : Perm n) :
    Continuous (fun v : DVec n × DVec n => phase σ τ v.1 v.2) := by
  unfold phase char link;fun_prop
theorem phase_norm {n : ℕ} (σ τ : Perm n) (z w : DVec n) : ‖phase σ τ z w‖=1 := by
  simp [phase,norm_mul,norm_prod,char_norm]
theorem dualW_integrable {n : ℕ} : Integrable (@dualW n) := by
  have hi : Integrable (fun x : ℝ => (fourierWeight x:ℂ)) :=
    Complex.ofRealCLM.integrable_comp fourierWeight_integrable
  have hv : Integrable (@dualSingle n) :=
    Integrable.fintype_prod (f:= fun (_:Fin n) x => (fourierWeight x:ℂ)) fun _ => hi
  exact hv.mul_prod hv
theorem posW_integrable {n : ℕ} (a : ℝ) {ε : ℝ} (he : 0<ε) : Integrable (@posW n a ε) := by
  have hv : Integrable (@posSingle n a ε) :=
    Integrable.fintype_prod (f:=fun (_:Fin n) x => wave a ε x) fun _ => wave_integrable a he
  exact hv.mul_prod (Complex.conjCLE.toContinuousLinearMap.integrable_comp hv)

theorem phase_inverse {n : ℕ} (σ τ : Perm n) (z : DVec n) :
    (∫ w : DVec n, dualW w * phase σ τ z w) = links σ z*links τ z := by
  let f (ρ : Perm n) (i : Fin n) (x : ℝ) : ℂ := (fourierWeight x:ℂ)*char (link ρ z i) x
  have hf (w : DVec n) : dualW w*phase σ τ z w =
      (∏ i, f σ i (w.1 i))*(∏ i, f τ i (w.2 i)) := by
    unfold dualW dualSingle phase f; simp only [Finset.prod_mul_distrib]; ring
  simp_rw [hf]
  rw [Measure.volume_eq_prod (Vec n) (Vec n),integral_prod_mul (μ:=volume) (ν:=volume) (fun p : Vec n => ∏ i, f σ i (p i))
    (fun q : Vec n => ∏ i, f τ i (q i)),integral_fintype_prod_volume_eq_prod,
    integral_fintype_prod_volume_eq_prod]
  simp [f,links,sech_inverse]
theorem phase_reorder {n : ℕ} (σ τ : Perm n) (z w : DVec n) :
    phase σ τ z w = (∏ i, char (plusFreq w i) (z.1 i)) *
      conj (∏ i, char (minusFreq σ τ w i) (z.2 i)) := by
  have hp (x y : Vec n) : (∏ i, char (x i) (y i)) = char (∑ i, x i*y i) 1 := by
    unfold char
    rw [← Complex.exp_sum]
    congr 1
    simp only [mul_one,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul]
  rw [phase,hp,hp,hp,hp,char_conj,char_add,char_add]
  apply congrArg (fun t => char t 1)
  unfold link plusFreq minusFreq
  simp only [sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have hσ := Equiv.sum_comp σ (fun i => w.1 (σ.symm i)*z.2 i)
  have hτ := Equiv.sum_comp τ (fun i => w.2 (τ.symm i)*z.2 i)
  simp only [Equiv.symm_apply_apply] at hσ hτ
  simp_rw [mul_comm (z.1 _) _,mul_comm (z.2 _) _]
  rw [hσ,hτ];ring
theorem pos_transform {n : ℕ} {a ε : ℝ} (he : 0<ε) (σ τ : Perm n) (w : DVec n) :
    (∫ z : DVec n, posW a ε z*phase σ τ z w) =
      ∏ i, paired a ε (plusFreq w i) (minusFreq σ τ w i) := by
  let f (t x : ℝ) := char t x * wave a ε x
  have hf (z : DVec n) : posW a ε z*phase σ τ z w =
      (∏ i, f (plusFreq w i) (z.1 i))*conj (∏ i, f (minusFreq σ τ w i) (z.2 i)) := by
    rw [phase_reorder]
    simp only [f,posW,posSingle,Finset.prod_mul_distrib,map_mul]
    ring
  simp_rw [hf]
  rw [Measure.volume_eq_prod (Vec n) (Vec n),integral_prod_mul (μ:=volume) (ν:=volume) (fun p : Vec n => ∏ i, f (plusFreq w i) (p i))
    (fun q : Vec n => conj (∏ i, f (minusFreq σ τ w i) (q i))),integral_conj,
    integral_fintype_prod_volume_eq_prod,integral_fintype_prod_volume_eq_prod,map_prod,
    ←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => coeff_paired he _ _

/-- Gaussian Fubini exchange, before removing ε: no oscillatory distribution is treated
as an absolutely integrable function at ε=0. -/
theorem regTerm_fourier {n : ℕ} {a ε : ℝ} (he : 0<ε) (σ τ : Perm n) :
    regTerm a ε σ τ = ∫ w : DVec n, dualW w *
      ∏ i, paired a ε (plusFreq w i) (minusFreq σ τ w i) := by
  let F (z w : DVec n) := posW a ε z * (dualW w*phase σ τ z w)
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hm : Integrable (fun x : DVec n×DVec n => ‖posW a ε x.1‖ * ‖dualW x.2‖)
        (volume.prod volume) := (posW_integrable a he).norm.mul_prod dualW_integrable.norm
    apply hm.mono'
    · have hc : Continuous (Function.uncurry F) := by unfold Function.uncurry F; fun_prop
      exact hc.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => by simp [F, Function.uncurry,norm_mul,phase_norm]
  calc regTerm a ε σ τ = ∫ z : DVec n, ∫ w : DVec n, F z w := by
         unfold regTerm F;simp_rw [integral_const_mul,phase_inverse]
       _ = ∫ w : DVec n, ∫ z : DVec n, F z w := integral_integral_swap hF
       _ = _ := by
         apply integral_congr_ae;apply Filter.Eventually.of_forall;intro w
         unfold F
         simp_rw [mul_left_comm (posW a ε _) (dualW w),integral_const_mul,pos_transform he]
#print axioms regTerm_fourier
end AdS4CFT3.Oscillatory
