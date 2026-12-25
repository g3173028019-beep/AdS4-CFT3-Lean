import AdS4CFT3.SechStrip
/-! # Two shifted matter determinants: exact Fourier weights and absolute bounds
Complex shifts d below the first sech pole are handled directly, not via
continuation of a regulated matrix model. -/
noncomputable section
namespace AdS4CFT3.MassGas.Mixed
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Set Filter Real
open scoped Topology
def aux (d:ℂ) (t:ℝ):ℂ:=(fourierWeight t:ℂ)*cx d t
def single {n:ℕ} (d:ℂ) (q:Vec n):ℂ:=∏i,aux d (q i)
def entry (d:ℂ) (t:ℝ):ℂ:=boltzC ((t:ℂ)+d)
def linked {n:ℕ} (d:ℂ) (σ:Perm n) (z:DVec n):ℂ:=∏i,entry d (link σ z i)
def torus {n:ℕ} (d e:ℂ) (v:DVec n):ℂ:=single d v.1*single e v.2
lemma cx_real (u t:ℝ):cx (u:ℂ) t=char u t:=by unfold cx char;push_cast;rfl
lemma cx_norm (d:ℂ) (t:ℝ):‖cx d t‖=exp (-d.im*t):=by unfold cx;rw [Complex.norm_exp];congr 1;simp [Complex.mul_re,Complex.mul_im]
lemma aux_cont (d:ℂ):Continuous (aux d):=by unfold aux cx;fun_prop
lemma aux_int {d:ℂ} (hd:|d.im|<π):Integrable (aux d):=by
  have h:0<π-|d.im|:=sub_pos.mpr hd
  apply (exp_abs_integrable_posRate h).mono' (aux_cont d).aestronglyMeasurable
  apply Eventually.of_forall;intro x
  have hw:0≤fourierWeight x:=by unfold fourierWeight boltz;positivity
  have hb:= (boltz_sandwich ((2*π)*x)).1
  have hp:0≤2*π:=by positivity
  rw [abs_mul,abs_of_nonneg hp] at hb
  rw [aux,norm_mul,cx_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw]
  calc _≤exp (-(2*π*|x|)/2)*exp (-d.im*x):=mul_le_mul_of_nonneg_right hb (exp_pos _).le
       _≤_:=by rw [←exp_add];apply exp_le_exp.mpr
               have H:=neg_le_abs (d.im*x);rw [abs_mul] at H;nlinarith only [H]
lemma single_cont {n:ℕ} (d:ℂ):Continuous (@single n d):=continuous_finsetProd _ fun i _=>(aux_cont d).comp (continuous_apply i)
lemma single_int {n:ℕ} {d:ℂ} (hd:|d.im|<π):Integrable (@single n d):=
  Integrable.fintype_prod (f:=fun (_:Fin n) t=>aux d t) (fun _=>aux_int hd)
lemma torus_cont {n:ℕ} (d e:ℂ):Continuous (@torus n d e):=((single_cont d).comp continuous_fst).mul ((single_cont e).comp continuous_snd)
lemma torus_int {n:ℕ} {d e:ℂ} (hd:|d.im|<π) (he:|e.im|<π):Integrable (@torus n d e):=by
  rw [Measure.volume_eq_prod];exact (single_int hd).mul_prod (single_int he)
lemma one_inverse {d:ℂ} (hd:|d.im|<π) (t:ℝ):
    (∫p:ℝ,aux d p*char t p)=entry d t := by
  have h:|((t:ℂ)+d).im|<π:=by simpa using hd
  rw [entry,←inverse_strip h]
  apply integral_congr_ae;apply Eventually.of_forall;intro p
  change ((fourierWeight p:ℂ)*cx d p)*char t p=(fourierWeight p:ℂ)*cx ((t:ℂ)+d) p
  rw [←cx_real,mul_assoc];apply congrArg ((fourierWeight p:ℂ)*·)
  unfold cx;rw [←Complex.exp_add];congr 1;ring
lemma link_inverse {n:ℕ} {d:ℂ} (hd:|d.im|<π) (σ:Perm n) (z:DVec n):
    (∫p:Vec n,single d p*singlePhase σ z p)=linked d σ z := by
  simp only [single,singlePhase,←Finset.prod_mul_distrib]
  let g(i:Fin n)(t:ℝ):=aux d t*char (link σ z i) t
  change (∫p:Vec n,∏i,g i (p i))=_
  rw [integral_fintype_prod_volume_eq_prod];simp [g,linked,one_inverse hd]
lemma double_inverse {n:ℕ} {d e:ℂ} (hd:|d.im|<π) (he:|e.im|<π) (σ τ:Perm n) (z:DVec n) :
    (∫v:DVec n,torus d e v*phase σ τ z v)=linked d σ z*linked e τ z := by
  have h(v:DVec n):torus d e v*phase σ τ z v=(single d v.1*singlePhase σ z v.1)*(single e v.2*singlePhase τ z v.2):=by
    change (single d v.1*single e v.2)*(singlePhase σ z v.1*singlePhase τ z v.2)=_;ring
  simp_rw [h];rw [Measure.volume_eq_prod (Vec n) (Vec n),integral_prod_mul (μ:=volume) (ν:=volume)
    (fun p=>single d p*singlePhase σ z p) (fun q=>single e q*singlePhase τ z q),link_inverse hd,link_inverse he]
end AdS4CFT3.MassGas.Mixed
