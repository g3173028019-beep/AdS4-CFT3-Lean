import AdS4CFT3.MellinKKPhaseGrowth
/-! # Absolute high-energy differential R⁴|R⁴ spectral weight

The normalized squared insertion grows as τ²³ with its exact coefficient;
the elastic tree mean grows as τ⁸ while the fraction at fixed p=2 falls
as τ⁻⁷. Combining this with the independent round S⁹ law yields a
weak limit of the *unnormalized* angular spectral density, in the stated
ACR conventions. No identification of the dilatation-matrix entries with
all individual perturbative eigenvalues is needed. -/
namespace AdS4CFT3.MellinKKPhaseAbsolute
open Filter Finset Real MellinEvenKKR4Physical MellinKKPhaseGrowth
open scoped Topology
noncomputable section
def shift (v:ℝ)(m:ℕ):ℝ:=1+v/ch m
theorem pos (m:ℕ):0<ch m:=by unfold ch;positivity
theorem limit (v:ℝ):Tendsto (shift v) atTop (𝓝 1):=by
  have g:Tendsto ch atTop atTop:=by
    exact ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num:0<(2:ℝ))).atTop_add (tendsto_const_nhds (x:=(2:ℝ)))
  unfold shift
  simpa using (tendsto_const_nhds (x:=(1:ℝ))).add ((tendsto_const_nhds (x:=v)).div_atTop g)
theorem finite_mean (m:ℕ)(k:ℝ):mean m k/ch m^8=
    (-16*C₄ k)*(∏i∈range 8,shift ((i:ℝ)-1) m):=by
  have e (v:ℝ):shift v m=(ch m+v)/ch m:=by
    unfold shift;field_simp [(pos m).ne']
  simp only [e,prod_div_distrib,prod_const,card_range,first]
  have p:(pol m:ℝ)= -16*(∏i∈range 8,(ch m+((i:ℝ)-1))):=by
    norm_num [pol,ch,prod_range_succ];ring
  rw [p];ring
theorem finite_D (m:ℕ):((D m:ℝ)/ch m^7)=1/128*(shift 2 m)^2*(shift 4 m)^2*(shift 6 m):=by
  have e (v:ℝ):shift v m=(ch m+v)/ch m:=by unfold shift;field_simp [(pos m).ne']
  simp only [e];field_simp [(pos m).ne'];unfold D ch;push_cast;ring
theorem tree (k:ℝ):Tendsto (fun m=>mean m k/ch m^8) atTop (𝓝 (-16*C₄ k)):=by
  simp only [finite_mean]
  have h:=tendsto_finsetProd (s:=range 8) (fun i _=>limit ((i:ℝ)-1))
  simpa using (tendsto_const_nhds (x:= -16*C₄ k)).mul h
theorem Dlimit:Tendsto (fun m=>(D m:ℝ)/ch m^7) atTop (𝓝 (1/128:ℝ)):=by
  simp only [finite_D]
  simpa using ((((tendsto_const_nhds (x:=(1/128:ℝ))).mul ((limit 2).pow 2)).mul ((limit 4).pow 2)).mul (limit 6))
theorem total (k:ℝ):Tendsto (fun m=>second m k/ch m^23) atTop (𝓝 (π*(C₄ k)^2/144)):=by
  have eq (m:ℕ):second m k/ch m^23=(mean m k/ch m^8)^2*Wallis.W m*((D m:ℝ)/ch m^7)/144:=by
    rw [all];ring
  simp only [eq]
  have t:=((((tree k).pow 2).mul Wallis.tendsto_W_nhds_pi_div_two).mul Dlimit).div_const 144
  convert t using 2;ring
theorem elastic_loss:Tendsto (fun m=>ch m^7*MellinKKPhaseInverse.rate m 0) atTop (𝓝 (36864/π)):=by
  have e (m:ℕ):ch m^7*MellinKKPhaseInverse.rate m 0=144/(Wallis.W m*((D m:ℝ)/ch m^7)):=by
    have w:0<(MellinEvenKKConvolution.weight m:ℝ):=by unfold MellinEvenKKConvolution.weight;push_cast;positivity
    have d:0<(D m:ℝ):=by unfold D;push_cast;positivity
    unfold MellinKKPhaseInverse.rate
    field_simp [(Wallis.W_pos m).ne',d.ne',w.ne',(pos m).ne']
    linear_combination ratio₀ m
  simp only [e]
  have t:=(tendsto_const_nhds (x:=(144:ℝ))).div (Wallis.tendsto_W_nhds_pi_div_two.mul Dlimit)
    (by positivity: π/2*(1/128:ℝ)≠0)
  convert t using 2;ring
def differential (m:ℕ)(k:ℝ)(f:C(ℝ,ℝ)):ℝ:=(∑b∈range (m+1),
    treeΓ b (ch b) (ch m) k^2/freeΓ (ch b) (ch m)*f (MellinKKPhaseFold.q m b))/
    (freeΓ (ch 0) (ch m)*ch m^23)
theorem angular (f:C(ℝ,ℝ)):Tendsto (fun m=>differential m 2 f) atTop
    (𝓝 ((π*(C₄ 2)^2/144)*MellinKKPhaseDictionary.sphere f)):=by
  have e (m:ℕ):differential m 2 f=(second m 2/ch m^23)*MellinKKPhasePhysical.cut 2 m f:=by
    have h:=positive (2:ℝ) (by norm_num) m
    unfold differential second MellinKKPhasePhysical.cut
    rw [show (∑b∈range (m+1),treeΓ b (ch b) (ch m) 2^2/freeΓ (ch b) (ch m)*f (MellinKKPhaseFold.q m b))=
      8*(∑b∈range (m+1),treeΓ b (ch b) (ch m) 2^2/(8*freeΓ (ch b) (ch m))*f (MellinKKPhaseFold.q m b)) by
        rw [mul_sum];apply sum_congr rfl;intro b hb;ring]
    field_simp [h.ne'] <;>ring
  simp only [e];exact (total 2).mul (MellinKKPhaseDictionary.recovered f)
#print axioms total
#print axioms angular
end
end AdS4CFT3.MellinKKPhaseAbsolute
