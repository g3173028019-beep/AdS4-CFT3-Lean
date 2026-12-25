import AdS4CFT3.DistantDiskFLMMaxwellFieldCorrelator

/-!
# Far-separated normalizable Maxwell exchange at finite bulk depths

The same conserved-current inversion tensor appears in the leading
far-distance term of the *actual* gauge-invariant image propagator.
All four image-derivative terms are kept at arbitrary finite probe
depths z,a. Divide by x⁴, x=1/D, before clearing the positive finite
denominators, and extend regularly to x=0. This supplies the bulk
normalizable spin-one field needed by the separated FLM dictionary.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.MaxwellImage

def direction (l : V) (x : ℝ) : V := fun i=>l i/x
def core (z a σ x : ℝ) := 1+(z-σ*a)^2*x^2
def regRad (z a σ x : ℝ) := 2*σ/(core z a σ x)^2-
  8*σ*(z-σ*a)^2*x^2/(core z a σ x)^3
def regTang (l : V) (z a σ x : ℝ) (i j : Fin 3) :=
  2*δ i j/(core z a σ x)^2-8*l i*l j/(core z a σ x)^3
def reg (g2 : ℝ) (l : V) (z a x : ℝ) (i j : Fin 3) :=
  g2/(4*π^2)*(δ i j*(regRad z a 1 x-regRad z a (-1) x)+
    regTang l z a 1 x i j+regTang l z a (-1) x i j)

theorem positive_core (z a σ x : ℝ) : 0<core z a σ x := by unfold core; positivity

theorem scaled_norm {l : V} (L : normSq l=1) {x : ℝ} (X : x≠0) :
    normSq (direction l x)=1/x^2 := by
  unfold normSq direction at ⊢
  simp only [Fin.sum_univ_three,div_pow]
  have H : l 0^2+l 1^2+l 2^2=1 := by simpa [normSq,Fin.sum_univ_three,add_assoc] using L
  field_simp [X]; linarith only [H]

theorem denominator_core {l : V} (L : normSq l=1) {x : ℝ} (X : x≠0) (z a σ : ℝ) :
    den (normSq (direction l x)) z a σ=core z a σ x/x^2 := by
  unfold den; rw [scaled_norm L X]; unfold core; field_simp [X] <;> ring

theorem radial_factorization {l : V} (L : normSq l=1) {x : ℝ} (X : x≠0) (z a σ : ℝ) :
    radialMixed (normSq (direction l x)) z a σ=x^4*regRad z a σ x := by
  unfold radialMixed regRad; rw [denominator_core L X]
  field_simp [X,(positive_core z a σ x).ne'] <;> ring

theorem tangential_factorization {l : V} (L : normSq l=1) {x : ℝ} (X : x≠0) (z a σ : ℝ) (i j : Fin 3) :
    tangMixed (direction l x) z a σ i j=x^4*regTang l z a σ x i j := by
  unfold tangMixed regTang; rw [denominator_core L X]; unfold direction
  field_simp [X,(positive_core z a σ x).ne'] <;> ring

theorem exact_field_factorization (g2 : ℝ) {l : V} (L : normSq l=1) {x : ℝ} (X : x≠0) (z a : ℝ) (i j : Fin 3) :
    fieldKernel g2 (direction l x) z a i j=x^4*reg g2 l z a x i j := by
  unfold fieldKernel reg; rw [radial_factorization L X,radial_factorization L X,
    tangential_factorization L X,tangential_factorization L X]; ring

theorem regular_at_zero (g2 : ℝ) (l : V) (z a : ℝ) (i j : Fin 3) :
    reg g2 l z a 0 i j=2*g2/π^2*(δ i j-2*l i*l j) := by
  unfold reg regTang regRad core; norm_num; ring

theorem reg_cont (g2 : ℝ) (l : V) (z a : ℝ) (i j : Fin 3) :
    Continuous (fun x=>reg g2 l z a x i j) := by
  unfold reg regTang regRad core; fun_prop (disch:=first | positivity | intro x; positivity)

theorem separated_bulk_field (g2 : ℝ) {l : V} (L : normSq l=1) (z a : ℝ) (i j : Fin 3) :
    Tendsto (fun x:ℝ=>fieldKernel g2 (direction l x) z a i j/x^4) (𝓝[>] (0:ℝ))
      (𝓝 (2*g2/π^2*(δ i j-2*l i*l j))) := by
  have H:=((reg_cont g2 l z a i j).continuousAt (x:=(0:ℝ))).continuousWithinAt.tendsto (s:=Ioi (0:ℝ))
  rw [regular_at_zero] at H; apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with x (X:0<x)
  rw [exact_field_factorization g2 L X.ne']; field_simp [X.ne']

#print axioms exact_field_factorization
#print axioms separated_bulk_field
end AdS4CFT3.DistantDiskFLM.MaxwellImage
