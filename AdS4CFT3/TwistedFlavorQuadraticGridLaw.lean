import AdS4CFT3.TwistedFlavorSharpGramReference
import AdS4CFT3.TwistedFlavorWeightedTags
/-!
# Quadratic comparison of a genuine density histogram and the BHZ density

The exact finite identity controls the histogram norm, rather than only
linear statistics. The quadrature below permits arbitrary continuous
macroscopic test weights against rho² and is uniform over dual tags.
-/
noncomputable section
namespace AdS4CFT3.Twisted.FlavorCertificate
open Real Finset Set Filter MeasureTheory
open scoped Topology

theorem tagged_integral_modulus {D:Charges} (H:D.positive) (ord:D.ordered)
    {k:ℝ} (kp:0<k) {M:ℕ} (hm:0<M) (C:Tags D k M) {f:ℝ→ℝ} (I:Integrable f)
    (z:∀t,t<start D k ∨ stop D k≤t → f t=0) {e:ℝ}
    (modulus:cellMod D k C.c f e) :
    |(∑j,step D k M*f (C.c j))-(∫t:ℝ,f t)|≤gridWidth D k*e := by
  let a:=start D k;let δ:=step D k M;let U:=cellI (M:=M) D k
  have dp:0<δ:=step_pos H ord kp hm
  have sep:=separated (M:=M) a dp
  have outside(t:ℝ)(ht:t∉⋃j,U j):f t=0:=by
    have idx:index (M:=M) a dp t=none:=by
      cases eq:index (M:=M) a dp t with
      | none=>rfl
      | some j=>exact (ht (mem_iUnion.mpr ⟨j,idx_inside dp eq⟩)).elim
    have escaped:=idx_outside dp idx
    change t<start D k ∨ start D k+(M:ℝ)*step D k M≤t at escaped
    apply z;simpa only [step_end hm] using escaped
  have whole:(∑j,∫t in U j,f t)=∫t,f t:=by
    rw [←integral_iUnion_fintype (s:=U) (fun _=>measurableSet_Ico) sep (fun _=>I.integrableOn),
      setIntegral_eq_integral_of_forall_compl_eq_zero outside]
  have row(j:Fin M):|δ*f (C.c j)-(∫t in U j,f t)|≤δ*e:=by
    have cc(x:ℝ):IntegrableOn (fun _:ℝ=>x) (U j):=integrableOn_const (hs:=measure_Ico_lt_top.ne)
    have val(x:ℝ):(∫_ in U j,x)=δ*x:=by
      rw [setIntegral_const,show volume.real (U j)=δ by
        simp [U,cellI,δ,Real.volume_real_Ico,max_eq_left dp.le],smul_eq_mul]
    have L:=setIntegral_mono_on (cc (f (C.c j)-e)) I.integrableOn measurableSet_Ico (fun t ht=>by
      have m:=abs_le.mp (modulus j t ht);linarith only [m.1])
    have R:=setIntegral_mono_on I.integrableOn (cc (f (C.c j)+e)) measurableSet_Ico (fun t ht=>by
      have m:=abs_le.mp (modulus j t ht);linarith only [m.2])
    rw [val] at L R
    exact abs_le.mpr ⟨by linarith only [R],by linarith only [L]⟩
  change |(∑j,δ*f (C.c j))-(∫t:ℝ,f t)|≤_
  rw [←whole,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s:=univ) (fun j _=>row j)).trans_eq _)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have e1:(M:ℝ)*δ=gridWidth D k:=by unfold gridWidth;linarith only [step_end (D:=D) (k:=k) hm]
  rw [←mul_assoc,e1]

theorem tags_integrate_continuous {D:Charges} (H:D.positive) (ord:D.ordered) {k:ℝ} (kp:0<k)
    {f:ℝ→ℝ} (cf:Continuous f) (I:Integrable f)
    (z:∀t,t<start D k ∨ stop D k≤t → f t=0) {ε:ℝ} (ep:0<ε) :
    ∀ᶠ M:ℕ in atTop,∀C:Tags D k M,|(∑j,step D k M*f (C.c j))-(∫t:ℝ,f t)|<ε := by
  have wp:0<gridWidth D k:=sub_pos.mpr (start_lt_stop H ord kp)
  have cp:0<ε/(2*gridWidth D k):=by positivity
  filter_upwards [eventually_gt_atTop (0:ℕ),mod_fine H ord kp cf cp] with M hm B
  intro C
  have e:=tagged_integral_modulus H ord kp hm C I z (B C)
  have eq:gridWidth D k*(ε/(2*gridWidth D k))=ε/2:=by field_simp [wp.ne']
  linarith only [e,eq,ep]
end AdS4CFT3.Twisted.FlavorCertificate
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent FlavorCertificate
open scoped Topology

def flatSquare {M:ℕ} (δ:ℝ) (ν:Fin M→ℝ) := ∑j,ν j^2/δ
def tagSquare {M:ℕ} (δ:ℝ) (v:Fin M→ℝ) := ∑j,δ*v j^2

theorem square_hist_error {M:ℕ} {δ:ℝ} (dp:0<δ) (ν v:Fin M→ℝ) :
    |flatSquare δ ν-tagSquare δ v|≤sqDensityLoss δ ν v+2*sqrt (sqDensityLoss δ ν v*tagSquare δ v) := by
  let f:=fun j=>(ν j-δ*v j)^2/δ
  let g:=fun j=>δ*v j^2
  let b:=fun j=>(ν j-δ*v j)*v j
  have bnd (j:Fin M):(b j)^2≤f j*g j:=by dsimp [b,f,g];apply le_of_eq;field_simp
  have c:=sum_sq_le_sum_mul_sum_of_sq_le_mul univ (f:=f) (g:=g)
    (fun _ _=>div_nonneg (sq_nonneg _) dp.le) (fun _ _=>mul_nonneg dp.le (sq_nonneg _)) (fun j _=>bnd j)
  have root : |∑j,b j|≤sqrt (sqDensityLoss δ ν v*tagSquare δ v):=by
    rw [←sqrt_sq_eq_abs];exact sqrt_le_sqrt c
  have pt (j:Fin M):ν j^2/δ-δ*v j^2=f j+2*b j:=by dsimp [f,b];field_simp [dp.ne'] <;>ring
  have id:flatSquare δ ν-tagSquare δ v=sqDensityLoss δ ν v+2*∑j,b j:=by
    unfold flatSquare tagSquare sqDensityLoss;rw [←sum_sub_distrib]
    simp_rw [pt];rw [sum_add_distrib,←mul_sum]
  have fn:0≤sqDensityLoss δ ν v:=sum_nonneg (fun _ _=>div_nonneg (sq_nonneg _) dp.le)
  rw [id]
  apply (abs_add_le ..).trans
  rw [abs_of_nonneg fn,abs_mul,abs_of_pos (by norm_num:0<(2:ℝ))]
  linarith only [root]

theorem hist_denominator_shift {N M:ℕ} (hn:0<N) (tag:Fin N→Option (Fin M)) {δ T:ℝ}
    (dp:0<δ) (tp:0≤T) :
    0≤flatSquare δ (binMass tag)-histSquare tag δ T ∧
    flatSquare δ (binMass tag)-histSquare tag δ T≤(M:ℝ)*(T/sqrt N)/δ^2 := by
  let sc:=T/sqrt N
  have sp:0≤sc:=div_nonneg tp (sqrt_nonneg _)
  have de:0<δ+sc:=by positivity
  have diff(j:Fin M):binMass tag j^2/δ-binMass tag j^2/(δ+sc)=
      binMass tag j^2*sc/(δ*(δ+sc)):=by field_simp [dp.ne',de.ne'] <;>ring
  have low(j:Fin M):0≤binMass tag j^2/δ-binMass tag j^2/(δ+sc):=by rw [diff];positivity
  have up(j:Fin M):binMass tag j^2/δ-binMass tag j^2/(δ+sc)≤sc/δ^2:=by
    rw [diff]
    have u:=bin_mass_unit hn tag j
    have a:binMass tag j^2≤1:=by nlinarith only [mul_nonneg u.1 (sub_nonneg.mpr u.2),u.2]
    have num:binMass tag j^2*sc≤sc:=by simpa using mul_le_mul_of_nonneg_right a sp
    apply (div_le_div_of_nonneg_right num (mul_nonneg dp.le de.le)).trans
    apply div_le_div_of_nonneg_left sp (sq_pos_of_pos dp)
    nlinarith only [mul_nonneg dp.le sp]
  unfold flatSquare histSquare
  rw [←sum_sub_distrib]
  refine ⟨sum_nonneg (fun j _=>low j),?_⟩
  apply (sum_le_sum (s:=univ) (fun j _=>up j)).trans_eq
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];ring

#print axioms square_hist_error
#print axioms hist_denominator_shift
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
