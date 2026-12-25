import AdS4CFT3.ThermalHairPolarAbelUVSeparation
import AdS4CFT3.ThermalHairPolarReflectedShooting

/-!
# Five physical boundary traces distinguish every exterior Cauchy solution

A nonzero vector has some nonzero coordinate j. Replace precisely
column j of the identity by its actual analytic seed; that determinant
is exactly this coordinate. Abel's normalized volume then prevents the
j-th column of the full boundary data from vanishing. This removes both
a chosen complementary frame and completeness assumptions on any dual
waves. Applying the argument separately at each ordinary radius gives
uniqueness of the entire actual on-shell wave from its five traces.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Abel
open Set Filter Complex Matrix Window
open scoped Topology

theorem replacement_det {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (u : ι→ℂ) :
    ((1:Matrix ι ι ℂ).updateCol i u).det=u i :=by
  have e:(fun k=>∑j,u j • (1:Matrix ι ι ℂ) k j)=u:=by
    funext k;simp [Matrix.one_apply,smul_eq_mul]
  have d:=Matrix.det_updateCol_sum (1:Matrix ι ι ℂ) i u
  rw [e] at d
  simpa only [Matrix.det_one,smul_eq_mul,mul_one] using d

def replacement (i : Fin 5) (v : ℂ→Cell) (j : Fin 5) : ℂ→Cell :=
  if j=i then v else fun _ k=>(1:Five) k j

theorem replacement_matrix (i : Fin 5) (v : ℂ→Cell) (z : ℂ) :
    Matrix.of (fun k j=>replacement i v j z k)=(1:Five).updateCol i (v z) :=by
  ext k j
  by_cases e:j=i
  · subst j;simp [replacement]
  · simp [replacement,e,Matrix.updateCol_ne]

theorem readout_faithful {a g γ lam : ℝ} {d s Z φ p : ℝ→ℝ} (H : RealExterior a d s Z φ p g)
    (D : ArealDensity a γ d s Z p) (F : GeometricRates d s Z φ p) {v : ℂ→Cell} {z : ℂ}
    (j : AnalyticAt ℂ v z) (zero : observations (H.seedChannels γ lam v) z=0) :
    v z=0 :=by
  funext i
  by_contra n
  let T:=replacement i v
  have jets (k : Fin 5):AnalyticAt ℂ (T k) z:=by dsimp [T,replacement];split_ifs <;> first | exact j | exact analyticAt_const
  have init:(Matrix.of (fun b k=>T k z b):Five).det≠0:=by
    rw [replacement_matrix,replacement_det];exact n
  have final:=physical_boundary_matrix_nonsingular H D F (lam:=lam) jets init
  apply final
  apply Matrix.det_eq_zero_of_column_eq_zero i
  intro k;change observations (H.seedChannels γ lam (T i)) z k=0
  have e:T i=v:=by simp [T,replacement]
  rw [e];exact congrFun zero k

theorem physical_no_silent_wave {R g γ lam : ℝ} {d s Z φ p : ℝ→ℝ}
    (chart : ∀a : ℝ,R<a → RealExterior a d s Z φ p g)
    (density : ∀a : ℝ,R<a → ArealDensity a γ d s Z p) (F : GeometricRates d s Z φ p)
    {z : ℂ} {w : ℝ→Cell} (E : OnShell R (reField d) (reField s) (reField Z) (reField p)
      (reField (fun r=>quarticPrime g (φ r))) (reField (fun r=>quarticHessian g (φ r))) γ lam z w)
    (M : MetricTrace z w 0 0 0)
    (B : BFPacket (reField (fun r=>Real.log (r/1))) (reField (fun r=>r^(3/2:ℝ))) (reField s) w 0 0) :
    ∀r : ℝ,R<r → w r=0 :=by
  intro a ra
  let H:=chart a ra
  let v:ℂ→Cell:=fun _=>w a
  let U:=H.seedChannels γ lam v
  have ja:AnalyticAt ℂ v z:=analyticAt_const
  obtain ⟨m,b,_⟩:=H.boundaries_at_center ra (density a ra) F ja (w:=w) rfl E (μ:=1) zero_lt_one
  obtain ⟨m₀,h₀,j₀⟩:=metric_trace_unique m M
  obtain ⟨α₀,β₀⟩:=scalar_trace_unique (positive_log_scale (μ:=1) zero_lt_one) b B
  have h:U.h z=0:=h₀;have k:U.j z=0:=j₀;have c:U.m z=0:=m₀;have n:U.alpha z=0:=α₀
  change U.betaAt 1 z=0 at β₀
  have q:U.beta z=0:=by simpa only [BoundaryChannels.betaAt,Real.log_one,Complex.ofReal_zero,zero_mul,add_zero] using β₀
  apply readout_faithful H (density a ra) F ja
  change observations U z=0
  funext i;fin_cases i <;> simp [observations,pack,h,k,c,n,q]

#print axioms readout_faithful
#print axioms physical_no_silent_wave
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Abel
