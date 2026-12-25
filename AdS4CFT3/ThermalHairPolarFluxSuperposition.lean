import AdS4CFT3.ThermalHairPolarAxisPencil

/-!
# Constructing the full two-source scattering map from just two actual modes

Linearity must hold for the subleading BF trace and the singular
ingoing reconstruction as well as the ordinary ODE. The result below
builds all superpositions and removes the need to assume that the
two-source map was already realized on every combination.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux
open Set Filter
open scoped Topology

def combo (c v : ℂ) (x y : Cell) : Cell := fun i=>c*x i+v*y i
def combine (c v : ℂ) (w y : ℝ→Cell) (r : ℝ) := combo c v (w r) (y r)
def advCombo (c v : ℂ) (x y : Advanced) : Advanced :=
  ⟨c*x.size+v*y.size,c*x.matter+v*y.matter,c*x.shift+v*y.shift,c*x.normal+v*y.normal,
   c*x.lapse+v*y.lapse,c*x.volumeJet+v*y.volumeJet⟩

theorem off_combo (r d s Z p γ lam z c v : ℂ) (x y : Cell) :
    offSlope r d s Z p γ lam z (combo c v x y)=c*offSlope r d s Z p γ lam z x+v*offSlope r d s Z p γ lam z y := by
  dsimp [offSlope,combo];ring

theorem diagonal_combo (r d s Z p b γ lam z c v : ℂ) (x y : Cell) :
    diagonal r d s Z p b γ lam z (combo c v x y)=c*diagonal r d s Z p b γ lam z x+v*diagonal r d s Z p b γ lam z y := by
  dsimp only [diagonal];rw [off_combo];dsimp [hamiltonLoad,combo];ring

theorem velocity_combo (r d s Z p b U γ lam z c v : ℂ) (x y : Cell) :
    velocity r d s Z p b U γ lam z (combo c v x y)=combo c v (velocity r d s Z p b U γ lam z x) (velocity r d s Z p b U γ lam z y) := by
  dsimp only [velocity];rw [off_combo]
  funext i;fin_cases i <;> dsimp [combo,pack] <;> ring

theorem OnShell.combine {R : ℝ} {d s Z p b U : ℝ→ℂ} {γ lam z : ℂ} {w y : ℝ→Cell}
    (H : OnShell R d s Z p b U γ lam z w) (J : OnShell R d s Z p b U γ lam z y) (c v : ℂ) :
    OnShell R d s Z p b U γ lam z (Flux.combine c v w y) := by
  constructor
  · intro r e i;dsimp only [Flux.combine];rw [velocity_combo]
    exact ((H.wave r e i).const_mul c).fun_add ((J.wave r e i).const_mul v)
  · intro r e;dsimp only [Flux.combine];rw [diagonal_combo,H.hamiltonian r e,J.hamiltonian r e];ring

theorem stationary_combo (r s z h c v : ℂ) (a b : Advanced) :
    stationary r s z h (advCombo c v a b)=combo c v (stationary r s z h a) (stationary r s z h b) := by
  funext i;fin_cases i <;> dsimp [stationary,advCombo,pack,combo] <;> ring

theorem sizeNormal_combo (s z h c v : ℂ) (a b : Advanced) :
    sizeNormal s z h (advCombo c v a b)=c*sizeNormal s z h a+v*sizeNormal s z h b := by
  dsimp [sizeNormal,advCombo];ring

theorem Ingoing.combine {R : ℝ} {d s Z p phase : ℝ→ℂ} {γ lam z : ℂ} {w y : ℝ→Cell} {a b : ℝ→Advanced} {A B : Advanced}
    (H : Ingoing R d s Z p γ lam z w phase a A) (J : Ingoing R d s Z p γ lam z y phase b B) (c v : ℂ) :
    Ingoing R d s Z p γ lam z (Flux.combine c v w y) phase (fun r=>advCombo c v (a r) (b r)) (advCombo c v A B) := by
  refine ⟨?_,H.nonzero,?_,?_⟩
  · apply tendsto_pi_nhds.mpr;intro i
    have f:=((tendsto_pi_nhds.mp H.regular i).const_mul c).add ((tendsto_pi_nhds.mp J.regular i).const_mul v)
    fin_cases i <;> exact f
  · filter_upwards [H.state,J.state] with r h j;dsimp only [Flux.combine];rw [h,j,stationary_combo]
  · filter_upwards [H.slope,J.slope] with r h j;dsimp only [Flux.combine];rw [off_combo,h,j,sizeNormal_combo]

theorem MetricTrace.combine {z m h j n k l : ℂ} {w y : ℝ→Cell} (A : MetricTrace z w m h j) (B : MetricTrace z y n k l) (c v : ℂ) :
    MetricTrace z (Flux.combine c v w y) (c*m+v*n) (c*h+v*k) (c*j+v*l) := by
  constructor
  · exact (A.angular.const_mul c).add (B.angular.const_mul v)
  · apply ((A.lapse.const_mul c).add (B.lapse.const_mul v)).congr'
    filter_upwards with r;dsimp [Flux.combine,combo];ring
  · apply (show Tendsto (fun r : ℝ=>c*((r:ℂ)*w r 1)+v*((r:ℂ)*y r 1)) atTop (𝓝 (2*z*(c*m+v*n))) by
      convert (A.shift.const_mul c).add (B.shift.const_mul v) using 1 <;> ring).congr'
    filter_upwards with r;dsimp [Flux.combine,combo];ring
  · apply (show Tendsto (fun r : ℝ=>c*((r:ℂ)*(w r 2-m))+v*((r:ℂ)*(y r 2-n))) atTop (𝓝 (-(c*h+v*k)/2)) by
      convert (A.size.const_mul c).add (B.size.const_mul v) using 1 <;> ring).congr'
    filter_upwards with r;dsimp [Flux.combine,combo];ring
  · apply ((A.current.const_mul c).add (B.current.const_mul v)).congr'
    filter_upwards with r;dsimp [Flux.combine,combo];ring

theorem BFPacket.combine {log weight s : ℝ→ℂ} {w y : ℝ→Cell} {α β a b : ℂ}
    (A : BFPacket log weight s w α β) (B : BFPacket log weight s y a b) (c v : ℂ) :
    BFPacket log weight s (Flux.combine c v w y) (c*α+v*a) (c*β+v*b) := by
  constructor
  · apply ((A.response.const_mul c).add (B.response.const_mul v)).congr'
    filter_upwards with r;dsimp [Flux.combine,combo];ring
  · apply (show Tendsto (fun r : ℝ=>c*(log r*(weight r*((3/2)*w r 3+w r 4/((r:ℂ)*s r))-α))+
      v*(log r*(weight r*((3/2)*y r 3+y r 4/((r:ℂ)*s r))-a))) atTop (𝓝 0) by
      simpa only [mul_zero,add_zero] using (A.normal.const_mul c).add (B.normal.const_mul v)).congr'
    filter_upwards with r;dsimp [Flux.combine,combo];ring

theorem TracedMode.combine {R γ lam : ℝ} {d s Z p b U log weight τ : ℝ→ℝ}
    {z m h j α β n k l A B : ℂ} {w y : ℝ→Cell} {a e : ℝ→Advanced} {t u : Advanced}
    (X : TracedMode R γ lam d s Z p b U log weight (fun r=>Complex.exp (z*(τ r:ℂ))) z m h j α β w a t)
    (Y : TracedMode R γ lam d s Z p b U log weight (fun r=>Complex.exp (z*(τ r:ℂ))) z n k l A B y e u) (c v : ℂ) :
    TracedMode R γ lam d s Z p b U log weight (fun r=>Complex.exp (z*(τ r:ℂ))) z (c*m+v*n) (c*h+v*k)
      (c*j+v*l) (c*α+v*A) (c*β+v*B) (Flux.combine c v w y) (fun r=>advCombo c v (a r) (e r)) (advCombo c v t u) := by
  refine ⟨X.physical.combine Y.physical c v,X.horizon.combine Y.horizon c v,X.geometry.combine Y.geometry c v,X.scalar.combine Y.scalar c v,?_⟩
  apply (show Tendsto (fun r : ℝ=>c*((r:ℂ)*w r 3)+v*((r:ℂ)*y r 3)) atTop (𝓝 0) by
    simpa only [mul_zero,add_zero] using (X.decay.const_mul c).add (Y.decay.const_mul v)).congr'
  filter_upwards with r;dsimp [Flux.combine,combo];ring

theorem realize_columns {R γ lam : ℝ} {d s Z p b U log weight τ : ℝ→ℝ} {S : Sources}
    {z h j k l : ℂ} {w y : ℝ→Cell} {a e : ℝ→Advanced} {t u : Advanced}
    (X : TracedMode R γ lam d s Z p b U log weight (fun r=>Complex.exp (z*(τ r:ℂ))) z S.metricC h j S.alphaC S.betaC w a t)
    (Y : TracedMode R γ lam d s Z p b U log weight (fun r=>Complex.exp (z*(τ r:ℂ))) z S.metricV k l S.alphaV S.betaV y e u)
    (xc : t.size=1) (xv : t.matter=0) (yc : u.size=0) (yv : u.matter=1) :
    Realized R γ lam d s Z p b U log weight τ z S := by
  constructor;intro c v
  refine ⟨c*h+v*k,c*j+v*l,Flux.combine c v w y,fun r=>advCombo c v (a r) (e r),advCombo c v t u,?_,?_,?_⟩
  · change (advCombo c v t u).size=c;simp [advCombo,xc,yc]
  · change (advCombo c v t u).matter=v;simp [advCombo,xv,yv]
  · simpa only [Sources.m,Sources.α,Sources.β,drive,mul_comm] using X.combine Y c v

#print axioms realize_columns
end AdS4CFT3.Scalar.Thermal.Polar.Flux
