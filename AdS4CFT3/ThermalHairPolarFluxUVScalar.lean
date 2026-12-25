import AdS4CFT3.ThermalHairPolarFluxUVMetric

/-!
# The BF logarithmic Wronskian, including metric–scalar density contact

Two scalar logarithms do not by themselves ensure a finite radial
current. The product of the logarithmic normal error with the logarithm
must tend to zero. This is exactly the archive's strong normal trace.
The final canonical form is invariant under a common finite BF scale
shift of the response coefficients.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux
open Set Filter
open scoped Topology

structure BFPacket (log weight : ℝ→ℂ) (s : ℝ→ℂ) (w : ℝ→Cell) (α β : ℂ) : Prop where
  response : Tendsto (fun r=>weight r*w r 3-log r*α) atTop (𝓝 β)
  normal : Tendsto (fun r : ℝ=>log r*(weight r*((3/2)*w r 3+w r 4/((r:ℂ)*s r))-α)) atTop (𝓝 0)

structure Scale (log weight : ℝ→ℂ) : Prop where
  nonzero : ∀ᶠ r in atTop,log r≠0
  inverse : Tendsto (fun r=>(log r)⁻¹) atTop (𝓝 0)
  square : ∀ᶠ r : ℝ in atTop,(weight r)^2=(r:ℂ)^3

def fieldX (weight : ℝ→ℂ) (w : ℝ→Cell) (r : ℝ) := weight r*w r 3
def fieldN (weight s : ℝ→ℂ) (w : ℝ→Cell) (r : ℝ) :=
  weight r*((3/2)*w r 3+w r 4/((r:ℂ)*s r))

theorem BFPacket.scaled {log weight s : ℝ→ℂ} (L : Scale log weight) {w : ℝ→Cell} {α β : ℂ}
    (B : BFPacket log weight s w α β) : Tendsto (fun r=>fieldX weight w r/log r) atTop (𝓝 α) := by
  apply (show Tendsto (fun r=>(weight r*w r 3-log r*α)*(log r)⁻¹+α) atTop (𝓝 α) by
    simpa only [mul_zero,zero_add] using (B.response.mul L.inverse).add_const α).congr'
  filter_upwards [L.nonzero] with r n;dsimp [fieldX];field_simp [n] <;> ring

theorem BFPacket.canonical_pair {log weight s : ℝ→ℂ} (L : Scale log weight) {w y : ℝ→Cell} {α β a b : ℂ}
    (W : BFPacket log weight s w α β) (Y : BFPacket log weight s y a b) :
    Tendsto (fun r=>fieldX weight w r*fieldN weight s y r-fieldN weight s w r*fieldX weight y r) atTop (𝓝 (β*a-α*b)) := by
  let X:=fieldX weight w;let U:=fieldX weight y;let N:=fieldN weight s w;let M:=fieldN weight s y
  have J:=((W.response.mul_const a).sub (Y.response.const_mul α)).add
    (((W.scaled L).mul Y.normal).sub (W.normal.mul (Y.scaled L)))
  apply (show Tendsto (fun r=>(X r-log r*α)*a-α*(U r-log r*a)+
    (X r/log r*(log r*(M r-a))-(log r*(N r-α))*(U r/log r))) atTop (𝓝 (β*a-α*b)) by
    simpa only [X,U,N,M,fieldX,fieldN,mul_zero,zero_mul,sub_zero,add_zero] using J).congr'
  filter_upwards [L.nonzero] with r n;field_simp [n] <;> ring

theorem uv_canonical_scalar {log weight s : ℝ→ℂ} (L : Scale log weight) (sn : ∀ᶠ r in atTop,s r≠0)
    (S : Tendsto (fun r : ℝ=>s r/(r:ℂ)^2) atTop (𝓝 1)) {w y : ℝ→Cell} {α β a b : ℂ}
    (W : BFPacket log weight s w α β) (Y : BFPacket log weight s y a b) :
    Tendsto (fun r=>w r 3*y r 4-w r 4*y r 3) atTop (𝓝 (β*a-α*b)) := by
  have T:=S.mul (W.canonical_pair L Y)
  apply (show Tendsto (fun r : ℝ=>s r/(r:ℂ)^2*(fieldX weight w r*fieldN weight s y r-
    fieldN weight s w r*fieldX weight y r)) atTop (𝓝 (β*a-α*b)) by simpa only [one_mul] using T).congr'
  filter_upwards [eventually_ne_atTop (0:ℝ),sn,L.square] with r rn en eq
  dsimp [fieldX,fieldN]
  field_simp [Complex.ofReal_ne_zero.mpr rn,en];linear_combination (norm:=ring) 2*(w r 3*y r 4-w r 4*y r 3)*eq

def boundaryValue (γ lam z m h j α β n k l a b : ℂ) :=
  gravityLimit lam z m h j n k l+2*γ*(β*a-α*b)

theorem entire_UV_value {d s Z p log weight : ℝ→ℂ} (G : MetricInfinity d s Z p) (L : Scale log weight)
    (sn : ∀ᶠ r in atTop,s r≠0) {γ lam z m h j α β n k l a b : ℂ} (nz : z≠0) {w y : ℝ→Cell}
    (W : MetricTrace z w m h j) (Y : MetricTrace (-z) y n k l) (BW : BFPacket log weight s w α β)
    (BY : BFPacket log weight s y a b) (v : Tendsto (fun r : ℝ=>(r:ℂ)*w r 3) atTop (𝓝 0))
    (u : Tendsto (fun r : ℝ=>(r:ℂ)*y r 3) atTop (𝓝 0)) :
    Tendsto (value d s Z p γ lam z w y) atTop (𝓝 (boundaryValue γ lam z m h j α β n k l a b)) := by
  apply ((uv_gravity_pair (γ:=γ) (lam:=lam) G nz W Y v u).add ((uv_canonical_scalar L sn G.speed BW BY).const_mul (2*γ))).congr'
  filter_upwards with r;dsimp [gravityCut,value,redPair,polarForm,alt,symm];ring

theorem real_pair_boundary_zero (γ lam z h j α β k l a b κ : ℂ) (f : β=κ*α) (g : b=κ*a) :
    boundaryValue γ lam z 0 h j α β 0 k l a b=0 := by
  rw [f,g];dsimp [boundaryValue,gravityLimit];ring

theorem Dirichlet_pair_boundary_zero (γ lam z h j β k l b : ℂ) :
    boundaryValue γ lam z 0 h j 0 β 0 k l 0 b=0 := by
  dsimp [boundaryValue,gravityLimit];ring

#print axioms entire_UV_value
end AdS4CFT3.Scalar.Thermal.Polar.Flux
