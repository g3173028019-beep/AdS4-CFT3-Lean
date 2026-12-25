import AdS4CFT3.MellinOddKKBarnesPolynomialCrossing
import AdS4CFT3.MellinOddKKMackFourLegParity
import AdS4CFT3.MellinOddKKAllRadialWardParity
/-!
# Integrated crossing parity of every genuine four-leg Mack block

The Mellin residue is first installed as a bounded-degree polynomial
in t=τ/4+v. Swapping the external legs gives its actual sign, not a
symmetrized replacement. The Barnes angular quadrature then turns the
integrand symmetry into Pfaff crossing at every angular moment. For
a physical finite sum of even-spin descendants, even Ward moments
suffice to check the whole angular window, at every radial depth.
-/
namespace AdS4CFT3.MellinOddKKIntegratedMackParity
open Finset Polynomial
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKNodeKinematics (Quad original external spinPart radialPart tau eta abscissa)
open MellinOddKKBarnesNewtonCoordinates (rising evaluated degree)
open MellinOddKKBarnesPolynomialCrossing (apply polynomial)
open MellinOddKKLeadingBarnesSource (reflect)
open MellinOddKKChargeReadout (a₀ mesh₀ head₀ mag₀ block₀ source₀ newton₀)

noncomputable section
def legs (a:ℚ) (i j s r:ℕ):ℚ[X]:=
  rising (C a-X) i*rising X j*rising X s*rising (C a-X) r

theorem legs_eval (a t:ℚ) (i j s r:ℕ):
    (legs a i j s r).eval t=external (2*a) (t-a/2) i j s r:=by
  simp only [legs,eval_mul,evaluated,eval_sub,eval_C,eval_X,external]
  rw [show 2*a/4-(t-a/2)=a-t by ring,show 2*a/4+(t-a/2)=t by ring]
theorem legs_degree (a:ℚ) (i j s r:ℕ):(legs a i j s r).natDegree ≤ (i + j + s + r):=by
  have D:(C a-X).natDegree≤1:=(natDegree_sub_le ..).trans (by simp)
  exact (natDegree_mul_le ..).trans (Nat.add_le_add
    ((natDegree_mul_le ..).trans (Nat.add_le_add
       ((natDegree_mul_le ..).trans (Nat.add_le_add (degree D i) (degree (x:=X) (by simp) j)))
       (degree (x:=X) (by simp) s))) (degree D r))

def wave (H η a:ℚ) (J:ℕ):ℚ[X]:=
  ∑r∈range (J/2+1),C (radialPart H η (2*a) J r)*
    ∑k:Quad J with (k 0).val+(k 1).val+(k 2).val+(k 3).val=J-2*r,
      C (spinPart H η J r (k 0) (k 1) (k 2) (k 3))*legs a (k 0) (k 1) (k 2) (k 3)

theorem wave_eval (H η a t:ℚ) (J:ℕ):(wave H η a J).eval t=original H η (2*a) (t-a/2) J:=by
  simp only [wave,original,eval_finsetSum,eval_mul,eval_C,legs_eval]
theorem wave_degree (H η a:ℚ) (J:ℕ):(wave H η a J).natDegree≤J:=by
  unfold wave
  apply natDegree_sum_le_of_forall_le;intro r _
  apply (natDegree_C_mul_le ..).trans
  apply natDegree_sum_le_of_forall_le;intro k hk
  apply (natDegree_C_mul_le ..).trans
  exact (legs_degree a (k 0) (k 1) (k 2) (k 3)).trans (((mem_filter.mp hk).2).le.trans (Nat.sub_le ..))

theorem actual_mesh (A:ℚ) (J d:ℕ):mesh₀ A J d=
    apply (A+d) J (wave (3/2) (eta A J) (A+d) J).eval:=by
  funext n
  have E:(fun m:ℕ=>(wave (3/2) (eta A J) (A+d) J).eval (-(m:ℚ)))=
      fun m:ℕ=>original (3/2) (eta A J) (tau A d) (abscissa A d m) J:=by
    funext m;rw [wave_eval];unfold tau abscissa
    rw [show -(m:ℚ)-(A+d)/2= -(A+d)/2-m by ring]
  simp only [mesh₀,apply,E]

theorem scalar_apply (a z:ℚ) (D n:ℕ) (f:ℚ→ℚ):
    apply a D (fun t=>z*f t) n=z*apply a D f n:=by
  unfold apply;rw [mul_sum]
  apply sum_congr rfl;intro s _
  have L:newton₀ (fun m=>z*f (-(m:ℚ))) s=z*newton₀ (fun m=>f (-(m:ℚ))) s:=by
    unfold newton₀;rw [←mul_div_assoc,mul_sum];congr 1
    apply sum_congr rfl;intro m _;ring
  rw [L];ring

theorem mesh_parity (A:ℚ) (J d n:ℕ) (positive:0<A+d):
    reflect (A+d) (mesh₀ A J d) n=(-1)^J*mesh₀ A J d n:=by
  let a:ℚ:=A+d
  let P:=wave (3/2) (eta A J) a J
  have E:(fun t=>P.eval (a-t))=fun t=>(-1:ℚ)^J*P.eval t:=by
    funext t;simp only [P,wave_eval]
    rw [show a-t-a/2= -(t-a/2) by ring,MellinOddKKMackFourLegParity.original_crossing]
  rw [actual_mesh]
  change reflect a (apply a J P.eval) n=(-1)^J*apply a J P.eval n
  rw [polynomial positive _ (wave_degree ..),E,scalar_apply]

theorem scalar_reflect (a z:ℚ) (f:ℕ→ℚ) (n:ℕ):
    reflect a (fun k=>z*f k) n=z*reflect a f n:=by
  unfold MellinOddKKLeadingBarnesSource.reflect;rw [mul_sum];apply sum_congr rfl;intro j _;ring
theorem block_parity (p:ℚ) (i J d n:ℕ) (positive:0<a₀ p+i+d):
    reflect (a₀ p+i+d) (block₀ p i J d) n=(-1)^J*block₀ p i J d n:=by
  let A:=a₀ p+i
  change reflect (A+d) (fun k=>head₀ p i J*mag₀ A J d*mesh₀ A J d k) n=
    (-1)^J*(head₀ p i J*mag₀ A J d*mesh₀ A J d n)
  rw [scalar_reflect,mesh_parity _ _ _ _ positive];ring

/-- All sampled children have the same *external* radial charge pole
α=a₀(p)+q, independently of the ancestor label i. -/
theorem ancestor {p:ℚ} (regular:1<p) (q i j n:ℕ) (below:i≤q):
    reflect (a₀ p+q) (block₀ p i (2*j) (q-i)) n=block₀ p i (2*j) (q-i) n:=by
  have eq:a₀ p+i+(q-i:ℕ)=a₀ p+q:=by rw [Nat.cast_sub below];ring
  have pos:0<a₀ p+i+(q-i:ℕ):=by rw [eq];unfold a₀;linarith [Nat.cast_nonneg (α:=ℚ) q]
  rw [←eq,block_parity _ _ _ _ _ pos,pow_mul];norm_num

def response (p:ℚ) (q:ℕ) (labels:Finset (ℕ×ℕ)) (weights:ℕ→ℕ→ℚ) (n:ℕ):ℚ:=
  ∑x∈labels,weights x.1 x.2*block₀ p x.1 (2*x.2) (q-x.1) n
theorem response_fixed {p:ℚ} (regular:1<p) (q n:ℕ) (I:Finset (ℕ×ℕ))
    (W:ℕ→ℕ→ℚ) (below:∀x∈I,x.1≤q):
    reflect (a₀ p+q) (response p q I W) n=response p q I W n:=by
  unfold response MellinOddKKLeadingBarnesSource.reflect;simp only [mul_sum];rw [sum_comm]
  apply sum_congr rfl;intro x hx
  let b:=block₀ p x.1 (2*x.2) (q-x.1)
  calc
    _=W x.1 x.2*reflect (a₀ p+q) b n:=by
      unfold MellinOddKKLeadingBarnesSource.reflect;rw [mul_sum];apply sum_congr rfl;intro k _;ring
    _=_:=by rw [ancestor regular q x.1 x.2 n (below x hx)]
theorem even_determines_source {p:ℚ} (regular:1<p) (q N:ℕ) (I:Finset (ℕ×ℕ))
    (W:ℕ→ℕ→ℚ) (below:∀x∈I,x.1≤q)
    (data:∀j,2*j≤N→ response p q I W (2*j)=source₀ p q (2*j)) (n:ℕ) (hn:n≤N):
    response p q I W n=source₀ p q n:=
  MellinOddKKAllRadialWardParity.physical_window p q N _
    (fun _ _=>response_fixed regular q _ I W below) data n hn
#print axioms block_parity
#print axioms even_determines_source
end
end AdS4CFT3.MellinOddKKIntegratedMackParity
