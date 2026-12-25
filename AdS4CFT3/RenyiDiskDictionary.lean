import AdS4CFT3.RenyiDiskModes
import AdS4CFT3.RenyiDiskRT
import AdS4CFT3.RenyiDiskMinimum
/-! # BPS shape of a noncircular disk and independent RT limit
The displacement shape-Ward variation gives (1/2) C_D ∫∫ f f K for
the coefficient of ε² in log Z, not for the second derivative itself.
The standard measure dφ has mass 2π. This is not a finite-amplitude
solution, nor is the charged answer identified with ordinary Rényi. -/
noncomputable section
namespace AdS4CFT3.Renyi.Disk
open Filter Real Set
open scoped Topology
/-- The regulated shape-Ward contribution to the Rényi ε² coefficient. -/
def shapeWard(q CD a:ℝ)(n:ℕ)(c:ℂ):=CD/(2*(1-q))*(Fourier.paired a n c).re
def profile(q L G:ℝ)(n:ℕ)(c:ℂ):=(q+1)/(2*q)*‖c‖^2*rtCoefficient n L G
lemma projected {n:ℕ}(hn:0<n)(q CD:ℝ)(c:ℂ):
    Tendsto (fun a=>shapeWard q CD a n c) (𝓝[<] (1:ℝ))
       (𝓝 (CD/(2*(1-q))*((2*π)^2*(‖c‖^2/2)*Fourier.weight n))):=by
  have h:=Complex.continuous_re.continuousAt.tendsto.comp (Fourier.limit_pair hn c)
  have k:=h.const_mul (CD/(2*(1-q)))
  convert k using 1
  congr 2;norm_cast
lemma profile_eq {q:ℝ}(hq:0<q)(L G:ℝ)(n:ℕ)(c:ℂ):
    profile q L G n c= -(π*L^2*(q+1)/(16*G*q))*‖c‖^2*(n:ℝ)*((n:ℝ)^2-1):=by
  unfold profile rtCoefficient;by_cases hG:G=0
  · simp [hG]
  · field_simp [hq.ne',hG];ring
theorem finite_replica {q G:ℝ}(hq:0<q)(hneq:q≠1)(hG:0<G)(L:ℝ){n:ℕ}(hn:0<n)(c:ℂ)
    {y:ℝ→ℝ}(dy:∀r,h q<r→DifferentiableAt ℝ y r)
    (eqn:∀r,h q<r→HasDerivAt (Shape.Flux (h q) y) (r^2/Shape.G (h q) r*y r) r)
    (ir:Tendsto y (𝓝[>] (h q)) (𝓝 0))(uv:Tendsto y atTop (𝓝 1))
    {β CD:ℝ}(hb:Shape.UVcoefficient y β)(fg:CD=Shape.FG q L G β):
    Tendsto (fun a=>shapeWard q CD a n c) (𝓝[<] (1:ℝ)) (𝓝 (profile q L G n c)):=by
  obtain ⟨_,v,_⟩:=Shape.dirichlet_displacement hq hG L dy eqn ir uv hb fg
  have l:=projected hn q CD c
  convert l using 1
  congr 1;rw [v,(Twist.weights hq L G).2,profile_eq hq,Fourier.weight]
  field_simp [hq.ne',hG.ne',pi_ne_zero,sub_ne_zero.mpr hneq.symm] <;> ring
theorem rt_limit (n:ℕ)(c:ℂ)(L G:ℝ):
    Tendsto (fun q=>profile q L G n c) (𝓝 (1:ℝ)) (𝓝 (‖c‖^2*rtCoefficient n L G)):=by
  have h:ContinuousAt (fun q=>profile q L G n c) 1:=by unfold profile;fun_prop (disch:=norm_num)
  simpa [profile] using h.tendsto
theorem disk_match {n:ℕ}(hn:0<n)(c:ℂ)(L G:ℝ):
    Tendsto (fun q=>profile q L G n c) (𝓝 (1:ℝ)) (𝓝 (‖c‖^2*rtCoefficient n L G)) ∧
    Tendsto (fun x=>‖c‖^2*(π*L^2/(8*G)*(endFlux n x-perimeter n x))) (𝓝[>] 0)
      (𝓝 (‖c‖^2*rtCoefficient n L G)):=⟨rt_limit n c L G,(renormalized_RT n L G).const_mul _⟩
theorem null_shapes (q L G:ℝ)(c:ℂ):profile q L G 0 c=0 ∧ profile q L G 1 c=0:=by simp [profile,rtCoefficient]
end AdS4CFT3.Renyi.Disk
