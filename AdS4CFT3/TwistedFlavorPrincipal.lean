import AdS4CFT3.TwistedPhysicalFlavorOrder
import AdS4CFT3.TwistedVacuumDilogKernel
import AdS4CFT3.TwistedForceLog
import Mathlib.Analysis.Complex.CoveringMap
/-! # Four physical principal logarithms, including their exact branch
The logarithm of a product is *not* replaced by the sum of principal
logarithms by fiat. Their exponential is checked algebraically, same
initial value is proved with the exact circle reflection formula, and
uniqueness of lifts of exp gives global equality on the entire radial line.
All four phases stay on the correct open dilogarithm branch. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Complex Set Chamber Chamber.Homotopy Independent RadialBethe
def cPlus (p:Region)(q:ℝ):ℝ:=Real.pi/2-q+p.β
def cMinus (p:Region)(q:ℝ):ℝ:=Real.pi/2-q-p.β
def aMinus (p:Region)(q:ℝ):ℝ:=3*Real.pi/2-q-p.α
def aPlus (p:Region)(q:ℝ):ℝ:=3*Real.pi/2-q+p.α
def channels {A:Type*}[AddGroup A](p:Region)(q:ℝ)(f:ℝ→A):A:=f (cPlus p q)+f (cMinus p q)-f (aMinus p q)-f (aPlus p q)
theorem phase_window {p:Region}{q:ℝ}(h:allowed p q):
    cPlus p q∈Ioo 0 (2*Real.pi) ∧ cMinus p q∈Ioo 0 (2*Real.pi) ∧
    aMinus p q∈Ioo 0 (2*Real.pi) ∧ aPlus p q∈Ioo 0 (2*Real.pi):=by
  obtain ⟨l,u⟩:=h;unfold lower at l;unfold upper at u
  simp only [Set.mem_Ioo,cPlus,cMinus,aMinus,aPlus];refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>linarith [p.total,p.α0,p.β0]
theorem phase_exp (δ:ℝ):phase δ=Strip.phaseM δ:=by unfold phase Strip.phaseM Strip.imShift;rw [Complex.ofReal_cos,Complex.ofReal_sin,Complex.exp_mul_I]
theorem node_split (h q c t:ℝ):node (h-q+c) t=1-Strip.phaseM h*Strip.phaseM c*Complex.exp (sa t q):=by
  unfold node;rw [phase_exp,Complex.ofReal_exp];unfold Strip.phaseM Strip.imShift sa
  rw [←Complex.exp_add,←Complex.exp_add,←Complex.exp_add];congr 2;push_cast;ring
theorem phase_half:Strip.phaseM (Real.pi/2)=I:=by simpa [Strip.phaseM,Strip.imShift] using Complex.exp_pi_div_two_mul_I
theorem phase_three:Strip.phaseM (3*Real.pi/2)= -I:=by
  have Q:Strip.imShift (3*Real.pi/2)=Strip.imShift (Real.pi/2)+(Real.pi:ℂ)*I:=by unfold Strip.imShift;push_cast;ring
  rw [Strip.phaseM,Q,Complex.exp_add,Complex.exp_pi_mul_I,←Strip.phaseM,phase_half,mul_neg_one]
theorem physical_ratio (p:Region)(q t:ℝ):
    node (cPlus p q) t*node (cMinus p q) t/(node (aMinus p q) t*node (aPlus p q) t)=chi p (sa t q):=by
  have cm:cMinus p q=Real.pi/2-q+(-p.β):=by unfold cMinus;ring
  have am:aMinus p q=3*Real.pi/2-q+(-p.α):=by unfold aMinus;ring
  have nv(c:ℝ):Strip.imShift (-c)= -Strip.imShift c:=by unfold Strip.imShift;push_cast;ring
  rw [←kernel_mobius,cPlus,cm,am,aPlus,node_split,node_split,node_split,node_split,phase_half,phase_three]
  simp [Strip.phaseM,Independent.lift,raw,fourth,kernel,nv,sub_neg_eq_add,mul_assoc]
def principal (p:Region)(q t:ℝ):ℂ:=channels p q (fun θ=>Complex.log (node θ t))
theorem exp_principal {p:Region}{q:ℝ}(h:allowed p q)(t:ℝ):Complex.exp (principal p q t)=Complex.exp (logChi p (sa t q)):=by
  obtain ⟨A,B,C,D⟩:=phase_window h
  have nz{θ:ℝ}(H:θ∈Ioo 0 (2*Real.pi)):node θ t≠0:=(Complex.mem_slitPlane_iff_arg.mp (nSlit_public H t)).2
  rw [principal,channels,Complex.exp_sub,Complex.exp_sub,Complex.exp_add,Complex.exp_log (nz A),Complex.exp_log (nz B),Complex.exp_log (nz C),Complex.exp_log (nz D),
    div_div,physical_ratio,logChi,Complex.exp_sub,Complex.exp_log (Complex.mem_slitPlane_iff_arg.mp (cut (sa_window h t))).2]
  rw [show Complex.exp Homotopy.center= -1 from Complex.exp_pi_mul_I];ring
theorem principal_zero {p:Region}{q:ℝ}(h:allowed p q):principal p q 0=logChi p (sa 0 q):=by
  obtain ⟨A,B,C,D⟩:=phase_window h
  have arg {θ:ℝ}(H:θ∈Ioo 0 (2*Real.pi)):(node θ 0).arg=(θ-Real.pi)/2:=by
    have g:=branch_sum H.1 H.2 0;rw [neg_zero] at g;linarith
  apply Complex.ext
  · have n:=congrArg norm (exp_principal h 0);simp only [Complex.norm_exp] at n;exact Real.exp_injective n
  · have e:=phase_odd h 0;rw [neg_zero] at e;unfold phK at e
    simp only [principal,channels,Complex.sub_im,Complex.add_im,Complex.log_im,arg A,arg B,arg C,arg D]
    unfold cPlus cMinus aMinus aPlus;linarith
private theorem continuousNodeLog {θ:ℝ}(H:θ∈Ioo 0 (2*Real.pi)):Continuous (fun t:ℝ=>Complex.log (node θ t)):=by
  have t:Continuous (fun s:ℝ=>(Real.exp s:ℂ)):=Complex.continuous_ofReal.comp Real.continuous_exp
  have n:Continuous (node θ):=continuous_const.sub (t.mul continuous_const)
  apply continuous_iff_continuousAt.mpr;intro x
  exact ((Complex.hasDerivAt_log (nSlit_public H x)).continuousAt).comp n.continuousAt
private theorem continuousPrincipal {p:Region}{q:ℝ}(h:allowed p q):Continuous (principal p q):=by
  obtain ⟨A,B,C,D⟩:=phase_window h
  change Continuous (fun t:ℝ=>Complex.log (node (cPlus p q) t)+Complex.log (node (cMinus p q) t)-Complex.log (node (aMinus p q) t)-Complex.log (node (aPlus p q) t))
  exact (((continuousNodeLog A).add (continuousNodeLog B)).sub (continuousNodeLog C)).sub (continuousNodeLog D)
private theorem continuousLift {p:Region}{q:ℝ}(h:allowed p q):Continuous (fun s:ℝ=>logChi p (sa s q)):=by
  have S:Continuous (fun s:ℝ=>sa s q):=Complex.continuous_ofReal.sub continuous_const
  apply continuous_iff_continuousAt.mpr;intro x
  have W:window p (sa x q):=sa_window h x
  have D:ContinuousAt (logChi p) (sa x q):=(log_deriv (p:=p) (z:=sa x q) W).continuousAt
  exact ContinuousAt.comp (g:=logChi p) (f:=fun s:ℝ=>sa s q) D S.continuousAt
private theorem eq_lifts {f g:ℝ→ℂ}(cf:Continuous f)(cg:Continuous g)(E:∀t,Complex.exp (f t)=Complex.exp (g t))(B:f 0=g 0):f=g:=by
  let πexp:ℂ→{z:ℂ//z≠0}:=fun z=>⟨Complex.exp z,Complex.exp_ne_zero _⟩
  have eq:πexp∘f=πexp∘g:=funext fun u=>Subtype.ext (E u)
  exact Complex.isCoveringMap_exp.eq_of_comp_eq cf cg eq 0 B
theorem principal_actual {p:Region}{q:ℝ}(h:allowed p q)(t:ℝ):principal p q t=logChi p (sa t q):=
  congrFun (eq_lifts (continuousPrincipal h) (continuousLift h) (exp_principal h) (principal_zero h)) t
theorem phase_force {p:Region}{q:ℝ}(h:allowed p q)(s:ℝ):
    channels p q (fun θ=>logSlope θ (-s))=Real.pi-phK p s q:=by
  have E:=congrArg Complex.im (principal_actual h (-s))
  rw [raw_im h s] at E
  simp only [principal,channels,Complex.sub_im,Complex.add_im,Complex.log_im] at E
  unfold channels logSlope;linarith
theorem modulus_force {p:Region}{q:ℝ}(h:allowed p q)(s:ℝ):
    channels p q (fun θ=>realLog θ (-s))=radK p s q:=by
  have E:=congrArg Complex.re (principal_actual h (-s))
  rw [raw_re h s] at E
  simp only [principal,channels,Complex.sub_re,Complex.add_re,Complex.log_re] at E
  unfold channels realLog;linarith
#print axioms principal_actual
#print axioms phase_force
#print axioms modulus_force
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential

