import AdS4CFT3.MonopoleAngularBasis
import AdS4CFT3.TwistedHelicalCircle
import AdS4CFT3.TwistedChiralFactor
/-! The Ω-refined determinant resolved by the *actual* left angular
characters. Matched angular massive blocks cancel individually even
when their helical circle frequencies depend on the spectator, and
each chiral zero line has its own shifted periodic determinant. -/
noncomputable section
namespace AdS4CFT3.TwistedOmegaSpectrum
open Complex Filter MonopoleLandau MonopoleAngularRotation TwistedMonopoleHessian TwistedCircleProduct TwistedChiralFactor
open scoped BigOperators Topology ComplexConjugate
def mag (n:ℕ) (j:Fin n):ℤ:=2*(j.val:ℤ)+1-n
theorem mag_ang (l:ℕ) (j:Fin (l+1)):mag (l+1) j=angular l j.val:=by unfold mag angular;push_cast;ring
def shift (n:ℕ) (j:Fin n) (u ω:ℂ):ℂ:=u+ω*(mag n j:ℂ)
def Nonzero (p:ℤ) (u ω:ℂ):Prop:=∀j:Fin p.natAbs,regular (shift _ j u ω)
def angularCut (p:ℤ) (R β:ℝ) (u ω:ℂ) (S:Finset (ℕ×ℤ)):ℂ:=
  ∏a∈S,∏j:Fin (copies p a.1),
    let h:=eigen β (shift _ j u ω) a.2
    (ferm h (level p a.1/R)).det/bos h (level p a.1/R)
theorem bos_mass {v:ℝ} (hv:0<v) (h:ℂ):bos h v≠0:=by
  unfold bos;rw [Complex.mul_conj]
  exact_mod_cast (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg h) (sq_pos_of_pos hv)).ne'
theorem angular_one (p:ℤ) {R:ℝ} (hr:0<R) (β:ℝ) (u ω:ℂ) (S:Finset (ℕ×ℤ)):angularCut p R β u ω S=1:=by
  unfold angularCut;dsimp only;simp_rw [pair_det,div_self (bos_mass (div_pos (level_pos p _) hr) _)];simp

def edge (p:ℤ) (h:ℂ):ℂ:=if 0<p then conj h/(h*conj h) else if p<0 then h else 1
theorem edge_pow (p:ℤ) {h:ℂ} (hn:h≠0):edge p h=h^(-p.sign):=by
  rcases p with n|n
  · cases n with
    | zero=>simp [edge]
    | succ n=>
      have hp:0<Int.ofNat (n+1):=by change 0<((n+1:ℕ):ℤ);positivity
      have hz:conj h≠0:=by simpa using hn
      simp [edge,hp,Int.sign_eq_one_of_pos hp];field_simp [hn,hz]
  · have hp:Int.negSucc n<0:=by omega
    simp [edge,hp,hp.not_gt,Int.sign_eq_neg_one_of_neg hp]
def edgePair (p:ℤ) (β:ℝ) (v:ℂ) (n:ℕ):ℂ:=
  let j:ℤ:=(n:ℤ)+1
  edge p (eigen β v j)*edge p (eigen β v (-j))/(edge p (eigen β 0 j)*edge p (eigen β 0 (-j)))
def edgeCut (p:ℤ) (β:ℝ) (v:ℂ) (N:ℕ):ℂ:=
  (-(β:ℂ))^(-p.sign)*edge p (eigen β v 0)*∏n∈Finset.range N,edgePair p β v n
theorem edgePair_eq (p:ℤ) {β:ℝ} (hb:0<β) {v:ℂ} (h:regular v) (n:ℕ):edgePair p β v n=(pair β v n)^(-p.sign):=by
  have j:(n:ℤ)+1≠0:=by omega
  unfold edgePair pair;dsimp only
  rw [edge_pow _ (eigen_ne hb h _),edge_pow _ (eigen_ne hb h _),edge_pow _ (ref_ne hb j),edge_pow _ (ref_ne hb (neg_ne_zero.mpr j))]
  simp only [div_zpow,mul_zpow]
theorem edgeCut_eq (p:ℤ) {β:ℝ} (hb:0<β) {v:ℂ} (h:regular v) (N:ℕ):edgeCut p β v N=(cut β v N)^(-p.sign):=by
  unfold edgeCut cut;rw [edge_pow _ (eigen_ne hb h 0)];simp_rw [edgePair_eq _ hb h];rw [Finset.prod_zpow];simp only [mul_zpow]

def superCut (p:ℤ) (R β:ℝ) (u ω:ℂ) (S:Finset (ℕ×ℤ)) (N:ℕ):ℂ:=
  angularCut p R β u ω S*∏j:Fin p.natAbs,edgeCut p β (shift _ j u ω) N
def answer (p:ℤ) (u ω:ℂ):ℂ:=∏j:Fin p.natAbs,(weight (shift _ j u ω))^(p.sign)
theorem determinant (p:ℤ) {R β:ℝ} (hr:0<R) (hb:0<β) {u ω:ℂ} (h:Nonzero p u ω) (S:ℕ→Finset (ℕ×ℤ)):
    Tendsto (fun N=>superCut p R β u ω (S N) N) atTop (𝓝 (answer p u ω)):=by
  simp only [superCut,angular_one _ hr,one_mul,answer]
  apply tendsto_finsetProd;intro j _
  have T:=(convergence hb (shift _ j u ω)).zpow₀ (-p.sign) (Or.inl (denominator_ne (h j)))
  rw [show edgeCut p β (shift _ j u ω)=(fun N=>(cut β (shift _ j u ω) N)^(-p.sign)) from funext (edgeCut_eq _ hb (h j))]
  simpa only [inverse_denom,inv_zpow,zpow_neg] using T
end AdS4CFT3.TwistedOmegaSpectrum
#print axioms AdS4CFT3.TwistedOmegaSpectrum.determinant
