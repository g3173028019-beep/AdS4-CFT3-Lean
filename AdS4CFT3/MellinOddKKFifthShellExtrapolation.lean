import AdS4CFT3.MellinOddKKFifthEdgeForecast
import AdS4CFT3.MellinOddKKTwoShellReadout
/-!
# One-, two- and three-shell resolution of the fifth KK angular moment

Forward differences must be formed at fixed total shell before taking a
flat limit. Richardson sampling at total shells m,2m,4m removes the first
one or two finite-radius biases without supplying the physical target to
the estimator. The signs are specific to the mixed Einstein/R⁴ channel;
the errors have uniform quantitative bounds already at m=5. The
connection to the raw primary spectrum is kept separate from this
rational error analysis.
-/
namespace AdS4CFT3.MellinOddKKFifthShellExtrapolation
open MellinOddKKFifthEdgeForecast (closed)
open MellinOddKKTwoShellReadout (evaluate)
set_option maxHeartbeats 5000000

inductive Layout where | single | double | triple deriving DecidableEq
open Layout

def order:Layout→ℕ | single=>1 | double=>2 | triple=>3
def orientation:Layout→ℚ | single=>1 | double=> -1 | triple=>1
def budget:Layout→ℚ | single=>11 | double=>29 | triple=>26

def blend (f:ℚ→ℚ) (m:ℚ):Layout→ℚ
 | single=>f m
 | double=>2*f (2*m)-f m
 | triple=>(8*f (4*m)-6*f (2*m)+f m)/3

def estimator (m:ℚ):Layout→ℚ:=blend (fun j=>closed j/120) m

def lattice (m:ℚ):ℚ:=(2*m-5)*(2*m-3)*(2*m-1)*(2*m+1)^2*(2*m+3)^2
def den (m:ℚ):Layout→ℚ
 | single=>693*lattice m
 | double=>693*lattice m*lattice (2*m)
 | triple=>693*lattice m*lattice (2*m)*lattice (4*m)

def residues:Layout→List ℚ
 | single=>[9277130842,9384203876,3967545672,897165008,114402080,7797120,221824]
 | double=>[5759520382827709470,13049032457016391860,13517217680478599688,8466414077162931536,3571486753891030688,1069083085835362176,232870166667691904,37193748619342848,4323455167500288,356726518595584,19832375738368,667089371136,10267131904]
 | triple=>[162246445771169256781508856450,566362906635893668680320984700,932440964018528039696173746840,962054423647125205441278672112,697096758218456414773535161056,376708766077904424513615465088,157345431989271377155356415104,51940233087475471511743915008,13736982375027141229902667776,2932642887838215642387152896,506575894220684816481976320,70635579759360071354810368,7891631278579635561431040,696869455096500688257024,47569159786698456956928,2422067873234563366912,86625148923625340928,1942002327976148992,20538739767902208]

def margins:Layout→List ℚ
 | single=>[2717404795,21348601060,22081193176,10023500624,2451485952,337655488,24756928,753920]
 | double=>[2331387910599273225,58141223761641590250,141479650223663744694,164580091672440402772,117875199091354822760,57659035819733074256,20301527943206526368,5289052963151791360,1031885603099228800,150727814031868928,16278461466677248,1263353887080448,66718274682880,2148881924096,31879331840]
 | triple=>[312034708210214268340809520500,8319756983495933062531201939650,30611708094720025917051407036670,56355944968904837083888139390866,66386561401316852559576465612492,55655151662439925153908420506872,35196607645380244832128965120368,17400329061463942834565992185120,6881838450861367909843710063104,2210673097133623889009339744128,582357171480088682203591375872,126476754630885498087815372800,22683569258160565393409540096,3353551841365176902618775552,406447920992210668862308352,39988578289445608938274816,3144525939945529355010048,192999135594843140521984,8910498155896229593088,291116853485421723648,6001198287615426560,58705262269169664]

theorem lattice_pos {m:ℚ} (hm:5≤m):0<lattice m :=by
  unfold lattice;positivity [show 0<2*m-5 by linarith,show 0<2*m-3 by linarith,
    show 0<2*m-1 by linarith,show 0<m by linarith]

theorem den_pos {m:ℚ} (hm:5≤m) (s:Layout):0<den m s :=by
  have u:=lattice_pos hm
  have v:=lattice_pos (show 5≤2*m by linarith)
  have w:=lattice_pos (show 5≤4*m by linarith)
  cases s <;> simp only [den] <;> positivity

theorem sign_certificate {m:ℚ} (hm:5≤m) (s:Layout):
    orientation s*(estimator m s-146/693)=evaluate (residues s) (m-5)/den m s :=by
  have pm:0<m:=by linarith
  cases s <;> norm_num [orientation,estimator,blend,closed,residues,evaluate,den,lattice]
    <;> field_simp (disch:=first|positivity|linarith) <;> ring

theorem margin_certificate (m:ℚ) (s:Layout):
    budget s*den m s-m^(order s)*evaluate (residues s) (m-5)=evaluate (margins s) (m-5) :=by
  cases s <;> norm_num [budget,den,lattice,order,residues,margins,evaluate] <;> ring

theorem controlled {m:ℚ} (hm:5≤m) (s:Layout):
    0<orientation s*(estimator m s-146/693) ∧
    |estimator m s-146/693|≤budget s/m^(order s) :=by
  have v:0≤m-5:=by linarith
  have n:0<evaluate (residues s) (m-5):=by cases s <;> norm_num [residues,evaluate] <;> positivity
  have w:0≤evaluate (margins s) (m-5):=by cases s <;> norm_num [margins,evaluate] <;> positivity
  have d:=den_pos hm s
  have h:=sign_certificate hm s
  have sign:0<orientation s*(estimator m s-146/693):=h.trans_gt (div_pos n d)
  refine ⟨sign,?_⟩
  have z:|orientation s|=1:=by cases s <;> norm_num [orientation]
  have a:=congrArg abs h
  rw [abs_mul,z,one_mul,abs_div,abs_of_pos n,abs_of_pos d] at a
  rw [a];apply (div_le_div_iff₀ d (pow_pos (show 0<m by linarith) _)).2
  linarith only [margin_certificate m s,w]

/-- No individual small-charge datum is treated as the flat optical
coefficient. The double shell is below target, the triple above. -/
theorem bracket {m:ℚ} (hm:5≤m):
    estimator m double<146/693 ∧ 146/693<estimator m triple ∧
    |estimator m triple-146/693|≤26/m^3 :=by
  have A:=(controlled hm double).1
  have B:=controlled hm triple
  change 0<(-1:ℚ)*_ at A
  have C:=B.1;change 0<(1:ℚ)*_ at C
  exact ⟨by linarith,by linarith,B.2⟩

#print axioms controlled
end AdS4CFT3.MellinOddKKFifthShellExtrapolation
