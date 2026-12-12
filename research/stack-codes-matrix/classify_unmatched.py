#!/usr/bin/env python3
"""Classify the 116 Tao constants unmatched in matrix.csv (11 Dec 2026 snapshot).

Labels are exact about provenance:
- stack codes are ASSIGNED here (arXiv primary;secondary x MSC2020 primary),
  not recovered from Tao/Palomar schema, except where candidate cites a
  Palomar classification.
- candidate match: exact = fc OptimizationConstants file for that constant,
  or Palomar/fc candidate statement-audited exact (PROSE-AUDIT-7.md +
  PROSE-AUDIT-40.md, 11 Dec 2026; audited KILLED/adjacent -> none,
  unidentified-ID or extraction-missing candidates stay prose);
  prose = title/keyword candidate in fc ErdosProblems or Palomar registry
  (statement equivalence NOT verified); none = no candidate found in
  Tao prose, fc sparse clone (ErdosProblems+OptimizationConstants), or
  Palomar title/theorem-name scan (2,562 entries, refetched 11 Dec 2026).
- tier = attackability by leverage (one lemma flips lock/statement status,
  not necessarily solves the constant):
  A certificate/finite/classical-bound formalization is the flip;
  B statement-layer or known-theorem formalization, substantial infra;
  C deep open bound research; D foundational/millennium-scale/definition open.
Rank: tier, then cert_sha present, Lean mention, AI mention (matrix fields).
"""
import csv, collections
from pathlib import Path
OUT = Path(__file__).parent

# constant: (arxiv, msc, tier, candidate_type, candidate, flip_lemma)
S = {
"C100a":("math.MG;math.CO","52C15","B","prose","Palomar title-adjacent planar triangle entries only (ID not recorded; unresolved)","finite unit-distance graph / density certificate replay"),
"C10a":("math.FA;math.PR","46B20","C","none","PALOMAR-2026-08-26-000002 GrothendieckBessel (audited KILLED: Bessel Gram constant K=1 != real Grothendieck constant)","SDP dual certificate beating current interval"),
"C10b":("math.FA;math.PR","46B20","C","none","","complex SDP dual certificate"),
"C10c":("math.CO;math.PR","05D40","A","none","PALOMAR-2026-11-29-000042 Spencer subsets only (audited KILLED, PROSE-AUDIT-7.md)","general [-1,1] matrix discrepancy formalization"),
"C11a":("math.PR;math.FA","60E15","A","exact","PALOMAR-2026-12-03-000034 C11a_eq = sqrt(pi/2) (audited EXACT-VALUE)","none: value locked; Tao prose ID join only"),
"C11b":("math.CO;math.PR","05D99","B","exact","PALOMAR-2026-11-23-000002 thm_1_1 (audited EXACT-BOUND: E sqrt(h_A)>=1/2 half-size, C11b<=1/2; lower bound not in entry)","exponent extraction from sharp inequality"),
"C12a":("math.PR;math.OC","60D05","C","none","","subadditivity rate lemma"),
"C13a":("math.MG","52A40","B","none","","explicit cover certificate + area lower bound"),
"C13b":("math.MG","52A40","B","none","PALOMAR-2026-12-05-000039 Rado ball covering (audited KILLED: unit-ball covering density != Lebesgue universal cover area)","universal cover certificate replay"),
"C14a":("math.LO;cs.CC","03D20","A","exact","fc OptimizationConstants/14.lean","one undecidability/independence formalization at smaller n"),
"C15a":("cs.CC;math.NA","15A69","D","none","","definition pin: title is bare '15a' in matrix snapshot"),
"C15b":("cs.CC;math.AG","15A69","C","none","Palomar matrix-multiplication rank entries (audited KILLED: rank bounds != dual exponent alpha, no omega(k)=2 statement)","tensor-rank lower-bound lemma"),
"C16a":("math.AP;math.CA","35J05","C","none","","remainder-term sharpness example"),
"C18a":("math.CO;math.NT","11B30","C","none","","PFR entropy increment formalization (solved theorem, heavy)"),
"C19a":("math.PR","60F05","B","none","","Berry-Esseen extremal example certificate"),
"C1c":("math.CA;math.CO","42A85","A","none","fc 1a autocorrelation only (audited KILLED: max autoconvolution != min autocorrelation C1c)","kernel/witness certificate as in C1a"),
"C1d":("math.CA;math.CO","42A85","A","none","fc 1a autocorrelation only (audited KILLED: nonnegative max != signed max|f*f| C1d)","signed kernel certificate"),
"C20a":("math.PR;math.MG","60E15","C","none","","thin-shell variance bound lemma"),
"C20b":("math.PR;math.MG","52A23","C","prose","PALOMAR-2026-11-01-000014 KLS Poincare (adjacent; extraction Poincare=>isotropic bound not in entry; unresolved)","isotropic constant extremal body"),
"C20c":("math.PR;math.MG","52A23","B","exact","PALOMAR-2026-11-28-000105 C_20c >= sqrt(2pi) (audited EXACT-BOUND one-way)","definition-equality lemma for upper-bound use; improve lower bound"),
"C21a":("math.NT;math.CV","11M26","C","none","","zero-free / Newman constant computation certificate"),
"C21b":("math.NT;math.CV","11M36","C","none","Palomar Epstein zeta entry (audited KILLED: adjacent zeta != disc -15 principal Epstein de Bruijn-Newman constant)","Epstein zeta zero location lemma"),
"C21c":("math.NT;math.CV","11M26","C","none","","Davenport-Heilbronn zero lemma"),
"C22a":("math.GT;math.MG","57K10","B","none","","tight knot configuration certificate"),
"C22b":("math.GT;math.MG","57K10","B","none","","alternating tight configuration certificate"),
"C22c":("math.GT;math.MG","57K10","B","none","","ropelength lower-bound lemma"),
"C23a":("math.CO","05B20","A","prose","Palomar Hadamard exclusion entries (adjacent, ID not recorded; PROSE-AUDIT-40 unresolved)","Hadamard matrix at smallest open order, or exclusion certificate"),
"C23b":("math.CO;math.PR","05B20","C","none","","kappa(n) rate lemma"),
"C23c":("math.CO","05B20","B","none","PALOMAR-2026-12-08-000065 Hadamard count upper bound (audited KILLED: count upper rate != uniform asymptotic regime exponent alpha)","counting exponent extraction"),
"C25a":("math.MG;math.FA","52A40","C","none","","Mahler product extremal body lemma"),
"C26a":("math.FA;math.CO","46B20","C","none","","Boolean Bohnenblust-Hille extremizer"),
"C26b":("math.FA","46B20","C","none","","multilinear extremizer / dual certificate"),
"C27a":("math.MG;math.CO","05C55","B","exact","fc Erdos 508 HadwigerNelson (audited EXACT-BOUND statement layer: 6<=chi(R2)<=7, formal_proof links in fc; no Palomar entry)","finite unit-distance graph chromatic certificate (6/7 frontier)"),
"C27b":("math.CO","05C15","B","none","","biplanar chromatic construction / upper-bound lemma"),
"C28a":("math.MG;math.CO","52A40","B","exact","fc Erdos 505 Borsuk (audited EXACT-IMPLICATION weak: not_forall + small_dim n<=3 gives 4<=C28<inf)","small-dimension Borsuk counterexample certificate"),
"C29a":("math.MG","52C17","A","none","PALOMAR-2026-12-03-000096 dims11/13 + 2026-09-30-000012 dim3 (audited KILLED for dim5: no tau_5 implication)","dim-5 configuration + exclusion certificate"),
"C2a":("math.FA;math.NA","47A12","C","none","","Crouzeix extremal matrix certificate"),
"C30a":("math.CO","05A15","C","none","","1324 pattern growth lemma"),
"C31a":("math.CO;math.PR","05A15","B","none","","LCS concentration / lower-bound construction"),
"C31b":("math.CO;math.PR","05A15","B","none","","four-letter LCS construction"),
"C32a":("cs.IT;math.PR","94A17","C","none","","one-shot simulation converse lemma"),
"C33a":("math.CO;math.NT","05C50","C","none","","Ihara zeta extremal graph lemma"),
"C34a":("math.CA;math.MG","28A75","C","exact","PALOMAR-2026-10-19-000011 Falconer stretched gauges (audited EXACT-BOUND: gauge implies dim>1 threshold, C34<=1)","distance-set dimension lemma in R2"),
"C35a":("math.OC;cs.LG","90C25","B","none","PALOMAR-2026-10-12-000006 constant-step GD (audited KILLED: restricted schedule class != time-varying schedule exponent)","exponent extraction from sharp trajectory bound"),
"C36a":("math.MG;math.NT","52C17","C","none","","R4 packing density lemma (D4 optimality is the flip)"),
"C37a":("cs.CC;math.CO","68Q15","B","exact","PALOMAR-2026-11-26-000003 DegreeSensitivity (audited EXACT-IMPLICATION: witness deg3 s6 gives C37>=log6/log3; asymptotic exponent distinct)","exponent extraction"),
"C38a":("math.PR;math.CO","60J65","C","none","","connective constant bridge lemma"),
"C39a":("math.MG;math.CO","52A40","B","none","PALOMAR-2026-12-08-000048 fractional illumination (audited KILLED for H3: fractional<=8 wrong direction for integer H3; rate is large-d)","illumination number construction in R3"),
"C3b":("math.CA;math.CO","28A75","C","none","fc Erdos 806/1097 (audited KILLED: integer sum-difference/AP != SD({0,1,inf};-1))","sum-difference Kakeya lemma"),
"C3c":("math.CA;math.CO","28A75","B","none","fc Erdos 806/1097 (audited KILLED: integer sum-difference/AP != 4-slope SD exponent)","4-slope finite certificate"),
"C3d":("math.CA;math.CO","28A75","C","none","fc Erdos 806/1097 (audited KILLED: integer sum-difference/AP != sigma<=delta^theta exponent)","single-set sum-difference exponent lemma"),
"C40a":("math.NT","11R06","C","none","Palomar Smyth/Mahler entries (audited KILLED: Smyth-type bounds != Lehmer infimum over all integer polynomials)","Lehmer extremal polynomial lemma"),
"C40b":("math.NT","11R06","C","none","","Dobrowolski constant lemma"),
"C41a":("math.MG;math.OC","52A40","B","none","","sofa shape certificate + optimality lemma"),
"C41b":("math.MG;math.OC","52A40","B","none","","ambidextrous sofa certificate"),
"C43a":("math.MG;cs.DS","52A40","C","none","Palomar Steiner horseshoe entry (audited KILLED: horseshoe construction != Steiner ratio infimum)","Steiner ratio construction/upper lemma"),
"C44a":("cs.CC;math.CO","68Q15","B","prose","Palomar Boolean-function entries (adjacent, ID not recorded; unresolved)","relevant-variables extremal function"),
"C46a":("math.CA","42B10","C","none","PALOMAR-2026-11-19-000026 sphere restriction (audited KILLED: local L2-input endpoint p=4 log factor != global L-inf extension exponent)","L-infinity extension extremizer"),
"C48a":("math.PR","60E15","B","none","","sub-Gaussian comparison extremal distribution"),
"C49a":("math.CO","05D05","A","exact","PALOMAR-2026-10-22-000016 set_bound k=3 (audited EXACT-IMPLICATION weak: C49 <= 2-1/144)","competitive capacity bound formalization (NS2017 1.8899)"),
"C4a":("math.CO;math.NT","11B30","C","none","","cap-set slice-rank / construction lemma"),
"C50a":("quant-ph;cs.CC","81P68","B","none","","quantum Max Cut rounding lemma"),
"C52a":("cs.CC;math.PR","68Q15","C","none","","3-SAT threshold second-moment lemma"),
"C53a":("math.CO;math.NT","11B75","A","exact","PALOMAR-2026-11-22-000017 Davenport rank three (audited EXACT-IMPLICATION: D=3n-2 family gives C53>=3)","C_n^3 Davenport value certificate/audit"),
"C54a":("math.CA","42B20","C","exact","PALOMAR-2026-11-25-000005 Beurling-Ahlfors norm (audited EXACT-VALUE: norm=p*-1 all p, C54=1)","transform norm extremizer"),
"C55a":("math.CO","05C15","B","prose","Palomar chromatic-index entries (adjacent, ID not recorded; unresolved)","acyclic chromatic index construction"),
"C56a":("math.NT;math.RT","11F70","D","none","","GL2 Ramanujan exponent lemma"),
"C57a":("math.CV","30C25","C","none","","Bloch extremal function lemma"),
"C57b":("math.CV","30C25","C","none","","Landau extremal function lemma"),
"C57c":("math.CV","30C25","B","none","","univalent Bloch certificate"),
"C58a":("math.NT","11J70","C","none","","Zaremba denominator construction"),
"C59a":("math.CV;math.FA","32A10","B","none","","bidisc Bohr radius extremal polynomial"),
"C61a":("math.NT;math.SP","11F72","D","none","","Selberg spectral gap lemma"),
"C62a":("math.NT","11M06","D","prose","Palomar Lindelof from RH entries (conditional exact-implication class RH=>C62a=0, ID not recorded; unresolved)","Lindelof exponent lemma"),
"C62b":("math.NT","11M06","C","none","PALOMAR-2026-12-11-000007 Lindelof Dirichlet from GRH (audited KILLED for C62b: conditional + t-aspect != unconditional q-aspect central exponent)","subconvexity exponent lemma"),
"C63a":("math.NT","11N37","B","exact","PALOMAR-2026-12-05-000072 divisor bounds (audited EXACT-BOUND weak: 1/4<=C63<=1/2)","exponent extraction from error term"),
"C64a":("math.NT;math.MG","11P21","B","exact","PALOMAR-2026-12-05-000072 Gauss circle bounds (audited EXACT-BOUND weak: 1/2<=C64<=1)","exponent extraction from error term"),
"C66a":("math.NT","11N35","D","none","","Elliott-Halberstam level lemma"),
"C67a":("math.CV","30C35","C","none","","Brennan exponent extremal map"),
"C68a":("math.CV;math.FA","30H20","B","none","","Korenblum extremal function certificate"),
"C69a":("math.CV","30C15","B","prose","Palomar Sendov entries (ID not recorded; fc Erdos 504 is minimax angle, NOT Sendov; unresolved)","Sendov radius polynomial certificate"),
"C6a":("math.CO","05D05","A","exact","fc OptimizationConstants/6a.lean; PALOMAR-2026-11-29-000025 Yu 0.38234 (audited EXACT-BOUND)","entropy lemma improving 0.382885 toward 1/2; statement already pinned"),
"C70a":("math.MG;math.FA","52A40","C","none","","reverse Brunn-Minkowski extremal body"),
"C71a":("cs.CC;math.PR","68Q15","C","none","","Fourier entropy-influence lemma"),
"C72a":("math.NT","11N37","B","none","","Polya-Vinogradov squarefree constant lemma"),
"C73a":("math.MG;math.NT","52A40","C","none","","flatness width extremal body in dim 3"),
"C74a":("math.AG","14C20","B","none","","Seshadri constant curve certificate"),
"C75a":("cs.DS;math.OC","90C27","A","exact","PALOMAR-2026-09-26-000005 song_gap 3/2-2.05522e-30 (audited EXACT-BOUND)","improve saving toward 4/3 conjecture"),
"C76a":("math.AG","14J70","C","none","","line-count extremal surface lemma"),
"C77a":("math.CA","42B15","C","none","","Bochner-Riesz exponent lemma"),
"C78a":("math.CO;math.MG","05C10","B","none","","thrackle construction certificate"),
"C79a":("math.GR;math.AG","20D06","C","none","","essential dimension ratio lemma"),
"C7a":("math.NT","11J70","B","exact","fc OptimizationConstants/7a.lean","irrationality-measure bound lemma for pi; statement pinned"),
"C80a":("math.PR;cs.LG","60K35","C","none","","perceptron capacity threshold lemma"),
"C81a":("math.NT","11N05","C","none","","Brun constant twin-prime lemma"),
"C82a":("math.NT;math.AG","11G50","B","none","","Zhang-Zagier height minimizer certificate"),
"C83a":("math.NT","11N37","C","none","fc Wirsing mentions only (audited KILLED: no statement of lambda_2 / C83)","Wirsing constant lemma"),
"C85a":("math.FA;math.OA","47B47","A","exact","PALOMAR-2026-11-28-000109 c85a_le_three (audited EXACT-BOUND)","lower-bound exponent lemma (Popa 1) or improve upper below 3"),
"C86a":("math.NT","11R29","B","none","","trace constant extremal field certificate"),
"C87a":("math.NT","11R29","B","none","","Martinet constant field certificate"),
"C88a":("math.NT","11N05","C","none","","bounded prime gap constant lemma"),
"C88b":("math.NT","11N05","C","none","","many-prime gap exponent lemma"),
"C89a":("math.CO;math.PR","05D10","B","none","Palomar Ramsey multiplicity K6/trees (audited KILLED for K4: different graph constant, no implication as identified)","K4 graphon flag-algebra certificate"),
"C89b":("math.CO;math.PR","05D10","B","none","Palomar Ramsey multiplicity K6/trees (audited KILLED for K5: different graph constant)","K5 graphon flag-algebra certificate"),
"C89d":("math.CO;math.PR","05D10","B","none","Palomar Ramsey multiplicity K6/trees (audited KILLED for K7: different graph constant)","K7 graphon flag-algebra certificate"),
"C8a":("math.NT","11M26","B","none","","zero-free region constant lemma"),
"C90a":("math.NT;math.CO","11B25","A","exact","PALOMAR-2026-10-05-000002 minimum_modulus_bound (audited EXACT-IMPLICATION weak: C90 <= B unspecified, PROSE-AUDIT-40.md)","max-min-modulus extraction from Erdos 2 formalization"),
"C91a":("cs.DS;math.PR","68Q25","B","none","","edit-distance concentration/expectation lemma"),
"C92a":("math.PR","60E15","B","none","","iid extremal distribution certificate"),
"C93a":("math.CA","42A85","A","none","","sign-uncertainty extremal function certificate"),
"C95a":("cs.DS;math.OC","90C27","B","none","","ring-loading integrality-gap certificate"),
"C96a":("math.CO","05C20","B","none","PALOMAR-2026-12-08-000061 weighted directed triangle 7/4 (audited KILLED: fractional covering/packing ratio != min out-degree threshold)","directed triangle density lemma"),
"C97a":("math.CA;math.NT","42A85","A","none","","reciprocal Fourier extremal certificate at A=4"),
"C98a":("math.CO;math.MG","05B10","B","none","","no-three-in-line construction density lemma"),
"C99a":("math.CO;math.PR","05D99","B","none","","hat-game strategy certificate"),
"C9a":("math.CO;cs.IT","05C55","B","exact","PALOMAR-2026-12-04-000055 Lovasz theta (audited EXACT-BOUND: Theta(C7) <= 7cos(pi/7)/(1+cos(pi/7)))","C7 strong-product independence certificate"),
}

def main():
    rows = [r for r in csv.DictReader(open(OUT/"matrix.csv")) if r["match_type"]=="unmatched"]
    assert len(rows)==116, len(rows)
    missing = [r["constant"] for r in rows if r["constant"] not in S]
    assert not missing, missing
    out=[]
    for r in rows:
        arxiv,msc,tier,ctype,cand,flip = S[r["constant"]]
        score = ({"A":0,"B":1,"C":2,"D":3}[tier],
                 0 if r["cert_sha"] else 1, 0 if r["lean_mention"]=="True" else 1,
                 0 if r["ai_mention"]=="True" else 1, r["constant"])
        out.append({**{k:r[k] for k in ("constant","title","asterisked","lean_mention","ai_mention","cert_sha")},
            "arxiv_assigned":arxiv,"msc2020_assigned":msc,"candidate_type":ctype,
            "candidate":cand,"prize":"none in matrix (prize_erdos blank)" if r["constant"]!="C90a"
              else "Erdos 2 candidate $1000 (yaml status disproved)",
            "tier":tier,"flip_lemma":flip,"_score":score})
    out.sort(key=lambda x:x["_score"])
    for i,o in enumerate(out,1): o["leverage_rank"]=i; del o["_score"]
    fields=["leverage_rank","constant","title","arxiv_assigned","msc2020_assigned",
            "candidate_type","candidate","prize","tier","flip_lemma",
            "asterisked","lean_mention","ai_mention","cert_sha"]
    with open(OUT/"classification-116.csv","w",newline="") as f:
        w=csv.DictWriter(f,fieldnames=fields); w.writeheader(); w.writerows(out)
    print("rows",len(out))
    print("tier",collections.Counter(o["tier"] for o in out))
    print("candidate",collections.Counter(o["candidate_type"] for o in out))
    print("arxiv_primary",collections.Counter(o["arxiv_assigned"].split(";")[0] for o in out).most_common())
    print("top20",[(o["leverage_rank"],o["constant"],o["tier"],o["candidate_type"]) for o in out[:20]])

if __name__=="__main__": main()
