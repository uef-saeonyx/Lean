#!/usr/bin/env python3
"""Compare the supplied UEF statements with the single-file Lean port and its axiom report."""

import argparse
import csv
from collections import Counter, defaultdict
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import re
import sys
import zipfile


COMMAND = re.compile(
    r"^(?:(?:noncomputable +)?(?:namespace|section|end)\b[^\n]*|"
    r"(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma)\s+[^\s({\[:]+|"
    r"instance\b(?:[ \t]+[^\s({\[:]+)?)",
    re.MULTILINE,
)
TOKEN = re.compile(r'''"(?:[^"\\]|\\.)*"|\w[\w'.]*|:=|[^\s]''', re.UNICODE)
AXIOM_ROW = re.compile(
    r"^(?:info: [^\n]+?:\d+:\d+: )?'(.+?)' "
    r"(does not depend on any axioms|depends on axioms: \[[^\]]*\])$",
    re.MULTILINE,
)
EQUATION_ROW = re.compile(r"[ \t]*\|[ \t]+.*=>.*")
STANDARD_TYPE_SPELLINGS = {'ℕ': 'Nat', 'ℤ': 'Int'}

SCOPE_DIFFERENCES = {
    'UEF.Ch29.step10': 'The port gives rank equality for a finite weighted sum. The original has a norm squared integrated over a general measure space.',
    'UEF.Ch29.step6': 'The finite list conclusion is double-negated and uses a weighted energy bound with decidable equality. The original proves finiteness and the cardinality bound for any type from the finite-subset bounds.',
    'UEF.Ch29.step7': 'The port proves vanishing of the finite real sum. The original has a general measure and a normed vector-valued divergence.',
    'UEF.Ch29.step8_torsion': 'The port proves the kernel and image-coset count for a cyclic model. The original quantifies over arbitrary finite abelian groups.',
    'UEF.Ch29.step9_torsion': 'The port proves the p-torsion result for a finite cyclic group. The original quantifies over any finite abelian group.',
    'UEF.Ch31.collapse_argmin': 'The port minimizes a rational cost over a finite list. The original minimizes an arbitrary real cost over any nonempty finite set.',
    'UEF.Ch31.min_nondecreasing': 'The port handles discrete nonnegative slopes. The original requires monotonicity of a differentiable real-time function from its derivative inequality.',
    'UEF.Ch31.volume_bound': 'The port proves a recurrence bound at natural time steps. The original requires the continuous derivative inequality and the real exponential bound on the full interval.',
    'UEF.Ch24.B1_iii': 'The original requires the actual Riemann zeta function and its spectral residual ξ₄. The port proves the implication for a supplied function ζ and its residual. The exact eta quotient is constructed on the critical strip and agrees with the Dirichlet series on their overlap. The original scope still requires analytic identification and the residual over the actual nontrivial zero set.',
    'UEF.Ch24.B2': 'The exact inequality is proved for a supplied gap ΔYM. The original writes the gap as the infimum of the spectrum with E₀ removed, minus E₀.',
    'UEF.Ch24.B3': 'The port proves continuation at all natural-number checkpoints. The original proves continuation at all real times from the real-time continuation and boundedness conditions.',
    'UEF.Ch24.B4': 'The port uses a finite weighted sum of the squared divergence. The original uses the integral over the supplied measure space and its normed vector-valued divergence.',
    'UEF.Ch24.B5': 'The port proves equality of membership for coordinate supports of finite size. The original proves equality of arbitrary finite-dimensional rational subspaces under inclusion and zero dimension gap.',
    'UEF.Ch24.B5_linear': 'The port proves surjectivity for an injective square rational matrix. The original quantifies over arbitrary finite-dimensional rational modules of equal dimension and a linear map between them.',
    'UEF.Ch25.quadratic_growth_step1': 'The amplitude is specified by its square. The theorem transfers the uniform derivative model in all perturbation directions, with constructive separation of the energy gap from zero.',
    'UEF.Ch28.step3_stone': 'Integer modes in a finite diagonal model. The original quantifies over complete complex Hilbert spaces and strongly continuous unitary groups.',
    'UEF.Ch28.ζc_eq': 'The pole cancellation holds for a supplied regular part. Its identification with the completed Riemann zeta function is open.',
    'UEF.Ch28.ζc_zero_one': 'The normalization gives the endpoints for a supplied regular part. The original endpoints are for the completed Riemann zeta function.',
    'UEF.Collapse.dimensional_access': 'The product law holds for stored rational exponents. The original is about the real logarithm on all positive inputs.',
    'UEF.Moral.energy_slope': 'The derivative uses a rational circle parameter. The original uses a real angle and the trigonometric energy.',
    'UEF.Predictions.F10_jarlskog': 'The numerical interval is squared. The phase is nonnegative and is represented by the exact alternating factorial series at 1147/1000.',
    'UEF.Riemann.xi4_zero_iff': 'The port establishes the equivalence for the residual of a supplied function. The original uses the supremum over the nontrivial zeros of the actual Riemann zeta function.',
    'UEF.Stone.UnitaryGroup.group_unique': 'Uniqueness for the finite diagonal representation follows from a shared phase derivative at zero. The original quantifies over general strongly continuous unitary groups on Hilbert spaces.',
    'UEF.Stone.UnitaryGroup.integral_U_sub': 'The subtraction law covers finite atomic integrals. The original involves the continuous Hilbert-space integral.',
    'UEF.Stone.UnitaryGroup.integral_abs_scaled': 'The absolute-value scaling law covers finite atomic integrals. The original uses Lebesgue measure on the real line.',
    'UEF.Stone.UnitaryGroup.integral_scaled': 'The scaling law covers finite atomic integrals. The original uses Lebesgue measure on the real line.',
    'UEF.Tunneling.eigenmode': 'The circle chart uses natural-number frequencies. The original allows arbitrary real frequencies and angles.',
    'UEF.Tunneling.lock_stable': 'The derivative uses the circle chart and its exact speed. The original is stated for the real sine function.',
}

# A review applies only while both audited theorem signatures match.
REVIEWED_TRANSLATIONS = {
    'UEF.Ch28.translate_group': (
        'e46d85e211d0b8a68e10241a31bfe1d0aee21804c4984865fbcf38329dcabc8e',
        '0ae044048ff6b938016ebada956af4f64fa9c9b13d6923de787364c48454a12e',
        'Both sides have exactly the same real additions and subtractions and all three real inputs.',
    ),
    'UEF.Ch28.fourier_K': (
        'fdd836f4b350d76f2d945397d39dd026cfc276a8755e1d9d06fb2a8d0192f008',
        '3e3834f490fae7475cad8a9a0e0e63bf7aa1a702a4533a5dfbe4945e1f1ff7f9',
        'Both rational expressions keep all real frequencies. The positive denominators follow from the strictly positive constant term and a squared real input.',
    ),
    'UEF.Ch28.bridge_step3': (
        'fc4e10313a5b01d49236983d1c82d086da8d49af367597449fab49c72a3fe1e6',
        'd4a58e1fe43e52102ddf7e80a3e9330fdbb27ff71b5f5cc96a77af1408b570bc',
        'The ordinate in both files is the imaginary coordinate of multiplication of rho minus one half by negative i. The equality and its converse hold for every complex input.',
    ),
    'UEF.Ch28.pole_bracket': (
        '7866f698599e3fa3250f0d9521bcf119f76912b8ce0d8426ead8ed9cc11dff7f',
        'aedfe8b3b2866605a6c5090b1c9c584477c1b9bb4bbefd09ac2b03fbc9b06a3f',
        'The two complex poles have real coordinates one half and negative one half, both with imaginary coordinate r. The common denominator is the negative of one quarter plus r squared. The numerator has imaginary coordinate r plus r. The divisions are defined for every real r.',
    ),
    'UEF.Ch29.step5': (
        '3f90c7a89f240db14ef407f560552bd2cfeb0641dd9990aa3a36e8f626acfb1e',
        'f74c0795dd1c4140ef5bb6572abdc773a36fe746aa8ba043ff7afc93ee76795a',
        'A duplicate-free list represents the finite set, erasing the distinguished zero yields the same summation domain, and the length gives cardinality. Exact finite sums are invariant under permutations. The statement keeps the lower bound, total bound and conclusion.',
    ),
    'UEF.Ch29.step9_collapse': (
        '298f1de1981b94c070f9ae89b9858b0c06903aa3546b7c5c58843a2d7eb88217',
        '730ac9670f1c86d37d23467e2131d7416cd64753176fe65886afcfabecaf5ed0',
        'Injectivity and surjectivity are written as a conjunction. The proof uses the same exactness equivalence and trivial target condition over arbitrary types. The argument applies to the original additive homomorphisms as functions.',
    ),
    'UEF.Ch29.step9_finitely_many': (
        'daa20cd2f45cd0233aa9d70bf755846f63094739a77888d5395573c5156c9322',
        'da15311c89b78eaf9b939db8422c13e86125c1413d6fd46cf175243c01cb56ea',
        'For every nonzero n the list from zero through n contains every divisor, hence every prime divisor. The explicit finite cover establishes the original finiteness for all n, including the empty set at zero.',
    ),
    'UEF.Ch29.step8_free': (
        '191c7d725fd93d0f78579ba628cf61f245d476ee3a05c407f5ee942988c67787',
        '03cac0e9ba11e4878a4b3650c4118553adf49820d5c395eaf4e4f104938e45cb',
        'Elements of the residue ring are represented by the integers from zero through p minus one. The duplicate-free enumeration contains every word of length r in that alphabet and has exactly p to the power r entries. It gives the original cardinality for all primes.',
    ),
    'UEF.Ch31.channel_forms': (
        '4b3a6c039c4773b704cc778826a31b48c8bba029c91873ba7c23d2fe07df98a5',
        'b4c5c3e4e036894f932dfa1a5e45592c7b4b853f9d53cc400cd40d5990fb93bc',
        'The original norm of the difference gives the distance on the same arbitrary normed additive group. The two residuals subtract and add the exact absolute difference of the topological invariants.',
    ),
    'UEF.Ch31.end_state': (
        'c3cc52d5cafca390ffee1768b8929fcfdfc798b5d0d08bb6cad98d0d6cec1bb4',
        '830b0d86f4704dbeaf201a1c2b233eaaebf946e8208b69262c2ae95b9322d7c7',
        'The original norm distance belongs to the exact distance interface. The same curvature equality and real invariant equality yield vanishing of both residuals.',
    ),
    'UEF.Ch28.laplace_cos': (
        'a0561a862a81c0dfabb13bf4af005aab7932fc18e636963db7230b3c4508255e',
        '5a9f34a351beeb2b87817f0bfe9ec0e41edcb75065515c3389fc722dc1dcba36',
        'The original integral is over the positive half-line for every positive a and every real t. The exact real kernel is the decaying exponential times the real coordinate of the imaginary-axis exponential. The port proves its finite-interval Riemann sums, the cofinal improper limit, and an integrable rational envelope for the same continuous kernel. The value a/(a²+t²) and its full input domain are preserved.',
    ),
    'UEF.Erdos.power_law': (
        'd998cd89ad1805cb4c07cda9a45f0d9be767ab5aca44b59bc5d9968ec457775a',
        'e09dfc7fbcc0805b4d880693b63ec11d048e33ed76151535cf9871baf3165fbd',
        'The original positive real weight on the natural numbers, normalized multiplicativity and strict decrease are all retained. Both conclusions give positive c and α and μ(n)=c/n^α at every positive n. The real power is exp(α·log n), and naturalLog_eq_logPositive verifies the logarithm at every positive integer.',
    ),
    'UEF.Cycle.tortoise': (
        '0276e7258e1860f780b5164e34417a4d459a3a9fc0b30f2393319d158215e96e',
        '26b04dabf25978ea9961c0d5df4987311e3290d406a845a880afa773613519e2',
        'The same positive mass and every real point outside the horizon are retained. The coordinate is evaluated on its local positive domain, with the exact derivative test and the same coefficient 1/(1−2m/r). The parameter (r−2m)/(2m) equals r/(2m)−1 by exact division.',
    ),
    'UEF.Complexity.threshold': (
        'ae93caaf74121280cd938126e5aedb98b5708a146b1d4f7bbb9573d3d3154c1e',
        '5f589a182018ed602c91e02ea0872baa5fbd94a2806aa2065bd48f817d90324f',
        'Every real K, P, and j remains in scope with the same positivity and logarithmic threshold. The same squared-distance bound uses the exact inverse of exp on positive values and exact rational 1/4.',
    ),
    'UEF.Ch25.theorem_xi1_3_step8': (
        '400bd14189c6079472336f8a3a93594f785c93838c2eac0168ac501e68574cb0',
        'a813fff8f2f05dd35adfff84d7225df9170510dfa72a901acd3a05fcba1141de',
        'The original all-real K and p are retained with positive K and p at least one. Both expressions use the same positive-real logarithm and the same products. The port carries positivity as exact rational witness data.',
    ),
    'UEF.Complexity.pow_le_exp': (
        '394241e5c30ef2e0142c76ad27147e9bdf7f81104b7cc92cf4bbb0901cb7fb7a',
        '356ab1b0e9173846113f4fe665832b8f8f5f268c3e105a0757d32b9a85f60cff',
        'The same real x and every natural j are retained, with 1 − x nonnegative. The repeated exact product is bounded by the real factorial-series exponential at −j·x.',
    ),
    'UEF.Riemann.transport_determinant': (
        '4529a445376ba10db8c140949eab1d9637611e331a08c081d1e54bf739191b9f',
        '83f5ac639404fc8467b75dc9182907e25a933a081ac2b7be1cbf72efeb5f264d',
        'The statements quantify over the same open half-plane of complex arguments. primePowerSum_series establishes each Z(k+1,s), primePowerSum_trace_series identifies the weighted sum by ascending degree, and zetaDirichlet_series identifies the Dirichlet definition of zeta on that half-plane. The exact exponential of that trace equals that Dirichlet value.',
    ),
    'UEF.Ch24.B1_i': (
        '6465819153a80abb935126b2be2440af4d75b76640fff1c270e74ce9acbb1a3e',
        'da8cebcdeec6e837b5c59d3f0689fd4158fcb5f4bc365c327bb04f638de75cc0',
        'The statements quantify over the same open half-plane of complex arguments. primePowerSum_series establishes each Z(k+1,s), primePowerSum_trace_series identifies the weighted sum by ascending degree, and zetaDirichlet_series identifies the Dirichlet definition of zeta on that half-plane. The exact exponential of that trace equals that Dirichlet value.',
    ),
    'UEF.Ch28.theorem_xi4_4_1': (
        '4529a445376ba10db8c140949eab1d9637611e331a08c081d1e54bf739191b9f',
        'da8cebcdeec6e837b5c59d3f0689fd4158fcb5f4bc365c327bb04f638de75cc0',
        'The statements quantify over the same open half-plane of complex arguments. primePowerSum_series establishes each Z(k+1,s), primePowerSum_trace_series identifies the weighted sum by ascending degree, and zetaDirichlet_series identifies the Dirichlet definition of zeta on that half-plane. The exact exponential of that trace equals that Dirichlet value.',
    ),
    'UEF.Riemann.unitarity': (
        '3b959ce90d5bccdeea62bcf31b33090a0af0b5e2554cb0711cae0a3b532231d5',
        'd43e2caa21709fa73ad49e846599c1a9e9a4013eb6183f6bfa105f468418967d',
        'The positive integer base and every complex argument are retained. The logarithm of the base and gamma give the same complex exponent. The two sides have equal squares, and unitarity_magnitude establishes the unique nonnegative magnitude.',
    ),
    'UEF.Ch28.unitarity_line': (
        '3b959ce90d5bccdeea62bcf31b33090a0af0b5e2554cb0711cae0a3b532231d5',
        '34abed50fd1841b1a55228bc6d965a51eaf2fa24d0f0e9db145bcf39ee57e778',
        'The positive integer base and every complex argument are retained. The logarithm of the base and gamma give the same complex exponent. The two sides have equal squares, and unitarity_magnitude establishes the unique nonnegative magnitude.',
    ),
    'UEF.Ch29.step3': (
        '001ccaf6925e1304fdd3490258a58dc0ca1388d6b046865597c31ebf0c890ad2',
        'b4285bb5fa5da348535e5964038b692c9a8fcde38f292e27b3dc463e8210754c',
        'All five real arguments and both identification equalities are retained. The residual subtracts the order and divergence term from the rank in both files.',
    ),
    'UEF.Ch31.reassembly': (
        'd4e912c17a6b566f1708b2c3960dba95613bc0b2ffd18378d687d71b20e0120d',
        '97702c9f7178faebb63e6eec6b07d5721ce97af3e5b2db5771f6e12da08acbd2',
        'This is the same list fold, right-unit law and conclusion over every type and natural number. Only the type notation differs.',
    ),
    'UEF.Ch31.ric_bound': (
        '4411869eed7a21bf83d6719094d029c56a08f5f7307458c8f3733a0f3ea07d52',
        'c3ebd4e4d9757e3f77240e4e7224618c3f7fb638f92023a7601c1386205cb7af',
        'The real inequality keeps all three free inputs. The square is represented by multiplication and division by three by multiplication with the exact fraction.',
    ),
    'UEF.Ch31.scalar_evolution': (
        '56c4e350bfe810f7cc547e00bb42b0a7fd4bf1151e2b7062a80b4f8894cfe7bb',
        'cfdba4178df7f773dba4c786662e7719cb3d0739f322d4145bb59b729297bd54',
        'The same assumed scalar evolution equation gives the same bound. The translated factors two and two thirds are exact and the squares use multiplication.',
    ),
    'UEF.Ch31.surgery_count': (
        '167e6cc4df7c6234dcc18d21b2a70bdc06d8ddb98e0c7612ae64091f6145337d',
        '0203c07ebf07c6d626b2972d9081f5b13a44d75c8887518d95df253308ba0f80',
        'Both statements quantify over the surgery count and all positive real c and h. The positive denominator is c times h cubed in both statements.',
    ),
    'UEF.Ch28.strong_continuity_limit': (
        '4912a1d0cf17a1bd3b7a2e5157e7124fe0a2aa72c1f48998b2a6640f4e622f03',
        'a9c8485ae0675bbb36adb34d846a0ebd253fd8acfade8ee9c49f2d0236d9e937',
        'The epsilon–delta limit is for the same exact exponential kernel on every real input. Continuity at zero together with the zero value gives the original neighborhood-limit statement.',
    ),
    'UEF.Ch24.B1_ii': (
        '56e9d64c5a05bbed282c23180c64905771f8d3c20f007faa95dc00b4445e0ad1',
        '3187a02689047e64484e4ac5653dffa833119a2ab1ec9c2310e749e763e9f2b9',
        'Both γ definitions multiply ρ − 1/2 by −i. Equality of regular real coordinates translates both equalities, and the proof covers every complex argument.',
    ),
    'UEF.Ch24.B6': (
        '610fd7533283da5031692f826999665eb9f56bcfad91b75783f743e6a7b736ac',
        '67025dd65f5cc84ce4e77b10e834e50210b72f3ea313d682a47a90d5ffc34a4a',
        'Both residuals take the supremum of |C(E) − V(E)| over all real E. The exact upper-bound cut represents that supremum at zero. The theorem retains every real argument and the same polynomial bound assumption.',
    ),
    'UEF.Ch24.B7': (
        '2d5cb418faf85b024625d59891d3ad38aa8efc02bdeebec4bd5404f0b6c18a7e',
        '3ae15d9ab29be1e3e1a7496afce4a765f7f61883b67fbe0246c1303370fbb2bf',
        'The original and port quantify over the same type, cover function and homeomorphism predicate, with the same two premises and conclusion. Type universes use different Lean spellings.',
    ),
    'UEF.Ch24.B7_einstein': (
        '3427088468ae5481e7270509b177637b93dcc819e6014152e259890bc5327a1b',
        '608f4152f25ca221665c2b14c8b9b19521a522b97a76f48be42eeb60473f423a',
        'Multiplication by the exact fractions 1/3 and 1/6 translates division by 3 and 6. The three curvature equations and all three conclusions are unchanged.',
    ),
}


REVIEWED_EQUIVALENT_NAMES = {
    'UEF.Ch28.strong_continuity_extend': (
        'UEF.Ch28.strong_continuity_extend_exact',
        'f32c38e649a03c0f4e37c2f82dd8822a2721ef3e9213f65ea44cac78ea10f998',
        '5fae96294317915dd77fe0e29c6f6b6d735f3c745d69e9a2dee90b67485141aa',
        'The norm distance of each arbitrary normed additive group satisfies the distance laws. The original additive isometry preserves this distance. The theorem proves the exact bound for all such distances.',
    ),
    'UEF.Ch28.K_zero': (
        'UEF.Ch28.K_zero_exact',
        'f9dbd10020f855b720d8ed1cd9e90d86c5782e8ca4edfdde4a27f1ed4554c272',
        'b974efab666d4de1e6392b0d23a333ff6e49299f6c32b8133f00d523c8be7dcd',
        'The same exact scalar kernel is evaluated at zero, using the constructed exponential.',
    ),
    'UEF.Ch28.K_even': (
        'UEF.Ch28.K_even_exact',
        'ef1d69ce1aed3180f4b95eb6d9242ea5a322ab36b0fc2882a523b8962a273ce5',
        '4aee1c881ede2c5117d3e8d49b986c93d1399a4c15c063569ea51ee7cdb72838',
        'The same exact scalar kernel is even on every real input. The exponential is constructed in the port.',
    ),
    'UEF.Ch28.translate': (
        'UEF.Ch28.translate_exact',
        '3bdbd12f53c50c2f4507e2cc9ce06d1fad4b3b8428986f322b178e184ee777e6',
        '7c0ef01605bb9b7e633f6b0e428459cfc04be0a3913e348bff4a88fd57be2ba0',
        'All three real inputs and both kernel arguments are preserved, with the constructed exponential in the kernel.',
    ),
    'UEF.Ch28.translate_inner': (
        'UEF.Ch28.translate_inner_exact',
        'e88e765098c9d8be91a616b46857138173624abb10a2f2ac7ff6894732182447',
        'b5e4bd672b9522de714000be05b063735315f58b13b5e55b572095f8281575c0',
        'The two shifted arguments and all three inputs are preserved, with the constructed exponential in the kernel.',
    ),
    'UEF.Ch28.strong_continuity_kernel': (
        'UEF.Ch28.strong_continuity_kernel_exact',
        '7e7d64a9197dd7e9ae457aadcf70fddbbd740767ca022b7cdf0dc804394ae584',
        'ba273a7c6035a2dccacbf4c06119b1ea6aabb182738ff6c861c2748795a25878',
        'The identity for every real shift uses the original exponential and its exact normalization.',
    ),
    'UEF.Ch28.gram_eq_normSq': (
        'UEF.Ch28.gram_eq_normSq_exact',
        '8a92e5507f577339a3350492222bda3dbcbe0038f0336ea901a28985644df946',
        '3edcfac366f57c659717b2d90165810c8e1cb81a0b9c506a412ff7075a8de384',
        'All finite index sets, complex coefficients, real sample points and real frequencies are retained. The phase uses the constructed complex exponential. The squared norm is the sum of the two coordinate squares.',
    ),
    'UEF.Ch25.theorem_xi1_3_step7': (
        'UEF.Ch25.theorem_xi1_3_step7_exact',
        'ae93caaf74121280cd938126e5aedb98b5708a146b1d4f7bbb9573d3d3154c1e',
        '0ea312fec173dd855a95ca794f60366bb71c7e90eb6275b2f0c61e2744850533',
        'All three real inputs, positivity requirements, the exact logarithmic threshold, and the bound on the squared distance are preserved. The existing geometric-power theorem remains in the file.',
    ),
    'UEF.Collapse.dimensional_access': (
        'UEF.Collapse.dimensional_access_exact',
        '53b9fc833b3dc052aed028161fd7f6ef752b186acbb990a1152f75aa6425d118',
        '1ecb8cfc04ca89295a42e1c365ec65bdb3c908033aa70894c8103b78d27f81f2',
        'The proof applies to all three positive real inputs and gives the same sum of logarithms. The existing stored-exponent theorem remains in the file.',
    ),
}


def statement_digest(decl):
    tokens = json.dumps(decl.tokens, ensure_ascii=False, separators=(',', ':'))
    return sha256(tokens.encode()).hexdigest()


RELATED_PROOFS = {
    'UEF.Ch24.B1_i': ('UEF.Riemann.complexExp_series',
                     'UEF.Riemann.complexExp_add',
                     'UEF.Riemann.primeWeight_normSq',
                     'UEF.Riemann.zetaDirichlet_series',
                     'UEF.Riemann.zetaDirichlet_tail',
                     'UEF.Riemann.primeTrace_euler_factor',
                     'UEF.Riemann.finitePrimeTrace_eulerProduct',
                     'UEF.Riemann.localTrace_limit',
                     'UEF.Riemann.localTrace_derivative_along',
                     'UEF.Riemann.logNatSucc_step',
                     'UEF.Riemann.primeWeight_zero',
                     'UEF.Riemann.localTrace_coordinate_bounds',
                     'UEF.Riemann.trace_coefficient_series_euler_factor',
                     'UEF.Num.C.SequenceLimit.rectangular_interchange',
                     'UEF.Erdos.naturalEulerProduct'),
    'UEF.Ch25.quadratic_growth_step1': ('UEF.Ch25.quadratic_growth_step1_positive',
                                        'UEF.Num.R.HasDerivAt.of_square_positive_part'),
    'UEF.Ch28.theorem_xi4_4_1': ('UEF.Erdos.eulerSieve_enclosure',),
    'UEF.Ch28.ζc_entire_symm': ('UEF.Ch28.ζc_entire_symm_of_regular',),
    'UEF.Riemann.transport_determinant': ('UEF.Riemann.complexExp_series',
                                         'UEF.Riemann.complexExp_add',
                                         'UEF.Riemann.primeWeight_normSq',
                                         'UEF.Riemann.primeTrace_euler_factor',
                                         'UEF.Riemann.finitePrimeTrace_eulerProduct',
                     'UEF.Riemann.primeTrace_euler_factor',
                     'UEF.Riemann.finitePrimeTrace_eulerProduct',
                                         'UEF.Riemann.localTrace_limit',
                                         'UEF.Erdos.naturalEulerProduct'),
    'UEF.Stone.UnitaryGroup.norm_integral_U_le': ('UEF.FiniteMeasure.integral_bounded',),
}

OPEN_FORMULAS = {
    'UEF.Ch25.descent_lemma': 'The inner-product-space inequality needs the Fréchet chain rule and the fundamental theorem of calculus along the segment from w to w + v.',
    'UEF.Ch25.lemma_xi1_0': 'The hull theorem needs compactness of the real standard simplex and preservation of compactness and connectedness under the continuous affine map.',
    'UEF.Ch25.lemma_xi1_2_a': 'The Lipschitz bound needs boundedness of the continuous Hessian operator norm on a compact set and the derivative bound along every segment in that set.',
    'UEF.Ch26.sobolev_R3': 'The statement needs the continuous L² and L⁶ norms with respect to volume on ℝ³ and the Sobolev inequality for compactly supported vector-valued functions.',
    'UEF.Ch28.continuation': 'The paired exact series converges on Re(s) > 0, and the quotient agrees with the Dirichlet series on Re(s) > 1. The original needs analytic continuation and the identity theorem for the actual zeta function on the punctured complex plane.',
    'UEF.Ch28.ζc_entire_symm': 'The related theorem preserves entireness and reflection of a supplied regular part. The original establishes both for the actual completed zeta function.',
    'UEF.Containment.feasible_later': 'The path must be spliced to the zero trajectory at the target time. The exact real port still needs this splice with the two neighborhood derivative identities away from the added event.',
    'UEF.E33': 'The continuity estimate gives the local lower bound. The original also needs compactness and strictly positive Lebesgue volume of the same Euclidean closed ball.',
    'UEF.G4_graph': 'The axiom-free graph consequence UEF.true_propositions_equal_of_graph_existence shows that even the existence clause implies equality of any two true propositions.',
    'UEF.Stone.UnitaryGroup.U_smooth': 'The orbit smoothing identity needs commutation of the unitary operator with the continuous vector integral and translation invariance of Lebesgue integration.',
    'UEF.Stone.UnitaryGroup.dense_D': 'The original constructs a smooth compactly supported approximate identity and uses its orbit integrals to approximate every Hilbert-space vector in norm.',
    'UEF.Stone.UnitaryGroup.ftc': 'The orbit derivative must be integrated over a real interval using the vector-valued fundamental theorem of calculus.',
    'UEF.Stone.UnitaryGroup.hasDerivAt_integral': 'The derivative at zero concerns a continuous vector integrand with variable upper endpoint in a complete Hilbert space.',
    'UEF.Stone.UnitaryGroup.integrable_smul': 'Continuity and compact support must imply Bochner integrability of the weighted orbit with respect to Lebesgue measure.',
    'UEF.Stone.UnitaryGroup.mem_D_of_integral': 'The orbit integral identity must give a norm limit of the difference quotient in the original generator domain.',
    'UEF.Stone.UnitaryGroup.norm_integral_U_le': 'The related bound concerns finite atomic integrals of real functions. The original uses the norm of a continuous Hilbert-space integral.',
    'UEF.Stone.UnitaryGroup.scaled_contDiff': 'The original needs preservation of infinite differentiability under real dilation and scalar multiplication.',
    'UEF.Stone.UnitaryGroup.scaled_hasCompactSupport': 'The original needs compactness of the inverse image of the support under a nonzero real dilation.',
    'UEF.Stone.UnitaryGroup.smooth_approx': 'The norm approximation needs continuous orbit integrals against normalized dilated test functions and a change of variables for Lebesgue measure.',
    'UEF.Stone.UnitaryGroup.smooth_mem_D': 'The original needs convergence of the shifted-test-function difference quotients under the continuous orbit integral.',
    'UEF.Stone.UnitaryGroup.stone': 'The original needs the dense, closed, self-adjoint generator on a complete complex Hilbert space, uniqueness in both directions and reality of its spectrum.',
}


@dataclass(frozen=True)
class Declaration:
    name: str
    line: int
    signature: str
    tokens: tuple[str, ...]


def without_comments(source):
    """Mask nested Lean comments while preserving source positions and strings."""
    chars = list(source)
    depth = 0
    index = 0
    while index < len(source):
        pair = source[index:index + 2]
        if pair == '/-':
            depth += 1
            chars[index:index + 2] = '  '
            index += 2
        elif depth:
            if pair == '-/':
                depth -= 1
                chars[index:index + 2] = '  '
                index += 2
            else:
                if source[index] != '\n':
                    chars[index] = ' '
                index += 1
        elif pair == '--':
            end = source.find('\n', index)
            if end == -1:
                end = len(source)
            chars[index:end] = ' ' * (end - index)
            index = end
        elif source[index] == '"':
            index += 1
            while index < len(source):
                char = source[index]
                index += 1
                if char == '"':
                    break
                if char == '\\':
                    index += 1
        else:
            index += 1
    if depth:
        raise ValueError('unterminated Lean block comment')
    return ''.join(chars)


def proof_start(text):
    brackets = 0
    lets = 0
    for token in TOKEN.finditer(text):
        value = token.group()
        if value in {'(', '{', '[', '⟨'}:
            brackets += 1
        elif value in {')', '}', ']', '⟩'}:
            brackets -= 1
        elif not brackets:
            if value == 'let':
                lets += 1
            elif value == ':=':
                if not lets:
                    return token.start()
                lets -= 1
            elif value == 'where':
                return token.start()
            elif value == '|':
                line_start = text.rfind('\n', 0, token.start()) + 1
                line_end = text.find('\n', token.start())
                line = text[line_start:line_end if line_end != -1 else len(text)]
                if EQUATION_ROW.fullmatch(line):
                    return token.start()
    return len(text)


def declarations(source, private_prefix=''):
    masked = without_comments(source)
    commands = list(COMMAND.finditer(masked))
    stack = []
    result = {}
    for index, command in enumerate(commands):
        words = command.group().split()
        if words[0] == 'noncomputable':
            words = words[1:]
        command_kind = words[0]
        if command_kind in {'namespace', 'section'}:
            stack.append((command_kind, words[1] if len(words) > 1 else ''))
        elif command_kind == 'end':
            if not stack:
                raise ValueError(f'unmatched {command.group()}')
            _, label = stack.pop()
            if len(words) > 1 and words[1] != label:
                raise ValueError(f'{command.group()} closes {label}')
        elif 'private' not in words or private_prefix:
            qualifier = '.'.join(name for kind, name in stack if kind == 'namespace')
            end = commands[index + 1].start() if index + 1 < len(commands) else len(masked)
            text = masked[command.end():end]
            header = text[:proof_start(text)]
            signature = ' '.join(header.split())
            leaf = words[-1]
            if words == ['instance']:
                instance_type = re.search(r': Nonempty \(([\w.]+)\b', signature)
                if not instance_type:
                    continue
                leaf = 'instNonempty' + instance_type[1].rsplit('.', 1)[-1]
            if leaf.startswith('_root_.'):
                name = leaf.removeprefix('_root_.')
            else:
                name = '.'.join(filter(None, [qualifier, leaf]))
            if 'private' in words:
                name = f'{private_prefix}.{name}'
            line = source.count('\n', 0, command.start()) + 1
            tokens = tuple(STANDARD_TYPE_SPELLINGS.get(token, token) for token in TOKEN.findall(header))
            result[name] = Declaration(name, line, signature, tokens)
    return result


def axiom_results(report):
    return {name: '[]' if outcome.startswith('does not') else ' '.join(outcome.removeprefix('depends on axioms: ').split())
            for name, outcome in AXIOM_ROW.findall(report)}


def original_axiom_results(path):
    if path.suffix == '.zip':
        with zipfile.ZipFile(path) as archive:
            report = archive.read('check/5_Check every theorem.txt').decode('utf-8-sig')
    else:
        report = path.read_text(encoding='utf-8-sig')
    untimed = re.sub(r'^\d{4}-\d\d-\d\dT\S+ ', '', report, flags=re.MULTILINE)
    return axiom_results(untimed)


def original_arithmetic(source):
    marker = 'section M_Num\n'
    return marker + source.split(marker, 1)[1].split('\nend M_Num\n', 1)[0] + '\nend M_Num\n'


def compare(original, port, axioms, names, preserved_lines):
    by_statement = defaultdict(list)
    by_leaf = defaultdict(list)
    for item in port.values():
        if item.name in axioms:
            by_statement[item.tokens].append(item)
            by_leaf[item.name.rsplit('.', 1)[-1]].append(item)
    for name in names:
        before = original[name]
        after = port.get(name)
        equivalents = [item for item in by_statement[before.tokens] if item.name != name]
        same_scope = [item for item in equivalents
                      if item.name.removeprefix('_private.UEF.0.').rpartition('.')[0] == name.rpartition('.')[0]]
        related = [item for item in by_leaf[name.rsplit('.', 1)[-1]] if item.name != name]
        reviewed = [port[match] for match in RELATED_PROOFS.get(name, ()) if match in port and match in axioms]
        candidates = list(dict.fromkeys(equivalents + related + reviewed))
        proof = name if after and name in axioms else ''
        note = OPEN_FORMULAS.get(name, '')
        review = REVIEWED_TRANSLATIONS.get(name)
        same_named_statement = proof and before.tokens == after.tokens
        alternate = min(same_scope, key=lambda item: (axioms[item.name] != '[]', item.name), default=None)
        reviewed_name = REVIEWED_EQUIVALENT_NAMES.get(name)
        equivalent = port.get(reviewed_name[0]) if reviewed_name else None
        if (not same_named_statement and equivalent is not None and axioms.get(equivalent.name) == '[]'
                and (statement_digest(before), statement_digest(equivalent)) == reviewed_name[1:3]):
            status = 'reviewed equivalent translation'
            after = equivalent
            proof = equivalent.name
            note = reviewed_name[3]
        elif alternate and (not same_named_statement or (axioms[proof] != '[]' and axioms[alternate.name] == '[]')):
            status = 'same written statement under another name'
            after = alternate
            proof = alternate.name
        elif proof:
            if before.line in preserved_lines and before.tokens == after.tokens:
                status = 'preserved arithmetic'
            elif before.tokens == after.tokens:
                status = 'same written statement'
            elif name in SCOPE_DIFFERENCES:
                status = 'scope differs'
                note = SCOPE_DIFFERENCES[name]
            elif review and (statement_digest(before), statement_digest(after)) == review[:2]:
                status = 'reviewed equivalent translation'
                note = review[2]
            else:
                status = 'translated statement needs comparison'
        elif equivalents:
            status = 'same written statement in a different namespace needs comparison'
        elif candidates:
            status = 'related proof needs comparison'
        else:
            status = 'missing proof'
        yield (name, before.line, before.signature, status, note, proof, axioms.get(proof, ''),
               after.line if after else '', after.signature if after else '',
               '\n'.join(f'{item.name}:{item.line} {axioms[item.name]} {item.signature}' for item in candidates))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    root = Path(__file__).resolve().parent
    bundle = root / 'UEF-Single-File' if (root / 'UEF-Single-File').is_dir() else root
    parser.add_argument('--original', type=Path, default=root / 'UEF-Original/UEF.lean')
    parser.add_argument('--port', type=Path, default=bundle / 'UEF.lean')
    parser.add_argument('--axioms', type=Path, default=bundle / 'axiom-report.log')
    parser.add_argument('--names', type=Path, default=root / 'OriginalAuditNames.txt')
    parser.add_argument('--output', type=Path, default=bundle / 'statement-coverage.tsv')
    source_audit = root / 'UEF-Original/logs_127014060655.zip'
    parser.add_argument('--original-audit', type=Path,
                        default=source_audit if source_audit.is_file() else None)
    args = parser.parse_args()
    original_source = args.original.read_text()
    port_source = args.port.read_text()
    original = declarations(original_source)
    port = declarations(port_source, private_prefix='_private.UEF.0')
    axioms = axiom_results(args.axioms.read_text())
    names = args.names.read_text().splitlines()
    if not names or len(set(names)) != len(names) or not axioms:
        parser.error('the original manifest and Lean axiom report must be nonempty and valid')
    if set(names) != original.keys():
        unindexed = sorted(set(names) - original.keys())
        unlisted = sorted(original.keys() - set(names))
        parser.error(f'original index differs from the original manifest. Missing {unindexed}. Unlisted {unlisted}.')
    original_axioms = original_axiom_results(args.original_audit) if args.original_audit else {}
    if args.original_audit:
        unreported = sorted(set(names) - original_axioms.keys())
        if unreported:
            parser.error(f'original axiom report has no dependency result for {unreported}')
    preserved_lines = range(0)
    arithmetic = original_arithmetic(original_source)
    arithmetic_lines = [line.rstrip() for line in without_comments(arithmetic).splitlines()]
    port_arithmetic_lines = [line.rstrip() for line in without_comments(original_arithmetic(port_source)).splitlines()]
    if arithmetic_lines == port_arithmetic_lines:
        start = original_source[:original_source.index(arithmetic)].count('\n') + 1
        preserved_lines = range(start, start + arithmetic.count('\n'))
    rows = [(*row, original_axioms.get(row[0], ''))
            for row in compare(original, port, axioms, names, preserved_lines)]
    with args.output.open('w', newline='', encoding='utf-8') as out:
        writer = csv.writer(out, delimiter='\t', lineterminator='\n')
        writer.writerow(('Original theorem', 'Original line', 'Original statement', 'Content status',
                         'Scope note', 'Port theorem', 'Lean axiom dependencies', 'Port line',
                         'Port statement', 'Other proof candidates', 'Original Lean axiom dependencies'))
        writer.writerows(rows)
    totals = Counter(row[3] for row in rows)
    print(f'Compared {len(rows)} original statements against the Lean port.')
    for status, count in sorted(totals.items()):
        print(f'{count:4}  {status}')
    print(f'{sum(bool(row[6]) and row[6] != "[]" for row in rows):4}  matched proofs depend on axioms')
    matched = {'preserved arithmetic', 'same written statement', 'same written statement under another name',
               'reviewed equivalent translation'}
    pending = sum(row[3] not in matched or row[6] != '[]' for row in rows)
    print(f'{pending:4}  original statements still need a proof or statement comparison')
    if original_axioms:
        originally_clean = {name for name in names if original_axioms[name] == '[]'}
        retained = sum(axioms.get(name) == '[]' for name in originally_clean)
        print(f'{retained:4}/{len(originally_clean)}  originally axiom-free names still axiom-free')
        print(f'{len(names) - len(originally_clean):4}  original names with axiom dependencies in the supplied report')
    return int(pending != 0)


if __name__ == '__main__':
    sys.exit(main())
