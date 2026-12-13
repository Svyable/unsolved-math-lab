"""Independent exact checker for the published Erdős 307 finite certificate.

Primality uses trial division. Characters use explicit sets of nonzero squares.
No sieve, modular exponentiation, or Gaussian elimination is used. This checks
finite data and rational inequalities; it is not a Lean proof of the 307 bound.
All checks raise explicitly and remain active under python -O.
"""
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from math import gcd, isqrt, prod
from pathlib import Path
import json
import sys


class CheckFailure(RuntimeError):
    pass


def require(condition, detail):
    if not condition:
        raise CheckFailure(detail)


def is_prime(n):
    if n < 2:
        return False
    if n == 2:
        return True
    if n % 2 == 0:
        return False
    for divisor in range(3, isqrt(n) + 1, 2):
        if n % divisor == 0:
            return False
    return True


def reciprocal_sum(values):
    return sum((Fraction(1, n) for n in values), Fraction(0))


def internally_coprime(values):
    return all(gcd(a, b) == 1 for a, b in combinations(values, 2))


def square_set(p):
    require(is_prime(p) and p % 2 == 1, ('odd_prime_required', p))
    squares = {(a * a) % p for a in range(1, p)}
    require(0 not in squares and len(squares) == (p - 1) // 2,
            ('square_set_size', p))
    return squares


def qr_bit(a, p, squares):
    residue = a % p
    require(residue != 0, ('nonzero_character_input', a, p))
    return int(residue not in squares)


def xor_sum(values):
    answer = 0
    for value in values:
        answer ^= value
    return answer


def verify_contradiction(masks, rhs):
    require(len(masks) == len(rhs) and len(masks) > 0, 'xor_input_shape')
    mask_xor = xor_sum(masks)
    rhs_xor = xor_sum(rhs)
    require(mask_xor == 0 and rhs_xor == 1,
            ('not_a_contradiction', mask_xor, rhs_xor))
    return mask_xor, rhs_xor


def expect_failure(name, operation):
    try:
        operation()
    except CheckFailure:
        return name
    raise CheckFailure(('negative_control_was_accepted', name))


def ratio_text(value):
    return str(value.numerator) + '/' + str(value.denominator)


def main(path):
    raw = path.read_bytes()
    cert = json.loads(raw)
    require(type(cert) is dict, 'certificate_object')
    require(type(cert.get('k')) is int and cert['k'] == 1412, 'support_bound')
    require(type(cert.get('denominator_lower')) is int
            and cert['denominator_lower'] == 100280245065, 'denominator_lower')
    require(type(cert.get('max_possible')) is int and cert['max_possible'] == 15592,
            'universe_cutoff')
    rule = 'sum_{q in support, q!=p} QRbit(q,p) = QRbit(-1,p)'
    require(cert.get('character_rule') == rule, 'character_rule')
    for key in ('forced', 'optional', 'universe', 'contradiction_rows'):
        require(type(cert.get(key)) is list and all(type(n) is int for n in cert[key]),
                ('integer_list_required', key))

    universe = [n for n in range(3, 15593, 2) if is_prime(n)]
    forced = [p for p in universe if p <= 9479]
    optional = [p for p in universe if p > 9479]
    require(len(forced) == 1174 and forced[-1] == 9479, 'forced_enumeration')
    require(len(universe) == 1817 and universe[-1] == 15583, 'universe_enumeration')
    require(len(optional) == 643 and optional[0] == 9491, 'optional_enumeration')
    require(cert['forced'] == forced, 'forced_literal_mismatch')
    require(cert['universe'] == universe, 'universe_literal_mismatch')
    require(cert['optional'] == optional, 'optional_literal_mismatch')
    require(15593 == cert['max_possible'] + 1, 'first_excluded_integer')
    require(type(cert.get('forced_product')) is str
            and cert['forced_product'] == str(prod(forced)), 'forced_product')

    selected = cert['contradiction_rows']
    require(len(selected) == 322 and selected == sorted(set(selected)), 'selected_rows')
    require(set(selected) <= set(forced), 'selected_rows_not_forced')
    masks_literal = cert.get('matrix_masks')
    rhs_literal = cert.get('matrix_rhs')
    require(type(masks_literal) is list and len(masks_literal) == 322,
            'literal_masks_shape')
    require(all(type(m) is str and m.isascii() and m.isdecimal() for m in masks_literal),
            'literal_mask_decimal_strings')
    literal_masks = [int(m) for m in masks_literal]
    require(all(0 <= m < (1 << len(optional)) for m in literal_masks), 'literal_mask_width')
    require(type(rhs_literal) is list and len(rhs_literal) == 322
            and all(type(b) is bool for b in rhs_literal), 'literal_rhs_shape')

    masks = []
    rhs = []
    squares_by_prime = {}
    for row_index, p in enumerate(selected):
        squares = square_set(p)
        squares_by_prime[p] = squares
        mask = sum(qr_bit(q, p, squares) << j for j, q in enumerate(optional))
        right = qr_bit(-1, p, squares)
        for q in forced:
            if q != p:
                right ^= qr_bit(q, p, squares)
        require(mask == literal_masks[row_index], ('mask_mismatch', row_index, p))
        require(right == int(rhs_literal[row_index]), ('rhs_mismatch', row_index, p))
        masks.append(mask)
        rhs.append(right)
    mask_xor, rhs_xor = verify_contradiction(masks, rhs)

    controls = []
    controls.append(expect_failure('delete_final_row',
                                  lambda: verify_contradiction(masks[:-1], rhs[:-1])))
    flipped_rhs = rhs[:-1] + [rhs[-1] ^ 1]
    controls.append(expect_failure('flip_final_rhs_bit',
                                  lambda: verify_contradiction(masks, flipped_rhs)))
    controls.append(expect_failure('perturb_literal_mask',
                                  lambda: require((literal_masks[0] ^ 1) == masks[0],
                                                  'perturbed_mask_mismatch')))

    M = 1000000000000000
    upper_constants = {1411: 1999935866426304, 1412: 2000020691263017,
                       1413: 2000105429844494}
    exact_sums = {}
    running = Fraction(0)
    for index, p in enumerate(universe[:1413], 1):
        running += Fraction(1, p)
        if index in upper_constants:
            exact_sums[index] = running
    for k, expected in upper_constants.items():
        rounded = sum((M + p - 1) // p for p in universe[:k])
        require(rounded == expected, ('rounded_reciprocal_sum', k, rounded))
        require(Fraction(rounded - k, M) < exact_sums[k] <= Fraction(rounded, M),
                ('rounding_bracket', k))
    require(prod(universe[:10]) == 100280245065, 'ten_prime_denominator')
    require(prod(universe[:6]) == 255255, 'six_prime_denominator')
    tau = Fraction(2) - Fraction(4, 100280245065)
    escape_upper = Fraction(upper_constants[1411], M) + Fraction(1, 15593)
    omit_forced_upper = Fraction(upper_constants[1413], M) - Fraction(1, 9479)
    require(escape_upper < tau, 'universe_cutoff_inequality')
    require(omit_forced_upper < tau, 'forced_cutoff_inequality')
    composite_target = Fraction(2) - Fraction(4, 255255)
    composite_bound = exact_sums[1411] + Fraction(1, 11789 * 11789)
    composite_rounded_bound = Fraction(upper_constants[1411], M) + Fraction(1, 11789 * 11789)
    require(composite_bound <= composite_rounded_bound < composite_target,
            'composite_support_inequality')
    require(exact_sums[1411] < 2 < exact_sums[1412], 'reciprocal_crossing')

    P, Q = (1, 5), (2, 3)
    require(internally_coprime(P) and internally_coprime(Q)
            and reciprocal_sum(P) * reciprocal_sum(Q) == 1
            and not all(n > 1 for n in P + Q), 'allow_one_control')
    controls.append('allow_one_countermodel')
    P, Q = (2, 3), (2, 3, 5, 6)
    require(all(n > 1 for n in P + Q) and internally_coprime(P)
            and not internally_coprime(Q)
            and reciprocal_sum(P) * reciprocal_sum(Q) == 1, 'no_coprimality_control')
    controls.append('drop_internal_coprimality_countermodel')

    near = sorted([p for p in universe[:1412] if p != 11783] + [11801])
    require(len(near) == len(set(near)) == 1412
            and all(is_prime(p) and p % 2 == 1 for p in near), 'near_miss_support')
    near_sum = reciprocal_sum(near)
    D = prod(near)
    T = sum(D // p for p in near)
    require(near_sum > 2 and sum(near) % 8 == 6 and D % 8 == 7, 'near_miss_data')
    require(T % 8 == (2 * D - 4) % 8, 'near_miss_passes_mod8')
    require(T != 2 * D - 4 and T > 2 * D, 'near_miss_is_not_exact_solution')
    failed_selected = [p for p in selected
                       if (-(D // p)) % p not in squares_by_prime[p]]
    require(len(failed_selected) > 0, 'near_miss_evades_no_character_test')
    controls.append('mod8_near_miss_rejected_by_exact_and_character_checks')

    return dict(status='PASS', certificate_sha256=sha256(raw).hexdigest(),
                arithmetic='exact integers and fractions',
                primality_method='trial division',
                character_method='explicit nonzero square-residue sets',
                forced_count=len(forced), universe_count=len(universe),
                optional_count=len(optional), selected_row_count=len(selected),
                character_entries_checked=len(selected) * (len(optional) + len(forced)),
                xor_mask=mask_xor, xor_rhs=rhs_xor,
                rounded_upper_sums=upper_constants,
                exact_positive_cutoff_margins=dict(
                    universe=ratio_text(tau - escape_upper),
                    forced=ratio_text(tau - omit_forced_upper),
                    composite_using_rounded_upper=ratio_text(composite_target - composite_rounded_bound)),
                controls=controls,
                near_miss=dict(size=len(near), reciprocal_sum_gt_two=True,
                               sum_mod8=sum(near) % 8, product_mod8=D % 8,
                               cofactor_sum_mod8=T % 8,
                               failed_selected_rows=len(failed_selected),
                               first_failed_selected_prime=failed_selected[0]),
                not_claimed=['rank verification', 'Lean verification',
                             'the complete Erdos 307 lower-bound theorem'])


if __name__ == '__main__':
    require(len(sys.argv) <= 2, 'usage: independent_check.py [certificate.json]')
    certificate_path = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).with_name('certificate.json')
    print(json.dumps(main(certificate_path), indent=2, sort_keys=True))
