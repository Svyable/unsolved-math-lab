"""Independent finite controls for the critical smooth-sum argument.

These regressions are not a proof and certify no unbounded assertion. Windows
are independently enumerated by exponent pairs, subset sums by bit masks, and
small packings by an exhaustive subsequence oracle. Synthetic cases exercise
multiple bands with complete subset enumeration. An additional sparse-event
control at T=2**4096 exercises four actual arithmetic centers without any
subset enumeration; that control checks centers, not represented-sum counts.
"""
from itertools import combinations, product
import json
from math import isqrt


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


def window(p, t):
    """Construct one indexed term at each eligible binary valuation."""
    out = []
    x = 1
    while x < p * t:
        v = x
        while v < t:
            v *= p
        out.append(v)
        x *= 2
    return out


def exponent_window(p, t, closed=False):
    """Independent definition: enumerate all exponent pairs below the cap."""
    cap = p * t
    values = set()
    odd_power = 1
    while odd_power <= cap:
        value = odd_power
        while value <= cap:
            if t <= value and (value <= cap if closed else value < cap):
                values.add(value)
            value *= 2
        odd_power *= p
    return values


def fast_window(p, t):
    """Carry the odd-power multiplier across columns in linear space/time."""
    cap = p * t
    value = 1
    while value < t:
        value *= p
    binary = 1
    out = []
    while binary < cap:
        while value >= cap:
            require(value % p == 0, 'fast-window exact p division')
            value //= p
        require(t <= value < cap, 'fast-window actual bounds')
        out.append(value)
        binary *= 2
        value *= 2
    return out


def subset_sums(weights):
    """Recursion used only as a predictor, compared with masked enumeration."""
    out = [0]
    for weight in weights:
        out += [value + weight for value in out]
    return out


def masked_sums(weights):
    """Direct enumeration of all Boolean assignments, retaining multiplicity."""
    return [sum(weight for index, weight in enumerate(weights)
                if (mask >> index) & 1)
            for mask in range(1 << len(weights))]


def central_good(weights, h):
    total = sum(weights)
    return [value for value in masked_sums(weights)
            if (2 * value - total) ** 2 <= h]


def positive_good(weights, h):
    return [value for value in central_good(weights, h) if value > 0]


def greedy_indices(centers, gap):
    selected = [0]
    for index in range(1, len(centers)):
        if centers[index] >= centers[selected[-1]] + gap:
            selected.append(index)
    return tuple(selected)


def all_packs(centers, gap):
    """Exhaustive independent oracle for subsequences containing the first point."""
    packs = []
    for mask in range(1 << (len(centers) - 1)):
        indices = (0,) + tuple(index for index in range(1, len(centers))
                               if (mask >> (index - 1)) & 1)
        if all(centers[j] - centers[i] >= gap for i, j in combinations(indices, 2)):
            packs.append(indices)
    return packs


def band_values(center, radius):
    """Literal integer points in a doubled-coordinate band, no center rounding."""
    return [n for n in range(1, center + radius + 2)
            if center - radius <= 2 * n <= center + radius]


def actual_window_controls(counts):
    for p in (3, 5, 7, 9, 11):
        for t in range(1, 501):
            weights = window(p, t)
            actual = exponent_window(p, t)
            successor = exponent_window(p, t + 1)
            doubled = exponent_window(p, 2 * t)
            require(set(weights) == actual and len(weights) == len(actual),
                    (p, t, 'indexed/window correspondence'))
            require(fast_window(p, t) == weights,
                    (p, t, 'fast window against independent enumeration'))
            counts['fast_window_cross_checks'] += 1
            require(len(weights) == (p * t - 1).bit_length(),
                    (p, t, 'exact choice dimension'))
            require(all(value % (2 ** index) == 0 and
                        (value // (2 ** index)) % 2 == 1
                        for index, value in enumerate(weights)),
                    (p, t, 'distinct valuations'))
            require(max(actual) < p * min(actual), (p, t, 'strict ratio'))
            counts['actual_windows'] += 1

            new_binary = set()
            binary = 1
            while binary < p * (t + 1):
                if p * t <= binary:
                    new_binary.add(binary)
                binary *= 2
            replacement = ({p * t} if t in actual else set())
            expected = (actual - {t}) | replacement | new_binary
            require(successor == expected, (p, t, 'exact step identity'))
            require(len(new_binary) <= 1, (p, t, 'at most one new exponent'))
            step = sum(successor) - sum(actual)
            require(step == (p - 1) * t * (t in actual) + sum(new_binary),
                    (p, t, 'exact center increment'))
            require(0 <= step <= 2 * p * (t + 1), (p, t, 'center increment bound'))
            counts['actual_step_identities'] += 1

            evens = {2 * value for value in actual}
            odd_part = {value for value in doubled if value % 2}
            require(len(odd_part) == 1 and doubled == evens | odd_part,
                    (p, t, 'exact doubling identity'))
            require(not evens.intersection(odd_part), (p, t, 'doubling disjointness'))
            require(len(doubled) == len(actual) + 1, (p, t, 'doubling dimension'))
            require(sum(doubled) == 2 * sum(actual) + sum(odd_part),
                    (p, t, 'doubling center identity'))
            require(sum(doubled) - sum(actual) >= t * len(actual),
                    (p, t, 'actual endpoint span'))
            counts['actual_doubling_identities'] += 1

            if t <= 100:
                sums = masked_sums(weights)
                require(sorted(sums) == sorted(subset_sums(weights)),
                        (p, t, 'independent Boolean enumeration'))
                require(len(sums) == 1 << len(weights), (p, t, 'exact choice count'))
                require(len({value % (1 << len(weights)) for value in sums}) == len(sums),
                        (p, t, 'residue bijection'))
                counts['residue_bijections'] += 1
                counts['boolean_assignments_checked'] += len(sums)

        for T in (1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024):
            k = len(exponent_window(p, T))
            K = k + 1
            q = isqrt(K) + (isqrt(K) ** 2 != K)
            radius = 4 * p * T * q
            gap = 3 * radius
            jump = 4 * p * T
            weights_by_t = [sorted(exponent_window(p, t)) for t in range(T, 2 * T + 1)]
            centers = [sum(weights) for weights in weights_by_t]
            require(all(0 <= b - a <= jump for a, b in zip(centers, centers[1:])),
                    (p, T, 'actual bounded-step sequence'))
            indices = greedy_indices(centers, gap)
            require(centers[-1] - centers[0] <= len(indices) * (gap + jump),
                    (p, T, 'actual greedy count budget'))
            require(16 * p * q * len(indices) >= k, (p, T, 'actual packing count'))
            seen = set()
            for index in indices:
                weights = weights_by_t[index]
                sums = masked_sums(weights)
                energy = sum(weight * weight for weight in weights)
                moment = sum((2 * value - sum(weights)) ** 2 for value in sums)
                require(moment == len(sums) * energy, (p, T, index, 'actual second moment'))
                require(4 * energy <= radius * radius, (p, T, index, 'actual energy cap'))
                good = positive_good(weights, radius * radius)
                require(len(set(good)) == len(good), (p, T, index, 'within-band injectivity'))
                require(2 * len(good) >= 1 << k, (p, T, index, 'positive half'))
                require(all(value <= 2 * p * T * K for value in good),
                        (p, T, index, 'actual cap'))
                require(not seen.intersection(good), (p, T, index, 'actual disjoint bands'))
                seen.update(good)
            require(32 * q * len(seen) >= T * k, (p, T, 'finite lower bound control'))
            counts['actual_band_replays'] += 1
            counts['actual_replays_with_multiple_bands'] += len(indices) > 1


def giant_actual_center_control(counts):
    """Exact sparse jumps at giant T; deliberately never enumerate subsets."""
    p = 3
    T = 1 << 4096
    k = (p * T - 1).bit_length()
    K = k + 1
    q = isqrt(K) + (isqrt(K) ** 2 != K)
    require((k, q) == (4098, 65), 'giant exact dimension/radius scale')
    weights = fast_window(p, T)
    require(len(weights) == k, 'giant initial window dimension')
    initial = sum(weights)

    # On [T, 2T], each original term below 2T expires exactly once.
    # Its replacement p*w and the sole entering column 2**k exceed 2T.
    # Thus these are all center changes, including simultaneous events.
    events = {}
    for weight in weights:
        if weight < 2 * T:
            time = weight + 1
            events[time] = events.get(time, 0) + (p - 1) * weight
    new_column = 1 << k
    entry_time = new_column // p + 1
    require(p * T <= new_column < p * (2 * T), 'unique entering dyadic column')
    events[entry_time] = events.get(entry_time, 0) + new_column

    points = [(T, initial)]
    center = initial
    jump = 4 * p * T
    for time, increment in sorted(events.items()):
        require(T < time <= 2 * T and 0 < increment <= jump,
                'giant actual aggregated jump bound')
        center += increment
        points.append((time, center))
    if points[-1][0] != 2 * T:
        points.append((2 * T, center))

    endpoint_weights = fast_window(p, 2 * T)
    require(len(endpoint_weights) == K and sum(endpoint_weights) == center,
            'giant endpoint recomputation independent of event accumulation')
    require(center - initial >= T * k, 'giant actual endpoint span')
    centers = [value for _, value in points]
    radius = 4 * p * T * q
    gap = 3 * radius
    indices = greedy_indices(centers, gap)
    require(len(indices) >= 2, 'giant actual multiple-center coverage')
    require(all(centers[j] - centers[i] >= gap
                for i, j in combinations(indices, 2)),
            'giant actual selected pairwise separation')
    require(2 * radius < gap, 'giant strict band separation')
    require(center - initial <= len(indices) * (gap + jump),
            'giant actual greedy span budget')
    require(T * k <= 16 * p * T * q * len(indices),
            'giant actual finite packing budget')
    for index in indices:
        time, selected_center = points[index]
        selected_weights = fast_window(p, time)
        require(len(selected_weights) == (p * time - 1).bit_length(),
                'giant selected window exact dimension')
        require(sum(selected_weights) == selected_center,
                'giant selected actual window recomputation')

    counts['event_driven_actual_cases'] += 1
    counts['event_driven_actual_events'] += len(events)
    counts['event_driven_actual_selected_centers'] += len(indices)
    counts['event_driven_actual_window_recomputations'] += len(indices) + 1
    counts['event_driven_actual_multiband_cases'] += len(indices) > 1
    # This explicit zero prevents these center checks being reported as a
    # computational verification of the 2**4098 Boolean subset family.
    counts['event_driven_actual_subset_enumerations'] += 0


def moment_controls(counts):
    for length in range(6):
        for weights in product((-2, 0, 1, 3), repeat=length):
            sums = masked_sums(weights)
            energy = sum(weight * weight for weight in weights)
            require(sum((2 * value - sum(weights)) ** 2 for value in sums)
                    == len(sums) * energy, (weights, 'signed second moment'))
            h = max(1, 4 * energy)
            good = central_good(weights, h)
            require(3 * len(sums) <= 4 * len(good), (weights, 'three-quarters count'))
            counts['second_moment_cases'] += 1
            counts['three_quarters_cases'] += 1
            if length >= 2 and all(weight > 0 for weight in weights):
                positive = positive_good(weights, h)
                require(len(sums) <= 2 * len(positive), (weights, 'positive-half count'))
                counts['positive_half_cases'] += 1


def multiple_band_controls(counts):
    for increments in product((0, 1, 3), repeat=5):
        centers = [4]
        for increment in increments:
            centers.append(centers[-1] + increment)
        for gap in (3, 5, 9):
            indices = greedy_indices(centers, gap)
            oracle = all_packs(centers, gap)
            require(indices in oracle, (centers, gap, 'oracle admissibility'))
            require(len(indices) == max(map(len, oracle)),
                    (centers, gap, 'independent maximum packing'))
            require(centers[-1] - centers[0] <= len(indices) * (gap + 3),
                    (centers, gap, 'bounded-step budget'))
            radius = (gap - 1) // 2
            require(2 * radius < gap, (gap, 'strict band separation'))
            families = [band_values(centers[index], radius) for index in indices]
            require(all(families), (centers, gap, 'nonempty bands'))
            flattened = [value for family in families for value in family]
            union = set(flattened)
            require(len(union) == len(flattened), (centers, gap, 'independent band union'))
            M = 2 * min(map(len, families))
            require(len(indices) * M <= 2 * len(union), (centers, gap, 'union cardinality'))
            counts['generic_packing_cases'] += 1
            counts['oracle_subsequences_examined'] += 1 << (len(centers) - 1)
            counts['generic_band_union_cases'] += 1
            counts['generic_cases_with_multiple_bands'] += len(indices) > 1


def falsifiers(counts):
    closed = exponent_window(3, 1, closed=True)
    require(closed == {1, 2, 3} and sum({1, 2}) == sum({3}), 'closed-window actual collision')
    counts['falsifier_cases'] += 1
    require(window(2, 2) == [2, 2] and exponent_window(2, 2) == {2},
            'even-p exponent-to-element collision')
    counts['falsifier_cases'] += 1
    require(positive_good([1, 3], 1) == [] and 4 * (1 + 9) > 1,
            'dropping the energy hypothesis must fail')
    counts['falsifier_cases'] += 1
    require(positive_good([0, 0], 1) == [] and 4 * 0 <= 1,
            'dropping strict positive weights must fail')
    counts['falsifier_cases'] += 1
    touching = band_values(4, 2) + band_values(8, 2)
    require(len(set(touching)) < len(touching) and 8 - 4 == 2 * 2,
            'touching closed bands collision')
    counts['falsifier_cases'] += 1
    require(len(set([0, 0])) < len([0, 0]), 'within-band injectivity is independent')
    counts['falsifier_cases'] += 1
    require(100 > len(greedy_indices([0, 100], 6)) * (6 + 3),
            'dropping the adjacent-jump bound must fail')
    counts['falsifier_cases'] += 1

    separated = [band_values(4, 2), band_values(12, 2)]
    perturbed = [band_values(4, 2), band_values(8, 2)]
    require(list(map(len, separated)) == list(map(len, perturbed)) == [3, 3],
            'perturbation must preserve both marginal counts')
    union_a = set().union(*separated)
    union_b = set().union(*perturbed)
    require(len(union_a) == 6 and len(union_b) == 5, 'marginal counts do not certify union counts')
    require(12 - 4 >= 6 and 8 - 4 < 6 and 2 * 2 < 6,
            'perturbation changes only the relevant separation gate')
    counts['perturbation_pairs'] += 1


def main():
    names = ('actual_windows', 'actual_step_identities', 'actual_doubling_identities',
             'residue_bijections', 'boolean_assignments_checked', 'actual_band_replays',
             'actual_replays_with_multiple_bands', 'second_moment_cases', 'three_quarters_cases',
             'positive_half_cases', 'generic_packing_cases', 'oracle_subsequences_examined',
             'generic_band_union_cases', 'generic_cases_with_multiple_bands',
             'falsifier_cases', 'perturbation_pairs', 'fast_window_cross_checks',
             'event_driven_actual_cases', 'event_driven_actual_events',
             'event_driven_actual_selected_centers',
             'event_driven_actual_window_recomputations',
             'event_driven_actual_multiband_cases',
             'event_driven_actual_subset_enumerations')
    counts = dict.fromkeys(names, 0)
    actual_window_controls(counts)
    giant_actual_center_control(counts)
    moment_controls(counts)
    multiple_band_controls(counts)
    falsifiers(counts)
    require(counts['generic_cases_with_multiple_bands'] > 0, 'multiple-band coverage is mandatory')
    print('PASS (finite regression only): ' + json.dumps(counts, sort_keys=True))


if __name__ == '__main__':
    main()
