"""Rational enclosure of the honeycomb monomer-dimer entropy per vertex."""

import json
from fractions import Fraction
from functools import lru_cache

ORDER = 34
NODE_SCALE = 2**21
# Rational interpolation points. Their construction affects tightness only.
NODES = {
    0: (
        132_931, 512_591, 1_133_971, 1_976_025, 3_017_331, 4_211_257,
        5_586_911, 6_971_717, 8_389_369, 9_815_571, 11_196_631, 12_484_465,
        13_635_881, 14_613_801, 15_387_225, 15_931_737, 16_230_317,
    ),
    8: (
        37_059, 296_477, 803_163, 1_546_077, 2_507_187, 3_626_105,
        4_917_965, 6_342_523, 7_751_253, 9_193_063, 10_616_343, 11_968_407,
        13_203_203, 14_279_549, 15_161_565, 15_816_459, 16_205_839,
    ),
}


def return_series(child_sums):
    """Root returns, from the sum of the return series of its children."""
    result = [1]
    for j in range(len(child_sums)):
        result.append(sum(child_sums[i] * result[j-i] for i in range(j+1)))
    return tuple(result)


def honeycomb_moments(order):
    """Count walks of lengths 0, 2, ..., 2*order returning to the path-tree root."""
    stride = 2 * order + 5
    centre = (order + 2) * stride + order + 2
    origin_bit = 1 << centre
    steps = ((1, -1, stride), (1, -1, -stride))
    directions = [tuple((d, 1 << (centre+d)) for d in ds) for ds in steps]

    # Only sites reachable within the remaining descent can obstruct a path.
    balls = []
    for parity in (0, 1):
        reached = {0}
        frontier = {0}
        masks = [origin_bit]
        for distance in range(order):
            ds = steps[(parity + distance) % 2]
            frontier = {u + d for u in frontier for d in ds} - reached
            reached.update(frontier)
            masks.append(sum(1 << (centre + u) for u in reached))
        balls.append(masks)

    def visit(remaining, occupied):
        if remaining == 0:
            return (1,)
        parity = (order - remaining) % 2
        ball = balls[1-parity][remaining-1]
        sums = [0] * remaining
        descend = visit_cached if remaining <= 15 else visit
        for step, neighbour_bit in directions[parity]:
            if occupied & neighbour_bit:
                continue
            shifted = occupied >> step if step > 0 else occupied << -step
            child = descend(remaining-1, (shifted & ball) | origin_bit)
            for i, count in enumerate(child):
                sums[i] += count
        return return_series(sums)

    visit_cached = lru_cache(maxsize=140_000)(visit)

    # Fix the first edge upward and the next edge to the right. Rotation at
    # the root and reflection across the first edge recover all six choices.
    occupied = origin_bit | (origin_bit >> 1) | (origin_bit >> (stride+1))
    representative = visit(order-2, occupied)
    first = return_series([2 * c for c in representative])
    root = return_series([3 * c for c in first])
    visit_cached.cache_clear()
    return root


def times_linear(poly, root):
    """Coefficients of (v-root)*poly(v), in ascending order."""
    result = [-root * c for c in poly] + [0]
    for i, c in enumerate(poly):
        result[i+1] += c
    return result


def divide_linear(poly, root):
    quotient = [0] * (len(poly)-1)
    carry = poly[-1]
    for i in range(len(quotient)-1, -1, -1):
        quotient[i] = carry
        carry = poly[i] + root * carry
    assert carry == 0
    return quotient


def evaluate(poly, point):
    value = 0
    for coefficient in reversed(poly):
        value = value * point + coefficient
    return value


def log_small(x):
    """Enclose log(x) for 1 <= x <= 2 by its rational atanh series."""
    assert 1 <= x <= 2
    v = (x-1) / (x+1)
    ratio = v*v
    power = v
    lower = Fraction(0)
    for j in range(32):
        lower += 2 * power / (2*j + 1)
        power *= ratio
    return lower, lower + 2 * power / (65 * (1-ratio))


def log_interval(x):
    exponent = 0
    while x > 2:
        x /= 2
        exponent += 1
    lo, hi = log_small(x)
    log2_lo, log2_hi = log_small(Fraction(2))
    return lo + exponent * log2_lo, hi + exponent * log2_hi


def directed_entropy(moments, endpoint, nodes):
    """Integrate the one-sided Hermite interpolant at these integer-scaled nodes."""
    scale = NODE_SCALE
    end = endpoint * scale
    assert len(set(nodes)) == len(nodes) == ORDER//2
    assert all(0 < node < 8 * scale for node in nodes)
    scaled_moments = [m * scale**k for k, m in enumerate(moments)]

    def integral(poly):
        return sum(c * scaled_moments[k] for k, c in enumerate(poly))

    product = [-end, 1]
    for node in nodes:
        product = times_linear(times_linear(product, node), node)

    basis = divide_linear(product, end)
    end_weight = Fraction(integral(basis), evaluate(basis, end))
    log_weights = [(end_weight, log_interval(Fraction(1 + endpoint)))]
    derivative_terms = Fraction(0)
    for node in nodes:
        once = divide_linear(product, node)
        twice = divide_linear(once, node)
        normaliser = evaluate(twice, node)
        slope = evaluate([i * twice[i] for i in range(1, len(twice))], node)
        derivative_weight = Fraction(integral(once), normaliser)
        value_weight = Fraction(integral(twice), normaliser) - derivative_weight * Fraction(slope, normaliser)
        log_weights.append((value_weight, log_interval(1 + Fraction(node, scale))))
        derivative_terms += derivative_weight / (scale + node)

    assert sum(weight for weight, _ in log_weights) == 1
    bound = derivative_terms
    for weight, (lo, hi) in log_weights:
        if endpoint == 0:
            bound += min(weight * lo, weight * hi)
        else:
            bound += max(weight * lo, weight * hi)
    return bound / 2


def main():
    moments = honeycomb_moments(ORDER)
    # Check against independent counts published on p. 15 of arXiv:1405.6740.
    assert moments[:5] == (1, 3, 15, 87, 543)
    assert moments[24] == 81898043907874542705
    lower = directed_entropy(moments, 0, NODES[0])
    upper = directed_entropy(moments, 8, NODES[8])
    assert 0 < lower <= upper < 1
    digits = 17
    precision = 10**digits
    lo = (lower * precision).__floor__()
    hi = (upper * precision).__ceil__()
    assert 0 < lo <= hi < precision
    print(json.dumps({"interval": [f"0.{lo:0{digits}d}", f"0.{hi:0{digits}d}"]}))


if __name__ == "__main__":
    main()
