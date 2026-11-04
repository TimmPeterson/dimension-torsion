"""Exact checks of the proposed integral prime-degree Lie lift.

This script is independent development evidence, not part of the Lean proof.
"""

from collections import defaultdict
from itertools import permutations
from math import comb, factorial


def bracket(poly, letter):
    result = defaultdict(int)
    for word, coefficient in poly.items():
        result[word + (letter,)] += coefficient
        result[(letter,) + word] -= coefficient
    return {w: c for w, c in result.items() if c}


def left_normed(word):
    result = {(word[0],): 1}
    for letter in word[1:]:
        result = bracket(result, letter)
    return result


def add_to(target, source, scalar=1):
    for word, coefficient in source.items():
        target[word] += scalar * coefficient


def audit(p):
    letters = tuple(range(p))
    fa, fb, phi = (defaultdict(int) for _ in range(3))
    for tail in permutations(letters[1:]):
        word = (0,) + tail
        expansion = left_normed(word)
        add_to(fa, expansion)
        k = word.index(1)
        numerator = 1 - (-1) ** k * comb(p - 1, k)
        assert numerator % p == 0
        add_to(phi, expansion, numerator // p)
    for tail in permutations(tuple(x for x in letters if x != 1)):
        add_to(fb, left_normed((1,) + tail))

    distinguished_coefficients = defaultdict(int)
    for word in permutations(letters):
        k = word.index(0)
        assert fa[word] == (-1) ** k * comb(p - 1, k)
        assert (fa[word] - 1) % p == 0
        assert (fb[word] - 1) % p == 0
        assert p * phi[word] == fa[word] - fb[word]
        distinguished_coefficients[word[0]] += phi[word]
    expected = {0: factorial(p - 2), 1: -factorial(p - 2)}
    assert all(distinguished_coefficients[i] == expected.get(i, 0) for i in letters)
    print(f"p={p}: integral lift and metabelian projection verified ({factorial(p)} words)")


if __name__ == "__main__":
    for prime in (2, 3, 5, 7):
        audit(prime)
