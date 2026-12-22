"""Independent exhaustive checks. Run python -B test_envelope.py."""

import unittest
from fractions import Fraction as F
from itertools import product

if __package__:
    from .envelope import binary_envelope, envelope, quantized_matrix, quotient
else:
    from envelope import binary_envelope, envelope, quantized_matrix, quotient


def line(points):
    return [[abs(x - y) for y in points] for x in points]


def cases():
    # All labelled three-state pseudometrics at these six edge lengths.
    for a, b, c in product(range(6), repeat=3):
        if 2 * max(a, b, c) <= a + b + c:
            d = [[0, a, b], [a, 0, c], [b, c, 0]]
            for m in range(5):
                yield d, F(3, 2), m
    for points in ([0], [0, F(5, 11)], [0, F(1, 7), F(1, 7), F(6, 5)],
                   [0, F(5, 6), F(9, 7), F(28, 13)]):
        for m in range(5):
            yield line(points), F(2, 3), m


def twice_error(d, step, task):
    # Diagonal gives zero even if all off-diagonal excesses are negative.
    return max(step * abs(x - y) - d[i][j]
               for i, x in enumerate(task) for j, y in enumerate(task))


class TestEnvelope(unittest.TestCase):
    def test_exhaustive(self):
        count = total = checks = 0
        for d, step, m in cases():
            n = len(d)
            tasks = [(b, twice_error(d, step, b))
                     for b in product(range(m + 1), repeat=n)]
            expected = [[max(step * abs(b[i] - b[j]) - a for b, a in tasks)
                         for j in range(n)] for i in range(n)]
            e = envelope(d, step, m)
            self.assertEqual(e, expected, (d, step, m))
            self.assertTrue(all(isinstance(x, F) for row in e for x in row))
            for i, j, k in product(range(n), repeat=3):
                self.assertLessEqual(e[i][j], e[i][k] + e[k][j])
            for b, a in tasks:
                self.assertEqual(twice_error(e, step, b), a)
            if m == 1:
                self.assertEqual(binary_envelope(d, step), expected)
            for t in (0, step / 6, step / 3, step / 2, step):
                q = quantized_matrix(d, step, m, t)
                feasible = [b for b, a in tasks if a <= 2 * t]
                q_expected = [[max(abs(b[i] - b[j]) for b in feasible)
                               for j in range(n)] for i in range(n)]
                self.assertEqual(q, q_expected, (d, step, m, t))
                if 2 * t < step:
                    r = quotient(d, step, m, t)
                    self.assertEqual(r, [[step * x for x in row] for row in q])
                    for b, a in tasks:
                        self.assertEqual(twice_error(r, step, b) <= 2*t, a <= 2*t)
                        checks += 1
            total += len(tasks)
            count += 1
        print(f"{count} grid cases, {total} tasks, {count * 5} Q matrices, "
              f"{checks} quotient decisions")

    def test_binary_and_boundary(self):
        d = line([0, 2, 5])
        self.assertEqual(binary_envelope(d, 4)[0][2], 3)
        # Strict inequality in the sublevel component criterion.
        self.assertEqual(quotient(d, 4, 2, F(1, 2))[0][2], 4)
        self.assertEqual(quotient(d, 4, 2, F(1, 2) - F(1, 10**90))[0][2], 0)
        # No loop over all m levels.
        self.assertEqual(envelope(d, '1/3', 10**80), d)

    def test_invalid_inputs(self):
        for d in ([], [[1]], [[0, 1]], [[0, 1], [0, 0]], [[0, -1], [-1, 0]],
                  [[0, 1, 3], [1, 0, 1], [3, 1, 0]]):
            with self.assertRaises(ValueError):
                envelope(d, 1, 2)
        for delta, m in [(0, 2), (1, -1)]:
            with self.assertRaises(ValueError):
                envelope([[0]], delta, m)
        with self.assertRaises(TypeError):
            envelope([[0]], 0.1, 2)
        with self.assertRaises(ValueError):
            quotient([[0]], 1, 2, F(1, 2))
        with self.assertRaises(ValueError):
            quantized_matrix([[0]], 1, 2, -1)


if __name__ == '__main__':
    unittest.main()
