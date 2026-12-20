package com.owendrye.symbala

package com.owendrye.symbala

class RationalSuite extends munit.FunSuite:

    private def r(n: Int, d: Int = 1): Rational = Rational(n, d)

    // ---------------------------------------------------------------- gcd

    test("gcd of ordinary numbers") {
        assertEquals(Util.gcd(12, 18), BigInt(6))
        assertEquals(Util.gcd(17, 5), BigInt(1))
    }

    test("gcd with zero returns the other argument") {
        assertEquals(Util.gcd(5, 0), BigInt(5))
        assertEquals(Util.gcd(0, 5), BigInt(5))
        assertEquals(Util.gcd(0, 0), BigInt(0))
    }

    test("gcd is never negative") {
        assertEquals(Util.gcd(-12, 18), BigInt(6))
        assertEquals(Util.gcd(12, -18), BigInt(6))
        assertEquals(Util.gcd(-12, -18), BigInt(6))
    }

    // ------------------------------------------------------ normalization

    test("lowest terms") {
        assertEquals(r(2, 4), r(1, 2))
        assertEquals(r(6, 3), r(2, 1))
        assertEquals(r(-10, -4), r(5, 2))
    }

    test("denominator is always positive") {
        assertEquals(r(1, -2), r(-1, 2))
        assertEquals(r(1, -2).denom, BigInt(2))
        assertEquals(r(-3, -6), r(1, 2))
    }

    test("zero has a single representation") {
        assertEquals(r(0, 5), r(0, 1))
        assertEquals(r(0, -7), Rational.Zero)
    }

    test("zero denominator is rejected") {
        intercept[IllegalArgumentException](Rational(1, 0))
        intercept[IllegalArgumentException](Rational(0, 0))
    }

    test("constants") {
        assertEquals(Rational.Zero, r(0))
        assertEquals(Rational.One, r(1))
        assertEquals(Rational.Two, r(2))
        assertEquals(Rational.NegOne, r(-1))
    }

    // ------------------------------------------------------------ queries

    test("isZero") {
        assert(r(0).isZero)
        assert(!r(1, 3).isZero)
        assert(!r(-1, 3).isZero)
    }

    test("isInteger") {
        assert(r(4, 2).isInteger)
        assert(r(0).isInteger)
        assert(!r(1, 2).isInteger)
    }

    // --------------------------------------------------------- arithmetic

    test("addition") {
        assertEquals(r(1, 2) + r(1, 3), r(5, 6))
        assertEquals(r(1, 3) + r(1, 6), r(1, 2))
        assertEquals(r(1, 2) + r(-1, 2), Rational.Zero)
    }

    test("subtraction") {
        assertEquals(r(1, 2) - r(1, 3), r(1, 6))
        assertEquals(r(1, 3) - r(1, 2), r(-1, 6))
        assertEquals(r(3, 4) - r(3, 4), Rational.Zero)
    }

    test("multiplication") {
        assertEquals(r(2, 3) * r(3, 4), r(1, 2))
        assertEquals(r(-2, 3) * r(3, 4), r(-1, 2))
        assertEquals(r(5, 7) * Rational.Zero, Rational.Zero)
    }

    test("division") {
        assertEquals(r(1, 2) / r(1, 3), r(3, 2))
        assertEquals(r(1, 2) / r(-1, 4), r(-2, 1))
        assertEquals(Rational.Zero / r(5, 3), Rational.Zero)
    }

    test("division by zero throws") {
        intercept[IllegalArgumentException](r(1, 2) / Rational.Zero)
    }

    test("negation") {
        assertEquals(-r(1, 2), r(-1, 2))
        assertEquals(-r(-1, 2), r(1, 2))
        assertEquals(-Rational.Zero, Rational.Zero)
    }

    test("powers with positive, zero and negative exponents") {
        assertEquals(r(2, 3) ^ 3, r(8, 27))
        assertEquals(r(2, 3) ^ 0, Rational.One)
        assertEquals(r(2, 3) ^ -2, r(9, 4))
        assertEquals(r(-2, 1) ^ 3, r(-8, 1))
        assertEquals(r(-2, 1) ^ -3, r(-1, 8))
    }

    test("zero to a negative power throws") {
        intercept[IllegalArgumentException](Rational.Zero ^ -1)
    }

    test("big numbers do not overflow") {
        assertEquals(r(2) ^ 100, Rational(BigInt(2).pow(100), 1))
        val harmonic10 = (1 to 10).map(i => r(1, i)).reduce(_ + _)
        assertEquals(harmonic10, r(7381, 2520))
    }

    // --------------------------------------------------------------- eval

    test("eval") {
        assertEqualsDouble(r(1, 2).eval, 0.5, 1e-12)
        assertEqualsDouble(r(1, 3).eval, 1.0 / 3.0, 1e-12)
        assertEqualsDouble(r(-7, 4).eval, -1.75, 1e-12)
        assertEqualsDouble(Rational.Zero.eval, 0.0, 0.0)
    }

    test("eval of a huge fraction does not become NaN") {
        val big = BigInt(10).pow(400)
        val value = Rational(big + 1, big).eval
        assert(!value.isNaN)
        assertEqualsDouble(value, 1.0, 1e-12)
    }

    // ---------------------------------------------------------- fromDouble

    test("fromDouble reads the decimal as written") {
        assertEquals(Rational.fromDouble(0.25), r(1, 4))
        assertEquals(Rational.fromDouble(0.1), r(1, 10))
        assertEquals(Rational.fromDouble(-2.5), r(-5, 2))
    }

    test("fromDouble on whole numbers") {
        assertEquals(Rational.fromDouble(3.0), r(3))
        assertEquals(Rational.fromDouble(0.0), Rational.Zero)
    }

    test("fromDouble on scientific notation") {
        assertEquals(Rational.fromDouble(1.0e10), Rational(BigInt(10).pow(10), 1))
        assertEquals(Rational.fromDouble(1.5e-3), r(3, 2000))
    }

    test("fromDouble rejects NaN and infinity") {
        intercept[IllegalArgumentException](Rational.fromDouble(Double.NaN))
        intercept[IllegalArgumentException](Rational.fromDouble(Double.PositiveInfinity))
        intercept[IllegalArgumentException](Rational.fromDouble(Double.NegativeInfinity))
    }

    // ----------------------------------------------------- algebraic laws

    private val numerators   = List(-3, -2, -1, 0, 1, 2, 3)
    private val denominators = List(-3, -1, 1, 2, 5)
    private val samples: List[Rational] =
        for n <- numerators; d <- denominators yield r(n, d)

    test("every sample is normalized") {
        for q <- samples do
            assert(q.denom.signum > 0, s"denominator not positive: $q")
            assertEquals(q.num.gcd(q.denom), BigInt(1), s"not in lowest terms: $q")
    }

    test("addition and multiplication commute") {
        for a <- samples; b <- samples do
            assertEquals(a + b, b + a)
            assertEquals(a * b, b * a)
    }

    test("addition and subtraction are inverses") {
        for a <- samples; b <- samples do
            assertEquals((a + b) - b, a)
    }

    test("multiplication and division are inverses") {
        for a <- samples; b <- samples if !b.isZero do
            assertEquals((a * b) / b, a)
    }

    test("multiplication distributes over addition") {
        for a <- samples.take(12); b <- samples.take(12); c <- samples.take(12) do
            assertEquals(a * (b + c), a * b + a * c)
    }

    test("double negation and additive inverse") {
        for a <- samples do
            assertEquals(-(-a), a)
            assertEquals(a + (-a), Rational.Zero)
    }

    test("eval agrees with Double arithmetic") {
        for a <- samples; b <- samples do
            assertEqualsDouble((a + b).eval, a.eval + b.eval, 1e-12)
            assertEqualsDouble((a * b).eval, a.eval * b.eval, 1e-12)
}
