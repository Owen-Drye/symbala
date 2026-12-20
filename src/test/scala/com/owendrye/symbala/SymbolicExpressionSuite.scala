package com.owendrye.symbala

import SymbolicExpression.*

class SymbolicExpressionSuite extends munit.FunSuite:

    // Enum case `apply` is widened to SymbolicExpression, but `d` and `eval`
    // want the narrower `Sym` type, so build symbols through this helper.
    private def sym(name: String): Sym = Sym(name).asInstanceOf[Sym]

    private def n(i: Int): SymbolicExpression = Num(Rational(i, 1))
    private def q(a: Int, b: Int): SymbolicExpression = Num(Rational(a, b))

    private val x = sym("x")
    private val y = sym("y")

    private def ev(e: SymbolicExpression, binds: (Sym, Double)*): Double =
        e.eval(using binds.toMap)

    private val Tol = 1e-9

    // ---------------------------------------------------------- operators

    test("infix operators build the matching nodes") {
        assertEquals(x + n(1), Add(x, n(1)))
        assertEquals(x - n(1), Sub(x, n(1)))
        assertEquals(x * n(2), Mul(x, n(2)))
        assertEquals(x / n(2), Div(x, n(2)))
        assertEquals(x ^ n(2), Pow(x, n(2)))
    }

    test("named and prefix operators build the matching nodes") {
        assertEquals(x.exp, Exp(x))
        assertEquals(x.log, Log(x))
        assertEquals(x.sin, Sin(x))
        assertEquals(x.cos, Cos(x))
        assertEquals(-x, Neg(x))
        assertEquals(-(-x), Neg(Neg(x)))
    }

    test("operators nest") {
        assertEquals((x + y) * n(2), Mul(Add(x, y), n(2)))
    }

    // --------------------------------------------------------------- eval

    test("eval of constants and symbols") {
        assertEqualsDouble(ev(n(7)), 7.0, Tol)
        assertEqualsDouble(ev(q(1, 4)), 0.25, Tol)
        assertEqualsDouble(ev(x, x -> 3.5), 3.5, Tol)
    }

    test("eval of arithmetic") {
        val e = (x + y) * n(2) - x / n(4)
        // (2 + 3) * 2 - 2/4 = 9.5
        assertEqualsDouble(ev(e, x -> 2.0, y -> 3.0), 9.5, Tol)
    }

    test("eval of functions") {
        assertEqualsDouble(ev(x.sin, x -> 1.0), math.sin(1.0), Tol)
        assertEqualsDouble(ev(x.cos, x -> 1.0), math.cos(1.0), Tol)
        assertEqualsDouble(ev(x.exp, x -> 1.0), math.E, Tol)
        assertEqualsDouble(ev(x.log, x -> math.E), 1.0, Tol)
        assertEqualsDouble(ev(x ^ n(3), x -> 2.0), 8.0, Tol)
        assertEqualsDouble(ev(-x, x -> 2.0), -2.0, Tol)
    }

    test("eval with a missing symbol throws") {
        intercept[IllegalArgumentException](ev(x + y, x -> 1.0))
    }

    test("eval follows Double semantics for division by zero") {
        assert(ev(n(1) / n(0)).isInfinite)
    }

    // --------------------------------------------------------- derivative

    test("derivative of constants and symbols") {
        assertEquals(n(5).d(x), n(0))
        assertEquals(x.d(x), n(1))
        assertEquals(y.d(x), n(0))
    }

    test("derivative is linear in the obvious cases") {
        assertEqualsDouble(ev((x + y).d(x), x -> 2.0, y -> 3.0), 1.0, Tol)
        assertEqualsDouble(ev((x - y).d(y), x -> 2.0, y -> 3.0), -1.0, Tol)
        assertEqualsDouble(ev((x * y).d(x), x -> 2.0, y -> 3.0), 3.0, Tol)
        assertEqualsDouble(ev((x * y).d(y), x -> 2.0, y -> 3.0), 2.0, Tol)
    }

    private def numericDerivative(e: SymbolicExpression, at: Double): Double =
        val h = 1e-6
        (ev(e, x -> (at + h)) - ev(e, x -> (at - h))) / (2 * h)

    private val derivativeCases: List[(String, SymbolicExpression)] = List(
        "x*x"           -> (x * x),
        "x + x*x"       -> (x + x * x),
        "sin x"         -> x.sin,
        "cos x"         -> x.cos,
        "exp x"         -> x.exp,
        "log x"         -> x.log,
        "-x"            -> (-x),
        "x/(x+1)"       -> (x / (x + n(1))),
        "x^3"           -> (x ^ n(3)),
        "x^x"           -> (x ^ x),
        "2^x"           -> (n(2) ^ x),
        "sin(x*x)"      -> (x * x).sin,
        "exp(-x)"       -> (-x).exp,
        "log(x)*cos(x)" -> (x.log * x.cos),
        "sin x / x"     -> (x.sin / x)
    )

    // Compares the symbolic derivative against a central finite difference.
    for (name, e) <- derivativeCases; at <- List(0.7, 1.3, 2.1) do
        test(s"d/dx of $name at x=$at matches a finite difference") {
            assertEqualsDouble(ev(e.d(x), x -> at), numericDerivative(e, at), 1e-5)
        }

    // ----------------------------------------------------------- simplify

    test("leaves atoms alone") {
        assertEquals(x.simplify, x)
        assertEquals(n(3).simplify, n(3))
    }

    test("constant folding is exact") {
        assertEquals((n(2) + n(3)).simplify, n(5))
        assertEquals((n(2) - n(5)).simplify, n(-3))
        assertEquals((n(4) * q(1, 2)).simplify, n(2))
        assertEquals((n(6) / n(4)).simplify, q(3, 2))
        assertEquals((q(1, 3) + q(1, 6)).simplify, q(1, 2))
        assertEquals((-n(4)).simplify, n(-4))
    }

    test("constant folding of nested expressions") {
        assertEquals(((n(2) * n(3)) + n(4)).simplify, n(10))
    }

    test("integer powers fold, within the size cap") {
        assertEquals((n(2) ^ n(10)).simplify, n(1024))
        assertEquals((n(2) ^ n(-2)).simplify, q(1, 4))
        assertEquals((n(2) ^ n(1000)).simplify, Num(Rational(BigInt(2).pow(1000), 1)))
        assertEquals((n(2) ^ n(1001)).simplify, n(2) ^ n(1001))
    }

    test("things with no exact rational value stay symbolic") {
        assertEquals(n(1).sin.simplify, n(1).sin)
        assertEquals((n(2) ^ q(1, 2)).simplify, n(2) ^ q(1, 2))
        assertEquals(n(-1).log.simplify, n(-1).log)
    }

    test("division by a zero constant is not folded") {
        assertEquals((n(2) / n(0)).simplify, n(2) / n(0))
    }

    test("zero to a negative power is not folded") {
        assertEquals((n(0) ^ n(-2)).simplify, n(0) ^ n(-2))
    }

    test("exact special values") {
        assertEquals(n(0).exp.simplify, n(1))
        assertEquals(n(1).log.simplify, n(0))
        assertEquals(n(0).sin.simplify, n(0))
        assertEquals(n(0).cos.simplify, n(1))
    }

    test("additive identities") {
        assertEquals((x + n(0)).simplify, x)
        assertEquals((n(0) + x).simplify, x)
        assertEquals((x - n(0)).simplify, x)
        assertEquals((n(0) - x).simplify, -x)
    }

    test("multiplicative identities") {
        assertEquals((x * n(1)).simplify, x)
        assertEquals((n(1) * x).simplify, x)
        assertEquals((x * n(0)).simplify, n(0))
        assertEquals((n(0) * x).simplify, n(0))
        assertEquals((x / n(1)).simplify, x)
        assertEquals((n(0) / x).simplify, n(0))
        assertEquals((n(1) / x).simplify, x ^ n(-1))
    }

    test("power identities") {
        assertEquals((x ^ n(1)).simplify, x)
        assertEquals((x ^ n(0)).simplify, n(1))
    }

    test("double negation") {
        assertEquals((-(-x)).simplify, x)
    }

    test("equal operands") {
        assertEquals((x - x).simplify, n(0))
        assertEquals((x + x).simplify, n(2) * x)
        assertEquals((x * x).simplify, x ^ n(2))
    }

    test("common factor on the left is factored out") {
        assertEquals((x * n(2) + x * n(3)).simplify, x * n(5))
        assertEquals((x * n(5) - x * n(2)).simplify, x * n(3))
    }
    test("trigonometric identities") {
        val sin2 = x.sin ^ n(2)
        val cos2 = x.cos ^ n(2)
        assertEquals((sin2 + cos2).simplify, n(1))
        assertEquals((n(1) - sin2).simplify, cos2)
        assertEquals((n(1) - cos2).simplify, sin2)
    }

    // Needs the mirrored rule  Add(Pow(Cos(a), 2), Pow(Sin(b), 2)) if a == b.
    // This test fails until that rule is added.
    test("cos^2 + sin^2 (mirrored operand order)") {
        assertEquals(((x.cos ^ n(2)) + (x.sin ^ n(2))).simplify, n(1))
    }

    test("exp and log cancel") {
        assertEquals(x.log.exp.simplify, x)
        assertEquals(x.exp.log.simplify, x)
    }

    test("derivative followed by simplify") {
        assertEquals((x * x).d(x).simplify, n(2) * x)
        assertEquals(n(5).d(x).simplify, n(0))
        assertEquals(x.d(x).simplify, n(1))
    }

    // ------------------------------------------------- simplify, in general

    private val simplifyCases: List[(String, SymbolicExpression)] = List(
        "x*2 + x*3"         -> (x * n(2) + x * n(3)),
        "(x+0)*1"           -> ((x + n(0)) * n(1)),
        "sin^2 + cos^2"     -> ((x.sin ^ n(2)) + (x.cos ^ n(2))),
        "1 - sin^2"         -> (n(1) - (x.sin ^ n(2))),
        "exp(log x)"        -> x.log.exp,
        "x / 1"             -> (x / n(1)),
        "x*y - x*y"         -> (x * y - x * y),
        "(2*3 + x) * 1"     -> ((n(2) * n(3) + x) * n(1)),
        "d(x*x*x)"          -> (x * x * x).d(x),
        "d(sin x * exp x)"  -> (x.sin * x.exp).d(x),
        "d(x / (x+1))"      -> (x / (x + n(1))).d(x)
    )

    for (name, e) <- simplifyCases do
        test(s"simplify is idempotent: $name") {
            val once = e.simplify
            assertEquals(once.simplify, once)
        }

        test(s"simplify preserves the value: $name") {
            val point = Seq(x -> 1.7, y -> 0.6)
            assertEqualsDouble(ev(e.simplify, point*), ev(e, point*), Tol)
        }
