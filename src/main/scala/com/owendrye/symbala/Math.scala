package com.owendrye.symbala

import scala.annotation.tailrec

object Util:
    @tailrec
    def gcd(i: BigInt, j: BigInt): BigInt =
        if j.signum == 0 then i.abs
        else gcd(j, i % j)

    
case class Rational(num: BigInt, denom: BigInt):
    
    def isZero: Boolean    = num.signum == 0
    def isInteger: Boolean = denom == 1

    def +(that: Rational): Rational = 
        Rational(num * that.denom + that.num * denom, denom * that.denom)
    
    def -(that: Rational): Rational = 
        Rational(num * that.denom - that.num * denom, denom * that.denom)
    
    def *(that: Rational): Rational = 
        Rational(num * that.num, denom * that.denom)
    
    def /(that: Rational): Rational = 
        Rational(num * that.denom, denom * that.num)
    
    def ^(k: Int): Rational = 
        if k >= 0 then Rational(num.pow(k), denom.pow(k))
        else Rational(denom.pow(-k), num.pow(-k))

    def unary_- : Rational = Rational(-num, denom)
    
    def eval: Double = (BigDecimal(num) / BigDecimal(denom)).toDouble
    

object Rational:
    def apply(n: BigInt, d: BigInt): Rational =
        require(d != 0, "denominator must not be zero")
        val g = Util.gcd(n, d)
        val s = if d < 0 then -1 else 1
        new Rational(s * n / g, s * d / g)
    
    val Zero = Rational(0, 1)
    val One  = Rational(1, 1)
    val Two  = Rational(2, 1)
    val NegOne = Rational(-1, 1)

    def fromDouble(x: Double): Rational =
        require(!x.isNaN && !x.isInfinite, "cannot convert NaN/Infinity")
        val bd = BigDecimal(x.toString)
        val unscaled = BigInt(bd.bigDecimal.unscaledValue)
        if bd.scale >= 0 then Rational(unscaled, BigInt(10).pow(bd.scale))
        else Rational(unscaled * BigInt(10).pow(-bd.scale), 1)
