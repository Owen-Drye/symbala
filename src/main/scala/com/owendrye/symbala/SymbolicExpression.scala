package com.owendrye.symbala

/**
  * A symbolic expression representing mathematical expressions.
  */
enum SymbolicExpression:
    case Num(value: Rational)
    case Sym(name: String)
    case Add(e1: SymbolicExpression, e2: SymbolicExpression)
    case Sub(e1: SymbolicExpression, e2: SymbolicExpression)
    case Mul(e1: SymbolicExpression, e2: SymbolicExpression)
    case Div(e1: SymbolicExpression, e2: SymbolicExpression)
    case Pow(e1: SymbolicExpression, e2: SymbolicExpression)
    case Exp(e1: SymbolicExpression)
    case Log(e1: SymbolicExpression)
    case Cos(e1: SymbolicExpression)
    case Sin(e1: SymbolicExpression)
    case Neg(e1: SymbolicExpression)
    
import SymbolicExpression.*
import com.owendrye.symbala.Rational.*
/**
  * Extension methods for SymbolicExpression to provide differentiation, evaluation, simplification, and arithmetic operations.
  */
extension (expr: SymbolicExpression)
    def d(sym: Sym): SymbolicExpression = 
        expr match
            case Num(i: Rational) => Num(Zero)
            case Sym(name)        => if name == sym.name then Num(One) else Num(Zero)
            case Add(e1, e2)      => Add(e1.d(sym), e2.d(sym))
            case Sub(e1, e2)      => Sub(e1.d(sym), e2.d(sym))
            case Mul(e1, e2)      => Add(Mul(e1.d(sym), e2), Mul(e1, e2.d(sym)))
            case Div(e1, e2)      => Div(Sub(Mul(e1.d(sym), e2), Mul(e2.d(sym), e1)), Pow(e2, Num(Two)))
            case Pow(e1, Num(n))  => Mul(Mul(Num(n), Pow(e1, Num(n - One))), e1.d(sym))
            case Pow(e1, e2)      => Mul(Pow(e1, e2), Add(Mul(e2.d(sym), Log(e1)), Div(Mul(e2, e1.d(sym)), e1)))
            case Exp(e1)          => Mul(e1.d(sym), Exp(e1))
            case Log(e1)          => Div(e1.d(sym), e1)
            case Cos(e1)          => Mul(Neg(Sin(e1)), e1.d(sym))
            case Sin(e1)          => Mul(Cos(e1), e1.d(sym))
            case Neg(e1)          => Neg(e1.d(sym))
    
    def eval(using symbols: Map[Sym, Double]): Double = 
        expr match
            case Num(value) => value.eval
            case s: Sym => symbols.getOrElse(s, throw IllegalArgumentException(s"Missing value for symbol $s"))
            case Add(e1, e2) => e1.eval + e2.eval
            case Sub(e1, e2) => e1.eval - e2.eval
            case Mul(e1, e2) => e1.eval * e2.eval
            case Div(e1, e2) => e1.eval / e2.eval
            case Pow(e1, e2) => math.pow(e1.eval, e2.eval)
            case Exp(e1)     => math.exp(e1.eval)
            case Log(e1)     => math.log(e1.eval)
            case Cos(e1)     => math.cos(e1.eval)
            case Sin(e1)     => math.sin(e1.eval)
            case Neg(e1)     => -e1.eval
    
    def mapChildren(f: SymbolicExpression => SymbolicExpression): SymbolicExpression = 
        expr match
            case Num(value) => Num(value)
            case Sym(name) => Sym(name)
            case Add(e1, e2) => Add(f(e1), f(e2))
            case Sub(e1, e2) => Sub(f(e1), f(e2))
            case Mul(e1, e2) => Mul(f(e1), f(e2))
            case Div(e1, e2) => Div(f(e1), f(e2))
            case Pow(e1, e2) => Pow(f(e1), f(e2))
            case Exp(e1)     => Exp(f(e1))
            case Log(e1)     => Log(f(e1))
            case Cos(e1)     => Cos(f(e1))
            case Sin(e1)     => Sin(f(e1))
            case Neg(e1)     => Neg(f(e1))

    
    def rule(e: SymbolicExpression): SymbolicExpression = 
        e match
            case Sym(name) => Sym(name)

            // constant folding
            case Add(Num(a), Num(b)) => Num(a + b)
            case Sub(Num(a), Num(b)) => Num(a - b)
            case Mul(Num(a), Num(b)) => Num(a * b)
            case Div(Num(a), Num(b)) if !b.isZero => Num(a / b)
            case Neg(Num(a))         => Num(-a)
            case Pow(Num(a), Num(b)) if b.isInteger && b.num.abs <= 1000
                                    && !(a.isZero && b.num.signum < 0) =>
                Num(a ^ (b.num.toInt))
            case Exp(Num(Zero)) => Num(One)
            case Log(Num(One))  => Num(Zero)
            case Sin(Num(Zero)) => Num(Zero)
            case Cos(Num(Zero)) => Num(One)

            // identities
            case Neg(Neg(e1)) => e1
            case Add(e1, Num(Zero)) => e1
            case Add(Num(Zero), e2) => e2
            case Sub(e1, Num(Zero)) => e1
            case Sub(Num(Zero), e2) => Neg(e2)
            case Mul(e1, Num(One)) => e1
            case Mul(Num(One), e2) => e2
            case Mul(e1, Num(Zero)) => Num(Zero)
            case Mul(Num(Zero), e2) => Num(Zero)
            case Div(e1, Num(One)) => e1
            case Div(Num(Zero), e2) => if e2 != Num(Zero) then Num(Zero) else throw IllegalArgumentException("0/0 is undefined")
            case Div(Num(One), e2) => Pow(e2, Num(NegOne))
            case Pow(e1, Num(One)) => e1
            case Pow(e1, Num(Zero)) => Num(One)

            // algebra
            case Sub(e1, e2) if e1 == e2 => Num(Zero)
            case Add(e1, e2) if e1 == e2 => Mul(Num(Two), e1)
            case Mul(e1, e2) if e1 == e2 => Pow(e1, Num(Two))
            case Add(Mul(a, e2), Mul(b, e3)) if a == b => Mul(a, Add(e2, e3))
            case Sub(Mul(a, e2), Mul(b, e3)) if a == b => Mul(a, Sub(e2, e3))

            // trigonometric
            case Add(Pow(Sin(e1), Num(Two)), Pow(Cos(e2), Num(Two))) if e1 == e2 => Num(One)
            case Add(Pow(Cos(e1), Num(Two)), Pow(Sin(e2), Num(Two))) if e1 == e2 => Num(One)

            case Sub(Num(One), Pow(Sin(e1), Num(Two))) => Pow(Cos(e1), Num(Two))
            case Sub(Num(One), Pow(Cos(e1), Num(Two))) => Pow(Sin(e1), Num(Two))

            // logarithmic
            case Exp(Log(e1)) => e1
            case Log(Exp(e1)) => e1

            case e => e
    
    def simplify: SymbolicExpression = 
        val simplifiedChildren = expr.mapChildren(_.simplify)
        val simplifiedExpr = rule(simplifiedChildren)
        if simplifiedExpr == expr then simplifiedExpr else simplifiedExpr.simplify

    def +(that: SymbolicExpression): SymbolicExpression = Add(expr, that)
    def -(that: SymbolicExpression): SymbolicExpression = Sub(expr, that)
    def *(that: SymbolicExpression): SymbolicExpression = Mul(expr, that)
    def /(that: SymbolicExpression): SymbolicExpression = Div(expr, that)
    def ^(that: SymbolicExpression): SymbolicExpression = Pow(expr, that)
    def exp: SymbolicExpression = Exp(expr)
    def log: SymbolicExpression = Log(expr)
    def sin: SymbolicExpression = Sin(expr)
    def cos: SymbolicExpression = Cos(expr)
    def unary_- : SymbolicExpression = Neg(expr)

