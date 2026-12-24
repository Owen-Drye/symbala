package com.owendrye.symbala

/**
  * A symbolic expression representing mathematical expressions.
  */
enum SymbolicExpression:
    case Num(value: Rational)
    case Sym(name: String)
    case Add(terms: Seq[SymbolicExpression])
    case Mul(factors: Seq[SymbolicExpression])
    case Pow(e1: SymbolicExpression, e2: SymbolicExpression)
    case Exp(e1: SymbolicExpression)
    case Log(e1: SymbolicExpression)
    case Cos(e1: SymbolicExpression)
    case Sin(e1: SymbolicExpression)


