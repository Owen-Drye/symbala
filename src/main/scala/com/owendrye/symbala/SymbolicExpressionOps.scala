package com.owendrye.symbala

import SymbolicExpression.*
import com.owendrye.symbala.Rational.*
import scala.annotation.tailrec
/**
  * Extension methods for SymbolicExpression to provide differentiation, evaluation, simplification, and arithmetic operations.
  */
  

object SymbolicExpressionOps:
    extension (expr: SymbolicExpression)
        def d(sym: Sym): SymbolicExpression = 
            expr match
                case Num(i: Rational) => Num(Zero)
                case Sym(name)        => if name == sym.name then Num(One) else Num(Zero)
                case Add(terms)       => Add(terms.map(_.d(sym)))
                case Mul(factors)     => Add(
                                            factors.indices.map { i =>
                                                Mul(
                                                    factors.updated(i, factors(i).d(sym))
                                                )
                                            }
                                        )
                case Pow(e1, Num(n))  => Mul(Seq(Num(n), Pow(e1, Num(n - One)), e1.d(sym)))
                case Pow(e1, e2)      => Mul(Seq(Pow(e1, e2), Add(Seq(Mul(Seq(e2.d(sym), Log(e1))), Mul(Seq(e2, e1.d(sym))) * (e1^Num(NegOne))))))
                case Exp(e1)          => Mul(Seq(e1.d(sym), Exp(e1)))
                case Log(e1)          => e1.d(sym) * (e1^Num(NegOne))
                case Cos(e1)          => Mul(Seq(-(Sin(e1)), e1.d(sym)))
                case Sin(e1)          => Mul(Seq(Cos(e1), e1.d(sym)))
        
        def eval(using symbols: Map[Sym, Double]): Double = 
            expr match
                case Num(value) => value.eval
                case s: Sym => symbols.getOrElse(s, throw IllegalArgumentException(s"Missing value for symbol $s"))
                case Add(terms) => terms.foldLeft(0.0)((acc, expr) => acc + expr.eval)
                case Mul(factors) => factors.foldLeft(1.0)((acc, expr) => acc * expr.eval)
                case Pow(e1, e2) => math.pow(e1.eval, e2.eval)
                case Exp(e1)     => math.exp(e1.eval)
                case Log(e1)     => math.log(e1.eval)
                case Cos(e1)     => math.cos(e1.eval)
                case Sin(e1)     => math.sin(e1.eval)
        
        def mapChildren(f: SymbolicExpression => SymbolicExpression): SymbolicExpression = 
            expr match
                case Num(value) => Num(value)
                case Sym(name) => Sym(name)
                case Add(terms) => Add(terms.map(f))
                case Mul(factors) => Mul(factors.map(f))
                case Pow(e1, e2) => Pow(f(e1), f(e2))
                case Exp(e1)     => Exp(f(e1))
                case Log(e1)     => Log(f(e1))
                case Cos(e1)     => Cos(f(e1))
                case Sin(e1)     => Sin(f(e1))
        
        def flatten: SymbolicExpression =
            expr.mapChildren(_.flatten) match
                case Add(terms) =>
                    Add(terms.flatMap {
                        case Add(inner) => inner
                        case e => Seq(e)
                    })
                case Mul(factors) =>
                    Mul(factors.flatMap {
                        case Mul(inner) => inner
                        case e => Seq(e)
                    })
                case e => e
        
        def cleanUp: SymbolicExpression =
            expr.mapChildren(_.cleanUp).flatten match
                case Mul(Seq()) => Num(One)
                case Mul(terms) => 
                    val constant = terms.collect { case Num(v) => v }.foldLeft(Rational.One)(_ * _)
                    val others = terms.filterNot(_.isInstanceOf[Num])
                    val all = if constant == Rational.One then others 
                        else others :+ Num(constant)
                    if constant == Rational.Zero then Num(Zero)
                    else all match
                        case Seq()       => Num(One)
                        case Seq(single) => single
                        case many        => Mul(many)

                case Add(terms) => 
                    val constant = terms.collect { case Num(v) => v }.foldLeft(Rational.Zero)(_ + _)
                    val others = terms.filterNot(_.isInstanceOf[Num])
                    val all = if constant == Rational.Zero then others else others :+ Num(constant)
                    all match
                        case Seq()       => Num(Zero)
                        case Seq(single) => single
                        case many        => Add(many)
                
                case Pow(e, exponent) =>
                    (e, exponent) match
                        case (e1, Num(Zero)) => Num(One)
                        case (e1, Num(One)) => e1
                        case (Num(v1), Num(v2)) if v2.isInteger => Num(v1 ^ v2.num.toInt)
                        case other => Pow(e, exponent)
                    
                case Exp(Log(e)) => e

                case v => v
        
            
        def canonicalize: SymbolicExpression =
            expr.mapChildren(_.canonicalize) match
                case Add(terms)   => Add(terms.toList.sortBy(_.toString))
                case Mul(factors) => Mul(factors.toList.sortBy(_.toString))
                case other        => other
        
        def ==== (e1: SymbolicExpression): Boolean =
            expr.canonicalize == e1.canonicalize
            
        
        def distribute: SymbolicExpression =
            expr match
                case Mul(factors) =>
                    val (adds, other) = factors.partition {
                        case Add(terms) => true
                        case _ => false
                    }

                    val flattened = adds.map(_.flatten)

                    def rec(flattenedAdds: Seq[SymbolicExpression]): SymbolicExpression =
                        flattenedAdds match
                            case h+:x+:t => 
                                val tailTerms = rec(x+:t)
                                h.mapChildren(j => tailTerms.mapChildren(i => Mul(Seq(j, i))))
                            case Seq(last) => last

                    if flattened.isEmpty then expr
                    else rec(flattened).flatten.mapChildren(j => Mul(j+:other))

                case e => e
        
        def groupConstantFactors: SymbolicExpression =
            expr.flatten match
                case Mul(factors) =>
                    val constant = factors.collect { case Num(v) => v }
                        .foldLeft(Rational.One)(_ * _)
                    val other = factors.filter {
                        case Num(_) => false
                        case _ => true
                    }
                    Mul(Num(constant) +: other)
                case e => e
        
        def split: (SymbolicExpression, Num) =
            expr match
                case Mul(factors) =>
                    val grouped = expr.flatten.groupConstantFactors
                    grouped match
                        case Mul(factors) => 
                            val num = factors.find(j => j.isInstanceOf[Num]).getOrElse(Num(One))
                            num match
                                case Num(value) =>
                                    val rest = factors.filter(j => j != num)
                                    val term = rest match
                                        case Seq(single) => single
                                        case _           => Mul(rest)
                                    (term, Num(value))
                                case _ => throw IllegalStateException()
                            
                        case _ => throw IllegalStateException()

                case _ => (expr, Num(One))
                
    

        def groupFactors: SymbolicExpression =
            expr.flatten.mapChildren(_.groupFactors) match
                case Mul(factors) => Mul(
                    (factors.foldLeft(Map[SymbolicExpression, SymbolicExpression]())((acc, e) =>
                        e match
                            case Pow(base, exponent) => 
                                val k = acc.keySet.find(k => k ==== base)
                                k match
                                    case None => acc.updated(base, exponent)
                                    case Some(value) => acc.updated(value, exponent + acc(value))
                                
                            case e => 
                                val k = acc.keySet.find(k => k ==== e)
                                k match
                                    case None => acc.updated(e, Num(One))
                                    case Some(value) => acc.updated(value, Num(One) + acc(value))
                        
                    )).toSeq.map((key, value) => 
                        value match
                            case Num(Zero) => Num(One)
                            case Num(One) => key
                            case v => Pow(key, v)
                    )
                )

                case other => other
        
        
        def collapseTerms: SymbolicExpression =
            expr.flatten match
                case Add(terms) =>
                    val canonical = terms.map(_.groupConstantFactors).map(_.groupFactors)

                    val folded = canonical.foldLeft(Map[SymbolicExpression, Rational]())((acc, term) =>
                        val (t, n) = term.split
                        val k = acc.keys.find(t.====)
                        k match
                            case Some(value) => acc.updated(value, acc(value) + n.value)
                            case None => acc.updated(t, n.value)
                    ).toSeq.map((e, r) => Mul(Seq(Num(r), e)))

                    Add(folded)
                case e => e
        
        def simplifyOnce: SymbolicExpression =
            expr.mapChildren(_.simplifyOnce)
                .flatten
                .distribute
                .groupFactors
                .collapseTerms
                .cleanUp
        
        @tailrec
        def simplify: SymbolicExpression = 
            val next = simplifyOnce
            if next == expr then expr else next.simplify

        def containsSymbol(sym: Sym): Boolean = 
            expr match
                case Sym(name) => name == sym.name
                case Num(_) => false
                case Add(terms) => terms.exists(_.containsSymbol(sym))
                case Mul(factors) => factors.exists(_.containsSymbol(sym))
                case Pow(e1, e2) => e1.containsSymbol(sym) || e2.containsSymbol(sym)
                case Exp(e1)     => e1.containsSymbol(sym)
                case Log(e1)     => e1.containsSymbol(sym)
                case Cos(e1)     => e1.containsSymbol(sym)
                case Sin(e1)     => e1.containsSymbol(sym)

        def isLinearIn(symList: List[Sym]): Boolean = 
            symList.forall(i => 
                val derivative = expr.d(i).simplify
                symList.forall(j => !derivative.containsSymbol(j))
            ) 
        
        def evalExpr(using symbols: Map[Sym, SymbolicExpression]): SymbolicExpression = 
            (expr match
                case Num(value) => Num(value)
                case s: Sym => symbols.getOrElse(s, throw IllegalArgumentException(s"Missing value for symbol $s"))
                case Add(terms) => Add(terms.map(_.evalExpr)).simplify
                case Mul(factors) => Mul(factors.map(_.evalExpr)).simplify
                case Pow(e1, e2) => Pow(e1.evalExpr, e2.evalExpr).simplify
                case Exp(e1)     => Exp(e1.evalExpr).simplify
                case Log(e1)     => Log(e1.evalExpr).simplify
                case Cos(e1)     => Cos(e1.evalExpr).simplify
                case Sin(e1)     => Sin(e1.evalExpr).simplify
            ).simplify
                

        def linearize(symList: List[Sym]): (Map[Sym, SymbolicExpression], SymbolicExpression) = 
            require(isLinearIn(symList), "Expression is not linear in the given symbols")
            val coeffs = symList.map(sym => (sym, getFactor(sym)))
            val coeffMap = coeffs.toMap
            val constantTerm = evalExpr(using symList.map(sym => (sym, Num(Zero))).toMap)
            (coeffMap, constantTerm)
            
        
        // Gets factor of a term in an expression
        def getFactor(sym: Sym): SymbolicExpression = 
            require(isLinearIn(List(sym)), "Expression is not linear in the given symbol")
            expr.d(sym).simplify


        // Expression construction operators
        def +(that: SymbolicExpression): SymbolicExpression = Add(Seq(expr, that))
        def -(that: SymbolicExpression): SymbolicExpression = 
            Add(Seq(expr.flatten, Mul(Seq(Num(NegOne), that.flatten))))
        def *(that: SymbolicExpression): SymbolicExpression = Mul(Seq(expr, that))
        def /(that: SymbolicExpression): SymbolicExpression = 
            Mul(Seq(expr, Pow(that, Num(NegOne))))
        def ^(that: SymbolicExpression): SymbolicExpression = Pow(expr, that)
        def exp: SymbolicExpression = Exp(expr)
        def log: SymbolicExpression = Log(expr)
        def sin: SymbolicExpression = Sin(expr)
        def cos: SymbolicExpression = Cos(expr)
        def sqrt: SymbolicExpression = Pow(expr, Num(Rational(1, 2)))
        def unary_- : SymbolicExpression = Num(NegOne) * expr


