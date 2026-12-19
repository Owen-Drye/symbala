ThisBuild / scalaVersion := "3.3.4"
ThisBuild / organization := "io.github.Owen-Drye"
ThisBuild / version      := "0.1.0-SNAPSHOT"

lazy val root = (project in file("."))
  .settings(
    name := "symbala",
    libraryDependencies += "org.scalameta" %% "munit" % "1.0.2" % Test
  )