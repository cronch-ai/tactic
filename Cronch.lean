module

public import Cronch.Answer
public import Cronch.Goal
public import Cronch.Quick
public import Cronch.Tactic
public import Cronch.Tools

/-- What answers the project has, so that Lake rebuilds the files that import `Cronch` when one
changes (`Cronch.Tools`, `answers_stamp%`). -/
@[expose] public def Cronch.answersStamp : Nat := answers_stamp%
