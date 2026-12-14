module

public import AlecuLozin.Statement
public import AlecuLozin.Proof

@[expose] public section

theorem alecu_lozin_question_1_disproved : ¬ AlecuLozin.AlecuLozinQuestion1 :=
  AlecuLozin.alecu_lozin_question_1_false

end
