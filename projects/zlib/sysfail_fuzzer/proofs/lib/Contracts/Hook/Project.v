(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Schedule Agreement.

(* A concrete call can include addresses and saved cursors that the
   functional model does not observe. *)
Section Project.
Context {C A B : Type} (logical : C -> A)
  (L : Hooked.layout C (Schedule.program B)).

Definition image : Hooked.layout A (Schedule.program B) :=
  {| Hooked.context := Hooked.context L; Hooked.response := Hooked.response L;
     Hooked.argument := fun s => logical (Hooked.argument L s);
     Hooked.memory := Hooked.memory L; Hooked.scratch := Hooked.scratch L;
     Hooked.valid := Hooked.valid L; Hooked.run := Hooked.run L;
     Hooked.returns := Hooked.returns L; Hooked.after := Hooked.after L;
     Hooked.mono := Hooked.mono L; Hooked.preserve := Hooked.preserve L |}.

Definition semantics (H : Agreement.interpreter L) : Agreement.interpreter image :=
  @Agreement.Build_interpreter A B image
    (Agreement.settings L H) (Agreement.executes L H) (Agreement.interpret L H).
End Project.
