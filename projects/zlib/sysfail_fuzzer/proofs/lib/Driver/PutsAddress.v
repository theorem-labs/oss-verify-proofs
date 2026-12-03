(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslMonad ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPut_m GzPutsAddr47S ZHooksS.

Lemma lift {S P : Type} (alloc : Z -> Monad.M S (option P)) (free : P -> Monad.M S unit)
    garb g a b str d st :
  ZHooksS.zliftS alloc free garb (fun hk => GzPut_m.gzputs_m hk g a str) d st =
  ZHooksS.zliftS alloc free garb (fun hk => GzPut_m.gzputs_m hk g b str) d st.
Proof.
  unfold ZHooksS.zliftS, DslMonad.bindD, DslMonad.getD.
  rewrite !Monad.mbind_mret. cbn [fst snd].
  destruct (GzPutsAddr47S.mrel47_eq_cases _ _
    (GzPutsAddr47S.gzputs_addr_rel47 _ (ZHooksS.hooksS garb) g a b str (ZHooksS.gs0 d)))
    as [(v & A & B) | (A & B)].
  - now rewrite A, B.
  - destruct (GzPut_m.gzputs_m (ZHooksS.hooksS garb) g a str (ZHooksS.gs0 d)) as [x| | |];
      [exfalso; exact (A x eq_refl)| | |];
      destruct (GzPut_m.gzputs_m (ZHooksS.hooksS garb) g b str (ZHooksS.gs0 d)) as [y| | |];
      first [reflexivity | exfalso; exact (B y eq_refl)].
Qed.
