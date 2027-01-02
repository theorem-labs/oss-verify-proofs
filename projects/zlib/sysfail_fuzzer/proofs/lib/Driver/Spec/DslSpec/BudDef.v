(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export BlkDef.
Open Scope Z_scope.

Definition BUD_W : Z := 8192.
Definition BUD_F : Z := 65536.

Section BudDef.
  Context {ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).

   
  Definition dbud (B : Z) (d : DS) : Prop :=
    forall i z ds, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      ds_strstart ds - ds_block_start ds + ds_lookahead ds <= B.

  Definition bud_pre (d : DS) : Prop := 1 <= d_steps d /\ dbud (BUD_W * (d_steps d - 1) + BUD_F) d /\ dblk d.
  Definition bud_post (d : DS) : Prop := dbud (BUD_W * d_steps d + BUD_F) d /\ dblk d.

  Lemma dbud_mono : forall B B' d, dbud B d -> B <= B' -> dbud B' d.
  Proof. intros B B' d H Hle i z ds E. specialize (H i z ds E). lia. Qed.

   
  Lemma dbud_eqh : forall B d d', dbud B d -> d_h d' = d_h d -> dbud B d'.
  Proof. intros B d d' H E i z ds Hs. rewrite E in Hs. exact (H i z ds Hs). Qed.
End BudDef.
