(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
Local Open Scope Z_scope.

Lemma replace_message garb g err msg initial :
  let hk := ZHooksS.hooksS garb in
  GzErrorS.gz_error_h hk g err msg initial =
  ZIface.sbind (GzErrorS.gz_error_h hk g (gz_err g) None)
    (fun released => GzErrorS.gz_error_h hk released err msg) initial.
Proof.
  cbv zeta. unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h.
  destruct (gz_msg_freed g) as [old|];
    cbn [gz_error_m gz_set_errmsg gz_msg_freed gz_set_msg gz_set_err gz_msg
      ZHooksS.hooksS ZHooksS.gh_free ZHooksS.tramp_free ZIface.sbind ZIface.sret Prog.mbind].
  all: destruct msg as [s|]; [destruct (err =? Z_MEM_ERROR) eqn:is_oom|].
  all: unfold gz_error_m; rewrite ?is_oom; reflexivity.
Qed.

Lemma allocation_id garb g err s tick sched cfg sys errno :
  let start := ZHooksS.mkGS tick sched cfg sys errno [] in
  gz_msg g = GzNoMsg ->
  exists value final, GzErrorS.gz_error_h (ZHooksS.hooksS garb) g err (Some s) start = Prog.MRet (value, final)
    /\ forall x n, In (ZHooksD.ZA x n) (ZHooksS.gs_log final) -> x = Z.to_N tick.
Proof.
  intros start empty. subst start. unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h, gz_msg_freed.
  rewrite empty. unfold ZIface.sbind, ZIface.sret. cbn [Prog.mbind].
  destruct (err =? Z_MEM_ERROR).
  - do 2 eexists. split; [reflexivity|]. intros x n [].
  - cbv [ZHooksS.hooksS ZHooksS.gh_malloc ZHooksS.tramp_alloc ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg fst snd].
    destruct (DslState.aef_bit sched (DslState.sched_ext cfg) tick);
       (do 2 eexists; split; [reflexivity|intros x n [event|[]]; inversion event; reflexivity]).
Qed.
