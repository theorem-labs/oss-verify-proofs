(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzqS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS GzqM.

Definition request := GzStateS.gzst.
Definition program := ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS request.
Definition model (g : request) : program := fun hooks => GzqM.gzclearerr_hm hooks g.

Definition after g env :=
  if gz_valid g then
    match gz_msg_freed (gz_clearerr_eof g) with
    | None => env
    | Some b => gs_with env (gs_tick env) (gs_sys env) (gs_errno env) (ZHooksD.ZF b :: gs_log env)
    end
  else env.

Theorem result g env garb :
  model g (hooksS garb) env = Prog.MRet (gz_clearerr_m g, after g env).
Proof.
  unfold model, GzqM.gzclearerr_hm, gz_clearerr_m, after.
  destruct (gz_valid g); [|reflexivity].
  unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h.
  destruct (gz_msg_freed (gz_clearerr_eof g)); reflexivity.
Qed.
