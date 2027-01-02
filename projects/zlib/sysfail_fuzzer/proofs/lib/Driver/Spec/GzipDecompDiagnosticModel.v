(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZApiMisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzPathS GzReadRun GzReadRunPf GzErrorS GzErrorRun ZHooksS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDcL0.
Import ListNotations.
Open Scope Z_scope.

Definition code rv := if rv=?Z_MEM_ERROR then Z_MEM_ERROR else if rv=?Z_DATA_ERROR then Z_DATA_ERROR else Z_STREAM_ERROR.
Definition message ans :=
  let rv:=GzDcL0.drc ans in let id:=zs_msg (zr_strm (snd (fst ans))) in
  if rv=?Z_MEM_ERROR then GzReadM.msg_oom else if rv=?Z_DATA_ERROR then
    if id=?MSG_NULL then GzReadM.msg_data_error else ZApiMisc.zmsg id
  else GzReadM.msg_inflate_corrupt.
Definition reports rv h := rv=Z_STREAM_ERROR \/ rv=Z_NEED_DICT \/ rv=Z_MEM_ERROR \/ (rv=Z_DATA_ERROR /\ gz_junk h<>1).

Lemma model hk f had acc g ans :
  let h:=GzDcL0.dg2 acc g ans in let rv:=GzDcL0.drc ans in
  reports rv h ->
  GzDcL0.dafter hk f had acc g ans =
    sbind (GzErrorS.gz_error_h hk h (code rv) (Some (message ans)))
      (fun updated=>sret (rv,GzDcL0.dacc acc ans,updated)).
Proof.
  intros h rv cases. unfold code,message;fold rv.
  destruct cases as [stream|[dict|[oom|[data active]]]].
  - rewrite (GzDcL0.dafter_corrupt hk f had acc g ans (or_introl stream));fold h rv;rewrite stream;reflexivity.
  - rewrite (GzDcL0.dafter_corrupt hk f had acc g ans (or_intror dict));fold h rv;rewrite dict;reflexivity.
  - rewrite (GzDcL0.dafter_oom hk f had acc g ans oom);fold h rv;rewrite oom;reflexivity.
  - rewrite (GzDcL0.dafter_data hk f had acc g ans data active);fold h rv;rewrite data;reflexivity.
Qed.

Lemma handle acc g ans : GzReadRunPf.dinv (GzDcL0.dg2c g ans) -> GzReadRunPf.dinv (GzDcL0.dg2 acc g ans).
Proof.
  rewrite GzDcL0.dg2_eq;destruct (0 <? Z.of_nat (length (GzDcL0.dacc acc ans)));[|auto].
  intros ((rh & msg) & size & reading). exact (conj (conj (GzReadRunPf.rhinv_set_junk _ 0 rh) msg) (conj size reading)).
Qed.

Lemma oracle g ans gh :
  GzReadRun.gz_msgok g -> GzPathS.gz_path_ok g -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  exists h gs, GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) g (code (GzDcL0.drc ans)) (Some (message ans)) gh =
    Prog.MRet (h,gs) /\ ZHooksS.gs_sched32 gs=ZHooksS.gs_sched32 gh /\ ZHooksS.gs_cfg gs=ZHooksS.gs_cfg gh.
Proof.
  intros msg path wf. assert (short:(length (message ans)<=40)%nat).
  { unfold message. destruct (GzDcL0.drc ans=?Z_MEM_ERROR);[vm_compute;lia|].
    destruct (GzDcL0.drc ans=?Z_DATA_ERROR);[|vm_compute;lia].
    destruct (zs_msg (zr_strm (snd (fst ans)))=?MSG_NULL);[vm_compute;lia|apply GzReadRunPf.zmsg_short]. }
  destruct (GzErrorRun.gz_error_runL ZHooksD.G0 g (code (GzDcL0.drc ans)) (Some (message ans)) (gz_blks g)
    msg (Permutation_refl _) (fun s E=>match E with eq_refl=>GzReadRunPf.req_ok_msg g (message ans) path short end) gh wf)
    as (h & gs & log & run & _ & sched & cfg & _).
  exists h,gs;auto.
Qed.
