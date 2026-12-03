(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame MState Cells RunConst Mem Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzipLookResetInput GzipLookCopyModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzRepsCA GzStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipLookHeaderA GzipLookMagicA GzipLookAvailInvokeA GzipLookResetExitA GzLookWalkPfA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation AI:=AInstanceFSA.AI_SA. Local Notation heap:=(AMalloc_iface.AHEAP AI). Local Notation image:=psegsAS.
Local Notation wz:=(Z_to_bv 64). Local Notation walk:=GzLookWalkPfA.glk_msA.
Local Notation rep:=(GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
Module Avail:=GzipLookAvailInvokeA. Module Exit:=GzipLookResetExitA.

Definition checked_shadow (sniff:bool) (v7 v8:word):=v7.
Lemma enter {rc:runConstT} L R m st bl lb lib fk p g h top v4 v7 v8 s9 s10 s11 gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  let pending:=gz_junk g=?0 in let sniff:=negb pending in let sh:=wz (shadow_of p+8) in
  heap L R st (GzCallA.gz_blocksA lb lib fk) m -> rep m (bmapA bl lib) p h -> GzReadM.gz_rhinv h ->
  GzipLookResetInput.suitable g h -> GzLookWalkPfA.glk_rd_preA p m R top ->
  rw_cells image m (p+144) [C4 (wz (gz_avail_in h))] -> rw_cells image m (p+76) [C4 (wz (gz_again h))] ->
  (pending=true -> v4=wz (p+144) /\ v8=wz (shadow_of p+18)) ->
  checked_shadow sniff v7 v8=sh ->
  evtF image R (fun last=>exists n7 n8 n9 b1 b2 b3 b4 b5,
    last=walk AddrAS.f_inflateReset p (wz (p+64)) (wz (p+68)) (wz (p+144)) sh n7 n8 n9 s10 s11 (wz (AddrAS.f_gz_look+Exit.site sniff))
      gp tp t0 t1 t2 (wz (p+136)) b1 b2 b3 b4 b5 a6 a7 t3 t4 t5 t6 fr fc m top /\ checked_shadow sniff n7 n8=sh)
    (walk (AddrAS.f_gz_look+Avail.site pending) p (wz (p+64)) (wz (p+68)) v4 sh v7 v8 s9 s10 s11 (Avail.link pending)
      gp tp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros pending sniff sh hp original rh [positive recognised] ready ain again cache registered.
  pose proof rh as (_ & _ & _ & _ & _ & span & _);pose proof (GzReadM.gz_rhinv_want h rh) as [_ max].
  assert (range:0<gz_avail_in h<2^31) by lia.
  unfold sniff,pending in *;destruct (Z.eqb_spec (gz_junk g) 0) as [zero|other].
  - destruct (cache eq_refl) as [-> ->].
    eapply evtF_mono;[eapply GzLookWalkPfA.gz_look_avail2_ret_reset_walkA with (a0:=wz 0)(ain:=gz_avail_in h);first [exact ready|exact ain|exact range|exact (wz 0)]|].
    intros last ->;do 8 eexists;split;[reflexivity|exact registered].
  - pose proof (recognised other) as yes. unfold GzipLookCopyModel.recognised in yes.
    assert (size:3<gz_avail_in h) by (apply Z.ltb_lt;apply Bool.andb_true_iff in yes;exact (proj1 yes)).
    eapply evtF_cut;[eapply GzLookWalkPfA.gz_look_avail_ret_sniff_walkA with (a0:=wz 0)(ain:=gz_avail_in h)(ag:=gz_again h);[exact ready|exact ain|exact again|left;lia]|].
    intros reached (tmp & ->);eapply evtF_mono;[eapply GzipLookHeaderA.decide;[exact hp|exact original|exact rh|exact positive|exact ready]|].
    intros last header;change (GzipLookHeaderA.recognised h=true) in yes;rewrite yes in header.
    destruct header as (v0 & v1 & v34 & v5 & ->);do 8 eexists;split;[reflexivity|exact registered].
Qed.
