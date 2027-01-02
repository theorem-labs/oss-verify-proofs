(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzCallInstSAU GzCallAU
  GzWriteSAU GzRepsCAU GzDpostSeqAU GzStateKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzRdOpsNrPfAU WriterHandleAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadSAUW2 GzOpenSAU GzKeepTransAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KillKeepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU GzArmCallFsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcRetryComposeAU PublicWriteFrameAU.
Local Notation tab d lib := (LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (tab d lib) p g).
Local Notation cleared g := (gz_error_m g 0 None None).
Section Nested.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pre := (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi (AMalloc_iface.AHEAP AI) GzCallInstSAU.gzc_sched_repA
  GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA
  ArmStmtSAU.atraces_okA (fun l=>AMalloc_iface.aresv_ok l resv)).
Local Notation post := (@GzCallAU.gz_call_postA rc psegsAUS (AMalloc_iface.AHEAP AI) (GzCallInstSAU.gzc_apresA AI)
  GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
  GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA).
Lemma restrict D T D' T' L R m st d lb lib fk ra ra' sp tp fc lo B :
  0<D'<=D -> T'<=T -> bv_unsigned ra' mod 2=0 ->
  pre D T L R m st d lb lib fk ra sp tp fc lo B -> pre D' T' L R m st d lb lib fk ra' sp tp fc lo B.
Proof.
  intros depth budget even before.
  pose proof before as [(_ & _ & _ & _ & _ & sys & _ & _ & _ & valid & _) _].
  destruct (GzCallInstSAU.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & floor).
  rewrite <- (Z_to_bv_bv_unsigned sp) at 1.
  eapply (GzDpostSeqAU.gz_call_pre_pushA psegsAUS AddrAUS.img_lo AddrAUS.img_hi (AMalloc_iface.AHEAP AI) GzCallInstSAU.gzc_sched_repA
      GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA
      GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun l=>AMalloc_iface.aresv_ok l resv) (GzCallInstSAU.gzc_pre_frameA AI _ _)
      GzCallInstSAU.gzc_sys_pre_lawA GzCallInstSAU.gzc_sys_pushA GzCallInstSAU.gzc_errno_pushA D T D' T' L R m m st d lb lib fk ra ra' sp tp fc (bv_unsigned sp) lo B before);
      first [exact budget|exact even|exact valid|exact stack|lia|replace (bv_unsigned sp-bv_unsigned sp) with 0 by lia;reflexivity|
             split;[apply wmono_refl|intros;reflexivity]].
Qed.

Definition scratch x := (AddrAUS.d_sc_io<=x<AddrAUS.d_sc_io+32769) \/ (AddrAUS.d_sc_file<=x<AddrAUS.d_sc_file+65536) \/
    (AddrAUS.d_sc_astr<=x<AddrAUS.d_sc_astr+40001) \/ (AddrAUS.d_ser_win<=x<AddrAUS.d_ser_win+32768).

Lemma scratch_kept D L R m st d lb lib fk p g sp tp lo sx dx now libx fc B Rx :
  AMalloc_iface.AHEAP AI L R st (GzCallAU.gz_blocksA lb lib fk) m -> handle m d lib p g -> tp=wz GzCallInstSAU.gzc_RATPA ->
  post D sp tp L R lb lib fk (fp d lib p g) lo m sx dx now libx fc B Rx ->
  forall x,scratch x -> now (wa x)=m (wa x) /\ (wview psegsAUS m (wa x)<>None -> wview psegsAUS now (wa x)<>None).
Proof.
  intros heap hand -> [(_ & _ & _ & _ & _ & _ & preserved & _) _] x within.
  assert (range:0<=x<AddrAUS.img_hi).
  { destruct within as [b|[b|[b|b]]];clear -b;
      match type of b with ?l<=_< ?h=>let a:=eval vm_compute in l in let z:=eval vm_compute in h in change (a<=x<z) in b end;
      let h:=eval vm_compute in AddrAUS.img_hi in change (0<=x<h);lia. }
  eapply (GzCallInstSAU.gzc_apres_clientA AI _ _ _ m now x preserved).
  - clear -range;lia.
  - right;left;rewrite AInstanceFSAU.AI_SA_aci. destruct within as [b|[b|[b|b]]];
      match type of b with ?l<=_< ?h=>apply (GlobalShadowAU.covb_in_ranges _ x l h);[exact b|vm_compute;reflexivity] end.
  - intros [touch|rt].
    + destruct (WriterHandleAU.hnd_fp_blkA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA _ p g lib m x
       (proj1 (proj1 hand)) (proj2 hand) touch) as (b & member & inside).
      assert (listed:In (GzCallAU.to_ablockS b) (GzCallAU.gz_blocksA lb lib fk)) by (apply in_or_app;left;apply in_map,in_or_app;right;exact member).
      pose proof (GzCallInstSAU.gzc_aheap_above_imgA AI _ _ _ _ _ _ heap listed) as low. change (AddrAUS.img_hi<=LibBlkMapA.ab3_addr b) in low. lia.
    + destruct within as [b|[b|[b|b]]];
        match type of b with ?l<=_< ?l+?n => exact (GzArmCallFsAU.xoffb_ok l n x eq_refl b rt) end.
Qed.

Lemma buffers D L R m st d lb lib fk p g sp tp lo sx dx now libx fc B Rx :
  AMalloc_iface.AHEAP AI L R st (GzCallAU.gz_blocksA lb lib fk) m -> handle m d lib p g -> tp=wz GzCallInstSAU.gzc_RATPA ->
  post D sp tp L R lb lib fk (fp d lib p g) lo m sx dx now libx fc B Rx ->
  ArmStmtSAU.sbufs_cellsA m -> ArmStmtSAU.sbufs_cellsA now.
Proof.
  intros heap hand thread after ready. eapply KillKeepSA.sbufs_cellsA_agree;[exact ready|].
  intros x band;exact (proj1 (scratch_kept D L R m st d lb lib fk p g sp tp lo sx dx now libx fc B Rx heap hand thread after x band)).
Qed.

Lemma read_state g d d1 : zt_sys (DState.d_t d1)=zt_sys (DState.d_t d) -> zt_errno (DState.d_t d1)=zt_errno (DState.d_t d) ->
  GzReadSAUW2.rd_f2sA g d -> GzReadSAUW2.rd_f2sA (cleared g) d1.
Proof. unfold GzReadSAUW2.rd_f2sA,GzReadSAUW2.rd_f2A. intros -> ->;exact (fun a=>a). Qed.
End Nested.
