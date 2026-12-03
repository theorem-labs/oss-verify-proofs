(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzCallInstSA GzCallA
  GzWriteSA GzRepsCA GzDpostSeqA GzStateKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzRdOpsNrPfA WriterHandleA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module Heap := AMalloc_iface.
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzReadSAW2 GzOpenSA GzKeepTransA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require KillKeepSA AciRowsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcRetryComposeA PublicWriteFrameA.
Local Notation tab d lib := (LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (tab d lib) p g).
Local Notation cleared g := (gz_error_m g 0 None None).
Section Nested.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation pre := (@GzCallA.gz_call_preA rc psegsAS AddrAS.img_lo AddrAS.img_hi (Heap.AHEAP AI) C.gzc_sched_repA
  C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSA.atraces_okA (fun l=>Heap.aresv_ok l resv)).
Local Notation post := (@GzCallA.gz_call_postA rc psegsAS (Heap.AHEAP AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
  C.gzc_rt_cellsA C.gzc_glob_shzA).
Lemma restrict D T D' T' L R m st d lb lib fk ra ra' sp tp fc lo B :
  0<D'<=D -> T'<=T -> bv_unsigned ra' mod 2=0 ->
  pre D T L R m st d lb lib fk ra sp tp fc lo B -> pre D' T' L R m st d lb lib fk ra' sp tp fc lo B.
Proof.
  intros depth budget even before.
  pose proof before as [(_ & _ & _ & _ & _ & sys & _ & _ & _ & valid & _) _].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & floor).
  rewrite <- (Z_to_bv_bv_unsigned sp) at 1.
  eapply (GzDpostSeqA.gz_call_pre_pushA psegsAS AddrAS.img_lo AddrAS.img_hi (Heap.AHEAP AI) C.gzc_sched_repA
      C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA
      C.gzc_glob_shzA ArmStmtSA.atraces_okA (fun l=>Heap.aresv_ok l resv) (C.gzc_pre_frameA AI _ _)
      C.gzc_sys_pre_lawA C.gzc_sys_pushA C.gzc_errno_pushA D T D' T' L R m m st d lb lib fk ra ra' sp tp fc (bv_unsigned sp) lo B before);
      first [exact budget|exact even|exact valid|exact stack|lia|replace (bv_unsigned sp-bv_unsigned sp) with 0 by lia;reflexivity|
             split;[apply wmono_refl|intros;reflexivity]].
Qed.

Definition scratch x := (AddrAS.d_sc_io<=x<AddrAS.d_sc_io+32769) \/ (AddrAS.d_sc_file<=x<AddrAS.d_sc_file+65536) \/
    (AddrAS.d_sc_astr<=x<AddrAS.d_sc_astr+40001) \/ (AddrAS.d_ser_win<=x<AddrAS.d_ser_win+32768).

Lemma scratch_kept D L R m st d lb lib fk p g sp tp lo sx dx now libx fc B Rx :
  Heap.AHEAP AI L R st (GzCallA.gz_blocksA lb lib fk) m -> handle m d lib p g -> tp=wz C.gzc_RATPA ->
  post D sp tp L R lb lib fk (fp d lib p g) lo m sx dx now libx fc B Rx ->
  forall x,scratch x -> now (wa x)=m (wa x) /\ (wview psegsAS m (wa x)<>None -> wview psegsAS now (wa x)<>None).
Proof.
  intros heap hand -> [(_ & _ & _ & _ & _ & _ & preserved & _) _] x within.
  assert (range:0<=x<AddrAS.img_hi).
  { destruct within as [b|[b|[b|b]]];clear -b;
      match type of b with ?l<=_< ?h=>let a:=eval vm_compute in l in let z:=eval vm_compute in h in change (a<=x<z) in b end;
      let h:=eval vm_compute in AddrAS.img_hi in change (0<=x<h);lia. }
  eapply (C.gzc_apres_clientA AI _ _ _ m now x preserved).
  - clear -range;lia.
  - right;left;rewrite AInstanceFSA.AI_SA_aci. destruct within as [b|[b|[b|b]]];
      match type of b with ?l<=_< ?h=>apply (AciRowsSA.covb_in_ranges _ x l h);[exact b|vm_compute;reflexivity] end.
  - intros [touch|rt].
    + destruct (WriterHandleA.hnd_fp_blkA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA _ p g lib m x
       (proj1 (proj1 hand)) (proj2 hand) touch) as (b & member & inside).
      assert (listed:In (GzCallA.to_ablockS b) (GzCallA.gz_blocksA lb lib fk)) by (apply in_or_app;left;apply in_map,in_or_app;right;exact member).
      pose proof (C.gzc_aheap_above_imgA AI _ _ _ _ _ _ heap listed) as low. change (AddrAS.img_hi<=LibBlkMapA.ab3_addr b) in low. lia.
    + destruct rt as [sys|[err|[block|ext]]];
        [change (0x652f00<=x<0x754b58) in sys|match type of err with ?l<=_< ?h=>let a:=eval vm_compute in l in let z:=eval vm_compute in h in change (a<=x<z) in err end|
         change (0x652ee8<=x<0x652ee8+24) in block|change (0x651ee4<=x<0x651ee4+4096) in ext];
      destruct within as [b|[b|[b|b]]];
      match type of b with ?l<=_< ?h=>let a:=eval vm_compute in l in let z:=eval vm_compute in h in change (a<=x<z) in b end;lia.
Qed.

Lemma buffers D L R m st d lb lib fk p g sp tp lo sx dx now libx fc B Rx :
  Heap.AHEAP AI L R st (GzCallA.gz_blocksA lb lib fk) m -> handle m d lib p g -> tp=wz C.gzc_RATPA ->
  post D sp tp L R lb lib fk (fp d lib p g) lo m sx dx now libx fc B Rx ->
  ArmStmtSA.sbufs_cellsA m -> ArmStmtSA.sbufs_cellsA now.
Proof.
  intros heap hand thread after ready. eapply KillKeepSA.sbufs_cellsA_agree;[exact ready|].
  intros x band;exact (proj1 (scratch_kept D L R m st d lb lib fk p g sp tp lo sx dx now libx fc B Rx heap hand thread after x band)).
Qed.

Lemma read_state g d d1 : zt_sys (DState.d_t d1)=zt_sys (DState.d_t d) -> zt_errno (DState.d_t d1)=zt_errno (DState.d_t d) ->
  GzReadSAW2.rd_f2sA g d -> GzReadSAW2.rd_f2sA (cleared g) d1.
Proof. unfold GzReadSAW2.rd_f2sA,GzReadSAW2.rd_f2A. intros -> ->;exact (fun a=>a). Qed.
End Nested.
