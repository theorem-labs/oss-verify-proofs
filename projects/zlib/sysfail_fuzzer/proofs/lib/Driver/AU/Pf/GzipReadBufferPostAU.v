(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem MState Step Cells Frame Walk FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU SAUSpFrame DAUSImg RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU GzWriteSAU GzRepsCAU stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadBufferEditAU GzipReadStaticStoreAU GzipGetcBufferedFrameAU GzHeapWriteAU GzipGetcIdleAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
Import ListNotations. Local Open Scope Z_scope.
Include GzipReadBufferEditAU.
Module S := stage_siteSA_io_proof.
Module Heap := GzHeapWriteAU.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module C := GzCallInstSAU.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation io := AddrAUS.d_sc_io.
Local Notation wz := (Z_to_bv 64).
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation X d lib p g len := (fun a=>GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) p g a \/ GzReadP.in_buf io len a).
Section Post.
Context {rc:runConstT}.
Lemma for_handle D L R m final s d lb lib fk sp fc lo B p g len kstack :
  let top:=bv_unsigned sp in
  0<kstack<=D -> 0<=len<=32769 -> B<=2^47 ->
  Heap.call_pre D L R m s d lb lib fk sp (wz RATP_A) lo B ->
  frm0 fc -> GzCallAU.gz_ids_okA (d_blocks d) (d_alloc_n d) -> handle m d lib p g ->
  munch [(io,io+len);(top-kstack,top);(p,p+248)] m final -> wmono psegsAUS m final ->
  mem_inv psegsAUS final -> stk psegsAUS final lo top ->
  GzipGetcIdleAU.native_post D sp (wz RATP_A) L R lb lib fk (X d lib p g len) lo m s d final lib fc B R.
Proof.
  intros top depth width B47 orig frm ids hand writes wm mi stack.
  pose proof orig as (_ & _ & _ & _ & _ & sys0 & _ & _ & floor & entry_mi & _).
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys0) as (_ & _ & room). fold top in room.
  change (ATOP+4096<=lo) in floor. pose proof (@ATOP_lo rc) as low.
  destruct (split_writes _ _ _ _ writes wm) as (copied_only & rest & forward & final_writable).
  set (mp:=copied len m final) in *.
  assert (valid:mem_inv psegsAUS mp) by (apply S.split_mem_invA;assumption).
  pose proof (GzipReadStaticStoreAU.preserve D L R m mp s d lb lib fk sp lo B len width ltac:(lia)
      B47 orig copied_only forward valid) as pre.
  destruct (GzipGetcBufferedFrameAU.block m d lib p g hand) as (k & member & addr & size).
  assert (known:In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lib fk))
    by (apply in_or_app;left;apply in_map,in_or_app;right;exact member).
  pose proof (M.AI_block_bounds AI _ _ _ _ _ _ (proj1 pre) known) as (first_addr & _).
  change (B.AIMG_HI<=LibBlkMapA.ab3_addr k) in first_addr.
  pose proof (Heap.write_post D _ _ mp final s d _ lib _ sp fc _ _ (X d lib p g len) _
    pre B47 frm ids rest final_writable) as output. fold top in output.
  assert (heap_writes:GzCallAU.gz_wr_okA (GzCallAU.gz_blocksA lb lib fk)
      lo top [(top-kstack,top);(p,p+248)]).
  { constructor;[left;cbn;lia|]. constructor;[right;exists k;cbn;auto with zarith|constructor]. }
  specialize (output heap_writes). assert (window:forall z,p<=z<p+248 -> X d lib p g len z).
  { intros z within;left;left;change (p<=z<p+248);lia. }
  specialize (output ltac:(constructor;[left;cbn;lia|];constructor;[right;cbn;intros;apply window;lia|constructor]) mi stack).
  destruct output as [(pk & mi' & stk_after & aux & heap & map & same & sys & err & sched & keys & rt & fields) ext].
  split;[|exact ext]. do 6 (split;[assumption|]). split.
  - intros a range client outside. destruct (same a range client outside) as [eq wr].
    assert (away:~(io<=a<io+len)) by (intro hit;apply outside;left;right;exact hit).
    assert (oldbyte:mp (wa a)=m (wa a)) by (apply S.splitmA_out;rewrite wa_unsigned by lia;exact away).
    split;[exact (eq_trans eq oldbyte)|exact (wm (wa a))].
  - do 4 (split;[assumption|]). exact (conj rt fields).
Qed.

End Post.
