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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA SASpFrame DASImg RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzCallInstSA LibRepFullA stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA MinvcIoSA ArmFrameKitSA LibRepA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadStaticStoreA GzHeapWriteA GzipGetcBufferedFrameA GzipReadPublicA GzipGetcIdleA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
Import ListNotations.
Local Open Scope Z_scope.
Module S := stage_siteSA_io_proof.
Module O := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.
Module Heap := GzHeapWriteA.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.
Module C := GzCallInstSA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation io := AddrAS.d_sc_io.
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadBufferEditA.
Include GzipReadBufferEditA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzWriteSA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_dkitF.
Module Kit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverRuntimeKitA.
Module Rep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.
Module Stack := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_dkitF.
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation X d lib p g len := (fun a=>GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) p g a \/ GzReadP.in_buf io len a).
Section Post.
Context {rc:runConstT}.
Lemma for_handle D L R m final s d lb lib fk sp fc lo B p g len kstack :
  let top:=bv_unsigned sp in
  0<kstack<=D -> 0<=len<=32769 -> B<=2^47 ->
  Heap.call_pre D L R m s d lb lib fk sp (wz RATP_A) lo B ->
  Kit.pointer m -> frm0 fc -> GzCallA.gz_ids_okA (d_blocks d) (d_alloc_n d) -> handle m d lib p g ->
  munch [(io,io+len);(top-kstack,top);(p,p+248)] m final -> wmono psegsAS m final ->
  mem_inv psegsAS final -> stk psegsAS final lo top ->
  GzipGetcIdleA.native_post D sp (wz RATP_A) L R lb lib fk (X d lib p g len) lo m s d final lib fc B R.
Proof.
  intros top depth width B47 orig pointer frm ids hand writes wm mi stack.
  pose proof orig as (_ & _ & _ & _ & _ & sys0 & _ & _ & floor & entry_mi & _).
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys0) as (_ & _ & room). fold top in room.
  change (ATOP+4096<=lo) in floor. pose proof (@ATOP_lo rc) as low.
  destruct (split_writes _ _ _ _ writes wm) as (copied_only & rest & forward & final_writable).
  set (mp:=copied len m final) in *.
  assert (valid:mem_inv psegsAS mp) by (apply S.split_mem_invA;assumption).
  pose proof (GzipReadStaticStoreA.preserve D L R m mp s d lb lib fk sp lo B len width ltac:(lia)
      B47 orig copied_only forward valid) as pre.
  destruct (GzipGetcBufferedFrameA.block m d lib p g hand) as (k & member & addr & size).
  assert (known:In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA lb lib fk))
    by (apply in_or_app;left;apply in_map,in_or_app;right;exact member).
  pose proof (M.AI_block_bounds AI _ _ _ _ _ _ (proj1 pre) known) as (first_addr & _).
  change (B.AIMG_HI<=LibBlkMapA.ab3_addr k) in first_addr.
  pose proof (Heap.write_post D _ _ mp final s d _ lib _ sp fc _ _ (X d lib p g len) _
    pre B47 frm ids rest final_writable) as output. fold top in output.
  assert (heap_writes:GzCallA.gz_wr_okA (GzCallA.gz_blocksA lb lib fk)
      lo top [(top-kstack,top);(p,p+248)]).
  { constructor;[left;cbn;lia|]. constructor;[right;exists k;cbn;auto with zarith|constructor]. }
  specialize (output heap_writes). assert (window:forall z,p<=z<p+248 -> X d lib p g len z).
  { intros z within;left;left;change (p<=z<p+248);lia. }
  specialize (output ltac:(constructor;[left;cbn;lia|];constructor;[right;cbn;intros;apply window;lia|constructor]) mi stack).
  destruct output as [(pk & mi' & stk_after & aux & heap & map & same & sys & err & sched & keys & rt & fields) ext].
  assert (ptr:Kit.pointer final).
  { eapply rw_cells_transport;[exact pointer|exact writes|exact wm|].
    cbn [disjoint_from cells_size csize]. change (AddrAS.img_hi<=LibBlkMapA.ab3_addr k) in first_addr.
    change (LibBlkMapA.ab3_addr k=p) in addr.
    assert (io+32769<=AddrAS.d__ZN14__interception13real_strerrorE \/ AddrAS.d__ZN14__interception13real_strerrorE+8<=io)
      by (vm_compute;auto with congruence).
    assert (AddrAS.d__ZN14__interception13real_strerrorE+8<=AddrAS.img_hi) by (vm_compute;congruence).
    assert (AddrAS.img_hi<ATOP_MIN) by (vm_compute;congruence). unfold ATOP_MIN in *;intuition lia. }
  split;[|exact ext]. do 6 (split;[assumption|]). split.
  - intros a range client outside. destruct (same a range client outside) as [eq wr].
    assert (away:~(io<=a<io+len)) by (intro hit;apply outside;left;right;exact hit).
    assert (oldbyte:mp (wa a)=m (wa a)) by (apply S.splitmA_out;rewrite wa_unsigned by lia;exact away).
    split;[exact (eq_trans eq oldbyte)|exact (wm (wa a))].
  - do 4 (split;[assumption|]). split;[exact (Kit.runtime _ _ _ _ _ ptr heap rt)|exact fields].
Qed.

Lemma for_call D L R m final s d lb lib fk sp fc lo B p g len kstack :
  let top:=bv_unsigned sp in
  0<kstack<=D -> 0<=len<=32769 -> B<=2^47 ->
  Heap.call_pre D L R m s d lb lib fk sp (wz RATP_A) lo B ->
  Kit.pointer m -> frm0 fc -> GzCallA.gz_ids_okA (d_blocks d) (d_alloc_n d) -> handle m d lib p g ->
  munch [(io,io+len);(top-kstack,top);(p,p+4);(p+8,p+24)] m final -> wmono psegsAS m final ->
  mem_inv psegsAS final -> stk psegsAS final lo top ->
  GzipGetcIdleA.native_post D sp (wz RATP_A) L R lb lib fk (X d lib p g len) lo m s d final lib fc B R.
Proof.
  intros top depth width B47 pre pointer frm ids hand writes wm mi stack.
  eapply (for_handle D L R m final s d lb lib fk sp fc lo B p g len kstack);try eassumption.
  eapply munch_weaken;[|exact writes]. intros z out;cbn [outside] in *;intuition lia.
Qed.

Lemma buffered F FB R d s m final c la lib fc p g (n:nat) bytes D :
  let top:=ac_s1 F in let len:=Z.of_nat n in
  actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> B.ablk FB (FB+1024) -> fpA F R ->
  O.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib (wz (zt_errno (d_t d))) -> dinv d ->
  Kit.kit m -> frm0 fc -> handle m d lib p g -> 4448<=D<=ARM_STACK_A-SA_DS_FRAME -> len<=32769 ->
  munch [(io,io+len);(top-4448,top);(p,p+4);(p+8,p+24)] m final -> wmono psegsAS m final ->
  mem_inv psegsAS final -> stk psegsAS final (ac_lo F) top -> rw_cells psegsAS final io [CB n bytes] ->
  GzipGetcIdleA.native_post D (wz top) (wz RATP_A) (ac_L F) R (ac_lb F++la) lib (ac_fk (arm_ctxA F FB))
    (X d lib p g len) (ac_lo F) m s d final lib fc (ac_ab F) R.
Proof.
  intros top len ok sp block fp opened inv kit frm hand depth width writes wm mi stack prefix.
  pose proof ok as (_ & floor & room & loB & B47 & _).
  pose proof (@ATOP_lo rc) as low. unfold ATOP_MIN in low.
  assert (bounds:0<=top<2^64 /\ ac_lo F+4096<=top-4448 /\ top<=ac_sp F)
    by (unfold top,ARM_STACK_A,SA_DS_FRAME in *;lia).
  assert (lit:bv_unsigned (wz top)=top) by (apply wa_unsigned;lia).
  pose proof (Heap.make_pre F FB R d s m c la lib _ top D ok sp fp opened inv ltac:(lia)
    ltac:(unfold top;lia) ltac:(apply Z.le_refl)) as pre.
  eapply for_call with (kstack:=4448);try solve [eassumption|exact (proj2 kit)|exact (di_ids _ inv)|lia|rewrite lit;assumption].
Qed.
End Post.
