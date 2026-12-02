(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame InitMem SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState GzReadFacts GzipAvailBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU GzLeafStateAU TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailFrameAU GzipAvailInputAU GzipBulkFileReadAU
  GzipRuntimePinAU GzipOpenSystemAU.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipAvailFrameAU. Module C:=GzCallInstSAU. Module S:=TrampSysStmt2SAU. Module P:=TrampSysStmt.
Local Notation mem:=(word->option byte). Local Notation wz:=(Z_to_bv 64). Local Notation depth:=S.READ_DEPTH_A.
Local Notation weak:=(GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation strong:=(GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).

Local Notation replace_bytes:=GzipAvailBytes.replace_bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailTransferAU GzipBulkFileFrameAU GzipPrintfTailPinAU GzipPrintShadowAU GzipInterceptorPointerAU BufferSourceAU.
Section Transfer.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem call (T:Z) L R m st d lb lib fk lo B (offset:Z) (old:list byte) (already fd:Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    (fr:bvmap 5 word) (fc:bv 32) r err bs sy :
  let base:=AddrAUS.d_sc_io+offset in let cap:=Z.of_nat (length old) in let dst:=base+already in let room:=cap-already in
  let X:=F.writes (bv_unsigned sp-depth) (bv_unsigned sp) tp dst room in
  F.pre resv depth T L R m st d lb lib fk ra sp tp fc lo B -> weak m tp ->
  0<=offset -> offset+cap<=32768 -> 0<=already<cap -> -2^31<=fd<2^31 ->
  rw_cells psegsAUS m base [CB (length old) old] ->
  SysState.sys_read (DslZlibS.zt_sys (DState.d_t d)) (bv_unsigned (wz (DslZlibS.zt_errno (DState.d_t d)))) fd room false=(r,err,bs,sy) ->
  evtF psegsAUS R (fun ms=>exists i0 i1 i2 b1 b2 b3 b4 b5 b6 b7 i3 i4 i5 i6 mf,
    ms=MS (mkR ra sp gp tp i0 i1 i2 s0 s1 (wz r) b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 i3 i4 i5 i6)
      fr (ret_pc ra) fc None mf (seg_rom psegsAUS) /\
    munch X m mf /\ wmono psegsAUS m mf /\
    rw_cells psegsAUS mf base [CB (length old) (replace_bytes old (Z.to_nat already) bs)] /\
    shz psegsAUS mf base cap /\ F.pre resv depth T L R mf st (F.state d sy err) lb lib fk ra sp tp fc lo B /\
    weak mf tp /\ (strong m tp -> strong mf tp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz fd) (wz dst) (wz room) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz AddrAUS.f_tramp_sys_read) fc None m (seg_rom psegsAUS)).
Proof.
  intros base cap dst room X entry locale above below part fd32 contents model.
  pose proof entry as [(_ & _ & _ & _ & ceiling & sys0 & _ & _ & floor & _ & _ & _ & stack_shadow & _)
    (thread & _ & _ & _ & top_bound & _)].
  pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys0) as (_ & _ & space).
  change (ATOP+4096<=lo) in floor. change (lo<=bv_unsigned sp-depth) in space.
  set (i:=Z.to_nat already). assert (iZ:Z.of_nat i=already) by (unfold i;lia).
  assert (caplen:Z.of_nat (length old)=cap) by reflexivity.
  destruct (GzipAvailTransferAU.parts m base old i ltac:(lia) contents) as (prefix & spare).
  rewrite iZ in spare. replace (length old-i)%nat with (Z.to_nat room) in spare by (unfold room;lia).
  pose proof (GzipBulkFileReadAU.call resv T L R m st d lb lib fk lo B (offset+already) room fd (skipn i old)
    ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc r err bs sy) as read.
  cbv zeta in read;replace (AddrAUS.d_sc_io+(offset+already)) with dst in read by (unfold dst,base;ring).
  specialize (read entry ltac:(lia) ltac:(unfold room;lia) ltac:(unfold room;lia) fd32 spare model).
  eapply evtF_mono;[exact read|].
  intros ms (i0 & i1 & i2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & i3 & i4 & i5 & i6 & mf & -> &
    raw & mono & valid & stack & sys & errno & written & clean).
  do 15 eexists. split;[reflexivity|].
  assert (actual:munch X m mf).
  { eapply (GzipOpenSystemAU.strip_shadow_writes sp depth);[pose proof (@ATOP_lo rc);lia|change (0<4144);lia|lia|exact stack_shadow|exact clean|].
    intros x away;apply raw. unfold X,F.writes,P.errno_ivl,S.stk_shadow_ivlA in *;cbn [outside] in away |- *;tauto. }
  split;[exact actual|]. split;[exact mono|].
  assert (fixed:0<AddrAUS.d_sc_io /\ AddrAUS.d_sc_io+32768<=P.PLAN_TAB AddrAUS.d_fabsent /\
    P.SYS_END AddrAUS.d_fabsent<=errno_addr (wz C.gzc_RATPA) /\ errno_addr (wz C.gzc_RATPA)+4<=C.gzc_RATPA-48 /\
    C.gzc_RATPA<=AciLocaleSAU.LOCP_SAU /\ AciLocaleSAU.LOCP_SAU+48<=AddrAUS.img_hi /\ AddrAUS.img_hi<=SHB /\
    AddrAUS.d_sc_io+32768<=ATOP_MIN /\ P.PLAN_TAB AddrAUS.d_fabsent<=P.SYS_END AddrAUS.d_fabsent)
    by (repeat split;first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity]).
  pose proof (@ATOP_lo rc).
  assert (range:Z.of_nat (length bs)<=room).
  { pose proof (GzReadFacts.sys_read_len (DslZlibS.zt_sys (DState.d_t d)) (bv_unsigned (wz (DslZlibS.zt_errno (DState.d_t d)))) fd room false ltac:(unfold room;lia)) as result.
    rewrite model in result;exact result. }
  split.
  { assert (prior:rw_cells psegsAUS mf base [CB i (firstn i old)]).
    { eapply rw_cells_transport;[exact prefix|exact actual|exact mono|]. unfold X,F.writes,P.errno_ivl. rewrite thread.
      cbn [cells_size csize disjoint_from]. rewrite Nat.add_0_r. unfold room,dst,base in *;repeat split;first [left;lia|right;lia|exact I]. }
    assert (nonnull:dst<>0) by (unfold dst,base;lia). specialize (written nonnull).
    assert (all:rw_cells psegsAUS mf base
      ([CB i (firstn i old)]++[CB (length bs) (map (Z_to_bv 8) bs);CB (Z.to_nat room-length bs) (skipn (length bs) (skipn i old))])).
    { apply Stdio_pure.rw_cells_app. split;[exact prior|]. cbn [cells_size csize]. rewrite Nat.add_0_r,iZ;exact written. }
    cbn [app] in all. destruct (GzipAvailInputAU.flatten _ _ _ _ _ _ _ _ all) as (flat & l1 & l2 & l3).
    unfold GzipAvailBytes.replace_bytes. fold i. rewrite skipn_skipn,Nat.add_comm in flat. rewrite skipn_skipn,Nat.add_comm in l3.
    replace (length old) with (length (firstn i old++map (Z_to_bv 8) bs++skipn (i+length bs) old)).
    - exact flat.
    - rewrite !length_app,l1,l2,l3;unfold room in *;lia. }
  pose proof (GzipBulkFileFrameAU.next_at resv T L R m mf st d lb lib fk ra sp tp fc lo B offset cap already sy err
    above part below entry locale) as restore.
  destruct (restore ltac:(replace (AddrAUS.d_sc_io+offset+already+(cap-already)) with (dst+room) by (unfold dst,base,room;ring);exact raw)
      mono valid stack clean sys errno) as (after & pinned & _).
  pose proof after as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & glob & _ & _ & (_ & _ & img & shadow) & _) _].
  destruct (BufferSourceAU.image_geometry_at false R mf offset cap above ltac:(lia) ltac:(change (offset+cap<=32769);lia)
      img shadow glob) as (addressable & _).
  split;[exact addressable|]. split;[exact after|]. split;[exact pinned|].
  intro original. eapply GzipPrintfTailPinAU.keep;[exact original|exact actual|exact mono|].
  intros a [anchor|[band_at|slot_at]];unfold X,F.writes,P.errno_ivl;rewrite thread;cbn [outside];unfold dst,base,room.
  - rewrite thread in anchor. change (C.gzc_RATPA-48<=a<C.gzc_RATPA-40 \/ AciLocaleSAU.LOCP_SAU+40<=a<AciLocaleSAU.LOCP_SAU+48) in anchor.
    unfold SHB,HIGHMEM_LO,ATOP_MIN in *;intuition lia.
  - pose proof (GzipPrintShadowAU.prefix_bounds _ band_at) as (_ & _ & band).
    unfold SHB,HIGHMEM_LO,ATOP_MIN in *;intuition lia.
  - unfold GzipInterceptorPointerAU.byte_at in slot_at.
    assert (C.gzc_RATPA<=AddrAUS.d__ZN14__interception13real_strerrorE /\ AddrAUS.d__ZN14__interception13real_strerrorE+8<=AddrAUS.img_hi \/
      P.SYS_END AddrAUS.d_fabsent<=AddrAUS.d__ZN14__interception13real_strerrorE /\
      AddrAUS.d__ZN14__interception13real_strerrorE+8<=errno_addr (wz C.gzc_RATPA) \/
      AddrAUS.d__ZN14__interception13real_strerrorE+8<=AddrAUS.d_sc_io)
      by (first [left;split;apply Z.leb_le;reflexivity|right;left;split;apply Z.leb_le;reflexivity|right;right;apply Z.leb_le;reflexivity]).
    unfold SHB,HIGHMEM_LO,ATOP_MIN in *;intuition lia.
Qed.
End Transfer.
