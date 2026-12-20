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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailFrameAU GzipAvailInputAU GzipAvailReadAU
  GzipRuntimePinAU GzipOpenSystemAU.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipAvailFrameAU. Module C:=GzCallInstSAU. Module S:=TrampSysStmt2SAU. Module P:=TrampSysStmt.
Local Notation mem:=(word->option byte). Local Notation wz:=(Z_to_bv 64). Local Notation depth:=S.READ_DEPTH_A.
Local Notation weak:=(GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation strong:=(GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).

Definition replace_bytes := GzipAvailBytes.replace_bytes.

Lemma parts m a (old:list byte) (i:nat) : (i<=length old)%nat ->
  rw_cells psegsAUS m a [CB (length old) old] ->
  rw_cells psegsAUS m a [CB i (firstn i old)] /\
  rw_cells psegsAUS m (a+Z.of_nat i) [CB (length old-i) (skipn i old)].
Proof.
  intros range old_cell.
  assert (pair:rw_cells psegsAUS m a ([CB i (firstn i old)]++[CB (length old-i) (skipn i old)])).
  { eapply rw_cells_recast;[exact old_cell| | |].
    - cbn [app cells_wf cell_wf];rewrite length_firstn,length_skipn;repeat split;lia.
    - cbn [app cells_bytes cbytes];rewrite !app_nil_r;apply firstn_skipn.
    - cbn [app cells_size csize];lia. }
  apply Stdio_pure.rw_cells_app in pair. cbn [cells_size csize] in pair. now rewrite Nat.add_0_r in pair.
Qed.

Inductive destination := Allocated (obj : AsanCtrl.aptr * Z * Z) | Direct (offset : Z).

Definition address place :=
  match place with Allocated obj => ab3_addr obj | Direct off => AddrAUS.d_sc_io + off end.

Definition available {rc : runConstT} place lib cap used :=
  match place with
  | Allocated obj =>
      In obj lib /\ AddrAUS.img_hi <= ab3_addr obj /\ cap <= ab3_size obj /\
      ab3_addr obj + ab3_size obj <= ATOP /\ amem_rng (ab3_addr obj) cap /\ cap <= 131072
  | Direct off => 0 <= off /\ off + cap <= 32768 /\ used < cap
  end.

Section Transfer.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition transfer (place:destination) :=
  forall (T:Z) L R m st d lb lib fk lo B (old:list byte) (already fd:Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    (fr:bvmap 5 word) (fc:bv 32) r err bs sy,
  let base:=address place in let cap:=Z.of_nat (length old) in let dst:=base+already in let room:=cap-already in
  let X:=F.writes (bv_unsigned sp-depth) (bv_unsigned sp) tp dst room in
  F.pre resv depth T L R m st d lb lib fk ra sp tp fc lo B -> weak m tp ->
  available place lib cap already -> shz psegsAUS m base cap -> 0<=already<=cap -> 0<cap -> -2^31<=fd<2^31 ->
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

Theorem call obj : transfer (Allocated obj).
Proof.
  intros T L R m st d lb lib fk lo B old already fd
    ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc r err bs sy
    base cap dst room X entry locale area shadow part width fd32 contents model.
  cbn [address] in base. cbn [available] in area.
  destruct area as (member & above & size & below & application & limit).
  pose proof (conj shadow application) as owned.
  assert (bounded:0<cap<=131072) by (split;assumption).
  pose proof entry as [(_ & _ & _ & _ & ceiling & sys0 & _ & _ & floor & _ & _ & _ & stack_shadow & _)
    (thread & _ & _ & _ & top_bound & _)].
  pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys0) as (_ & _ & space).
  change (ATOP+4096<=lo) in floor. change (lo<=bv_unsigned sp-depth) in space.
  set (i:=Z.to_nat already). assert (iZ:Z.of_nat i=already) by (unfold i;lia).
  assert (caplen:Z.of_nat (length old)=cap) by reflexivity.
  destruct (parts m base old i ltac:(lia) contents) as (prefix & spare).
  rewrite iZ in spare. replace (length old-i)%nat with (Z.to_nat room) in spare by (unfold room;lia).
  assert (small:Z.min room (2^30)=room) by (unfold room;apply Z.min_l;lia).
  pose proof (GzipAvailReadAU.call resv T L R m st d lb lib fk lo B obj cap already fd (skipn i old)
    ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc r err bs sy) as read.
  cbv zeta in read. fold base dst room in read. rewrite small in read.
  specialize (read entry member above size below owned part fd32 spare model).
  eapply evtF_mono;[exact read|].
  intros ms (i0 & i1 & i2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & i3 & i4 & i5 & i6 & mf & -> &
    raw & mono & valid & stack & sys & errno & written & clean).
  do 15 eexists. split;[reflexivity|].
  assert (actual:munch X m mf).
  { eapply (GzipOpenSystemAU.strip_shadow_writes sp depth);[pose proof (@ATOP_lo rc);lia|change (0<4144);lia|lia|exact stack_shadow|exact clean|].
    intros x away;apply raw. unfold X,F.writes,P.errno_ivl,S.stk_shadow_ivlA in *;cbn [outside] in away |- *;tauto. }
  split;[exact actual|]. split;[exact mono|].
  assert (fixed:0<AddrAUS.img_hi /\ P.SYS_END AddrAUS.d_fabsent<=AddrAUS.img_hi /\
    errno_addr (wz C.gzc_RATPA)+4<=AddrAUS.img_hi /\ AddrAUS.img_hi<=SHB)
    by (repeat split;first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity]).
  assert (range:Z.of_nat (length bs)<=room).
  { pose proof (GzReadFacts.sys_read_len (DslZlibS.zt_sys (DState.d_t d)) (bv_unsigned (wz (DslZlibS.zt_errno (DState.d_t d)))) fd room false ltac:(unfold room;lia)) as result.
    rewrite model in result;exact result. }
  split.
  { assert (prior:rw_cells psegsAUS mf base [CB i (firstn i old)]).
    { eapply rw_cells_transport;[exact prefix|exact actual|exact mono|]. unfold X,F.writes,P.errno_ivl. rewrite thread.
      cbn [cells_size csize disjoint_from]. rewrite Nat.add_0_r. unfold room,dst in *;intuition lia. }
    assert (nonnull:dst<>0) by (unfold dst;intuition lia). specialize (written nonnull).
    assert (all:rw_cells psegsAUS mf base
      ([CB i (firstn i old)]++[CB (length bs) (map (Z_to_bv 8) bs);CB (Z.to_nat room-length bs) (skipn (length bs) (skipn i old))])).
    { apply Stdio_pure.rw_cells_app. split;[exact prior|]. cbn [cells_size csize]. rewrite Nat.add_0_r,iZ;exact written. }
    cbn [app] in all. destruct (GzipAvailInputAU.flatten _ _ _ _ _ _ _ _ all) as (flat & l1 & l2 & l3).
    unfold replace_bytes,GzipAvailBytes.replace_bytes. fold i. rewrite skipn_skipn,Nat.add_comm in flat. rewrite skipn_skipn,Nat.add_comm in l3.
    replace (length old) with (length (firstn i old++map (Z_to_bv 8) bs++skipn (i+length bs) old)).
    - exact flat.
    - rewrite !length_app,l1,l2,l3;unfold room in *;lia. }
  split.
  { destruct owned as (before & app).
    assert (kept:forall y,base<=y<base+cap -> mf (wa (shadow_of y))=m (wa (shadow_of y))).
    { intros y where_.
      assert (band:SHB<=shadow_of y<HIGHMEM_LO).
      { unfold shadow_of,HIGHMEM_LO,SHB. pose proof (@ATOP_hi rc).
        rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations;intuition lia. }
      assert (address:0<=shadow_of y<2^64) by (unfold SHB,HIGHMEM_LO in band;lia).
      apply actual. unfold X,F.writes,P.errno_ivl. rewrite thread. cbn [outside]. rewrite wa_unsigned by exact address.
      pose proof (@ATOP_lo rc). unfold dst,room in *. unfold amem_rng,HIGHMEM_LO,SHB in app,band,fixed |- *;intuition lia. }
    eapply (GzLeafStateAU.shz_agreeA psegsAUS m mf base cap);[intuition lia|exact before|apply kept;lia|exact kept]. }
  pose proof (F.restore resv depth T L R m mf st d lb lib fk ra sp tp fc lo B (bv_unsigned sp-depth) (bv_unsigned sp)
    dst room obj sy err entry member space (Z.le_refl _) ltac:(unfold dst;lia) ltac:(unfold dst,room;lia)
    actual mono valid stack sys errno) as returned.
  exact (F.next resv depth T L R m mf st d lb lib fk ra sp tp fc lo B dst room obj sy err
    ltac:(change (0<4144);lia) entry locale member ltac:(unfold dst;lia) ltac:(unfold dst,room;lia) returned).
Qed.
End Transfer.
