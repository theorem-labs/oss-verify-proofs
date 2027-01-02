(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame Cells SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadFileModel GzReadM GzGrowS_proof GzBoundS DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzStateRebuildP Pf.GzqRepCellsP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU GzLeafStateAU GzLeafRebuildAU GzLeafKeepAU
  GzRepsCAU GzRepsCKeepAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailCellsAU GzipAvailFrameAU GzipAvailOuterAU GzipRuntimePinAU WriterCommitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileHandleA.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipAvailFrameAU. Module C:=GzCallInstSAU. Module P:=GzStateP.
Local Notation wz:=(Z_to_bv 64). Local Notation img:=psegsAUS.
Local Notation step:=GzipReadFileModel.advance. Local Notation room:=GzipReadFileHandleA.room.
Local Notation table d lib:=(bmapA (DState.d_blocks d) lib).
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pin:=(GzipRuntimePinAU.pin img AciLocaleSAU.LOCP_SAU).

Lemma fields m mf p g n pa ma ia oa nx st jk hw ef rs fn ni no ao pd1 pd2 zr1 zr2 :
  let cs:=fun h=>P.gz_cells h pa ma ia oa nx st jk hw ef rs fn ni no ao pd1 pd2 zr1 zr2 in
  rw_cells img m p (cs g) -> munch [(p+16,p+24)] m mf -> wmono img m mf ->
  rw_cells img mf (p+16) [C8 (wz (gz_pos g+n))] -> SysState.s64 (gz_pos g+n)=gz_pos g+n ->
  rw_cells img mf p (cs (step g n)).
Proof.
  intros cs before stores mono pos same.
  set (first:=firstn 3 (cs g)). set (last:=skipn 4 (cs g)).
  change (rw_cells img mf p (first++[C8 (wz (SysState.s64 (gz_pos g+n)))]++last)). rewrite same.
  apply (GzipAvailCellsAU.join _ p _ (p+16));[| |unfold first,cs;cbn;lia].
  - replace p with (p+0) at 1 by ring. eapply rw_cells_transport;[exact (GzqRepCellsP.rw_cells_slice img m p (cs g) 0 3 before)|exact stores|exact mono|].
    change (disjoint_from [(p+16,p+24)] (p+0) 16);cbn [disjoint_from];intuition lia.
  - apply (GzipAvailCellsAU.join _ (p+16) _ (p+24));[exact pos| |cbn;lia].
    eapply rw_cells_transport;[exact (GzqRepCellsP.rw_cells_slice img m p (cs g) 4 28 before)|exact stores|exact mono|].
    change (disjoint_from [(p+16,p+24)] (p+24) 224);cbn [disjoint_from];intuition lia.
Qed.

Theorem represented {rc:runConstT} resv D T L R m mf st d lb lib fk ra sp tp fc lo B p g n :
  F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> hand m d lib p g -> gz_mode g=GZ_READ ->
  0<=n -> room g n -> munch [(p+16,p+24)] m mf -> wmono img m mf ->
  rw_cells img mf (p+16) [C8 (wz (gz_pos g+n))] -> hand mf d lib p (step g n).
Proof.
  intros call (before & owned) mode positive bound stores mono pos. destruct before as (physical & inputs & writes).
  pose proof physical as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2 &
    self & cells & l1 & l2 & l3 & l4 & ranges & rest & bufs & modes & apart & blk).
  destruct (GzipReadFileHandleA.offsets_room g n ranges bound positive) as (same & valid).
  destruct (inputs mode) as (rh & wq & ui & wb & copy).
  assert (rh1:GzReadM.gz_rhinv (step g n)).
  { eapply GzGrowS_proof.rhinv_xfer;[exact rh| | |]. all:destruct rh as (_ & _ & _ & hv & nx0 & _ & _ & sk & _);assumption. }
  split;[|exact owned]. split;[|split;[intros _;exact (conj rh1 (conj wq (conj ui (conj wb copy))))|
    intros write;change (gz_mode g=GZ_WRITE) in write;rewrite mode in write;discriminate]].
  pose proof call as [(heap & _) _]. pose proof (proj2 (proj2 blk)) as band.
  assert (bounds:forall id k,table d lib id=Some k -> 0<=ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=ATOP).
  { intros id k hit. assert (listed:In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lib fk))
      by (apply in_or_app;left;apply in_map,in_or_app;right;eapply bmapA_In;exact hit).
    exact (C.gzc_aheap_below_lawA AInstanceFSAU.AI_SA _ _ _ _ _ _ heap listed). }
  pose proof (@ATOP_hi rc) as cap.
  assert (inrange:forall a,p<=a<p+248 \/ gz_blks_fpA (table d lib) (gz_ownedA g) a -> 0<=a<2^47).
  { intros a [head|(id & k & _ & hit & inside)];[unfold amem_rng,HIGHMEM_LO,SHB in band;lia|pose proof (bounds _ _ hit);unfold ATOP_MAX in cap;lia]. }
  assert (shadow:forall a,0<=a<2^47 -> mf (wa (shadow_of a))=m (wa (shadow_of a))).
  { intros a good. assert (shade:SHB<=shadow_of a<HIGHMEM_LO) by
      (unfold shadow_of,SHB,HIGHMEM_LO;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
    apply stores;rewrite wa_unsigned by (unfold SHB,HIGHMEM_LO in shade;lia).
    cbn [outside];unfold amem_rng,HIGHMEM_LO,SHB in *;intuition lia. }
  eapply (GzLeafRebuildAU.gzrepA_rebuild GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m mf (table d lib) p g (step g n)
    pa ma ia oa nx st0 jk hw ef rs fn ni no ao pd1 pd2 zr1 zr2).
  all:try first [eassumption|apply GzLeafKeepAU.gz_defrep_frame_of_keepA,GzRepsCKeepAU.gz_defrepCA_keepA|
    apply GzLeafKeepAU.gz_infrep_frame_of_keepA,GzRepsCKeepAU.gz_infrepCA_keepA|
    solve [unfold GzStateRebuildP.gz_same_blocks;repeat split;auto]].
  - split;[|split].
    + intros a hit off;apply stores;rewrite wa_unsigned by (pose proof (inrange _ hit);lia).
      unfold P.gz_state_w in off;cbn [outside];intuition lia.
    + intros a hit;apply shadow,inrange;exact hit.
    + intros id k _ hit;apply shadow;pose proof (bounds _ _ hit);unfold ATOP_MAX in cap;lia.
  - eapply fields;first [eassumption|exact cells].
Qed.

Theorem field_effect {rc:runConstT} resv D T L R m mf st d lb lib fk ra sp tp fc lo B p g off n :
  0<D -> F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> hand m d lib p g ->
  0<=off -> 0<=n -> off+n<=248 -> munch [(p+off,p+off+n)] m mf -> wmono img m mf -> mem_inv img mf ->
  F.post D sp tp L R lb lib fk (fun a=>p+off<=a<p+off+n) lo m st d mf lib fc B R /\
  F.pre resv D T L R mf st d lb lib fk ra sp tp fc lo B /\ pin mf tp.
Proof.
  intros deep call pinned hand0 left width fit store mono valid.
  pose proof call as [(heap & _ & _ & _ & _ & sys & errno & _ & _ & _) (thread & _)].
  pose proof (proj1 (proj1 hand0)) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & (obj & hit & addr & size) & _).
  assert (owned:In obj lib) by (eapply bmapA_In;exact hit).
  assert (listed:In (GzCallAU.to_ablockS obj) (GzCallAU.gz_blocksA lb lib fk))
    by (apply in_or_app;left;apply in_map,in_or_app;now right).
  pose proof (C.gzc_aheap_above_imgA AInstanceFSAU.AI_SA _ _ _ _ _ _ heap listed) as above.
  change (AddrAUS.img_hi<=ab3_addr obj) in above.
  pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (system & stack & floor).
  assert (static:TrampSysStmt.SYS_END AddrAUS.d_fabsent<=AddrAUS.img_hi /\ C.gzc_errno_addrA (wz C.gzc_RATPA)+4<=AddrAUS.img_hi)
    by (split;apply Z.leb_le;reflexivity).
  assert (post:F.post D sp tp L R lb lib fk (fun a=>p+off<=a<p+off+n) lo m st (F.state d (DslZlibS.zt_sys (DState.d_t d))
     (DslZlibS.zt_errno (DState.d_t d))) mf lib fc B R).
  { eapply (F.restore resv D T L R m mf st d lb lib fk ra sp tp fc lo B lo (bv_unsigned sp) (p+off) n obj);
      first [exact call|exact owned|exact mono|exact valid|lia|idtac].
    - eapply munch_weaken;[|exact store]. intros address free;unfold F.writes in free;cbn [outside] in *;tauto.
    - apply WriterCommitAU.stack_up with (m:=m);[exact stack|exact mono|].
      pose proof (proj1 call) as (_ & _ & _ & _ & _ & _ & _ & _ & fl & _). change (ATOP+4096<=lo) in fl.
      pose proof (@ATOP_lo rc);assert (AddrAUS.img_hi<2147450880) by (apply Z.ltb_lt;reflexivity);lia.
    - eapply ASpPresSAU.sys_cells_munchSAU;[exact system|exact store|]. cbn [disjoint_from];intuition lia.
    - eapply rw_cells_transport;[exact (proj1 errno)|exact store|exact mono|]. rewrite thread;cbn [disjoint_from cells_size csize];intuition lia. }
  destruct (F.next resv D T L R m mf st d lb lib fk ra sp tp fc lo B (p+off) n obj _ _ deep call (proj1 pinned) owned
      ltac:(lia) ltac:(lia) post) as (pre & weak & strong).
  rewrite GzipAvailOuterAU.state_same in post,pre. exact (conj post (conj pre (strong pinned))).
Qed.
