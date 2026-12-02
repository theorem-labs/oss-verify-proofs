(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Tac Walk RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipAvailBytes GzipAvailModel GzipAvailFailedModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP Pf.GzqRepCellsP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA GzHandleSAU LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU GzRepsCKeepAU GzLeafKeepAU GzLeafStateAU AddrAUS GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailKeepAU GzipAvailFailedContentsAU GzipAvailKitAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module E:=GzipAvailKeepAU. Module B:=GzipAvailFailedContentsAU. Module V:=GzipAvailModel.
Module H:=GzipAvailFailedModel. Module F:=GzipAvailFrameAU. Module K:=GzipAvailCellsAU. Module M:=GzipAvailMoveAU.
Module I:=GzipAvailInputAU. Module X:=GzipAvailEffectAU. Module P:=GzipAvailPrepareAU.
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation wz:=(Z_to_bv 64). Local Notation count b:=(Z.of_nat (length b)).
Definition writes low top p base cap tp := (p+76,p+80)::F.writes low top tp base cap.

Lemma cells m mf p g bi ii got er pa ma ia oa nx st jk hw ef rs fn ni no ao pd1 pd2 zr1 zr2 :
  let cs:=GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pd1 pd2 zr1 zr2 in
  let h:=H.before g bi ii got er in rw_cells psegsAUS m p cs -> wmono psegsAUS m mf ->
  (forall a,p<=a<p+248 -> ~(p+76<=a<p+80) -> mf (wa a)=m (wa a)) ->
  rw_cells psegsAUS mf (p+76) [C4 (wz (H.retry er))] ->
  rw_cells psegsAUS mf p (GzStateP.gz_cells h pa ma ia oa nx st jk hw ef rs fn ni no ao pd1 pd2 zr1 zr2).
Proof.
  intros cs h old mono same retry. unfold h;rewrite H.before_set.
  set (new:=GzStateP.gz_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
  assert (part:forall i j,(forall a,p+Z.of_nat (cells_size (firstn i cs))<=a<
    p+Z.of_nat (cells_size (firstn i cs))+Z.of_nat (cells_size (firstn j (skipn i cs))) -> p<=a<p+248 /\ ~(p+76<=a<p+80)) ->
    rw_cells psegsAUS mf (p+Z.of_nat (cells_size (firstn i cs))) (firstn j (skipn i cs))).
  { intros i j bounds; eapply GzStateP.rw_cells_agree;[apply GzqRepCellsP.rw_cells_slice;exact old|exact mono|].
    intros a range;destruct (bounds a range);auto. }
  change (rw_cells psegsAUS mf p (firstn 14 new++firstn 1 (skipn 14 new)++skipn 15 new)).
  apply (K.join _ p _ (p+76));[| |reflexivity].
  1: replace p with (p+0) at 1 by lia;apply (part 0%nat 14%nat).
  2: apply (K.join _ (p+76) _ (p+80));[exact retry|apply (part 15%nat 40%nat)|unfold new;cbn;lia].
  all:intros a range;unfold cs in range;cbn [GzStateP.gz_cells cells_size csize GzStateP.c4 GzStateP.c8 firstn skipn] in range;intuition lia.
Qed.

Section Return.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem rebuild D T L R m mf st d lb lib fk ra sp tp fc lo B p g bi ii obj self nin off bs got er :
  let table:=bmapA (DState.d_blocks d) lib in let base:=ab3_addr obj in let ai:=gz_avail_in g in let h:=H.before g bi ii got er in
  F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> rep m table p g -> gz_in_heapA table g (lb++lib) ->
  0<gz_size g -> ai+count got<=gz_size g -> Forall (fun b:Z=>0<=b<256) got ->
  I.input m table p g bi ii obj nin off bs -> P.blocks table lib p g bi obj self ->
  rw_cells psegsAUS mf (p+76) [C4 (wz (H.retry er))] ->
  rw_cells psegsAUS mf base [CB (length bs) (GzipAvailBytes.replace_bytes (M.compact bs ai off) (Z.to_nat ai) got)] ->
  shz psegsAUS mf base (gz_size g) -> gz_blkA mf p ->
  munch (writes (bv_unsigned sp-D) (bv_unsigned sp) p base (gz_size g) tp) m mf -> wmono psegsAUS m mf ->
  rep mf table p h /\ gz_in_heapA table h lib.
Proof.
  intros table base ai h entry old owned size fit bytes input blocks retry data clean gz effects mono.
  pose proof input as [oldin hit cap extent pending offbound cursor original len live shadow _ _ _ _]. fold ai in pending.
  destruct old as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2 &
      selfmap & initial & lp & lq & lr & ls & ranges & rest & empty & mode & apart & blk).
  assert (wide:munch (X.writes (bv_unsigned sp-D) (bv_unsigned sp) p base (gz_size g) tp) m mf).
  { eapply munch_weaken;[|exact effects]. intros x away;unfold writes,X.writes,GzipAvailFinishAU.stores,F.writes in *;cbn [app outside] in *;tauto. }
  destruct (E.preserve resv D T L R m mf st d lb lib fk ra sp tp fc lo B p g bi ii obj self
       entry blocks owned apart oldin hit extent wide mono) as (_ & _ & others).
  assert (same:forall a,p<=a<p+248 -> ~(p+76<=a<p+80) -> mf (wa a)=m (wa a)).
  { pose proof entry as [(_ & _ & _ & _ & _ & sys & _ & _ & low & _) (thread & _)].
    destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & floor).
    pose proof blocks as [_ above end_ _ _ addr slab begin limit separated _].
    change (ATOP+4096<=lo) in low;pose proof (@ATOP_hi rc).
    assert (fixed:0<AddrAUS.img_hi /\ TrampSysStmt.SYS_END AddrAUS.d_fabsent<=AddrAUS.img_hi /\
      errno_addr (wz C.gzc_RATPA)+4<=AddrAUS.img_hi) by (repeat split;first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity]).
    intros a inside untouched;apply effects;rewrite wa_unsigned by lia.
    unfold writes,F.writes,TrampSysStmt.errno_ivl;rewrite thread;cbn [outside];unfold base;intuition lia. }
  assert (ident:ia=base).
  { destruct rest as (_ & _ & _ & _ & buffers & _). destruct (buffers ltac:(unfold GzStateP.gz_bufs;rewrite (proj2 (Z.eqb_neq (gz_size g) 0) ltac:(lia));reflexivity)) as [bf _].
    unfold GzLeafStateAU.buf_okA in bf;rewrite oldin in bf. destruct bf as [(k & mapped & addr & rooms) _].
    rewrite hit in mapped;injection mapped as eqn;subst k;exact (eq_sym addr). }
  assert (valid:Forall (fun b:Z=>0<=b<256) ii).
  { destruct ranges as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & bound & _) & _).
    now rewrite oldin in bound. }
  subst ia. split.
  - eapply (GzipAvailKitAU.pf_rep_refillAU _ _ (GzLeafKeepAU.gz_defrep_frame_of_keepA _ GzRepsCKeepAU.gz_defrepCA_keepA)
       (GzLeafKeepAU.gz_infrep_frame_of_keepA _ GzRepsCKeepAU.gz_infrepCA_keepA) m mf table p g h
       pa ma base oa nx st0 jk hw ef rs fn ni no ao pd1 pd2 zr1 zr2 bi ii (V.contents g ii got)).
    all:first [assumption|solve [unfold h;rewrite H.before_set;reflexivity]|eapply H.ranges_before;[exact ranges|exact oldin|lia|exact bytes]|idtac].
    + exact (cells _ _ _ _ _ _ _ er _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ initial mono same retry).
    + exact (B.buffer m mf table p g bi ii obj nin off bs got er input valid fit data clean).
  - assert (names:gz_blks h=gz_blks g) by (unfold h;rewrite H.before_set;unfold gz_blks;rewrite oldin;reflexivity).
    destruct owned as (unique & present & ids). unfold gz_in_heapA;rewrite names. split;[exact unique|]. split;[|exact ids].
    intros id member;destruct (present id member) as (k & lookup & _);exists k;split;[exact lookup|eapply bmapA_In;exact lookup].
Qed.
End Return.
