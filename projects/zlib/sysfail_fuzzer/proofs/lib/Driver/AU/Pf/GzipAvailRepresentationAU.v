(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Tac Walk RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzipAvailBytes GzipAvailModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU GzRepsCKeepAU GzLeafKeepAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailKeepAU GzipAvailContentsAU GzipAvailKitAU.
Import ListNotations. Local Open Scope Z_scope.
Module E:=GzipAvailKeepAU. Module B:=GzipAvailContentsAU. Module V:=GzipAvailModel.
Module F:=GzipAvailFrameAU. Module H:=GzipAvailCellsAU. Module M:=GzipAvailMoveAU.
Module I:=GzipAvailInputAU. Module X:=GzipAvailEffectAU. Module P:=GzipAvailPrepareAU. Module K:=GzipAvailFinishAU.
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation wz:=(Z_to_bv 64). Local Notation count b:=(Z.of_nat (length b)).
Section Return.
Context {rc:runConstT} (resv:list (Z*Z)).

Theorem rebuild_flag (again:bool) D T L R m mf st d lb lib fk ra sp tp fc lo B p g bi ii obj self nin off bs r got :
  let table:=bmapA (DState.d_blocks d) lib in let base:=ab3_addr obj in let ai:=gz_avail_in g in let h:=V.result_flag again g bi ii r got in
  F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> rep m table p g -> gz_in_heapA table g (lb++lib) ->
  gz_mode g=GZ_READ -> 0<gz_size g -> ai+count got<=gz_size g -> Forall (fun b:Z=>0<=b<256) got ->
  I.input m table p g bi ii obj nin off bs -> P.blocks table lib p g bi obj self ->
  K.written mf p base (ai+count got) (if r=?0 then 1 else 0) -> rw_cells psegsAUS mf (p+76) [C4 (wz (if again then 1 else 0))] ->
  rw_cells psegsAUS mf base [CB (length bs) (GzipAvailBytes.replace_bytes (M.compact bs ai off) (Z.to_nat ai) got)] ->
  shz psegsAUS mf base (gz_size g) -> gz_blkA mf p ->
  munch (X.writes (bv_unsigned sp-D) (bv_unsigned sp) p base (gz_size g) tp) m mf -> wmono psegsAUS m mf ->
  rep mf table p h /\ gz_in_heapA table h (lb++lib) /\
  (forall a,p+160<=a<p+172 -> mf (wa a)=m (wa a)) /\
  (forall bo oo k,gz_out g=Some (bo,oo) -> table bo=Some k -> forall a,ab3_addr k<=a<ab3_addr k+ab3_size k -> mf (wa a)=m (wa a)).
Proof.
  intros table base ai h pre entry owned mode size fit bytes input blocks written retry data clean final writes mono.
  pose proof input as [original hit len capa bounds interval cursor old olen live sz _ _ _ _]. fold ai in bounds.
  pose proof entry as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2 &
       self_id & cells & lp & lq & lr & ls & ranges & rest & no_buffers & md & apart & blk).
  destruct (E.preserve resv D T L R m mf st d lb lib fk ra sp tp fc lo B p g bi ii obj self
       pre blocks owned apart original hit capa writes mono) as (state & output & others).
  assert (ident:ia=base).
  { destruct rest as (_ & _ & _ & _ & buffers & _). destruct (buffers ltac:(unfold GzStateP.gz_bufs;rewrite (proj2 (Z.eqb_neq (gz_size g) 0) ltac:(lia));reflexivity)) as [bf _].
    unfold GzLeafStateAU.buf_okA in bf;rewrite original in bf. destruct bf as [(k & mapped & addr & fit') _].
    rewrite hit in mapped;injection mapped as eqn;subst k;exact (eq_sym addr). }
  subst ia. split.
  - eapply (GzipAvailKitAU.pf_rep_refillAU _ _ (GzLeafKeepAU.gz_defrep_frame_of_keepA _ GzRepsCKeepAU.gz_defrepCA_keepA)
       (GzLeafKeepAU.gz_infrep_frame_of_keepA _ GzRepsCKeepAU.gz_infrepCA_keepA) m mf table p g h
       pa ma base oa nx st0 jk hw ef rs fn base no ao pd1 pd2 zr1 zr2 bi ii (V.contents g ii got)).
    all:first [assumption|reflexivity|eapply V.ranges_flag;[exact ranges|exact original|lia|exact bytes]|idtac].
    + eapply H.update_flag;[exact mode|exact cells|exact mono|exact state|exact retry|exact written].
    + exact (B.buffer m mf table p g bi ii obj nin off bs r got input fit data clean).
  - assert (names:gz_blks h=gz_blks g).
    { unfold gz_blks;rewrite original;reflexivity. }
    split;[unfold gz_in_heapA in owned |- *;now rewrite names|]. split;[|exact output].
    intros a inside;apply state;[lia|unfold H.kept;intuition lia].
Qed.
Theorem rebuild D T L R m mf st d lb lib fk ra sp tp fc lo B p g bi ii obj self nin off bs r got :
  let table:=bmapA (DState.d_blocks d) lib in let base:=ab3_addr obj in let ai:=gz_avail_in g in let h:=V.result g bi ii r got in
  F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> rep m table p g -> gz_in_heapA table g (lb++lib) ->
  gz_mode g=GZ_READ -> 0<gz_size g -> ai+count got<=gz_size g -> Forall (fun b:Z=>0<=b<256) got ->
  I.input m table p g bi ii obj nin off bs -> P.blocks table lib p g bi obj self ->
  K.written mf p base (ai+count got) (if r=?0 then 1 else 0) -> rw_cells psegsAUS mf (p+76) [C4 (wz 0)] ->
  rw_cells psegsAUS mf base [CB (length bs) (GzipAvailBytes.replace_bytes (M.compact bs ai off) (Z.to_nat ai) got)] ->
  shz psegsAUS mf base (gz_size g) -> gz_blkA mf p ->
  munch (X.writes (bv_unsigned sp-D) (bv_unsigned sp) p base (gz_size g) tp) m mf -> wmono psegsAUS m mf ->
  rep mf table p h /\ gz_in_heapA table h (lb++lib) /\
  (forall a,p+160<=a<p+172 -> mf (wa a)=m (wa a)) /\
  (forall bo oo k,gz_out g=Some (bo,oo) -> table bo=Some k -> forall a,ab3_addr k<=a<ab3_addr k+ab3_size k -> mf (wa a)=m (wa a)).
Proof. apply (rebuild_flag false). Qed.
End Return.
