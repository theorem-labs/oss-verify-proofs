(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Walk Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipAvailFailedModel GzipAvailModel GzReadFacts GzReadM SysStateBody GzipAvailBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailInputAU GzipAvailMoveAU.
Import ListNotations. Local Open Scope Z_scope.
Module I:=GzipAvailInputAU. Module M:=GzipAvailMoveAU. Module V:=GzipAvailModel. Module H:=GzipAvailFailedModel.
Local Notation encode:=GzStateP.zbytes. Local Notation num l:=(Z.of_nat (length l)).
Lemma decoded xs: Forall (fun c:Z=>0<=c<256) xs -> map bv_unsigned (encode xs)=xs.
Proof.
  intros bounded;unfold GzStateP.zbytes;induction bounded;[reflexivity|].
  cbn [map];rewrite IHbounded;f_equal. rewrite Z_to_bv_unsigned;now apply bv_wrap_small.
Qed.
Lemma encoded (bs:list byte): encode (map bv_unsigned bs)=bs.
Proof. unfold GzStateP.zbytes;induction bs;[reflexivity|]. cbn [map];rewrite IHbs;f_equal;apply bv_eq;rewrite Z_to_bv_unsigned;apply bv_wrap_small,bv_unsigned_in_range. Qed.

Theorem buffer m mf table p g bi ii obj nin off bs got er :
  let ai:=gz_avail_in g in let base:=ab3_addr obj in let moved:=M.compact bs ai off in
  let new:=GzipAvailBytes.replace_bytes moved (Z.to_nat ai) got in let h:=H.before g bi ii got er in
  I.input m table p g bi ii obj nin off bs -> Forall (fun c:Z=>0<=c<256) ii -> ai+num got<=gz_size g ->
  rw_cells psegsAUS mf base [CB (length bs) new] -> shz psegsAUS mf base (gz_size g) ->
  GzLeafStateAU.buf_okA mf table (gz_in h) base (fst (gz_in_live h)) (snd (gz_in_live h)).
Proof.
  intros ai base moved new h input valid fits cell clean.
  destruct input as [hin hit cap block pending range cursor _ oldlen live [_ app] _ _ _ _].
  fold ai in cursor,pending,range,live. set (raw:=map bv_unsigned bs). assert (lr:length raw=length bs) by (unfold raw;apply length_map).
  assert (back:encode raw=bs) by apply encoded.
  set (n:=Z.to_nat ai). set (q:=if ai=?0 then 0 else off). set (j:=Z.to_nat q).
  assert (bounds:0<=q /\ q+ai<=gz_size g) by (unfold q;destruct (ai=?0);lia).
  assert (active:0<ai->gz_next_in g=GpBuf q).
  { intros nonempty;unfold q;rewrite (proj2 (Z.eqb_neq ai 0) ltac:(lia));exact (proj1 (cursor nonempty)). }
  assert (window:gz_in_live h=(q,q+ai)).
  { assert (old:gz_in_live h=gz_in_live g) by (unfold h,H.before,H.M.flagged;destruct (er=?SysState.EAGAIN);reflexivity).
    rewrite old. unfold gz_in_live,q. destruct (ai=?0) eqn:empty.
    - apply Z.eqb_eq in empty;fold ai;rewrite empty;destruct (gz_next_in g);reflexivity.
    - apply Z.eqb_neq in empty;rewrite (proj1 (cursor ltac:(lia)));fold ai;rewrite (proj2 (Z.eqb_neq _ _) empty);reflexivity. }
  assert (previous:firstn n (skipn j raw)=firstn n (skipn j ii)).
  { unfold gz_slice in live;replace (off+ai-off) with ai in live by lia;fold n in live.
    unfold j,q;destruct (ai=?0) eqn:empty;[apply Z.eqb_eq in empty;unfold n;rewrite empty;reflexivity|].
    unfold raw;rewrite skipn_map,firstn_map,live. apply decoded,SysStateBody.Forall_firstnL,SysStateBody.Forall_skipnL;exact valid. }
  assert (model_moved:moved=encode (GzReadFacts.gz_avail_ii g raw)).
  { unfold moved,M.compact,GzReadFacts.gz_avail_ii;fold ai. destruct (ai=?0) eqn:empty;[symmetry;exact back|].
    apply Z.eqb_neq in empty;rewrite (proj1 (cursor ltac:(lia))). destruct (off=?0);[symmetry;exact back|].
    cbn [orb];rewrite <-back at 1;apply M.K.fwd_copyB_map. }
  assert (final_bytes:new=encode (V.contents g raw got)).
  { unfold new,GzipAvailBytes.replace_bytes,V.contents;fold ai n.
    rewrite GzReadFacts.write_at_eq by (rewrite GzReadFacts.gz_avail_ii_length;unfold n;lia).
    rewrite model_moved. unfold GzStateP.zbytes;rewrite !map_app,firstn_map,skipn_map;reflexivity. }
  assert (middle:firstn n (skipn j new)=encode (gz_slice (V.contents g ii got) q (q+ai))).
  { rewrite final_bytes. unfold GzStateP.zbytes,gz_slice;replace (q+ai-q) with ai by lia;fold n j.
    rewrite skipn_map,firstn_map;f_equal. apply H.original_slice;try exact active;try exact previous;unfold j,n in *;lia. }
  rewrite window;cbn [fst snd]. change (gz_in h) with (Some (bi,V.contents g ii got)).
  cbn [GzLeafStateAU.buf_okA];rewrite V.lengths. replace (q+ai-q) with ai by lia;fold j n.
  split;[exists obj;split;[exact hit|split;[reflexivity|lia]]|]. split;[lia|]. split;[lia|].
  split;[|rewrite cap;exact (conj clean app)].
  set (tail:=(length ii-Z.to_nat (q+ai))%nat). exists (firstn j new),(firstn tail (skipn n (skipn j new))).
  pose proof (rw_cells_split_CB psegsAUS mf base [] (length bs) new [] [j;n;tail] cell
     ltac:(cbn [sum_nat];unfold tail,j,n;lia)) as splitcells.
  cbn [mk_CB_cells List.app] in splitcells;rewrite middle in splitcells. exact splitcells.
Qed.
