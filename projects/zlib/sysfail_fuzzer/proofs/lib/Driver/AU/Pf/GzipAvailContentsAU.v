(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Cells Walk InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadFacts GzipAvailModel GzipAvailBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailInputAU GzipAvailMoveAU.
Import ListNotations. Local Open Scope Z_scope.
Module I:=GzipAvailInputAU. Module M:=GzipAvailMoveAU. Module V:=GzipAvailModel.
Local Notation count b:=(Z.of_nat (length b)).

Lemma initial m table p g bi ii obj nin off bs:
  let ai:=gz_avail_in g in I.input m table p g bi ii obj nin off bs ->
  firstn (Z.to_nat ai) (M.compact bs ai off)=GzStateP.zbytes (firstn (Z.to_nat ai) (GzReadFacts.gz_avail_ii g ii)).
Proof.
  intros ai input. destruct input as [_ _ cap _ bounds offset cursor _ oldlen live _ _ _ _ _].
  fold ai in cursor,bounds,offset,live. unfold gz_slice in live. replace (off+ai-off) with ai in live by lia.
  unfold GzReadFacts.gz_avail_ii,M.compact;fold ai.
  destruct (ai=?0) eqn:empty.
  - apply Z.eqb_eq in empty;subst ai;rewrite empty;reflexivity.
  - apply Z.eqb_neq in empty. destruct (cursor ltac:(lia)) as [next _]. rewrite next.
    destruct (off=?0) eqn:atbase.
    + apply Z.eqb_eq in atbase;subst off;exact live.
    + cbn [orb]. rewrite M.prefix, GzReadFacts.fwd_copy_firstn0 by lia. exact live.
Qed.

Theorem buffer m mf table p g bi ii obj nin off bs r got:
  let ai:=gz_avail_in g in let base:=ab3_addr obj in let moved:=M.compact bs ai off in let new:=GzipAvailBytes.replace_bytes moved (Z.to_nat ai) got in
  let h:=V.result g bi ii r got in
  I.input m table p g bi ii obj nin off bs -> ai+count got<=gz_size g ->
  rw_cells psegsAUS mf base [CB (length bs) new] -> shz psegsAUS mf base (gz_size g) ->
  GzLeafStateAU.buf_okA mf table (gz_in h) base (fst (gz_in_live h)) (snd (gz_in_live h)).
Proof.
  intros ai base moved new h input fits data clean. pose proof (initial _ _ _ _ _ _ _ _ _ _ input) as pre.
  destruct input as [_ hit cap block bounds offbound _ _ oldlen _ [_ app] _ _ _ _].
  fold ai moved in pre. fold ai in bounds. set (n:=Z.to_nat ai). set (hi:=ai+count got).
  assert (ix:Z.to_nat hi=(n+length got)%nat) by (unfold hi,n;lia).
  pose proof (V.lengths g ii got) as sizes.
  assert (content: GzStateP.zbytes (gz_slice (V.contents g ii got) 0 hi)=firstn n moved++map (Z_to_bv 8) got).
  { unfold V.contents. replace hi with (Z.of_nat (n+length got)) by (unfold hi,n;lia). fold ai n.
    rewrite GzReadFacts.write_at_slice0 by (rewrite GzReadFacts.gz_avail_ii_length;unfold n;lia).
    unfold GzStateP.zbytes in pre |- *;fold n in pre;rewrite map_app;now rewrite <-pre. }
  assert (newlen:length new=length bs) by exact (proj1 (proj1 (proj1 data))).
  assert (middle:length (GzStateP.zbytes (gz_slice (V.contents g ii got) 0 hi))=Z.to_nat hi).
  { unfold GzStateP.zbytes,gz_slice;rewrite length_map,length_firstn,length_skipn,sizes;lia. }
  assert (splitbytes:new=GzStateP.zbytes (gz_slice (V.contents g ii got) 0 hi)++skipn (n+length got) moved).
  { unfold new,GzipAvailBytes.replace_bytes. rewrite content;now rewrite app_assoc. }
  unfold h;rewrite V.live;fold ai hi. change (gz_in (V.result g bi ii r got)) with (Some (bi,V.contents g ii got)).
  cbn [fst snd GzLeafStateAU.buf_okA]. rewrite Z.sub_0_r,sizes.
  split;[exists obj;split;[exact hit|split;[reflexivity|lia]]|]. split;[unfold hi;lia|]. split;[unfold hi;lia|]. split;[|rewrite cap;split;[exact clean|exact app]].
  exists [],(skipn (n+length got) moved).
  assert (tail:length (skipn (n+length got) moved)=(length ii-Z.to_nat hi)%nat)
    by (rewrite splitbytes,length_app,middle in newlen;lia).
  eapply rw_cells_recast;[exact data| | |].
  - cbn [cells_wf cell_wf];auto.
  - cbn [cells_bytes cbytes];rewrite !app_nil_r;symmetry;exact splitbytes.
  - cbn [cells_size csize];lia.
Qed.
