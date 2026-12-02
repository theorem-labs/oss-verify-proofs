(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadAtSkipBufferHandleAU GzipReadAtEofHandleAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadAtEofModel GzipReadAtSkipBufferWalkA.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation rep := (GzStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation bound k := (0<=ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=ATOP).
Lemma bounds {rc:runConstT} m lm p g lib :
  rep m lm p g -> gz_in_heapA lm g lib -> (forall k, In k lib -> bound k) ->
  0<=p /\ p+248<=ATOP /\ (forall b k, In b (gz_ownedA g) -> lm b=Some k -> bound k).
Proof.
  intros (pa & ma & ia & oa & nx & strm & junk & hw & ef & rs & fn & ni & no & ao & pad & pad2 & zr1 & zr2 &
    self & _) (_ & mapped & _) within.
  destruct self as (k & matchk & addr & size).
  assert (bounds_block:forall b block, In b (gz_blks g) -> lm b=Some block -> bound block).
  { intros id block member found. destruct (mapped _ member) as (x & known & listed).
    rewrite found in known;injection known as <-;now apply within. }
  destruct (bounds_block (gz_self g) k (or_introl eq_refl) matchk) as (lo & _ & upper).
  split;[lia|]. split;[lia|]. intros b block member found. apply (bounds_block b block);[right;exact member|exact found].
Qed.

Lemma buffered {rc:runConstT} m mf lm p g nx lib :
  rep m lm p g -> gz_in_heapA lm g lib -> (forall k, In k lib -> bound k) ->
  gz_mode g=GZ_READ -> 0<gz_have g -> 0<gz_skip g ->
  rw_cells psegsAUS m (p+8) [C8 (wz nx)] ->
  rw_cells psegsAUS mf p [C4 (wz (gz_have g-Z.min (gz_have g) (gz_skip g)))] ->
  rw_cells psegsAUS mf (p+8) [C8 (wz (nx+Z.min (gz_have g) (gz_skip g)))] ->
  rw_cells psegsAUS mf (p+16) [C8 (wz (gz_pos g+Z.min (gz_have g) (gz_skip g)))] ->
  rw_cells psegsAUS mf (p+112) [C8 (wz (gz_skip g-Z.min (gz_have g) (gz_skip g)))] ->
  munch [(p,p+4);(p+8,p+16);(p+16,p+24);(p+112,p+120)] m mf ->
  wmono psegsAUS m mf -> rep mf lm p (GzReadM.gz_skip_have_m g).
Proof.
  intros original owner limit mode have skip next count advance pos left edits writable.
  destruct (bounds m lm p g lib original owner limit) as (lo & hi & inner).
  eapply GzipReadAtSkipBufferHandleAU.represented with (sp:=ATOP+272)(cursor:=nx);try solve [eassumption|lia].
  eapply munch_weaken;[|exact edits].
  intro a;unfold GzipReadAtSkipBufferWalkA.writes;cbn [outside];intuition lia.
Qed.

Lemma at_eof {rc:runConstT} m mf lm p g lib :
  rep m lm p g -> gz_in_heapA lm g lib -> (forall k, In k lib -> bound k) ->
  rw_cells psegsAUS mf (p+112) [C8 (wz 0)] -> rw_cells psegsAUS mf (p+92) [C4 (wz 1)] ->
  munch [(p+112,p+120);(p+92,p+96)] m mf -> wmono psegsAUS m mf ->
  rep mf lm p (gz_set_past 1 (GzReadM.gz_set_xfer (gz_have g) (gz_next g) (gz_pos g) 0 g)).
Proof.
  intros original owner limit skip past edits writable.
  destruct (bounds m lm p g lib original owner limit) as (lo & hi & inner).
  change (rep mf lm p (GzipReadAtEofModel.after_skip g)).
  eapply GzipReadAtEofHandleAU.represented_after_skip with (sp:=ATOP+272)(lo:=ATOP);try solve [eassumption|lia].
  eapply munch_weaken;[|exact edits]. intro a;cbn [outside];intuition lia.
Qed.
