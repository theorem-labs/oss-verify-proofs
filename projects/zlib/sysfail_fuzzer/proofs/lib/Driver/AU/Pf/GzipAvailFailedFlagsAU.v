(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipAvailFailedModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailFinishAU.
Import ListNotations. Local Open Scope Z_scope.
Module K:=GzipAvailFinishAU. Module P:=GzipAvailPrepareAU. Module F:=GzipAvailFrameAU.
Local Notation wz:=(Z_to_bv 64). Local Notation count b:=(Z.of_nat (length b)).
Local Notation weak:=(GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation strong:=(GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Section Report.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition observed D T L R st d lb lib fk ra sp tp fc lo B p base (old bytes:list byte) er original m phase :=
  rw_cells psegsAUS m (p+76) [C4 (wz (GzipAvailFailedModel.retry er))] /\
  F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B /\ weak m tp /\ (strong original tp->strong m tp) /\
  rw_cells psegsAUS m base [CB (length old) bytes] /\ shz psegsAUS m base (count old) /\ gz_blkA m p /\
  munch ((p+76,p+80)::phase) original m /\ wmono psegsAUS original m.
Lemma kept D T L R st d lb lib fk ra sp tp fc lo B p g table bi obj self old bytes er original m mb phase :
  0<D -> F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> weak m tp -> (strong original tp->strong m tp) ->
  P.blocks table lib p g bi obj self -> count old<=ab3_size obj -> length bytes=length old ->
  rw_cells psegsAUS m (ab3_addr obj) [CB (length old) bytes] -> shz psegsAUS m (ab3_addr obj) (count old) ->
  gz_blkA m p -> munch phase original m -> wmono psegsAUS original m ->
  rw_cells psegsAUS mb (p+76) [C4 (wz (GzipAvailFailedModel.retry er))] ->
  munch [(p+76,p+80)] m mb -> wmono psegsAUS m mb -> mem_inv psegsAUS mb ->
  observed D T L R st d lb lib fk ra sp tp fc lo B p (ab3_addr obj) old bytes er original mb phase.
Proof.
  intros deep parent pin prior region fit len buffer clean blk reads prev retry changed mono inv.
  assert (wide:munch (K.all_flags p) m mb).
  { eapply munch_weaken;[|exact changed]. intros x away;unfold K.all_flags in away;cbn [outside] in *;intuition lia. }
  destruct (K.accept_flags resv D T L R m mb st d lb lib fk ra sp tp fc lo B table p g bi obj self bytes
      deep parent pin region ltac:(now rewrite len) ltac:(now rewrite len) ltac:(now rewrite len) blk wide mono inv)
    as (entry & pinned & preserved & data & shadow & block). rewrite len in data,shadow.
  unfold observed;split;[exact retry|]. split;[exact entry|]. split;[exact pinned|]. split;[intuition|].
  split;[exact data|]. split;[exact shadow|]. split;[exact block|]. split;[|eapply wmono_trans;eassumption].
  eapply munch_trans;[eapply munch_weaken;[|exact reads]|eapply munch_weaken;[|exact changed]].
  all:intros x away;cbn [outside] in *;tauto.
Qed.
End Report.
