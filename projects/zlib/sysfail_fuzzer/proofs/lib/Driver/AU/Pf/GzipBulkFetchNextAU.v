(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadTicks GzipReadTurnProgress GzipReadSmallCopyModel ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadTurnFetchP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzWriteSAU GzRepsCAU ZliftSKitA ZliftTblA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadShortAU GzipBulkFetchRoundAU.
Import ListNotations. Local Open Scope Z_scope.
Module Loop:=GzipBulkReadLoopAU. Module Short:=GzipBulkReadShortAU.
Module Head:=GzipBulkReadHeadAU. Module Dst:=GzipBulkReadDestinationAU. Module F:=GzipAvailFrameAU.
Local Notation len xs:=(Z.of_nat (length xs)).
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Lemma destination {rc:runConstT} m fk B base n : Dst.placed m fk B base n -> GzipBulkFetchBufferAU.destination base n fk.
Proof. intros [here|(fb & rest & -> & -> & -> & _)];[now left|right;exists fb;split;[reflexivity|split;[reflexivity|now left]]]. Qed.

Theorem run {rc:runConstT} resv D f L orig entry d0 lb lib0 fk lo B p base n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    st0 fc0 fuel acc code h dx sx Rx mx libx fcx ms :
  let left:=n-len acc in let k:=GzReadTurnFetchP.rtf_K f fuel left acc (code,h) in
  let Q:=Loop.exit D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 in
  let stop:=((code=? -1) && (gz_have h=?0))%bool in
  4368<=D -> 0<n<=32768 -> 0<left<=32768 -> Dst.placed entry fk B base n ->
  F.pre resv D GzReadPW2.GZREAD_TICKS_W L orig entry st0 d0 lb lib0 fk ra sp tp fc0 lo B -> hand entry d0 lib0 p g0 ->
  Loop.holds resv D f L orig entry d0 lb lib0 fk lo B p base n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 Q fuel ->
  Loop.contents resv D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp tp Rx mx sx dx libx fcx h acc ->
  GzipReadTicks.bounded (d_alloc_n d0+GzReadP.GZREAD_TICKS_S) k (ZHooksS.gs0 dx) ->
  (~(code= -1 /\ gz_have h=0) -> GzipReadTurnProgress.state fuel left h dx) ->
  (if stop then Short.at_tail lo p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 Rx mx fcx (len acc) ms
    else Head.at_head Rx mx lo p (base+len acc) (len acc) left ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fcx ms) ->
  impl Rx (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0 k dx) sx Q ms.
Proof.
  intros left k Q stop depth width remain placed parent held ih resources bound smaller next.
  destruct stop eqn:route.
  - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD Rx _ ZHooksD.G0 _ (acc,h) dx sx).
    + unfold k. rewrite GzipReadSmallCopyModel.continue by lia. unfold stop in route;now rewrite route.
    + exact (Short.run resv D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        st0 fc0 Rx mx sx dx libx fcx h acc ms depth width (proj1 remain) placed parent held resources next).
  - assert (active:~(code= -1 /\ gz_have h=0)) by (intros [x y];unfold stop in route;rewrite x,y in route;discriminate).
    assert (same:forall hk gh,k hk gh=Loop.model fuel f left acc h hk gh).
    { intros hk gh;unfold k,GzReadTurnFetchP.rtf_K;rewrite (proj2 (Z.eqb_neq left 0) ltac:(lia));unfold stop in route;now rewrite route. }
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftTblA.zliftS_eqrunA with (m1:=Loop.model fuel f left acc h);[symmetry;apply same|].
    apply (ih Rx mx sx dx libx fcx h acc ms remain (smaller active) (conj next resources)).
    eapply GzipReadTicks.ext;[apply same|exact bound].
Qed.
