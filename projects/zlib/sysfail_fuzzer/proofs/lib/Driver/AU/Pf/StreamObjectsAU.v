(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SerializerFrameContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU SAUSpInv SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA A_vnvA A_serKeptA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_leafStmt A_irwStmt A_pureA ZiPureStmtA ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdStmtA A_dbStmt A_dbA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamAccessAU StreamContextAU StreamViewAU StreamLocalsAU DescriptorLocalsAU SerializerStateAU SerializerGeometryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateApi2 InflateCarDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslBytes DslState DState DslZlib DslZlibS.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.
Module St:=SerializerStateAU.
Module Ge:=SerializerGeometryAU.
Module C:=StreamContextAU.
Module A:=StreamAccessAU.
Module Loc:=StreamLocalsAU.
Local Notation LIB:=LibRepFullA.librepFullA.
Section Objects.
Context {rc:runConstT}.
Variables (F:actxA)(m:mem)(d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj)
 (ps:list Z) (LA LBL:list (AsanCtrl.aptr*Z*Z)) (i:N)(z:zstrm)(hn:Z).
Let pv:=nthN i ps 0. Let lm:=LibRepA.bmapA (d_blocks d) LBL.
Hypothesis LR : LIB m d ps LA LBL.
Hypothesis HI : (i<16)%N.
Lemma deflate ds : nthN i (d_h d) h_empty = {|h_kind:=K_DEF;h_p:=Some(ZO_def z ds);h_n:=hn|} ->
 exists HA, StreamViewAU.obj_block (A_minvA.LBa F LA LBL) pv /\ ZdRepA.srep_defA m lm HA pv z ds /\ ZtRepA.trepA m (d_t d) LA HA /\
 (ds_gzhead ds <> 0 -> In (ds_gzhead ds) (map fst (zt_heads (d_t d))) /\ ZtInvU.hdr_nul (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds))).
Proof.
 intros NTH. destruct LR as (HA & _ & [T SL] & _ & _ & _ & _ & N & _ & _ & (_ & _ & NUL & _) & _).
 pose proof (SL (N.to_nat i) ltac:(lia)) as S. rewrite <- !nthN_nth,NTH in S. destruct S as (_ & _ & AR & REP).
 assert (I:In (nthN i (d_h d) h_empty) (d_h d)) by (rewrite nthN_nth;apply nth_In;lia).
 destruct (NUL _ z ds I ltac:(rewrite NTH;reflexivity)) as [Z0|HZ].
 all:exists HA;split;[apply StreamViewAU.arena,AR|];split;[exact REP|];split;[exact T|];tauto.
Qed.
Lemma inflate ist : nthN i (d_h d) h_empty = {|h_kind:=K_INF;h_p:=Some(ZO_inf z ist);h_n:=hn|} ->
 exists HA, StreamViewAU.obj_block (A_minvA.LBa F LA LBL) pv /\ ZiRepA.srep_infA m lm HA pv z ist /\ InflateCarDef.CAR ist.
Proof.
 intros NTH. destruct LR as (HA & _ & [_ SL] & _ & _ & _ & _ & N & _ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & CAR & _) & _).
 pose proof (SL (N.to_nat i) ltac:(lia)) as S. rewrite <- !nthN_nth,NTH in S. destruct S as (_ & _ & AR & REP).
 assert (I:In (nthN i (d_h d) h_empty) (d_h d)) by (rewrite nthN_nth;apply nth_In;lia).
 destruct (CAR _ z ist I ltac:(rewrite NTH;reflexivity)) as [H _].
 exists HA;split;[apply StreamViewAU.arena,AR|];auto.
Qed.
End Objects.
