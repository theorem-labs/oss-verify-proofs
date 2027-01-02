(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU SAU_A12_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflateCopyBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require PendingStreamA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=DeflateCopyBodyA.

Section State.
Context {rc:runConstT}.
Variables (F:actxA)(FB:Z)(R:footprint)(d:DS)(s:PStateA)(m:mem)(sv:list word).
#[local] Abbreviation G:=(arm_ctxA F FB).
Definition granted (idx:N)(hn:Z)(z:zstrm)(st:deflate_state)(pv q:Z):= exists before c p A LA LBL er HA lo mid,
 q=A+16 /\ MemInvAo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.fixed HA) HP AI G R d s m c ((p,A,128)::LA) LBL er /\
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.fixed HA m before (pws c) LA LBL /\
 d_arena d=(p,128)::d_arena before /\ d_h d=d_h before /\ d_t d=d_t before /\ d_blocks d=d_blocks before /\
 C.src12 d c idx hn z st pv (wz hn) /\ fpA F R /\ dframeA F FB lo mid sv m /\ dfkA FB m /\
 rw_cells psegsAUS m (ac_s1 F+112) [C8(wz hn)] /\ rw_cells psegsAUS m q [CB 112 (repeat (Z_to_bv 8 0) 112)].
Definition pending (hn:Z)(z:zstrm)(st:deflate_state)(q:Z):= exists c nb lo mid,
 MemInvAc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.pending (ZO_def z st) q hn nb) HP AI G R d s m c /\
 fpA F R /\ dframeA F FB lo mid sv m /\ dfkA FB m /\ rw_cells psegsAUS m (ac_s1 F+112) [C8(wz hn)] /\
 0<q<2^64 /\ 0<=hn<2^64.
End State.
