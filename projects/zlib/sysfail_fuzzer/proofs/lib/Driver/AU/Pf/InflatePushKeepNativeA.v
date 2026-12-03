(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateCopyBodyA InflatePushKeepFrameA
  InflatePushReportFrameA DeflateParamsBufferA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState.
Import ListNotations. Local Open Scope Z_scope.
Module C := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.
Module Frame := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushKeepFrameA.
Module Stack := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushReportFrameA.
Module Out := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateParamsBufferA.
Module Native := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Section Call.
Context {rc:runConstT} (F:actxA) (FB:Z) (sv:list word) (resv:list (Z*Z)) (R:footprint)
  (d:DS) (s:PStateA) (m:mem) (c:vmc) (la lbl:list (aptrA*Z*Z)) (ha:Z->option Z) (err:word)
  (slot:N) (z:zstrm) (ist:inflate_state) (pv inp outp count hp:Z) (input:list Z).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F.
Theorem effects st' zr hd' dr sr Rr msr ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :
  C.ctx23 resv F FB sv ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo LR HP AI G R d s m c la lbl err ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullAH ha m d (pws c) la lbl ->
  (slot<16)%N -> h_p (nthN slot (d_h d) h_empty)=Some (ZO_inf z ist) -> nthN slot (pws c) 0=pv ->
  0<outp<2^64 -> rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz outp)] -> 0<=count<=16384 ->
  Native.infw_postA AI ra (wz sp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    (ac_L G) R d s (ac_lb G++la) lbl (ac_fk G) ha (ac_lo G) pv inp outp count hp input ist
    (DslZlib.hd_lookup (zt_heads (d_t d)) (is_head ist)) m (((st',zr),hd'),dr) sr Rr msr ->
  Frame.above F m (ms_mem msr) /\ Zone.fpk (ac_L F) R Rr /\ -2^31<=zr_rc zr<2^31 /\
  (exists blocks,dr=sd_alloc_n (sd_blocks d blocks) (d_alloc_n dr)) /\ d_alloc_n d<=d_alloc_n dr<=d_alloc_n d+1.
Proof.
  intros ((align & floor & depth & height & ceiling & _) & top & _) opened library small handle pointer address cell count_ok native.
  pose proof (@ATOP_lo rc) as atop. unfold ATOP_MIN in atop.
  assert (bounds:ATOP<=sp /\ 0<=sp<2^64 /\ ac_sp F<=2^47) by (unfold sp,SAU_DS_FRAME,ARM_STACK_A in *;lia).
  destruct (Out.buffer G R d s m c la lbl err outp count opened address cell count_ok)
    as (out & junk & tail & listed & _ & _ & limit & end_out & _).
  pose proof (Stack.cells G R d s m c la lbl err slot z ist pv inp outp count ha hp input st' zr hd' dr sr Rr msr
    ra (wz sp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 opened library small handle pointer
    ltac:(rewrite MState.unsigned_lit by lia;lia) ltac:(lia) native) as caller.
  split.
  - intros a cs low high words. eapply caller;[rewrite MState.unsigned_lit by lia;exact low|lia|exact words].
  - destruct native as (grow & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 &
      fr & fc & mr & nb & blocks & machine & rounding & state & ticks & _ & _ & _ & _ & _ & _ & _ & _ & _ &
      _ & _ & status & _).
    split;[exact (Zone.fpk_of_le _ _ _ grow)|]. split;[exact status|]. split;[eexists;exact state|exact ticks].
Qed.
End Call.
