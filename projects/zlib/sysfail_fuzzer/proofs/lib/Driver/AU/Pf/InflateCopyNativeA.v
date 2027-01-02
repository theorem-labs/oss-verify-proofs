(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA SAU_A23_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateCopyBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require PendingStreamA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=InflateCopyBodyA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateCopySourceA InflateResetPreA InflateResetOpenA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require StreamAreaA StreamInitStaticA KillKitSA ShzArithA LibRepA A_copyCS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_icL2A A_icwStmt A_icStmt InflateCopyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
Section Native.
Context {rc:runConstT}.
Variables (resv:list(Z*Z))(F:actxA)(FB:Z)(R:footprint)(before d:DS)(s:PStateA)(m:mem)(c:vmc)(p:aptrA)(A:Z)(LA LBL:list(aptrA*Z*Z))(HA:Z->option Z)
 (er:word)(idx:N)(hn:Z)(z:zstrm)(st:inflate_state)(pv:Z).
Variables (ra t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
#[local] Abbreviation head:=((p,A,128)::LA).
#[local] Abbreviation q:=(A+16).
#[local] Abbreviation G:=(arm_ctxA F FB).
#[local] Abbreviation sp:=(ac_s1 F).
Definition post:=A_copyCS.copy_postA AI A_icL2A.srep_infTA LibRepA.inf_blksA (fun st dd=>is_head dd=is_head st /\ (LibRepA.CARS st -> LibRepA.CARS dd)) 2 A_icwStmt.ICOPY_STK_A
 ra (wz sp) (wz(ac_gp F)) (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (ac_L F) R d s (ac_lb G++head) LBL (ac_fk G) HA (ac_lo F) q z st m.
Theorem run :
 actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> fpA F R -> AMalloc_iface.aresv_ok (ac_L F) resv ->
 MemInvAo (LibRepFullA.librepFullAH HA) HP AI G R d s m c head LBL er ->
 LibRepFullA.librepFullAH HA m before (pws c) LA LBL ->
 d_h d=d_h before -> d_t d=d_t before -> d_blocks d=d_blocks before ->
 C.src23 d c idx hn z st pv (wz hn) -> dinv d -> d_alloc_n d+2<2^31 -> bv_unsigned ra mod 2=0 -> frm0 fc ->
 rw_cells psegsAUS m q [CB 112 (repeat (Z_to_bv 8 0) 112)] ->
 implMDA R (C.mIC23 resv st d) s post
 (MS (mkR ra (wz sp) (wz(ac_gp F)) (wz RATP_A) t0 t1 t2 s0 s1 (wz q) (wz pv) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_inflateCopy) fc None m (seg_rom psegsAUS)).
Proof.
 intros ctx top fp reserved inv origin handles target blocks src di ticks even f0 fresh.
 pose proof src as (pr & _ & small & hr & slot & ptr).
 pose proof inv as (vat & rel & wf & chain & scratch & heap & rep & rest).
 assert (ordinary:MemInvAo LR HP AI G R d s m c head LBL er) by
 (repeat first [assumption|split;[assumption|]|split;[exists HA;exact rep|]]).
 pose proof (InflateResetPreA.prepare resv F FB R d s m c head LBL er ra fc A_icwStmt.ICOPY_STK_A ctx top fp reserved ordinary di ltac:(lia) even f0 ltac:(unfold A_icwStmt.ICOPY_STK_A,ABase.AFREE_STACK;lia)) as
   (hp & rs & ci & labels & eff & sched & alloc & ticks0 & cfg & ids & mi & rt & stk0 & low & high & gap & cap & align & shstk & tp & even' & f0' & stkr & stks & im & ims).
 pose proof (InflateCopySourceA.get G R before d s m c p A LA LBL HA idx hn z st pv heap origin handles target blocks src) as (oldslot & tabs & isolated).
 pose proof (InflateResetOpenA.stream G R d s m c head LBL HA idx z st hn pv (ac_lo F) (wz sp)
  heap rep ltac:(lia) small slot ptr) as (_ & _ & owner & _ & slice & _).
 pose proof (slice pv 112 ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & sr & ss).
 destruct (StreamAreaA.geometry G R s m p A LA LBL heap) as (band & qr & al8 & range & floor & below & dst & dstsh & clearsh).
 pose proof (actx_okA_site F ctx) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & single & _ & _ & _ & traces).
 pose proof (proj1 (StreamInitStaticA.traces _ traces)) as malloc.
 assert (released:In [ABase.AFREE_PC;A_icStmt.A_IC_RA_ZF] (ABase.al_U (ac_L F))).
 { apply atraces_inA;[exact traces|repeat first [left;reflexivity|right]]. }
 unfold post. eapply (InflateCopyA.run AI resv (ac_L F) R d s (ac_lb G++head) LBL (ac_fk G) HA m);
   first [assumption|reflexivity|solve [constructor;[exact released|constructor]]|solve [left;lia]|solve [lia]|idtac].
 - exact fresh.
 - exists (p,A,128). split;[apply in_or_app;right;now left|change (A<=q /\ q+112<=A+128);lia].
 - replace (Z.of_nat(nshz q 112)) with 14;[exact dstsh|rewrite ShzArithA.nshz_val by lia;Z.div_mod_to_equations;lia].
 - unfold CalleeF6a.win_shad_rng in ss;rewrite !KillKitSA.shad_shadow_of in ss. eapply ExecF.rng_sub';[exact ss|].
   rewrite ShzArithA.nshz_val by lia. rewrite !ShzArithA.shadow_of_div. Z.div_mod_to_equations;lia.
Qed.
End Native.
