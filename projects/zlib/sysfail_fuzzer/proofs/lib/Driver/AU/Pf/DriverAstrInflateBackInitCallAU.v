(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr Image Tac Cells Frame ZBridge RunConst Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InfBack.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA RTlsA ShadowA StackA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmLocalKitSA LibRepA StreamInitStaticA ShadowKitA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.BackInit Require StartCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_ibiwStmt A_i2wStmt InflateBackStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFrameAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Back := DriverAstrInflateBackFrameAU.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module Bk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.InflateBackStmtA.
Module Init := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ibiwStmt.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wStmt.
Module Block := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Static := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.StreamInitStaticA.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation wz := (Z_to_bv 64).
Section InitCall.
Context {rc:runConstT}.
Variables (resv:list (Z*Z)) (F:actxA) (fb:Z) (sv:list word) (cl:list cell).
Variables (ra t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) (FR:bvmap 5 word) (fc:bv 32).
#[local] Abbreviation G := (arm_ctxA F fb).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation pv := (fb+544).
Lemma run R d s m c w wb :
 actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> Block.ablk fb (fb+1024) ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
 Back.frame F fb R d s m c sv cl 0 -> dinv d -> d_alloc_n d+1<2^31 ->
 bv_unsigned ra mod 2=0 -> frm0 fc -> rw_cells psegsAUS m pv I.fresh_zstreamA ->
 shz0 psegsAUS m pv 112 -> 8<=wb<=15 -> 0<w<2^64 ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R
    (zliftD (amallocD resv) afreeD req_fa G0 (fun hk=>InfBack.inflateBackInit_m hk zstrm0 wb false) d) s
    (fun r s' R' ms' => exists la lbl err,
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo LR HP AI G R d s m c la lbl err /\
       Init.ibiw_postA AI ra (wz sp) (wz (ac_gp F)) (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         (ac_L F) R d s (ac_lb G++la) lbl (ac_fk G) (ac_lo F) pv w m r s' R' ms')
    (MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz wb) (wz w) (wz I.A_ZLIB_VERSION_A)
         (wz 112) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflateBackInit_) fc None m (seg_rom psegsAUS)).
Proof.
 intros ctx top fake reserve slot di ticks ra_ok fc_ok fresh zsh wb_ok win.
 pose proof slot as (fp & inv & _). pose proof inv as (la & lbl & err & opened).
 pose proof opened as (_ & _ & wf & _ & _ & heap & [(hmap & _ & _ & blocks & _) _] & ef & _ & _ & _ & _ & _ & _ & _ & _ & mi & stack & _ & rt & shstack & _ & _ & global & _).
 pose proof (actx_okA_site F ctx) as (align & lo & depth & height & high & _ & _ & run_top & _ & _ & _ & _ & single & _ & _ & _ & traces).
 pose proof fp as (stkr & stks & image & images & _). destruct (Static.traces _ traces) as (malloc_at & frees).
 destruct (Static.version m mi global) as (ver & versh).
 pose proof (vw_sched32 _ wf) as sched. pose proof (vw_alloc_n _ wf) as alloc. pose proof (vw_cfg _ wf) as cfg_bytes. pose proof (di_ids _ di) as ids.
 pose proof (@ATOP_lo rc) as al. unfold ARM_STACK_A,SAU_DS_FRAME in top,depth.
 pose proof (LK.arm_slot_numA fb fake) as (flo & fhi & shlo & shhi).
 pose proof (Block.ablk_lin _ _ fake) as (_ & low & topfb & ceiling).
 pose proof (FrameAlignment.AU.arm_frame_aligned LR HP F fb R d s m c inv) as aligned.
 assert (shape:LK.slot_okA 544 112 68 14) by (vm_compute;intuition congruence).
 destruct (LK.arm_slot_rngA LR HP AI F fb R d s m c 544 112 68 14 shape fp inv) as (body & sfp).
 assert (sfp':rng R (shadow_of pv) (Z.of_nat (nshz pv Bk.ZSTRM_SIZE_BA))).
 { replace (shadow_of pv) with (shadow_of fb+68) by (rewrite !shadow_of_div;Z.div_mod_to_equations;lia).
   replace (Z.of_nat (nshz pv Bk.ZSTRM_SIZE_BA)) with 14 by (unfold Bk.ZSTRM_SIZE_BA;rewrite nshz_val by lia;Z.div_mod_to_equations;lia);exact sfp. }
 assert (fake_cell : Bk.in_fake_listA (ac_fk G) pv Bk.ZSTRM_SIZE_BA).
 { exists SAU_DS_FKC,fb,1024;split;[left;reflexivity|unfold Bk.ZSTRM_SIZE_BA;lia]. }
 assert (actual : bv_unsigned (wz sp)=sp) by (apply unsigned_lit;lia).
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
 - eapply (StartCombined.lower AI resv (ac_L F) R d s (ac_lb G++la) lbl (ac_fk G) m
     ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc (ac_lo F) pv wb w);
     rewrite ?actual;first [exact reserve|exact Static.hook_clients|exact blocks|exact ef|exact ids|exact mi|exact rt|exact cfg_bytes|
       exact ra_ok|exact fc_ok|exact malloc_at|exact single|exact ver|exact versh|exact fresh|exact zsh|exact fake_cell|
       exact stkr|exact stks|exact image|exact images|exact body|exact sfp'|exact wb_ok|exact win|reflexivity|
       solve [rewrite <- app_assoc;exact heap]|solve [change Init.IBIW_STACK_A with 4176 in *;unfold HIGHMEM_LO,Bk.ZSTRM_SIZE_BA in *;Z.div_mod_to_equations;lia]|solve [unfold amem_rng,HIGHMEM_LO,SHB,Block.ablk,Block.AIMG_HI,Block.KLS,Bk.ZSTRM_SIZE_BA in *;intuition lia]|
       solve [left;unfold Bk.ZSTRM_SIZE_BA;lia]|idtac].
   + apply (proj1 (stk_split psegsAUS m (ac_lo F) sp (ac_sp F) stack ltac:(lia))).
   + unfold stk_shz0. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS m (ac_sp F-ARM_STACK_A) ARM_STACK_A);[| | | | |exact shstack];change Init.IBIW_STACK_A with 4176;unfold ARM_STACK_A;lia.
 - intros r s' R' ms' post. now exists la,lbl,err.
Qed.
End InitCall.
