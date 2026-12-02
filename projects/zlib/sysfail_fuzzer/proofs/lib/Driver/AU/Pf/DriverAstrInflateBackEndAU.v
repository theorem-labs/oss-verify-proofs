(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackNativeFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr Image Tac Cells Frame ZBridge RunConst Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState InfBack.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA RTlsA ShadowA StackA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmLocalKitSA LibRepA StreamInitStaticA ShadowKitA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_ibewA A_ibewStmt A_hookStmt InflateBackStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackNativeFrameAU DriverAstrInflateBackFillAU InflateBackCallsA.
Import ListNotations.
Local Open Scope Z_scope.
Module Back := DriverAstrInflateBackNativeFrameAU.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module Bk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.InflateBackStmtA.
Module EndCall := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ibewStmt.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module Block := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Static := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.StreamInitStaticA.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation wz := (Z_to_bv 64).
Module EA_minvA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module ELibRepA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.
Module EZRepA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.
Module EA_hookStmt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.
Module ERtCellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.
Module EImplA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.
Module EA_ibewA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ibewA.
Module EShadowKitA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.
Section EndCall.
Context {rc:runConstT}.
Variables (resv:list (Z*Z)) (F:actxA) (fb:Z) (sv:list word) (cl:list cell).
Variables (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
          (FR:bvmap 5 word) (fc:bv 32).
Local Abbreviation G := (arm_ctxA F fb).
Local Abbreviation sp := (ac_s1 F).
Local Abbreviation pv := (fb+544).
Lemma run rep R d0 d s m c mx la lbl S j1 j2 ist z :
 actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> Block.ablk fb (fb+1024) ->
 H.aresv_ok (ac_L F) resv -> Back.frame F fb sv rep R d0 s m c cl 0 ->
 H.AHEAP AI (ac_L F) R (psa_m s) (EA_minvA.LBa G la lbl) mx ->
 ELibRepA.lbl_relA (d_blocks d) lbl ->
 EZRepA.grant_atA EA_hookStmt.HOOK_HDR_A (ELibRepA.bmapA (d_blocks d) lbl) (is_self_blk ist) S Bk.ISTATE_SIZE_A ->
 mem_inv psegsAUS mx -> ERtCellsA.rt_cellsA mx -> stk psegsAUS mx (ac_lo F) sp ->
 stk_shz0 psegsAUS mx sp Bk.IB_STACK_A -> bv_unsigned ra mod 2=0 -> frm0 fc ->
 rw_cells psegsAUS mx pv (Bk.zstrm_back_cellsA j1 S j2) -> shz0 psegsAUS mx pv Bk.ZSTRM_SIZE_BA ->
 EImplA.implMDA R (zliftD (amallocD resv) afreeD req_fa G0 (fun hk=>InfBack.inflateBackEnd_m hk ist z) d) s
   (EndCall.ibew_postA AI ra (wz sp) (wz (ac_gp F)) (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
     (ac_L F) R d s (ac_lb G++la) lbl (ac_fk G) (ac_lo F) pv (is_self_blk ist) mx)
   (MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) a1 a2 a3 a4 a5 a6 a7
       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflateBackEnd) fc None mx (seg_rom psegsAUS)).
Proof.
 intros ctx top fake reserve slot heap labels grant mi rt stack stksh ra_ok fc_ok stream zsh.
 pose proof slot as (fp & inv & _).
 pose proof (actx_okA_site F ctx) as (align & lo & depth & height & high & _ & _ & run_top & _ & _ & _ & _ & single & _ & _ & _ & traces).
 pose proof fp as (stkr & stks & image & images & _).
 pose proof (@ATOP_lo rc) as al. unfold ARM_STACK_A,SAU_DS_FRAME in top,depth.
 pose proof (LK.arm_slot_numA fb fake) as (flo & fhi & shlo & shhi).
 pose proof (Block.ablk_lin _ _ fake) as (_ & low & topfb & ceiling).
 pose proof (FrameAlignment.AU.arm_frame_aligned rep HP F fb R d0 s m c inv) as aligned.
 assert (shape:LK.slot_okA 544 112 68 14) by (vm_compute;intuition congruence).
 destruct (LK.arm_slot_rngA rep HP AI F fb R d0 s m c 544 112 68 14 shape fp inv) as (body & sfp).
 assert (sfp':rng R (shadow_of pv) (Z.of_nat (nshz pv Bk.ZSTRM_SIZE_BA))).
 { replace (shadow_of pv) with (shadow_of fb+68) by (rewrite !shadow_of_div;Z.div_mod_to_equations;lia).
   replace (Z.of_nat (nshz pv Bk.ZSTRM_SIZE_BA)) with 14 by (unfold Bk.ZSTRM_SIZE_BA;rewrite nshz_val by lia;Z.div_mod_to_equations;lia);exact sfp. }
 assert (fake_cell:Bk.in_fake_listA (ac_fk G) pv Bk.ZSTRM_SIZE_BA).
 { exists SAU_DS_FKC,fb,1024;split;[left;reflexivity|unfold Bk.ZSTRM_SIZE_BA;lia]. }
 assert (actual:bv_unsigned (wz sp)=sp) by (apply unsigned_lit;lia).
 eapply (EA_ibewA.inflateBackEnd_A AI resv (ac_L F) R d s (ac_lb G++la) lbl (ac_fk G) mx)
    with (S:=S) (j1:=j1) (j2:=j2); rewrite ?actual;
 first [exact reserve|exact labels|exact grant|exact mi|exact rt|exact stack|exact ra_ok|exact fc_ok|exact stream|exact zsh|
   exact fake_cell|exact stkr|exact stks|exact image|exact images|exact body|exact sfp'|reflexivity|
   solve [rewrite <-app_assoc;exact heap]|solve [apply atraces_inA;[exact traces|unfold ATRACES_A;repeat first [left;reflexivity|right]]]|
   solve [unfold EndCall.IBEW_STACK_A,Block.AFREE_STACK,HIGHMEM_LO,Bk.ZSTRM_SIZE_BA in *;Z.div_mod_to_equations;lia]|
   solve [unfold amem_rng,HIGHMEM_LO,SHB,Block.ablk,Block.AIMG_HI,Block.KLS,Bk.ZSTRM_SIZE_BA in *;intuition lia]|
   solve [left;unfold Bk.ZSTRM_SIZE_BA;lia]|idtac].
 unfold stk_shz0 in *. eapply (EShadowKitA.shz0_sub psegsAUS mx (sp-Bk.IB_STACK_A) Bk.IB_STACK_A);
 [| | | | |exact stksh];unfold EndCall.IBEW_STACK_A,Block.AFREE_STACK,Bk.IB_STACK_A;lia.
Qed.
End EndCall.
