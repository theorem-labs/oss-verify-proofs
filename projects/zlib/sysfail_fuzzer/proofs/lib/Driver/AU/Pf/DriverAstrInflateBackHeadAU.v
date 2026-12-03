(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFrameAU DriverAstrInflateBackOperandsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr Image Cells Frame RunConst Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA StackA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LocalCursorA ProgramInputA LibRepA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateBackCursorA DriverAstrInflateBackFrameAU DriverAstrInflateBackOperandsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_vop_libA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import dsl_flag_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FlagModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_u8_specA_r2_proof.
Import ListNotations.
Local Open Scope Z_scope.
Module Byte := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackCursorA.
Module Operand := DriverAstrInflateBackOperandsAU.
Module Back := DriverAstrInflateBackFrameAU.
Module Input := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ProgramInputA.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Input.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (sv:list word) (cl:list cell).
Hypotheses (ctx:actx_okA F) (top:ac_sp F=ac_s1 F+SAU_DS_FRAME)
 (block:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024))
 (len:length sv=13%nat) (size:Z.of_nat (cells_size cl)=192).
Variables (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word).
Variables (FR:bvmap 5 word) (fc:bv 32).
Local Abbreviation at_step off := (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_step+off)).
Local Abbreviation regs r1 r5 r10 r11 r12 r13 r14 r15 r16 r17 r22 r24 :=
 (mkR r1 (wz (ac_s1 F)) x3 x4 r5 x6 x7 x8 x9 r10 r11 r12 r13 r14 r15 r16 r17
  x18 x19 x20 x21 r22 x23 r24 x25 x26 (wz (V_A F)) x28 x29 x30 x31).
Lemma window_model R d s m c :
 Back.frame F FB R d s m c sv cl 0 ->
 let raw:=u8_val c (to_bytes (d_prog d)) in let choice:=A_hsiteSA.choiceDA 8%N d in
 snd choice=sd_pc d (u8_pc c) /\ 8+Z.of_N (fst choice)=Z.land raw 7+8.
Proof.
 intros (_ & (_ & _ & _ & _ & rel & wf & _) & _). cbv zeta.
 pose proof rel as (_ & _ & pceq & _ & feeq & _). pose proof (vw_cur _ wf) as current.
 assert (byte : A_vop_libA.u8DSA d=(u8_val c (to_bytes (d_prog d)),sd_pc d (u8_pc c))).
 { rewrite (A_vop_libA.u8DSA_fun d (vw_prog _ wf) ltac:(lia)). rewrite <- pceq, <- feeq.
   rewrite <- U_u32.u8_val_obyte, <- U_u32.u8_pc_obyte. reflexivity. }
 unfold A_hsiteSA.choiceDA. change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA d=
    (u8_val c (to_bytes (d_prog d)),sd_pc d (u8_pc c))) in byte. rewrite byte.
 cbn [fst snd]. split;[reflexivity|]. change 7 with (Z.ones 3). rewrite Z.land_ones by lia.
 rewrite N2Z.inj_mod, Z2N.id by (pose proof (u8_val_range c (to_bytes (d_prog d)));lia).
 change (8 + u8_val c (to_bytes (d_prog d)) mod 8 = u8_val c (to_bytes (d_prog d)) mod 8 + 8). ring.
Qed.

Lemma read_inputs R d s m c :
 Back.frame F FB R d s m c sv cl 0 -> 0<zlength (d_prog d) ->
 let prog := to_bytes (d_prog d) in let raw:=u8_val c prog in let pc:=u8_pc c in
 let after:=sd_pc d pc in let flags:=FlagModel.flagD after in let cv:=flag_vmc (set_pc c pc) prog in
 evtF psegsAUS R (fun ms => exists r1 r5 r11 r12 r13 r14 r15 r16 r17 mx,
   ms=MS (regs r1 r5 (wz (Z.b2z (fst flags))) r11 r12 r13 r14 r15 r16 r17 x22 (wz raw))
     FR (at_step 0x13b0) fc None mx (seg_rom psegsAUS) /\
   0<=raw<256 /\ d_pc d<=pc<=d_fe d /\
   Back.frame F FB R (snd flags) s mx cv sv cl 0 /\ presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m mx)
 (MS (regs x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x22 x24) FR (at_step 0x139c) fc None m (seg_rom psegsAUS)).
Proof.
 intros slot live. cbv zeta. pose proof slot as (fp & inv & _). set (bs:=to_bytes (d_prog d)).
 destruct (Input.available LR HP AI F FB R d s m c ctx top block fp inv live) as
 (vat & data & mi & pre & stack & depth & high & apart & endp & plen & bound & shadow & psh & vr & pr & vi & sr & ir & vf & vs & pf & ps & rel & wf).
 fold bs in data,pre. pose proof rel as (_ & _ & pceq & _ & feeq & _).
 pose proof (vw_cur _ wf) as current. assert (pc:d_pc d<=u8_pc c<=d_fe d)
    by (unfold u8_pc;destruct (Z.ltb_spec (mv_pc c) (mv_frame_end c));lia).
 eapply Byte.read_byte. eapply evtF_cut.
 { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof R (ac_s1 F) (V_A F) c bs (ac_lo F) m);eassumption. }
 intros ms (u1 & u11 & u12 & u13 & u14 & u15 & mx & -> & mu & wm & mi' & updated & _).
 rewrite MState.ret_pc_even by (vm_compute;intuition congruence).
 destruct (Operand.finish_byte F FB sv cl ctx top block len size R d s m mx c 0 slot pc updated mu wm mi') as [slot' kept].
 eapply Byte.read_flag.
 eapply evtF_mono.
 - eapply (Operand.flag F FB sv cl ctx top block len size);[exact slot'|exact live].
 - intros ms (r1 & r5 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & mf & regs' & slot'' & kept').
   exists r1,r5,r11,r12,r13,r14,r15,r16,r17,mf. split.
   + rewrite regs'. rewrite MState.ret_pc_even by (vm_compute;intuition congruence). reflexivity.
   + split;[apply u8_val_range|]. split;[exact pc|]. split;[exact slot''|].
     eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans;[exact kept|exact kept'].
Qed.
End Input.
