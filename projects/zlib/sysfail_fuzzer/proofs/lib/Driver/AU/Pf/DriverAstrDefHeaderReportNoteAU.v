(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A08_T SU_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A8_zlines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Site := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.
Definition returned:Z:=addr! (AddrAUS.f_dsl_step+0x23c0).
Definition format_address:Z:=0x22900.
Section Note.
Context {rc:runConstT}.
Variables (F:actxA)(FB:Z)(R:footprint)(d:DS)(s:PStateA)(m:mem)(c:vmc).
Variables (wb xl nm cm hc rw code:Z).
Let sp:=ac_s1 F-16. Let G:=arm_ctxA F FB. Let line:=SU_A08_T.dheader_line8T wb xl nm cm hc rw code.
Variables (t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
Definition post r sx Rx ms := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R Rx /\
 Site.note_postA LR HP AI G d c line m sp (wz returned) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r sx Rx ms.
Definition start := MS (mkR (wz returned) (wz sp) (wz(ac_gp F)) (wz RATP_A) t0 t1 t2 s0 s1
 (wz(V_A F)) (wz format_address) (wz wb) (wz xl) (wz nm) (wz cm) (wz hc) (wz rw)
 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS).
Lemma call : actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
 fpA F R -> MemInvAc LR HP AI G R d s m c -> frm0 fc ->
 rw_cells psegsAUS m sp [C8(wz code)] -> -2^31<=wb<2^31 -> 0<=xl<=256 ->
 0<=nm<=1 -> 0<=cm<=1 -> 0<=hc<=1 -> 0<=rw<=1 -> -2^31<=code<2^31 ->
 d_out_bytes d+239<2^63 ->
 implMDA R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote psa_so set_so_psa line d) s post start.
Proof.
 intros ok top fake fp inv f0 cell win extra name comment crc rewind ret bytes.
 pose proof ok as (s32 & floor & depth & high & bound & _). unfold SAU_DS_FRAME in top.
 assert (aligned:sp mod 16=0) by (unfold sp;Z.div_mod_to_equations;lia).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok fake) as (site & free0 & free3 & _).
 unfold post,start,line. eapply (DriverAstrCallsAU.note G R d s m c ZF_def_header_wb _
   [PA_i wb;PA_u xl;PA_i nm;PA_i cm;PA_i hc;PA_i rw;PA_i code] format_address sp [wz code]);
   [exact site|exact fp|exact inv|exact free0|exact free3| | |exact aligned| | | | | | | |exact bytes|exact f0].
 - change (ac_sp F-ARM_STACK_A+Site.NOTE_STACK_A<=sp). unfold sp,ARM_STACK_A,Site.NOTE_STACK_A;lia.
 - change (sp+8*1<=ac_sp F-32). unfold sp;lia.
 - pose proof (rw_cells_bytes_at _ _ _ _ cell) as stack. cbn [cells_bytes cbytes u64s map app] in stack |- *. exact stack.
 - vm_compute;reflexivity.
 - cbn [Site.args_staticA app]. repeat split;first [apply SU_A15_lib.arg_i_ofSU;lia|apply SU_A15_lib.arg_u_ofSU;lia|lia].
 - apply A8_zlines.zline_def_header;lia.
 - vm_compute;reflexivity.
 - apply SU_A08_T.dheader_line8T_len.
 - apply SU_A08_T.dheader_line8T_bytes.
Qed.
End Note.
