(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr Image Mem Cells Frame RunConst Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA StackA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ProgramInputA LocalCursorA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require QueryStackAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
Import ListNotations.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation librep := LibRepFullA.librepFullA.
#[local] Abbreviation hp := LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.

Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hclearA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_hclear_segA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AsanCalleeF6a.
Section Call.
Context {rc:runConstT}.
Definition entry k := if k =? 3 then AddrAUS.f_deflateEnd else AddrAUS.f_inflateEnd.
Lemma run Q F FB R d s m c sp i kd pv n FR fc x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 :
 actx_okA F -> ac_sp F = ac_s1 F+SAU_DS_FRAME -> ABase.ablk FB (FB+1024) -> fpA F R ->
 MemInvAc librep hp AI (arm_ctxA F FB) R d s m c -> 0<zlength (d_prog d) ->
 ac_lo F+4128<=sp<=ac_s1 F -> ac_sp F-ARM_STACK_A+4128<=sp -> sp mod 16=0 -> 0<=i<16 -> nth_error (mv_h c) (Z.to_nat i)=Some (kd,pv,n) ->
 (kd=3 \/ kd=4) ->
 (forall m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31,
    A_hclearA.hclr_mem (V_A F) i sp (ac_lo F) c m m' ->
    ExecF.evtF psegsAUS R Q (MS (mkR x1 (wz sp) x3 x4 y5 y6 y7 x8 x9 (wz pv) y11 y12 y13 y14 y15 y16 y17
        x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) FR (wz (entry kd)) fc None m' (seg_rom psegsAUS))) ->
 ExecF.evtF psegsAUS R Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz (V_A F)) (wz i) x12 x13 x14 x15 x16 x17
        x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_hclear) fc None m (seg_rom psegsAUS)).
Proof.
 intros ok top fake fp inv live room ceiling align idx row kind next.
 destruct (ProgramInputA.available librep hp AI F FB R d s m c ok top fake fp inv live)
   as (vat & payload & mi & pre & stack & dep & high & apart & pend & plen & base & vsh & psh & vr & pr & img & sr & ir & vf & vs & pf & ps & rel & wf).
 pose proof pre as (wfc & al & _). apply MemInvAc_iff in inv as (LA & LBL & er & mo).
 pose proof mo as (_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&rt&zero&_&_&_&hull&_).
 pose proof (QueryStackAU.v_belowA F (actx_okA_site F ok)) as vlow.
 pose proof ok as (_ & low & long & ab & ab47 & _). pose proof (@ATOP_lo rc).
 unfold SAU_DS_FRAME in top. unfold ARM_STACK_A in long,ceiling. unfold SAU_V_SIZE in vlow.
 assert (stk':stk psegsAUS m (ac_lo F) sp) by (eapply (proj1 (stk_split psegsAUS m (ac_lo F) sp (ac_s1 F) stack ltac:(lia)))).
 assert (range:ExecF.rng R (ac_lo F) (sp-ac_lo F)) by (eapply ExecF.rng_sub';[exact sr|lia]).
 assert (z':stk_shz0 psegsAUS m sp 4128) by
  (unfold stk_shz0 in *;eapply ShadowKitA.shz0_sub;[| | | | |exact zero];unfold ARM_STACK_A;change (ac_sp (arm_ctxA F FB)) with (ac_sp F) in *;lia).
 eapply (dsl_hclear_segA_r2_proof.dsl_hclear_segA_r2_proof AsanCalleeF6a.asan_memset_run6aF_ok Q R (V_A F) i sp (ac_lo F) c kd pv n m FR fc);
  first [assumption|solve [unfold VSIZE;lia]|idtac].
 - intro eq. subst kd. exact next.
 - intro eq. subst kd. exact next.
Qed.
End Call.
