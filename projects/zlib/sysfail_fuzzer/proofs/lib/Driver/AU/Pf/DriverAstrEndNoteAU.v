(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA EndWalkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU DeflateTuneSuffixAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require ModelFrameA SA_A05_proof_3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS ArmFrameKitSA AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_zfmts.
Import ListNotations.
Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hinsPfA RuntimeInsertionProofA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A25_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_lines.
#[local] Abbreviation line := SU_A25_proof.end_lineSU.
Section Print.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (R0 R:footprint) (d0 d:DS) (s:PStateA) (m0 m:mem) (c:vmc) (sv:list word) (lo mid:list BvBase.byte).
Variables (which found:bool).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation fpK := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F)).
#[local] Abbreviation post := (fun r s' R' ms =>fpK R0 R' /\ arm_postSAU DriverAstrRepAU.rep HP AI F FB 25 d0 m0 sv (wz (ac_gp F)) (wz RATP_A) r s' R' ms).
Lemma note t0 t1 t2 a4 a5 a6 a7 s7 s8 s9 s10  t3 t4 t5 t6 FR fc :
 actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
 fpA F R -> MemInvAc DriverAstrRepAU.rep HP AI G R d s m c -> dframeA F FB lo mid sv m -> dfkA FB m -> frm0 fc ->
 fpK R0 R -> presFA AI G (winArmSAU F FB) m0 m -> mfSA 0 d0 d -> dinv d -> d_out_bytes d+239<2^63 ->
 implMDA R (bindD (DslZlibDS.znote psa_so set_so_psa (line which found)) (fun _ => DslPrimD.ret (EndWalkA.code found)) d) s post
 (MS (arm_regsSAU F FB (wz (Z.b2z found)) (wz EndWalkA.note) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz EndWalkA.format)
 (wz (EndWalkA.wordptr which)) (wz (Z.b2z found)) a4 a5 a6 a7 (wz (Z.b2z which)) s7 s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6)
 FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)).
Proof.
 intros ok top fake len fp inv df fk f0 grown0 pres0 mf di bytes.
 destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok fake) as (site & free0 & free3 & _).
 pose proof ok as (aligned & lo0 & lower & upper & ceiling & _). pose proof (@ATOP_lo rc).
 assert (sp16:ac_s1 F mod 16=0) by (unfold SAU_DS_FRAME in top;Z.div_mod_to_equations;lia).
 assert (apart:FB+1024<=V_A F \/ V_A F+SAU_V_SIZE<=FB).
 { destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff DriverAstrRepAU.rep HP AI _ _ _ _ _ _) inv) as (LA & LBL & er & opened).
   exact (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_fb_apartSA DriverAstrRepAU.rep HP AI F FB R d s m c LA LBL er ok opened)). }
 apply RuntimeInsertionProofA.implMDA_bindD_cps. unfold arm_regsSAU.
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
 { eapply (DriverAstrCallsAU.note G R d s m c SU_A25_proof.FMT_endSU (line which found)
      [PA_s (if which then [100;101;102] else [105;110;102]);PA_i (Z.b2z found)] EndWalkA.format (ac_s1 F) []);
      [exact site|exact fp|exact inv|exact free0|exact free3| | |exact sp16| | | | | | | |exact bytes|exact f0].
   - change (ac_sp F-ARM_STACK_A+OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.NOTE_STACK_A<=ac_s1 F). unfold SAU_DS_FRAME in top;unfold ARM_STACK_A,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.NOTE_STACK_A;lia.
   - change (ac_s1 F+8*0<=ac_sp F-32). unfold SAU_DS_FRAME in top;lia.
   - cbn [u64s]. apply bytes_at_nil. unfold ARM_STACK_A,SAU_DS_FRAME in *;lia.
   - vm_compute;reflexivity.
   - cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.args_staticA app]. split;[destruct which;vm_compute;reflexivity|]. split;[apply SU_A15_lib.arg_i_ofSU;destruct found;cbn;lia|exact I].
   - exact (SU_A25_proof.end_lineSU_renders which found).
   - destruct which,found;vm_compute;reflexivity.
   - apply SU_A25_proof.end_lineSU_len.
   - apply SU_A25_proof.end_lineSU_bytes. }
 intros [[] d'] s' R' ms (grown & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & fr' & fc' & m' &
       -> & f0' & state' & inv' & pr & mu & mono & same). cbn [fst snd] in *. subst d'.
 destruct (DeflateTuneSuffixAU.tune_frames05 AI F FB lo mid sv m m' apart pr same df fk) as (df' & fk').
 apply RuntimeInsertionProofA.implMDA_retD'. eapply (EndWalkA.finish F FB R').
 intro x10. apply ExecF.evtF_done. split;[eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;[exact grown0|exact grown]|].
 unfold arm_postSAU. do 22 eexists. exists fr',fc',m',lo,mid. split;[reflexivity|].
 split;[exact f0'|]. split;[destruct found;cbv [EndWalkA.code];lia|]. split;[eexists;exact inv'|].
 split;[exact df'|]. split;[exact fk'|]. split.
 - eapply ASpPresSAU.presFA_trans;[exact pres0|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact pr];intros a h;right;exact h.
 - apply (ModelFrameA.mf_arm_frameA 1);[|lia]. apply (mf_transA 0 1 _ d);[exact mf| |lia|lia].
   apply ModelFrameA.vnote_dA_mfA;[exact (proj2 (SU_A25_proof.end_lineSU_len which found))|pose proof (vw_cur _ (di_wf _ di));lia].
Qed.
End Print.
