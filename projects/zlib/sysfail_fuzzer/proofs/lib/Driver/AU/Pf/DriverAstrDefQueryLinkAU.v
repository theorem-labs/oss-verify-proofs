(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefQuerySelectAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrQueryPostAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import QueryContextA SA_A11_walk_1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require QueryWalkA QueryPostA DeflatePrimeBodyA DefQueryReadA DefQuerySelectA CoreCallsAU SAU_A00_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteSA A_vop_libA A_zallocA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u32.
Module W:=QueryWalkA.
Module Q:=DeflatePrimeBodyA.
Module FZ:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Local Open Scope Z_scope.
Section Operand.
Context {rc:runConstT}.
Variables (resv:list (Z*Z)) (F:actxA)(FB:Z)(R0:footprint)(d0:DS)(m0:mem)(sv:list word).
#[local] Abbreviation G:=(arm_ctxA F FB).
#[local] Abbreviation final:=(DriverAstrQueryPostAU.final F FB R0 d0 m0 sv).
Variables (R:footprint)(d:DS)(s:PStateA)(m:mem)(c:vmc)(hw:word)(pv:Z).
Variables (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
Theorem read w : Q.ctx09 resv F FB sv -> Q.st09c DriverAstrRepAU.rep HP AI F FB R d s m c sv hw ->
 FZ.fpk (ac_L F) R0 R -> presFA AI G (winArmSAU F FB) m0 m -> Q.room09 d0 21 d -> Q.wres09 w d c pv hw -> frm0 fc ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (bindD dsl_u32 (DriverAstrDefQuerySelectAU.after w) d) s final
  (W.state F FB m t0 t1 t2 a3 a4 a5 a6 a7 (wz (FB+512)) s7 s8 s9 s10 t3 t4 t5 t6 fr fc
    (wz (FB+496)) ra (wz pv) a1 a2 (wz SA11_RET_WD)).
Proof.
 intros ctx (fp & inv & ((lo & mid & frame) & cell) & fk) grow pres room source f0.
 pose proof ctx as (ok & top & fake & len & reserve). pose proof room as (((_ & _ & space) & live) & gz & mf & di).
 pose proof (mf_out_bytesA _ _ _ mf) as out. unfold ARM_OUT_MAX,ARM_NOTES_MAX in space.
 assert (prog:0<zlength (d_prog d)) by (rewrite (mf_progA _ _ _ mf);exact live).
 pose proof inv as (la & lb & er & mo). pose proof mo as (_ & rel & wf & _).
 pose proof rel as (_ & _ & ipc & _ & ife & _). pose proof (vw_cur _ wf) as cur.
 set (P:=to_bytes (d_prog d)).
 destruct (SAU_A00_u32.u32_simA HP (ac_pay F) (ac_cfg F) d c rel wf) as (uv & rel4 & wf4 & keep4).
 fold P in uv,rel4. destruct (U_u32.u32_bounds (mv_frame_end c) P (mv_pc c) ltac:(lia)) as [ur cr].
 change (0<=U_u32.u32_val c P<2^32) in ur.
 set (x:=snd (A_vop_libA.u32_funSA (d_fe d) P (d_pc d))).
 assert (model:snd (A_vop_libA.u32DSA d)=sd_pc d x) by (rewrite A_vop_libA.u32DSA_fun by (first [apply (vw_prog _ wf)|lia]);reflexivity).
 assert (progress:d_pc d<=x<=d_fe d).
 { pose proof (A_vop_libA.u32_funSA_pc (d_fe d) P (d_pc d) ltac:(lia)) as lower;fold x in lower.
   pose proof (vw_cur _ wf4) as bounds. rewrite model in bounds;change (0<=d_op_off d<=x /\ x<=d_fe d /\ d_fe d<=zlength (d_prog d)) in bounds;lia. }
 eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.implMDA_run_bind R DslPrimD.dsl_u32 A_vop_libA.u32DSA);[apply A_vop_libA.dsl_u32_evalSA|].
 cbv beta zeta. rewrite uv. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
 unfold W.state,arm_regsSAU. eapply SA_A11_walk_1.sa11_s1.
 eapply (DefQueryReadA.sa0_u32A DriverAstrRepAU.rep HP AI ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame)
     ltac:(DriverAstrCallsAU.operation_frame) ltac:(first [DriverAstrCallsAU.operation_frame|CoreCallsAU.operation_cell]) ltac:(first [DriverAstrCallsAU.operation_frame|CoreCallsAU.operation_cell])
     _ F FB R d s m c la lb er lo mid sv fr fc);[exact ok|exact top|exact fake|exact fp|exact mo|exact prog|exact len|exact frame|exact fk|].
 intros m1 y1 y11 y12 y13 y14 y15 y16 y17 inv1 df1 fk1 keep nextcell. fold P in inv1 |- *.
 apply ExecF.evtF_done. eapply (DriverAstrDefQuerySelectAU.select resv F FB R0 d0 m0 sv R (snd (A_vop_libA.u32DSA d)) s m1 (set_pc c (U_u32.u32_pc c P)) hw pv _);
    first [assumption|idtac].
 - exact (conj fp (conj inv1 (conj (conj (ex_intro _ lo (ex_intro _ mid df1)) (nextcell _ cell)) fk1))).
 - eapply ASpPresSAU.presFA_trans;[exact pres|exact keep].
 - rewrite model. rewrite model in wf4. destruct room as [ar [gz0 [frm0 di0]]].
   refine (conj ar (conj gz0 (conj _ _))).
   + destruct frm0;constructor;dvcbnA;first [assumption|lia].
   + destruct di0;constructor;first [exact wf4|assumption].
 - rewrite model. destruct w as [[[[i n] z] ds]|];exact source.
 - rewrite model. change (x<=d_fe d);lia.
 - rewrite model. change (d_out_bytes d+239<2^63);lia.
Qed.
End Operand.
