(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateNewExitAU DriverAstrStreamMessageCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateNewExitAU InflateNewTailWalkA InflateNewLabelsA DriverAstrStreamMessageCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA A_nsiteS InitCallerFrames14A A_hinsPfA ArmNoteRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require note_msg_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require note_msg_siteOSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module E:=DriverAstrInflateNewExitAU. Module W:=InflateNewTailWalkA. Module L:=InflateNewLabelsA.
Module N:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.
Module S:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.note_msg_siteSA.
Module K:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Section Message.
Context {rc:runConstT}.
Variables (F:actxA)(FB:Z)(R0 R:footprint)(d0 d:DS)(s:PStateA)(m0 m:mem)(c:vmc)(lo mid:list BvBase.byte)(sv:list word).
Variables (q:Z)(z:zstrm).
Variables (t0 t1 t2 a2 a3 a4 a5 a6 a7 status s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
#[local] Abbreviation G:=(arm_ctxA F FB).
#[local] Abbreviation sp:=(ac_s1 F).
Theorem message k:
 actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
 arm_roomA d0 -> E.history F FB R0 d0 m0 k R d m -> 0<=k<=40 -> dinv d -> fpA F R -> MemInvAc LR HP AI G R d s m c ->
 dframeA F FB lo mid sv m -> dfkA FB m -> frm0 fc -> zs_msg z=MSG_NULL ->
 rw_cells psegsAUS m (q+48) [C8(wz 0)] -> (q+48) mod 8=0 -> 0<q -> q+48+8<=ac_lo F -> q+48+8<=2^47 ->
 u8ro psegsAUS m (shadow_of(q+48)) [Z_to_bv 8 0] -> rng R (q+48) 8 -> rng R (shadow_of(q+48)) 1 ->
 implMDA R (bindD (ZArmsGen.note_msg (ptr:=aptrA) psa_so set_so_psa z) (fun _=>retD 1) d) s (E.result F FB R0 d0 m0 sv)
 (MS (arm_regsSAU F FB status (wz L.MSG) (wz(ac_gp F)) (wz RATP_A) t0 t1 t2 (wz(V_A F)) (wz q) a2 a3 a4 a5 a6 a7
    s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_note_msg) fc None m (seg_rom psegsAUS)).
Proof.
 intros ctx top fake len room hist kr valid fp inv df fk f0 null msg align q0 below high sh cell shadow.
 pose proof (E.limits F FB R0 d0 m0 k R d m room hist kr) as (_ & space & _).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake) as (site & free0 & free3 & _).
 pose proof ctx as (spalign & _). pose proof top as top';unfold SAU_DS_FRAME in top'.
 unfold bindD;eapply K.implMDA_bind.
 - unfold arm_regsSAU. eapply (DriverAstrStreamMessageCallAU.call G R d s m c z q 0 sp);
   first [exact site|exact fp|exact inv|exact free0|exact free3|exact msg|exact align|exact q0|exact high|exact sh|exact cell|exact shadow|exact space|exact f0|idtac].
   + change (ac_sp F-131072+N.NOTE_STACK_A<=sp);unfold N.NOTE_STACK_A;lia.
   + change (sp<=ac_sp F-32);lia.
   + Z.div_mod_to_equations;lia.
   + left;exact below.
   + auto.
   + congruence.
 - intros [tt' e] s' R' ms' (grow & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr' & fc' & mx & -> & good & next & closed & pr & mu & mono & above).
   cbn [snd] in next,closed;rewrite next in *. pose proof inv as (la & lb & er & opened).
   assert (save:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.InitCallerFrames14A.above F m mx).
   { intros B cs low ceiling src;eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_agreeA;[exact src|]. intros x hx;apply above;lia. }
   destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.InitCallerFrames14A.keep F FB R d s m mx c la lb er lo mid sv LR ctx top fake len opened save pr df fk) as (frame & fk' & kept).
   assert (len_line:1<=zlength(S.nm_lineSA z)<=239).
   { unfold S.nm_lineSA,note_msg_siteOSU.nm_linePSU;rewrite null,Z.eqb_refl;vm_compute;intuition congruence. }
   pose proof (vw_cur _ (di_wf _ valid)) as cur.
   assert (h:E.history F FB R0 d0 m0 (k+1) R' (N.vnote_dA true (S.nm_lineSA z) d) mx).
   { eapply E.extend;[exact hist|lia|lia|exact grow|exact kept|apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmNoteRetSA.mf_vnoteA;lia]. }
   apply K.implMDA_ret. replace (MState.ret_pc(wz L.MSG)) with (wz L.MSG) by (apply bv_eq;vm_compute;reflexivity).
   apply W.failed. apply ExecF.evtF_done. eapply (E.finish F FB R0 d0 m0 sv (k+1) R' _ s' mx _ fc' lo mid 1 (wz L.MSG) u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 fr');[exact h|lia|exact good|lia|exact closed|exact frame|exact fk'].
Qed.
End Message.
