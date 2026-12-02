(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefQueryCalleeFrameAU DriverAstrDefQueryFinishAU DriverAstrDefQueryScopeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrQueryPostAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import QueryContextA SA_A11_walk_1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SA_A11_walk_2 QueryPostA DeflatePrimeBodyA DefQueryScopeA DefQueryCalleeFrameA DefQueryFinishA CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS AFpZoneSAU ASpPresSAU ArmNoteRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A11_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_zfmts.
Module Q:=DeflatePrimeBodyA.
Module N:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.
Module I:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Module A:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Import ListNotations.
Local Open Scope Z_scope.
Section Note.
Context {rc:runConstT}.
Variables (resv:list (Z*Z)) (F:actxA)(FB:Z)(R0:footprint)(d0:DS)(m0:mem)(sv:list word).
#[local] Abbreviation G:=(arm_ctxA F FB).
#[local] Abbreviation sp:=(ac_s1 F).
#[local] Abbreviation final:=(DriverAstrQueryPostAU.final F FB R0 d0 m0 sv).
Variables (R:footprint)(d:DS)(s:PStateA)(m:mem)(c:vmc)(hw:word)(wb slen bound cb pend bits prc:Z).
Variables (t0 t1 t2 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
Let line:=SU_A11_lib.query_line11 wb slen bound cb pend bits prc.
Let code:=if prc =? 0 then 0 else 1.
Theorem call : Q.ctx09 resv F FB sv -> DriverAstrDefQueryScopeAU.frame F FB R d s m c sv hw (wz pend) (wz bits) ->
  A.fpk (ac_L F) R0 R -> presFA AI G (winArmSAU F FB) m0 m -> mfSA 21 d0 d -> d_pc d<=d_fe d -> d_out_bytes d+239<2^63 ->
 -2^31<=wb<2^31 -> 0<=slen<2^20 -> 0<=bound<2^64 -> 0<=cb<2^64 -> 0<=pend<2^31 -> 0<=bits<2^31 -> -2^31<=prc<2^31 ->
 rw_cells psegsAUS m (sp-16) [C8 (wz prc)] -> frm0 fc ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (bindD (znote psa_so set_so_psa line) (fun _=>retD code) d) s final
  (MS (mkR (wz SA11_RET_NOTE) (wz (sp-16)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (ac_sp F)) (wz sp) (wz (V_A F))
   (wz SA11_FMT) (wz wb) (wz slen) (wz bound) (wz cb) (Mem.sx32 (wz pend)) (Mem.sx32 (wz bits))
   (wz FB) (wz (shadow_of FB)) (wz FB) (wz (FB+496)) (wz (FB+512)) (wz bound) (wz slen) (wz prc) (wz wb)
   (wz (V_A F)) t3 t4 t5 t6) fr (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)).
Proof.
 intros ctx old grow pres mf pc room wbr slr br cr pr bi rr cell f0. pose proof ctx as (ok & top & fake & len & reserve).
 pose proof old as (fp & inv & _). destruct (arm_site_ofSA F FB ok fake) as (site & free0 & free3 & _).
 pose proof ok as (align & floor & depth & height & ceil & _). pose proof (@ATOP_lo rc). unfold SAU_DS_FRAME in top. unfold ARM_STACK_A in depth.
 unfold bindD. eapply I.implMDA_bind.
 - eapply (DriverAstrCallsAU.note G R d s m c ZF_def_query_wb line [PA_i wb;PA_lu slen;PA_lu bound;PA_lu cb;PA_u pend;PA_i bits;PA_i prc] SA11_FMT (sp-16) [wz prc]);
    [exact site|exact fp|exact inv|exact free0|exact free3| | | | | | | | | | |exact room|exact f0].
   + change (ac_sp F-ARM_STACK_A+N.NOTE_STACK_A<=sp-16). unfold ARM_STACK_A,N.NOTE_STACK_A;lia.
   + change (sp-16+8*1<=ac_sp F-32);lia.
   + Z.div_mod_to_equations;lia.
   + exact (proj2 (proj1 cell)).
   + vm_compute;reflexivity.
   + cbn [N.args_staticA N.arg_staticA app]. repeat split;first [lia|apply SU_A15_lib.arg_i_ofSU;lia|
       apply SU_A11_lib.sx32_u32_low11;lia|apply SU_A11_lib.sx32_i32_low11;lia|rewrite unsigned_lit by lia;reflexivity|
       rewrite Z_to_bv_unsigned;change (bv_modulus 64) with (2^64);apply Z.mod_small;lia].
   + apply SU_A11_lib.zline_def_query11;lia.
   + vm_compute;reflexivity.
   + apply SU_A11_lib.query_line11_len.
   + apply SU_A11_lib.query_line11_bytes.
 - intros [u dx] sx Rx msx (grow2 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & frx & fx & mx &
     -> & f0x & eq & invx & prx & writes & wm & above).
   cbn [snd] in *. apply I.implMDA_ret. rewrite (ret_pc_even SA11_RET_NOTE) by (vm_compute;intuition congruence).
   eapply SA_A11_walk_2.sa11_s6;[exact rr|lia|lia|]. eapply (DriverAstrDefQueryFinishAU.finish resv F FB R0 d0 m0 sv Rx dx sx mx _ hw (wz pend) (wz bits) code 22);
     first [exact ctx|exact f0x|solve [unfold code;destruct (prc=?0);lia]|solve [lia]|eapply A.fpk_trans;[exact grow|exact grow2]|idtac].
   + eapply (DriverAstrDefQueryCalleeFrameAU.vm_after resv);[exact ctx|exact old| |exact invx|exact prx|].
     * change (fpA G Rx). eapply AFpZoneSAU.fpA_fpk_minvc;[exact site|exact inv|exact grow2|exact fp].
     * intros a ha;apply above;lia.
   + eapply ASpPresSAU.presFA_trans;[exact pres|]. eapply ASpPresSAU.presFA_weaken;[exact prx|]. intros a h;now right.
   + eapply (mf_transA 21 1 _ d);[exact mf| |lia|lia]. rewrite eq. apply ArmNoteRetSA.mf_vnoteA;unfold line;pose proof (SU_A11_lib.query_line11_len wb slen bound cb pend bits prc);lia.
Qed.
End Note.
