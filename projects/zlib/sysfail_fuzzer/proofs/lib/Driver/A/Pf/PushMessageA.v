(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require PushCountersA StreamMessageCallA PushMessageAccessA PushStatusWalkA InflateCopyBodyA .
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_nsiteS ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require note_msg_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require PushReportModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Module Counter:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PushCountersA. Module Note:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_nsiteS.
Module Zone:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone. Module Msg:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites.note_msg_siteSA.
Module Mark:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PushStatusWalkA.Mark.
Definition returned:=wz (addr! (AddrAS.f_dsl_step+0x4cbc)).
Section Message.
Context {rc:runConstT} (F:actxA) (FB:Z) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc) (pv:Z) (cap fl:N) (zr:ZRet).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let v:=V_A F. Let count:=Z.of_N cap. Let flush:=PushReportModel.Arm.def_flushes fl.
Let produced:=zlength (zr_output zr). Let code:=zr_rc zr. Let z:=zr_strm zr.
Definition post (r:unit*DS) sx Rx ms := Zone.fpk (ac_L G) R Rx /\
 Note.note_postA LR HP AI G d c (Msg.nm_lineSA z) m sp returned (wz (ac_sp F)) (wz sp) (wz FB) (wz (shadow_of FB)) (wz v) (wz flush) (wz pv) (wz Mark.Flag.Guard.output_page) (wz produced) (wz count) (wz code) (wz SHB) r sx Rx ms.
Theorem emit resv sv slot ds ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
 B.ctx13 resv F FB sv -> fpA G R -> MemInvAc LR HP AI G R d s m c -> (slot<16)%N -> h_p (nthN slot (d_h d) h_empty)=Some (ZO_def z ds) ->
 nthN slot (pws c) 0=pv -> d_out_bytes d+239<2^63 -> frm0 fc ->
 implMDA R (PushReportModel.Arm.note_msg psa_so set_so_psa z d) s post
 (MS (arm_regsSA F FB (wz flush) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz pv) (wz Mark.Flag.Guard.output_page) (wz produced) (wz count) (wz code) (wz SHB) t3 t4 t5 t6)
  fr Counter.counter_return fc None m (seg_rom psegsAS)).
Proof.
 intros (ctx & top & fake & _) fp closed small selected word budget round.
 assert (ordinary:MemInvAc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA HP AI G R d s m c) by (exact closed).
 destruct (PushMessageAccessA.pointer G R d s m c slot z ds pv ordinary small selected word)
 as (pv_pos & aligned & limit & access & shade & shadow & ma & cell & null & string).
 destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake) as (site & free0 & free3 & _).
 pose proof ctx as (stack_align & floor & depth & height & ceiling & _).
 pose proof (@ATOP_hi rc);unfold ATOP_MAX in *.
 apply InflateCopyBodyA.implMDA_prefix23. unfold Counter.counter_return,arm_regsSA. do 3 zstep. apply ExecF.evtF_done.
 unfold post. eapply (StreamMessageCallA.call G R d s m c z pv ma sp returned);
   first [exact site|exact fp|exact closed|exact free0|exact free3|exact cell|exact pv_pos|exact access|exact shade|
     exact shadow|exact null|exact string|exact budget|exact round|
     solve [change ((pv+48) mod 8=0);Z.div_mod_to_equations;lia]|solve [left;change (pv+48+8<=ac_lo F);lia]|
     solve [change (pv+48+8<=2^47);lia]|solve [change (ac_sp G) with (ac_sp F);unfold sp,ARM_STACK_A,Note.NOTE_STACK_A,SA_DS_FRAME in *;lia]|
     solve [unfold sp,SA_DS_FRAME in *;Z.div_mod_to_equations;lia]].
Qed.
End Message.
