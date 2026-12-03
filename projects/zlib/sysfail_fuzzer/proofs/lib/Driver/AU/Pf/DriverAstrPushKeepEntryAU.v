(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrPushMessageAU DriverAstrPushKeepCallAU DriverAstrPushKeepOutcomeAU PushCursorAccessA InflatePushReportOutputA InflateCopyBodyA DriverAstrRepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverCloseSiteA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require PushReportModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module O:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrPushKeepOutcomeAU. Module Raw:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrPushKeepCallAU.
Module Message:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrPushMessageAU. Module Mark:=Message.Mark.
Module Output:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushReportOutputA.
Module C:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA. Module M:=PushReportModel.
Definition returned:=wz (addr! (AddrAUS.f_dsl_step+0x2034)).
Section Keep.
Context {rc:runConstT} (F:actxA) (FB:Z) (sv:list word) (resv:list (Z*Z)) (native:DriverCloseSiteA.close_spec resv)
 (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc) (lo mid:list BvBase.byte) (pv outp:Z) (cap fl:N) (zr:ZRet).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let v:=V_A F. Let count:=Z.of_N cap. Let flush:=M.Arm.def_flushes fl.
Let bytes:=zr_output zr. Let produced:=zlength bytes. Let code:=zr_rc zr.
Definition post (r:unit*DS) sx Rx ms:=Message.Zone.fpk (ac_L G) R Rx /\
 O.post F FB d m lo mid sv returned (wz (ac_sp F)) (wz sp) (wz FB) (wz (shadow_of FB)) (wz FB) (wz flush) (wz pv) (wz v) (wz produced) (wz Mark.Flag.Guard.output_page) (wz SHB) (wz code) pv r sx Rx ms.
Theorem run Q slot ds ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
 B.ctx13 resv F FB sv -> fpA G R -> MemInvAc LR HP AI G R d s m c -> (slot<16)%N ->
 h_p (nthN slot (d_h d) h_empty)=Some (ZO_def (zr_strm zr) ds) -> nthN slot (pws c) 0=pv ->
 dinv d -> 0<zlength (d_prog d) -> d_alloc_n d+15<2^31 -> dframeA F FB lo mid sv m -> DriverRuntimeKitA.kit m ->
 Output.payload (Output.Note.noteWA G sp) m outp bytes -> frm0 fc ->
 (forall dx sx Rx mx,post (tt,dx) sx Rx mx -> evtFA psegsAUS Rx (Q (M.result zr,dx) sx Rx) mx) ->
 implMDA R (M.retain resv zr d) s Q
 (MS (arm_regsSAU F FB (wz flush) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz pv) (wz v) (wz produced) (wz Mark.Flag.Guard.output_page) (wz SHB) (wz code) t3 t4 t5 t6)
 fr Message.returned fc None m (seg_rom psegsAUS)).
Proof.
 intros (ctx & top & fake & len & reserve) fp closed small selected pointer valid prog ticks frame kit (source & data & typed & size & _) round next.
 assert (ordinary:MemInvAc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA HP AI G R d s m c) by (exact (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) closed))).
 pose proof (PushCursorAccessA.stream G R d s m c slot ds (zr_strm zr) pv ordinary small selected pointer) as (_ & aligned & _).
 assert (active:O.active pv d (pws c)).
 { split;[exact aligned|]. exists (N.to_nat slot),(zr_strm zr),ds. rewrite <-!nthN_nth;auto with lia. }
 pose proof source as (_ & global). change (rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz outp)]) in global.
 pose proof fp as (_ & _ & image & _). assert (range:rng R AddrAUS.d_sc_out 8) by (eapply ExecF.rng_sub;[exact image|vm_compute;easy|vm_compute;easy]).
 unfold M.retain. eapply C.implMDA_bindD23 with (Q1:=post).
 - apply C.implMDA_prefix23. unfold Message.returned,arm_regsSAU,Mark.Flag.Guard.output_page. do 5 zstep. apply ExecF.evtF_done.
   unfold post. eapply (Raw.run_from pv (Output.Source.Output outp) resv F FB R s d m c DslZlib.K_ZBUF bytes lo mid sv returned
     t0 t1 t2 (wz (ac_sp F)) (wz sp) (wz produced) a4 a5 a6 a7 (wz FB) (wz (shadow_of FB)) (wz FB) (wz flush) (wz pv) (wz v) (wz produced) (wz Mark.Flag.Guard.output_page) (wz SHB) (wz code) t3 t4 t5 t6 fr fc native);
     first [eassumption|right;reflexivity|vm_compute;reflexivity].
 - intros [] dx sx Rx mx out. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret. now apply next.
Qed.
End Keep.
