(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushReportOutputA PushStatusWalkA InflateCopyBodyA DriverAstrCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS ArmFrameKitSA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require PushReportModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Output:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushReportOutputA. Module Source:=Output.Source.
Module Walk:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushStatusWalkA. Module Mark:=Walk.Mark. Module Note:=Output.Note.
Module Zone:=Output.Zone. Module M:=PushReportModel.
Definition returned:=addr! (AddrAUS.f_dsl_step+0x2008).
Section Call.
Context {rc:runConstT} (F:actxA) (FB:Z) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc) (pv outp:Z) (cap fl:N) (zr:ZRet).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let v:=V_A F. Let count:=Z.of_N cap. Let flush:=M.Arm.def_flushes fl.
Let bytes:=zr_output zr. Let produced:=zlength bytes. Let code:=zr_rc zr.
Definition post (r:unit*DS) sx Rx ms:=Zone.fpk (ac_L G) R Rx /\
 Note.note_postA LR HP AI G d c (firstn 239 (DslState.report_line M.what code bytes)) m sp (wz returned)
 (wz (ac_sp F)) (wz sp) (wz FB) (wz (shadow_of FB)) (wz FB) (wz flush) (wz pv) (wz v) (wz produced) (wz Mark.Flag.Guard.output_page) (wz SHB) (wz code) r sx Rx ms.
Theorem emit resv sv ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
 B.ctx13 resv F FB sv -> fpA G R -> MemInvAc LR HP AI G R d s m c -> Output.payload (Note.noteWA G sp) m outp bytes ->
 -2^31<=code<2^31 -> d_out_bytes d+239<2^63 -> frm0 fc ->
 implMDA R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zreport psa_so set_so_psa M.what code bytes d) s post
 (MS (arm_regsSAU F FB (wz flush) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz pv) (wz v) (wz produced) (wz Mark.Flag.Guard.output_page) (wz SHB) (wz code) t3 t4 t5 t6)
  fr (wz Walk.note_return) fc None m (seg_rom psegsAUS)).
Proof.
 intros (ctx & top & fake & _) fp closed (located & data & typed & size & _) rc_ok budget round.
 pose proof closed as (la & lbl & er & opened). pose proof opened as (_ & _ & _ & _ & scratch & heap & _).
 pose proof (Source.find G R s m la lbl (Source.Output outp) d located scratch heap) as member. destruct member as [op in_la].
 pose proof located as (positive & global). assert (inside:In (op,outp-16,16400) (ac_lb G++la++lbl)) by (apply in_or_app;right;apply in_or_app;now left).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI _ _ _ G la lbl m _ heap inside) as (blk & _ & bound).
 change (outp-16+16400<=ATOP) in bound. pose proof (@ATOP_hi rc);unfold ATOP_MAX in *.
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake) as (site & free0 & free3 & _).
 pose proof ctx as (aligned & floor & reserve & _). pose proof fp as (_ & _ & image & _).
 pose proof (ExecF.rng_sub R _ _ AddrAUS.d_sc_out 8 image ltac:(lia) ltac:(lia)) as access.
 assert (clean:glob_shzSAU m) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in opened;tauto).
 assert (regions:0<produced -> shz psegsAUS m outp produced /\ rng R outp produced /\ rng R (shadow_of outp) (Z.of_nat(nshz outp produced))).
 { intros nonempty. destruct (Source.regions G R s m la lbl (Source.Output outp) produced (ex_intro _ op in_la) heap fp clean (conj nonempty size)) as (sh & _ & range & shadows).
   split;[exact sh|]. split;[exact range|]. change (CalleeF6a.win_shad_rng R outp produced) in shadows. unfold CalleeF6a.win_shad_rng in shadows. eapply ExecF.rng_sub';[exact shadows|].
   unfold AsanEmbed.shad,AsanEmbed.ASHOFF,shadow_of,nshz,SHB. cbn [Source.address]. rewrite !Z.shiftr_div_pow2 by lia.
   change (2^3) with 8. rewrite Z2Nat.id by (Z.div_mod_to_equations;lia). Z.div_mod_to_equations;lia. }
 change (rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz outp)]) in global.
 apply InflateCopyBodyA.implMDA_prefix23. unfold Walk.note_return,arm_regsSAU,Mark.Flag.Guard.output_page. do 7 zstep. apply ExecF.evtF_done.
 unfold post. apply (DriverAstrCallsAU.report G R d s m c M.what bytes AddrAUS.d___str__135 outp code sp (wz returned)
   t0 t1 t2 (wz (ac_sp F)) (wz sp) a5 a6 a7 (wz FB) (wz (shadow_of FB)) (wz FB) (wz flush) (wz pv) (wz v) (wz produced) (wz Mark.Flag.Guard.output_page) (wz SHB) (wz code) t3 t4 t5 t6 fr fc).
 - exact site.
 - exact fp.
 - exact closed.
 - exact free0.
 - exact free3.
 - change (ac_sp F-131072+20480<=sp). unfold sp,SAU_DS_FRAME in *;lia.
 - change (sp<=ac_sp F-32). unfold sp,SAU_DS_FRAME in *;lia.
 - unfold sp,SAU_DS_FRAME in *;Z.div_mod_to_equations;lia.
 - vm_compute;reflexivity.
 - change (8<=64)%nat;lia.
 - exact rc_ok.
 - exact typed.
 - exact data.
 - lia.
 - change (outp+produced<2^64);lia.
 - change (outp+produced+16<=2^47);lia.
 - left;change (outp+produced<=ac_lo F);lia.
 - intros p;exact (proj1 (proj2 (regions p))).
 - intros p;exact (proj2 (proj2 (regions p))).
 - intros p;exact (proj1 (regions p)).
 - exact budget.
 - exact round.
Qed.
End Call.
