(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrPushCountersAU DriverAstrPushOutputAU SAU_A16_sites CoreCallsAU DriverAstrCallsAU PushStatusWalkA InflateCopyBodyA DriverAstrRepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS ArmFrameKitSA LocalCursorA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require PushReportModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Counter:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrPushCountersAU. Module Note:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.
Module Zone:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module Mark:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushStatusWalkA.Mark.
Module Cursor:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.
Module Core:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.
Section Counters.
Context {rc:runConstT} (F:actxA) (FB:Z) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc) (pv:Z) (cap fl:N) (zr:ZRet).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let v:=V_A F. Let count:=Z.of_N cap. Let flush:=PushReportModel.Arm.def_flushes fl.
Let produced:=zlength (zr_output zr). Let code:=zr_rc zr. Let z:=zr_strm zr.
Definition post (r:unit*DS) sx Rx ms := exists mx,
 munch [(sp-16,sp)] m mx /\ wmono psegsAUS m mx /\ presFA AI G (winVA G) m mx /\ MemInvAc LR HP AI G R d s mx c /\
 Zone.fpk (ac_L G) R Rx /\ Note.note_postA LR HP AI G d c (Counter.line z) mx sp Counter.counter_return
 (wz (ac_sp F)) (wz sp) (wz FB) (wz (shadow_of FB)) (wz FB) (wz flush) (wz pv) (wz v) (wz produced) (wz Mark.Flag.Guard.output_page) (wz SHB) (wz code) r sx Rx ms.
Theorem emit resv sv slot ds ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
 B.ctx13 resv F FB sv -> fpA G R -> MemInvAc LR HP AI G R d s m c -> (slot<16)%N -> h_p (nthN slot (d_h d) h_empty)=Some (ZO_def z ds) ->
 nthN slot (pws c) 0=pv -> d_out_bytes d+239<2^63 -> frm0 fc ->
 implMDA R (PushReportModel.Arm.note_counters psa_so set_so_psa z d) s post
 (MS (arm_regsSAU F FB (wz flush) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz pv) (wz v) (wz produced) (wz Mark.Flag.Guard.output_page) (wz SHB) (wz code) t3 t4 t5 t6)
  fr (wz DriverAstrPushOutputAU.returned) fc None m (seg_rom psegsAUS)).
Proof.
 intros (ctx & top & fake & _) fp opened small selected pointer budget rounding.
 pose proof (Counter.restored G R d s m c slot ds z pv opened small selected pointer) as cells.
 pose proof (proj1 cells) as limits_ok.
 destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake) as (site & free0 & free3 & _).
  destruct opened as (la & lbl & err & before).
  pose proof before as (vat & rel & wf & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & st & _ & (shbase & _) & _).
  pose proof ctx as (align & floor & depth & height & ceiling & _ & _ & layout & _).
  change (stk psegsAUS m (ac_lo F) (ac_sp F)) in st.
  pose proof (proj1 (stk_split psegsAUS m (ac_lo F) sp (ac_sp F) st ltac:(unfold sp,SAU_DS_FRAME,ARM_STACK_A in *;lia))) as stack.
  pose proof fp as (stack_range & _ & image & _).
  assert (frame_range:rng R (sp-16) 16).
  { eapply ExecF.rng_sub;[exact stack_range| |];change (ac_lo G) with (ac_lo F);change (ac_L G) with (ac_L F);
    unfold sp,SAU_DS_FRAME,ARM_STACK_A in *;lia. }
  apply InflateCopyBodyA.implMDA_prefix23.
  eapply Counter.walk with (lo:=ac_lo F) (z:=zr_strm zr).
  - exact cells.
  - lia.
  - unfold sp,SAU_DS_FRAME,ARM_STACK_A in *;lia.
  - unfold sp,SAU_DS_FRAME in *;lia.
  - unfold sp,SAU_DS_FRAME in *;Z.div_mod_to_equations;lia.
  - exact stack.
  - exact mi.
  - exact shbase.
  - exact frame_range.
  - exact image.
  - intros mx y16 moved wm valid. apply ExecF.evtF_done.
    assert (new_vm:VAT psegsAUS mx (V_A F) c).
    { eapply rw_cells_transport;[exact vat|exact moved|exact wm|]. rewrite vcells_size.
      pose proof (SAU_A16_sites.v_below16 F (actx_okA_site F ctx)).
      unfold sp,ARM_STACK_A,SAU_DS_FRAME,VSIZE,SAU_V_SIZE in *;cbn [disjoint_from];intuition lia. }
    assert (larger:munch (Cursor.operand_writes_to F 16 sp) m mx).
    { eapply munch_weaken;[|exact moved]. intros a outside_region.
      unfold Cursor.operand_writes_to,sp in *;cbn [outside] in *;tauto. }
    destruct (Cursor.operand_region LR HP AI ltac:(Core.operation_frame) ltac:(Core.operation_frame)
      ltac:(Core.operation_frame) ltac:(first [Core.operation_frame|CoreCallsAU.operation_cell])
      ltac:(first [Core.operation_frame|CoreCallsAU.operation_cell]) F FB R d d s m mx c c 16 sp la lbl err
      ctx top fake before ltac:(lia) ltac:(unfold sp,SAU_DS_FRAME in *;lia) new_vm rel wf
      eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl larger wm valid) as (current & _ & _ & client).
    unfold Counter.at_note. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    + eapply (Counter.note G R d s mx c (zr_strm zr) sp Counter.counter_return);
      first [exact site|exact fp|exists la,lbl,err;exact current|exact free0|exact free3|exact limits_ok|exact budget|exact rounding|
        solve [change (ac_sp G) with (ac_sp F);unfold sp,ARM_STACK_A,Note.NOTE_STACK_A,SAU_DS_FRAME in *;Z.div_mod_to_equations;lia]|
        solve [unfold sp,SAU_DS_FRAME in *;pose proof (@ATOP_lo rc);unfold ATOP_MIN in *;Z.div_mod_to_equations;lia]].
    + intros r sc Rc mc (grew & result). exists mx. split;[exact moved|]. split;[exact wm|]. split;[exact client|]. split;[now exists la,lbl,err|exact (conj grew result)].
Qed.
End Counters.
