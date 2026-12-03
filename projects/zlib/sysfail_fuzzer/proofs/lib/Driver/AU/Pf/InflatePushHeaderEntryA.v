(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushHeaderReportA InflatePushHeaderFieldsA InflatePushHeaderNoteA InflatePushHeaderWalkA
  InflateCopyBodyA InflatePushMessageA InflatePushCountersA InflatePushGuardA InflatePushReportOutputA
  CoreCallsAU SAU_A16_sites.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS AFpZoneSAU ArmFrameKitSA LocalCursorA ASpKitTDSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require note_msg_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A20_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen RihLinesS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import ListNotations. Local Open Scope Z_scope.
Module Note := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.
Module Message := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushMessageA.
Module Guard := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushGuardA.
Module Cursor := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.
Module Core := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushHeaderReportA.
Module Fields := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushHeaderFieldsA.
Module Call := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushHeaderNoteA.
Module Walk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushHeaderWalkA.
Section Header.
Context {rc:runConstT} (F:actxA) (FB:Z) (c:vmc) (hn pv:Z) (input:list Z) (cap fl:N) (s0 s2 s3 s4_other:word)
  (zr:ZRet) (dc:DS) (Rc:footprint) (mc:machine_state) (dm:DS) (sm:PStateA) (Rm:footprint) (mm:machine_state).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let vm:=V_A F. Let s11_other:=wz SHB.
Let flush:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.inf_flushes fl. Let used:=zlength (zr_output zr). Let code:=zr_rc zr.
Let after_line v l:=U_vnote.vnote_vmc 1 v l (U_vnote.vnote_emitted v (zlength l)).
Let status_line:=S_A20_proof.push_line20 (DslZlib.WB_OF hn) flush (zlength input) (Z.of_N cap) code (zlength input-zr_consumed zr).
Let output_line:=firstn 239 (DslState.report_line InflatePushReportOutputA.what code (zr_output zr)).
Let cm:=after_line (after_line (after_line (after_line c status_line) output_line) (InflatePushCountersA.line (zr_strm zr)))
                   (note_msg_siteSA.nm_lineSA (zr_strm zr)).


Let g:=DslZlib.hd_lookup (zt_heads (d_t dm)) (zt_ihdr (d_t dm)).
Definition scalar_post (r:unit*DS) sh Rh mh :=
  exists mx junk,
    munch [(sp-48,sp)] (ms_mem mm) mx /\ wmono psegsAUS (ms_mem mm) mx /\ presFA AI G (winVA G) (ms_mem mm) mx /\
    rw_cells psegsAUS mx (sp-48) (Call.stack_args g++[CB 8 junk;C8 (wz sp);C8 s0;C8 H.header_return]) /\
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L G) Rm Rh /\
    Note.note_postA LR HP AI G dm cm (RihLinesS.rih_note_line g) mx (sp-48) Call.note_return (wz vm) (wz AddrAUS.d_ihdr)
      s2 s3 s4_other (wz flush) (wz pv) (wz (pv+32)) (wz used) (wz Guard.output_base) (wz vm) (wz code) r sh Rh mh.

Theorem after_message_present :
  actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  fpA F Rc -> zt_ihdr (d_t dm)<>0 -> d_out_bytes dm+239<2^63 ->
  Message.message_post F FB c hn pv input cap fl s0 s2 s3 s4_other zr dc Rc mc (tt,dm) sm Rm mm ->
  implMDA Rm (DslZlibDS.znote psa_so set_so_psa (RihLinesS.rih_note_line g) dm) sm scalar_post mm.
Proof.
  intros ctx top fake fp installed budget (growth & b5 & b6 & b7 & b10 & b11 & b12 & b13 & b14 & b15 & b16 & b17 &
    b28 & b29 & b30 & b31 & fr & fc & m & machine & rounding & noted & opened & _).
  change (MemInvAc LR HP AI G Rm dm sm m cm) in opened.
  destruct (Fields.restored G Rm dm sm m cm opened installed) as (h & e & n & k & pad & globals & fields & buffers).
  fold g in fields,globals. pose proof fields as (_ & _ & _ & _ & limits & _).
  pose proof (proj1 (proj1 (ABytes.rw_cells_app _ _ _ [_] _) globals)) as global.
  destruct (ArmFrameKitSA.arm_site_ofSA F FB ctx fake) as (site & free0 & free3 & _).
  pose proof (AFpZoneSAU.fpA_fpk_minvc AI LR HP G Rc Rm Rm dm sm m cm site opened growth fp) as footprint.
  pose proof ctx as (aligned & floor & depth & height & ceiling & _ & _ & layout & _).
  destruct opened as (la & lbl & err & before).
  pose proof before as (vat & rel & wf & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & valid & stack & _ & (shbase & _) & _).
  change (stk psegsAUS m (ac_lo F) (ac_sp F)) in stack.
  pose proof (proj1 (stk_split psegsAUS m (ac_lo F) sp (ac_sp F) stack ltac:(unfold sp,SAU_DS_FRAME,ARM_STACK_A in *;lia))) as lower.
  pose proof footprint as (stack_range & _ & image & _).
  assert (access:rng Rm (sp-48) 48).
  { eapply ExecF.rng_sub;[exact stack_range| |];change (ac_lo G) with (ac_lo F);change (ac_L G) with (ac_L F);
    unfold sp,SAU_DS_FRAME,ARM_STACK_A in *;lia. }
  assert (memory:ms_mem mm=m) by now rewrite machine.
  rewrite machine. rewrite MState.ret_pc_even by (vm_compute;intuition congruence).
  apply InflateCopyBodyA.implMDA_prefix23. eapply Walk.to_note with (lo:=ac_lo F) (g:=g) (h:=h).
  - exact fields.
  - lia.
  - unfold sp,SAU_DS_FRAME,ARM_STACK_A in *;lia.
  - unfold sp,SAU_DS_FRAME in *;lia.
  - unfold sp,SAU_DS_FRAME in *;Z.div_mod_to_equations;lia.
  - exact lower.
  - exact valid.
  - exact shbase.
  - exact access.
  - exact image.
  - exact global.
  - intros mx y5 junk moved wm mi saved. apply ExecF.evtF_done.
    assert (new_vm:VAT psegsAUS mx (V_A F) cm).
    { eapply rw_cells_transport;[exact vat|exact moved|exact wm|]. rewrite vcells_size.
      pose proof (SAU_A16_sites.v_below16 F (actx_okA_site F ctx)).
      unfold sp,ARM_STACK_A,SAU_DS_FRAME,VSIZE,SAU_V_SIZE in *;cbn [disjoint_from];intuition lia. }
    assert (larger:munch (Cursor.operand_writes_to F 48 sp) m mx).
    { eapply munch_weaken;[|exact moved]. intros a out. unfold Cursor.operand_writes_to,sp in *;cbn [outside] in *;tauto. }
    destruct (Cursor.operand_region LR HP AI ltac:(Core.operation_frame) ltac:(Core.operation_frame)
      ltac:(Core.operation_frame) ltac:(first [Core.operation_frame|Core.operation_cell])
      ltac:(first [Core.operation_frame|Core.operation_cell]) F FB Rm dm dm sm m mx cm cm 48 sp la lbl err
      ctx top fake before ltac:(lia) ltac:(unfold sp,SAU_DS_FRAME in *;lia) new_vm rel wf
      eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl larger wm mi) as (current & _ & _ & client).
    unfold Walk.at_note. change (rw_cells psegsAUS mx (sp-48) (Call.stack_args g++[CB 8 junk;C8 (wz sp);C8 s0;C8 H.header_return])) in saved.
    pose proof (proj1 (proj1 (ABytes.rw_cells_app _ _ _ (Call.stack_args g) _) saved)) as args.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    + eapply (Call.note G Rm dm sm mx cm g (sp-48));
      first [exact site|exact footprint|exists la,lbl,err;exact current|exact free0|exact free3|exact limits|exact budget|exact rounding|exact args|
        solve [change (ac_sp G) with (ac_sp F);unfold sp,ARM_STACK_A,Note.NOTE_STACK_A,SAU_DS_FRAME in *;Z.div_mod_to_equations;lia]|
        solve [unfold sp,SAU_DS_FRAME in *;Z.div_mod_to_equations;lia]].
    + intros r sh Rh mh (grew & result). exists mx,junk. rewrite memory.
      exact (conj moved (conj wm (conj client (conj saved (conj grew result))))).
Qed.

Definition optional_report what (bs:option (list Z)) : DS -> Monad.M PStateA (unit*DS) :=
  match bs with Some bytes => DslZlibDS.zreport psa_so set_so_psa what 0 bytes | None => retD tt end.
Definition buffer_reports :=
  let b:=DslZlib.ib_lookup (zt_ibufs (d_t dm)) (zt_ihdr (d_t dm)) in
  bindD (optional_report (DslBytes.s "  hdr_extra"%string) (DslZlib.ib_extra b)) (fun _ =>
  bindD (optional_report (DslBytes.s "  hdr_name"%string) (DslZlib.ib_name b)) (fun _ =>
         optional_report (DslBytes.s "  hdr_comm"%string) (DslZlib.ib_comm b))).

Theorem report_present Q :
  actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  fpA F Rc -> zt_ihdr (d_t dm)<>0 -> d_out_bytes dm+239<2^63 ->
  Message.message_post F FB c hn pv input cap fl s0 s2 s3 s4_other zr dc Rc mc (tt,dm) sm Rm mm ->
  (forall dh sh Rh mh, scalar_post (tt,dh) sh Rh mh -> implMDA Rh (buffer_reports dh) sh Q mh) ->
  implMDA Rm (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.report_ihdr psa_so set_so_psa (DslBytes.s "hdr"%string) dm) sm Q mm.
Proof.
  intros ctx top fake foot installed room noted next.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.report_ihdr,DslPrimD.tget.
  apply ASpKitTDSAU.implMDA_pure_bindA. cbn [fst snd]. apply Z.eqb_neq in installed as branch. rewrite branch.
  eapply InflateCopyBodyA.implMDA_bindD23.
  - exact (after_message_present ctx top fake foot installed room noted).
  - intros [] dh sh Rh mh result. exact (next dh sh Rh mh result).
Qed.
End Header.
