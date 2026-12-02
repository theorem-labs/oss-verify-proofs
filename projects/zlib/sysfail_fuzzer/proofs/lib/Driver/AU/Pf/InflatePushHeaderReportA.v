(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushMessageA InflatePushCountersA InflatePushGuardA InflatePushReportOutputA
  CoreCallsAU SAU_A16_sites.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA A_nsiteS AFpZoneSAU ArmFrameKitSA LocalCursorA ASpKitTDSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require note_msg_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A20_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import ListNotations. Local Open Scope Z_scope.
Module Note := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.
Module Message := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushMessageA.
Module Guard := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushGuardA.
Module Cursor := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.
Module Core := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Table := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.
Definition header_return:=wz (addr! (AddrAUS.f_dsl_step+0x1aac+20)).

Lemma absent_cell {rc:runConstT} F R d s m c :
  MemInvAc LR HP AI F R d s m c -> zt_ihdr (d_t d)=0 -> rw_cells psegsAUS m AddrAUS.d_ihdr [C8 (wz 0)].
Proof.
  intros (la & lbl & err & _ & _ & _ & _ & _ & _ & (ha & _ & [table _] & _) & _) absent.
  destruct table as [(h & e & n & k & en & nn & kn & pad & image & _ & selected) _].
  rewrite absent,Z.eqb_refl in selected. subst h.
  exact (proj1 (proj1 (ABytes.rw_cells_app _ _ _ [_] _) image)).
Qed.

Section Walk.
Context {rc:runConstT} (R:footprint) (m:mem) (lo sp vm:Z)
  (ra gp tp t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6:word)
  (fr:bvmap 5 word) (fc:bv 32).
Let regs link arg0 arg1 := mkR link (wz sp) gp tp t0 t1 t2 x8 x9 arg0 arg1 a2 a3 a4 a5 a6 a7
  x18 x19 x20 x21 x22 x23 x24 x25 (wz vm) x27 t3 t4 t5 t6.
Definition at_message := MS (regs ra a0 a1) fr Message.message_return fc None m (seg_rom psegsAUS).
Definition at_keep mx := MS (regs header_return (wz vm) (wz 0)) fr header_return fc None mx (seg_rom psegsAUS).

Lemma walk_absent Q : ATOP<=lo -> lo+48<=sp -> sp<=2^47 -> stk psegsAUS m lo sp -> mem_inv psegsAUS m ->
  rng R (sp-48) 48 -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  rw_cells psegsAUS m AddrAUS.d_ihdr [C8 (wz 0)] ->
  (forall mx, munch [(sp-48,sp)] m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx -> evtFA psegsAUS R Q (at_keep mx)) ->
  evtFA psegsAUS R Q at_message.
Proof.
  intros floor room high stack valid access image header next. pose proof (@ATOP_lo rc);unfold ATOP_MIN in *.
  pose proof (munch_refl [(sp-48,sp)] m) as changed. pose proof (wmono_refl psegsAUS m) as writable.
  unfold at_message,at_keep,regs,Message.message_return,header_return in *.
  do 3 zstep. carve_frame 48%nat stack. do 7 zstep. try if_true. do 5 zstep.
  replace (sp+ -48+48) with sp by lia. eapply next;eassumption.
Qed.
End Walk.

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

Definition absent_post (r:unit*DS) sh Rh mh :=
  r=(tt,dm) /\ sh=sm /\ Rh=Rm /\ fpA F Rm /\
  MemInvAc LR HP AI G Rm dm sm (ms_mem mh) cm /\ munch [(sp-48,sp)] (ms_mem mm) (ms_mem mh) /\
  wmono psegsAUS (ms_mem mm) (ms_mem mh) /\ presFA AI G (winVA G) (ms_mem mm) (ms_mem mh) /\
  exists t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc,
    frm0 fc /\ mh=MS (mkR header_return (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 (wz sp)
      (wz vm) (wz 0) a2 a3 a4 a5 a6 a7 s2 s3 s4_other (wz flush) (wz pv) (wz (pv+32)) (wz used) (wz Guard.output_base) (wz vm) (wz code) t3 t4 t5 t6)
      fr header_return fc None (ms_mem mh) (seg_rom psegsAUS).

Theorem after_message_absent :
  actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  fpA F Rc -> zt_ihdr (d_t dm)=0 ->
  Message.message_post F FB c hn pv input cap fl s0 s2 s3 s4_other zr dc Rc mc (tt,dm) sm Rm mm ->
  implMDA Rm (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.report_ihdr psa_so set_so_psa (DslBytes.s "hdr"%string) dm) sm absent_post mm.
Proof.
  intros ctx top fake fp absent (growth & b5 & b6 & b7 & b10 & b11 & b12 & b13 & b14 & b15 & b16 & b17 &
    b28 & b29 & b30 & b31 & fr & fc & m & machine & rounding & noted & opened & _).
  change (MemInvAc LR HP AI G Rm dm sm m cm) in opened.
  pose proof (absent_cell G Rm dm sm m cm opened absent) as global.
  pose proof (proj1 (ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site.
  pose proof (AFpZoneSAU.fpA_fpk_minvc AI LR HP G Rc Rm Rm dm sm m cm site opened growth fp) as footprint.
  pose proof ctx as (aligned & floor & depth & height & ceiling & _ & _ & layout & _).
  destruct opened as (la & lbl & err & before).
  pose proof before as (vat & rel & wf & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & valid & stack & _).
  change (stk psegsAUS m (ac_lo F) (ac_sp F)) in stack.
  pose proof (proj1 (stk_split psegsAUS m (ac_lo F) sp (ac_sp F) stack ltac:(unfold sp,SAU_DS_FRAME,ARM_STACK_A in *;lia))) as lower.
  pose proof footprint as (stack_range & _ & image & _).
  assert (access:rng Rm (sp-48) 48).
  { eapply ExecF.rng_sub;[exact stack_range| |];change (ac_lo G) with (ac_lo F);change (ac_L G) with (ac_L F);
    unfold sp,SAU_DS_FRAME,ARM_STACK_A in *;lia. }
  assert (memory:ms_mem mm=m) by now rewrite machine.
  rewrite machine. rewrite MState.ret_pc_even by (vm_compute;intuition congruence).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.report_ihdr,DslPrimD.tget.
  apply ASpKitTDSAU.implMDA_pure_bindA. cbn [fst snd]. rewrite absent,Z.eqb_refl.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret.
  eapply walk_absent with (lo:=ac_lo F);[lia|unfold sp,SAU_DS_FRAME,ARM_STACK_A in *;lia|
    unfold sp,SAU_DS_FRAME in *;lia|exact lower|exact valid|exact access|exact image|exact global|].
  intros mx moved wm mi. apply ExecF.evtF_done.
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
  unfold absent_post. rewrite memory. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[exact footprint|].
  split;[exists la,lbl,err;exact current|]. split;[exact moved|]. split;[exact wm|]. split;[exact client|].
  exists b5,b6,b7,b12,b13,b14,b15,b16,b17,b28,b29,b30,b31,fr,fc. exact (conj rounding eq_refl).
Qed.
End Header.
