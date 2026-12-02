(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushReportEntryA InflatePushReportOutputA InflatePushGuardA InflateCopyBodyA CoreCallsAU SAU_A16_sites InflateBackNoteA InflateBackFormatsA QueryAccessA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LibRepAP LocalCursorA ArmFrameKitSA AFpZoneSAU A_minvA A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sites Require note_counters_siteA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require A_notecntL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A20_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import ListNotations. Local Open Scope Z_scope.

Module Note := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Lib := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.
Module Formats := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackFormatsA.
Module Lines := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sites.note_counters_siteA_r2_proof.
#[local] Abbreviation fmt_addr := AddrAUS.d___str__187.

Definition line z := DslBytes.s "  tin="%string ++ udecZ (zs_total_in z) ++ DslBytes.s " tout="%string ++ udecZ (zs_total_out z)
  ++ DslBytes.s " adler="%string ++ DslZlib.hex8 (zs_adler z) ++ DslBytes.s " dtype="%string ++ sdecZ (zs_data_type z) ++ [10].
Definition limits z := 0<=zs_total_in z<2^64 /\ 0<=zs_total_out z<2^64 /\ 0<=zs_adler z<2^64 /\ -2^31<=zs_data_type z<2^31.

Definition fields {rc:runConstT} R m pv z :=
  limits z /\ 0<pv /\ pv mod 8=0 /\ pv+112<=ATOP /\ rng R pv 112 /\
  rw_cells psegsAUS m (pv+16) [C8 (wz (zs_total_in z))] /\ rw_cells psegsAUS m (pv+40) [C8 (wz (zs_total_out z))] /\
  rw_cells psegsAUS m (pv+96) [C8 (wz (zs_adler z))] /\ rw_cells psegsAUS m (pv+88) [C4 (wz (zs_data_type z))] /\
  forall k, In k [16;40;96;88] ->
    rng R (shadow_of (pv+k)) 1 /\ rw_cells psegsAUS m (shadow_of (pv+k)) [C1 (Z_to_bv 8 0)].

Lemma restored {rc:runConstT} F R d s m c slot ist z pv :
  MemInvAc LR HP AI F R d s m c -> (slot<16)%N -> h_p (nthN slot (d_h d) h_empty)=Some (ZO_inf z ist) ->
  nthN slot (pws c) 0=pv -> fields R m pv z.
Proof.
  intros (la & lbl & err & _ & _ & _ & _ & _ & heap & (ha & _ & [_ reps] & _) & _) small selected pointer.
  specialize (reps (N.to_nat slot) ltac:(lia)). unfold Lib.slot_repA in reps. rewrite <-!nthN_nth, selected, pointer in reps.
  destruct reps as (_ & positive & (blk & owned & lo & hi) & st & _ & S & W & h & zs & _).
  destruct zs as (_ & _ & _ & _ & tin & tout & dt & adler & _ & _ & r1 & r2 & r3 & r4 & pos & aligned & _).
  assert (listed:In blk (ac_lb F++la++lbl)) by
    (apply in_or_app;right;apply in_or_app;left;apply Heap.In_lib_arenaA,LibRepAP.pay_arenaA_sub;exact owned).
  pose proof (Heap.blkA_range AI _ _ _ _ _ _ _ _ heap listed) as (_ & _ & endblk).
  pose proof (QueryAccessA.slice F R (psa_m s) m la lbl heap blk (Heap.In_LBa_l _ _ _ _ listed)) as slice.
  destruct (slice pv 112 ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & object & _).
  split;[exact (conj r1 (conj r2 (conj r3 r4)))|]. split;[exact pos|]. split;[exact aligned|]. split;[lia|].
  split;[exact object|]. split;[exact tin|]. split;[exact tout|]. split;[exact adler|]. split;[exact dt|].
  intros k choice. cbn in choice. pose proof (@ATOP_hi rc). unfold ATOP_MAX in *.
  apply InflatePushReportEntryA.shadow_read;[lia|lia|Z.div_mod_to_equations;lia|]. intros q n lower upper length. apply slice;lia.
Qed.

Theorem note {rc:runConstT} F R d s m c z sp ra t0 t1 t2 x8 x9 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 fr fc :
  actx_siteA F -> fpA F R -> MemInvAc LR HP AI F R d s m c ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 3 ->
  ac_sp F-ARM_STACK_A+Note.NOTE_STACK_A<=sp -> 0<=sp<=ac_sp F-32 -> sp<=2^64 -> sp mod 16=0 ->
  limits z -> d_out_bytes d+239<2^63 -> frm0 fc ->
  implMDA R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.note_counters psa_so set_so_psa z d) s
    (fun r s' R' ms'=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' /\ Note.note_postA LR HP AI F d c (line z) m sp ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' R' ms')
    (MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 (wz (V_A F)) (wz fmt_addr)
      (wz (zs_total_in z)) (wz (zs_total_out z)) (wz (zs_adler z)) (wz (zs_data_type z)) x16 x17
      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) fr (wz Note.A_DSL_NOTE) fc None m (seg_rom psegsAUS)).
Proof.
  intros site fp opened free0 free3 stack avail high aligned (tin & tout & adler & dt) room rounding.
  apply (InflateBackNoteA.native F R d s m c ZF_tin (line z)
    [PA_lu (zs_total_in z);PA_lu (zs_total_out z);PA_lu (zs_adler z);PA_i (zs_data_type z)] fmt_addr sp []).
  - exact site.
  - exact fp.
  - exact opened.
  - exact free0.
  - exact free3.
  - exact stack.
  - change (sp+8*0<=ac_sp F-32);lia.
  - exact aligned.
  - apply Mem.bytes_at_nil;lia.
  - vm_compute;reflexivity.
  - split;[now apply Formats.unsigned|]. split;[now apply Formats.unsigned|]. split;[now apply Formats.unsigned|].
    split;[now apply SA_A15_lib.arg_i_ofSA|exact I].
  - apply A_notecntL.zline_tin;assumption.
  - vm_compute;reflexivity.
  - apply Lines.tin_line_len.
  - unfold line. repeat first [apply Lines.bytes_ok_hex8|apply bytes_ok_udecZ|apply bytes_ok_sdecZ|apply bytes_ok_s|
      apply bytes_ok_nil|apply bytes_ok_app|apply bytes_ok_cons;[lia|]].
  - exact room.
  - exact rounding.
Qed.

Local Lemma read_zero m p : rw_cells psegsAUS m p [C1 (Z_to_bv 8 0)] ->
  ov_read_bytes psegsAUS m (wz p) 1=Some [Z_to_bv 8 0].
Proof.
  intro cell. pose proof (rw_cells_read _ _ _ _ O _ cell eq_refl) as read.
  change (ov_read_bytes psegsAUS m (wz (p+0)) 1=Some [Z_to_bv 8 0]) in read. now rewrite Z.add_0_r in read.
Qed.

#[local] Abbreviation pc off := (wz (addr! (AddrAUS.f_dsl_step+off))).
Definition counter_return := pc 0x1aac.
Section Walk.
Context {rc:runConstT} (R:footprint) (z:zstrm) (m:mem) (lo sp vm pv:Z)
  (ra gp tp t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x23 x24 x25 x26 x27 t3 t4 t5 t6:word)
  (fr:bvmap 5 word) (fc:bv 32).
Let regs link u v w b e f g := mkR link (wz sp) gp tp t0 t1 t2 x8 x9 u v w b e f g a7
  x18 x19 x20 x21 (wz pv) x23 x24 x25 (wz vm) x27 t3 t4 t5 t6.
Definition at_return := MS (regs ra a0 a1 a2 a3 a4 a5 a6) fr (pc 0x1aa0) fc None m (seg_rom psegsAUS).
Definition at_note mx y16 := MS (regs counter_return (wz vm) (wz fmt_addr) (wz (zs_total_in z)) (wz (zs_total_out z))
  (wz (zs_adler z)) (wz (zs_data_type z)) y16) fr (wz Note.A_DSL_NOTE) fc None mx (seg_rom psegsAUS).

Lemma walk Q :
  fields R m pv z -> ATOP<=lo -> lo+16<=sp -> sp<=2^47 -> sp mod 16=0 ->
  stk psegsAUS m lo sp -> mem_inv psegsAUS m -> shbase_ok psegsAUS m ->
  rng R (sp-16) 16 -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  (forall mx y16,munch [(sp-16,sp)] m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx -> evtFA psegsAUS R Q (at_note mx y16)) ->
  evtFA psegsAUS R Q at_return.
Proof.
  intros ((tin & tout & adler & dtype) & pos & aligned & endstr & object & c16 & c40 & c96 & c88 & sh)
    low room high aligned_sp stack mi (got & shbase) stack_range image next.
  destruct (sh 16 ltac:(cbn;tauto)) as (r16 & sh16). destruct (sh 40 ltac:(cbn;tauto)) as (r40 & sh40).
  destruct (sh 96 ltac:(cbn;tauto)) as (r96 & sh96). destruct (sh 88 ltac:(cbn;tauto)) as (r88 & sh88).
  pose proof (@ATOP_lo rc) as bottom. unfold ATOP_MIN in bottom.
  assert (below:forall k, 0<=k<=96 -> 0<=shadow_of (pv+k) /\ shadow_of (pv+k)+1<=sp-16).
  { intros k bound. unfold shadow_of,SHB. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations;lia. }
  pose proof (below 16 ltac:(lia)). pose proof (below 40 ltac:(lia)).
  pose proof (below 88 ltac:(lia)). pose proof (below 96 ltac:(lia)).
  pose proof (munch_refl [(sp-16,sp)] m) as changed. pose proof (wmono_refl psegsAUS m) as writable.
  unfold at_return,at_note,regs,counter_return,Note.A_DSL_NOTE in *.
  unfold A_SHGOT,A_SHVAR in got,shbase. unfold shadow_of in *.
  do 4 zstep. carve_frame 16%nat stack. do 3 zstep. replace (Z.land pv 7) with 0 by (change 7 with (Z.ones 3);rewrite Z.land_ones by lia;lia). try if_false.
  apply read_zero in sh16,sh40,sh88,sh96.
  Ltac advance_counter p := zstep; rewrite ?(Z.mod_small (p+16) 18446744073709551616),
    ?(Z.mod_small (p+40) 18446744073709551616), ?(Z.mod_small (p+96) 18446744073709551616),
    ?(Z.mod_small (p+88) 18446744073709551616) by lia; try if_true; try if_false.
  do 32 (advance_counter pv). replace (sp-16+16) with sp by lia.
  rewrite ?(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_ncntWA.ncA_sx32 (zs_data_type z)) by lia.
  eapply next; eassumption.
Qed.
End Walk.

Module Output := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushReportOutputA.
Module Guard := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushGuardA.
Module Cursor := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.
Module Core := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.
Module Copy := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.
Section FromOutput.
Context {rc:runConstT} (F:actxA) (FB:Z) (sv:list word) (resv:list (Z*Z)) (c:vmc) (slot:N) (hn pv:Z) (input:list Z)
 (cap fl:N) (s0 s2 s3 s4_other:word) (zr:ZRet) (ist:inflate_state) (dn:DS) (Rn:footprint) (mn:machine_state).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let vm:=V_A F. Let s11_other:=wz SHB.
Let flush:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.inf_flushes fl.
Let used:=zlength (zr_output zr). Let code:=zr_rc zr.
Let status_line:=S_A20_proof.push_line20 (DslZlib.WB_OF hn) flush (zlength input) (Z.of_N cap) code (zlength input-zr_consumed zr).
Let report_line:=firstn 239 (DslState.report_line Output.what code (zr_output zr)).
Let after_line v l:=U_vnote.vnote_vmc 1 v l (U_vnote.vnote_emitted v (zlength l)).
Let cr:=after_line (after_line c status_line) report_line.
Variable (dr:DS) (sr:PStateA) (Rr:footprint) (mr:machine_state).

Definition counter_post (r:unit*DS) sc Rc mc :=
  exists mx, munch [(sp-16,sp)] (ms_mem mr) mx /\ wmono psegsAUS (ms_mem mr) mx /\
     presFA AI G (winVA G) (ms_mem mr) mx /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L G) Rr Rc /\
     Note.note_postA LR HP AI G dr cr (line (zr_strm zr)) mx sp counter_return s0 (wz sp) s2 s3 s4_other (wz flush)
        (wz pv) (wz (pv+32)) (wz used) (wz Guard.output_base) (wz vm) (wz code) r sc Rc mc.

Theorem after_output_ready :
  Copy.ctx23 resv F FB sv -> fpA F Rn -> (slot<16)%N -> nthN slot (pws c) 0=pv ->
  h_p (nthN slot (d_h dn) h_empty)=Some (ZO_inf (zr_strm zr) ist) -> d_out_bytes dn+478<2^63 ->
  Output.report_post F FB c hn pv input cap fl s0 s2 s3 s4_other zr dn Rn mn (tt,dr) sr Rr mr ->
  fpA F Rr /\ h_p (nthN slot (d_h dr) h_empty)=Some (ZO_inf (zr_strm zr) ist) /\
  d_out_bytes dr<=d_out_bytes dn+239 /\
  implMDA Rr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.note_counters psa_so set_so_psa (zr_strm zr) dr) sr counter_post mr.
Proof.
  intros (ctx & top & fake & _ & _) fp small pointer selected budget
    (growth & b5 & b6 & b7 & b10 & b11 & b12 & b13 & b14 & b15 & b16 & b17 & b28 & b29 & b30 & b31 &
     fr & fc & m & machine & rounding & noted & opened & _).
  change (dr=Note.vnote_dA true report_line dn) in noted.
  change (MemInvAc LR HP AI G Rr dr sr m cr) in opened.
  assert (same:d_h dr=d_h dn /\ d_out_bytes dr=d_out_bytes dn+zlength report_line).
  { rewrite noted. unfold Note.vnote_dA. cbv zeta; repeat match goal with |- context [if ?b then _ else _] => destruct b end;split;reflexivity. }
  assert (growth_bound:d_out_bytes dr<=d_out_bytes dn+239).
  { pose proof (firstn_le_length 239 (DslState.report_line Output.what code (zr_output zr))).
    unfold report_line,zlength in same;lia. }
  assert (space:d_out_bytes dr+239<2^63) by lia.
  rewrite <- (proj1 same) in selected. change (nthN slot (pws cr) 0=pv) in pointer.
  pose proof (restored G Rr dr sr m cr slot ist (zr_strm zr) pv opened small selected pointer) as cells.
  pose proof (proj1 cells) as limits_ok.
  destruct (ArmFrameKitSA.arm_site_ofSA F FB ctx fake) as (site & free0 & free3 & _).
  pose proof (AFpZoneSAU.fpA_fpk_minvc AI LR HP G Rn Rr Rr dr sr m cr site opened growth fp) as footprint.
  split;[exact footprint|]. split;[exact selected|]. split;[exact growth_bound|].
  destruct opened as (la & lbl & err & before).
  pose proof before as (vat & rel & wf & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & st & _ & (shbase & _) & _).
  pose proof ctx as (align & floor & depth & height & ceiling & _ & _ & layout & _).
  change (stk psegsAUS m (ac_lo F) (ac_sp F)) in st.
  pose proof (proj1 (stk_split psegsAUS m (ac_lo F) sp (ac_sp F) st ltac:(unfold sp,SAU_DS_FRAME,ARM_STACK_A in *;lia))) as stack.
  pose proof footprint as (stack_range & _ & image & _).
  assert (frame_range:rng Rr (sp-16) 16).
  { eapply ExecF.rng_sub;[exact stack_range| |];change (ac_lo G) with (ac_lo F);change (ac_L G) with (ac_L F);
    unfold sp,SAU_DS_FRAME,ARM_STACK_A in *;lia. }
  assert (memory:ms_mem mr=m) by now rewrite machine.
  rewrite machine. rewrite MState.ret_pc_even by (vm_compute;intuition congruence).
  apply Copy.implMDA_prefix23.
  eapply walk with (lo:=ac_lo F) (z:=zr_strm zr).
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
    assert (new_vm:VAT psegsAUS mx (V_A F) cr).
    { eapply rw_cells_transport;[exact vat|exact moved|exact wm|]. rewrite vcells_size.
      pose proof (SAU_A16_sites.v_below16 F (actx_okA_site F ctx)).
      unfold sp,ARM_STACK_A,SAU_DS_FRAME,VSIZE,SAU_V_SIZE in *;cbn [disjoint_from];intuition lia. }
    assert (larger:munch (Cursor.operand_writes_to F 16 sp) m mx).
    { eapply munch_weaken;[|exact moved]. intros a outside_region.
      unfold Cursor.operand_writes_to,sp in *;cbn [outside] in *;tauto. }
    destruct (Cursor.operand_region LR HP AI ltac:(Core.operation_frame) ltac:(Core.operation_frame)
      ltac:(Core.operation_frame) ltac:(first [Core.operation_frame|Core.operation_cell])
      ltac:(first [Core.operation_frame|Core.operation_cell]) F FB Rr dr dr sr m mx cr cr 16 sp la lbl err
      ctx top fake before ltac:(lia) ltac:(unfold sp,SAU_DS_FRAME in *;lia) new_vm rel wf
      eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl larger wm valid) as (current & _ & _ & client).
    unfold at_note. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    + eapply (note G Rr dr sr mx cr (zr_strm zr) sp counter_return);
      first [exact site|exact footprint|exists la,lbl,err;exact current|exact free0|exact free3|exact limits_ok|exact space|exact rounding|
        solve [change (ac_sp G) with (ac_sp F);unfold sp,ARM_STACK_A,Note.NOTE_STACK_A,SAU_DS_FRAME in *;Z.div_mod_to_equations;lia]|
        solve [unfold sp,SAU_DS_FRAME in *;pose proof (@ATOP_lo rc);unfold ATOP_MIN in *;Z.div_mod_to_equations;lia]].
    + intros r sc Rc mc (grew & result). exists mx. rewrite memory. exact (conj moved (conj wm (conj client (conj grew result)))).
Qed.
Definition after_output ctx fp small pointer selected budget emitted :=
  proj2 (proj2 (proj2 (after_output_ready ctx fp small pointer selected budget emitted))).
End FromOutput.
