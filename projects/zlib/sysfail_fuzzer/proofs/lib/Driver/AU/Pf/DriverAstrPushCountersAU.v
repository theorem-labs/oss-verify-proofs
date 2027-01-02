(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushReportEntryA InflatePushReportOutputA InflatePushGuardA InflateCopyBodyA CoreCallsAU SAU_A16_sites DriverAstrInflateBackNoteAU InflateBackFormatsA QueryAccessA.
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
  MemInvAc LR HP AI F R d s m c -> (slot<16)%N -> h_p (nthN slot (d_h d) h_empty)=Some (ZO_def z ist) ->
  nthN slot (pws c) 0=pv -> fields R m pv z.
Proof.
  intros valid. apply DriverAstrRepAU.cells in valid as [valid _]. revert valid.
  intros (la & lbl & err & _ & _ & _ & _ & _ & heap & (ha & _ & [_ reps] & _) & _) small selected pointer.
  specialize (reps (N.to_nat slot) ltac:(lia)). unfold Lib.slot_repA in reps. rewrite <-!nthN_nth, selected, pointer in reps.
  destruct reps as (_ & positive & (blk & owned & lo & hi) & ds & _ & (S & pp & gh & zs & _) & _).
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
  apply (DriverAstrInflateBackNoteAU.native F R d s m c ZF_tin (line z)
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
Definition counter_return := pc 0x2014.
Section Walk.
Context {rc:runConstT} (R:footprint) (z:zstrm) (m:mem) (lo sp vm pv:Z)
  (ra gp tp t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x23 x24 x25 x26 x27 t3 t4 t5 t6:word)
  (fr:bvmap 5 word) (fc:bv 32).
Let regs link u v w b e f g := mkR link (wz sp) gp tp t0 t1 t2 x8 x9 u v w b e f g a7
  x18 x19 x20 x21 (wz pv) (wz vm) x24 x25 x26 x27 t3 t4 t5 t6.
Definition at_return := MS (regs ra a0 a1 a2 a3 a4 a5 a6) fr (pc 0x2008) fc None m (seg_rom psegsAUS).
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
