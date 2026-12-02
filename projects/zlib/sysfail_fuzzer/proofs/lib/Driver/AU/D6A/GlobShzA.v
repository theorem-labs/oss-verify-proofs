(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobRelroA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
Import ListNotations.
Local Open Scope Z_scope.

Definition ASAN_GLOBALS_A : list (Z * Z) :=
  [(AddrAUS.d_dsl____str__1, 85); (AddrAUS.d_dsl____str__2, 13); (AddrAUS.d_dsl____str__3, 25); (AddrAUS.d_dsl____str__4, 13);
   (AddrAUS.d_dsl____str__5, 26); (AddrAUS.d_dsl____str__6, 43); (AddrAUS.d_dsl____str__7, 5); (AddrAUS.d_dsl____str__8, 5);
   (AddrAUS.d_dsl____str__9, 25); (AddrAUS.d_dsl____str__10, 34); (AddrAUS.d_dsl____str__11, 41); (AddrAUS.d_dsl____str__12, 24);
   (AddrAUS.d_dsl____str__13, 34); (AddrAUS.d_dsl____str__14, 31); (AddrAUS.d_dsl____str__15, 24); (AddrAUS.d_dsl____str__16, 32);
   (AddrAUS.d_dsl____str__17, 39); (AddrAUS.d_dsl____str__18, 24); (AddrAUS.d___str__19, 32); (AddrAUS.d___str__20, 39);
   (AddrAUS.d___str__21, 23); (AddrAUS.d___str__22, 31); (AddrAUS.d___str__23, 30); (AddrAUS.d___str__24, 50);
   (AddrAUS.d___str__25, 45); (AddrAUS.d___str__26, 66); (AddrAUS.d___str__27, 7); (AddrAUS.d___str__28, 1);
   (AddrAUS.d___str__29, 25); (AddrAUS.d___str__30, 34); (AddrAUS.d___str__31, 28); (AddrAUS.d___str__32, 71);
   (AddrAUS.d___str__33, 28); (AddrAUS.d___str__34, 40); (AddrAUS.d___str__36, 40); (AddrAUS.d___str__37, 78);
   (AddrAUS.d___str__38, 29); (AddrAUS.d___str__39, 10); (AddrAUS.d___str__40, 24); (AddrAUS.d___str__41, 6);
   (AddrAUS.d___str__42, 18); (AddrAUS.d___str__43, 41); (AddrAUS.d___str__44, 4); (AddrAUS.d___str__45, 49);
   (AddrAUS.d___str__46, 47); (AddrAUS.d___str__47, 36); (AddrAUS.d___str__48, 37); (AddrAUS.d___str__49, 24);
   (AddrAUS.d___str__50, 7); (AddrAUS.d___str__51, 62); (AddrAUS.d___str__52, 49); (AddrAUS.d_dsl_step__flushes, 28);
   (AddrAUS.d___str__53, 55); (AddrAUS.d___str__54, 68); (AddrAUS.d___str__55, 16); (AddrAUS.d___str__56, 29);
   (AddrAUS.d___str__57, 30); (AddrAUS.d___str__58, 32); (AddrAUS.d___str__59, 25); (AddrAUS.d___str__60, 24);
   (AddrAUS.d___str__61, 48); (AddrAUS.d___str__62, 32); (AddrAUS.d_dsl_step__flushes__63, 20); (AddrAUS.d___str__64, 55);
   (AddrAUS.d___str__65, 4); (AddrAUS.d___str__66, 20); (AddrAUS.d___str__67, 40); (AddrAUS.d___str__68, 16);
   (AddrAUS.d___str__69, 27); (AddrAUS.d___str__70, 43); (AddrAUS.d___str__71, 43); (AddrAUS.d___str__72, 24);
   (AddrAUS.d___str__73, 4); (AddrAUS.d___str__74, 4); (AddrAUS.d___str__75, 55); (AddrAUS.d___str__76, 46);
   (AddrAUS.d___str__77, 63); (AddrAUS.d___str__78, 58); (AddrAUS.d___str__79, 5); (AddrAUS.d___str__80, 4);
   (AddrAUS.d___str__81, 9); (AddrAUS.d___str__82, 36); (AddrAUS.d___str__83, 30); (AddrAUS.d___str__84, 8);
   (AddrAUS.d___str__85, 26); (AddrAUS.d___str__86, 77); (AddrAUS.d___str__87, 40); (AddrAUS.d___str__88, 29);
   (AddrAUS.d___str__89, 39); (AddrAUS.d___str__90, 37); (AddrAUS.d_dsl_step__sizes, 84); (AddrAUS.d___str__91, 32);
   (AddrAUS.d___str__92, 40); (AddrAUS.d___str__93, 36); (AddrAUS.d___str__94, 7); (AddrAUS.d___str__95, 52);
   (AddrAUS.d___str__96, 33); (AddrAUS.d___str__97, 29); (AddrAUS.d___str__98, 38); (AddrAUS.d___str__99, 7);
   (AddrAUS.d___str__100, 37); (AddrAUS.d___str__101, 46); (AddrAUS.d___str__102, 27); (AddrAUS.d___str__103, 28);
   (AddrAUS.d___str__104, 3); (AddrAUS.d___str__105, 3); (AddrAUS.d___str__106, 3); (AddrAUS.d___str__107, 3);
   (AddrAUS.d___str__108, 3); (AddrAUS.d___str__109, 13); (AddrAUS.d___str__110, 5); (AddrAUS.d___str__111, 5);
   (AddrAUS.d___str__112, 8); (AddrAUS.d___str__113, 36); (AddrAUS.d___str__114, 29); (AddrAUS.d___str__115, 43);
   (AddrAUS.d___str__116, 24); (AddrAUS.d___str__117, 17); (AddrAUS.d___str__118, 26); (AddrAUS.d___str__119, 14);
   (AddrAUS.d___str__120, 24); (AddrAUS.d___str__121, 27); (AddrAUS.d___str__122, 17); (AddrAUS.d___str__123, 6);
   (AddrAUS.d___str__124, 38); (AddrAUS.d___str__135, 9); (AddrAUS.d___str__136, 10); (AddrAUS.d___str__137, 9);
   (AddrAUS.d___str__138, 10); (AddrAUS.d___str__139, 8); (AddrAUS.d___str__140, 10); (AddrAUS.d___str__141, 12);
   (AddrAUS.d___str__142, 12); (AddrAUS.d___str__143, 11); (AddrAUS.d___str__144, 10); (AddrAUS.d___str__145, 9);
   (AddrAUS.d___str__146, 10); (AddrAUS.d___str__147, 9); (AddrAUS.d___str__148, 9); (AddrAUS.d___str__149, 9);
   (AddrAUS.d___str__150, 4); (AddrAUS.d___str__151, 9); (AddrAUS.d___str__152, 7); (AddrAUS.d___str__153, 9);
   (AddrAUS.d___str__154, 9); (AddrAUS.d___str__155, 12); (AddrAUS.d___str__156, 9); (AddrAUS.d___str__157, 8);
   (AddrAUS.d___str__158, 9); (AddrAUS.d___str__159, 8); (AddrAUS.d___str__160, 9); (AddrAUS.d___str__161, 10);
   (AddrAUS.d___str__162, 13); (AddrAUS.d___str__163, 8); (AddrAUS.d___str__164, 9); (AddrAUS.d___str__165, 8);
   (AddrAUS.d___str__166, 10); (AddrAUS.d___str__167, 8); (AddrAUS.d___str__168, 9); (AddrAUS.d___str__169, 10);
   (AddrAUS.d___str__170, 8); (AddrAUS.d___str__171, 8); (AddrAUS.d___str__172, 10); (AddrAUS.d___str__173, 9);
   (AddrAUS.d___str__174, 8); (AddrAUS.d___str__175, 10); (AddrAUS.d___str__176, 8); (AddrAUS.d___str__177, 10);
   (AddrAUS.d___str__178, 7); (AddrAUS.d___str__179, 10); (AddrAUS.d___str__180, 12); (AddrAUS.d___str__181, 9);
   (AddrAUS.d___str__182, 9); (AddrAUS.d___str__183, 2); (AddrAUS.d___str__184, 26); (AddrAUS.d___str__185, 12);
   (AddrAUS.d___str__186, 41); (AddrAUS.d___str__187, 41); (AddrAUS.d___str__188, 22); (AddrAUS.d___str__189, 59);
   (AddrAUS.d___str__190, 12); (AddrAUS.d___str__191, 11); (AddrAUS.d___str__192, 11); (AddrAUS.d_build_mode__base, 5);
   (AddrAUS.d_build_mode__extra, 22); (AddrAUS.d_switch__table__dsl_step, 28); (AddrAUS.d_compress____str, 4); (AddrAUS.d_crc_table, 1024);
   (AddrAUS.d_crc_braid_table, 4096); (AddrAUS.d_x2n_table, 128); (AddrAUS.d_gzlib____str, 8); (AddrAUS.d_gzlib____str__1, 14);
   (AddrAUS.d_gzlib____str__2, 1); (AddrAUS.d_gzlib____str__3, 7); (AddrAUS.d_gzlib____str__4, 3); (AddrAUS.d_gzlib____str__5, 3);
   (AddrAUS.d_gzread____str, 31); (AddrAUS.d_gzread____str__1, 33); (AddrAUS.d_gzread____str__2, 31); (AddrAUS.d_gzread____str__3, 23);
   (AddrAUS.d_gzread____str__4, 39); (AddrAUS.d_gzread____str__5, 14); (AddrAUS.d_gzread____str__6, 22); (AddrAUS.d_gzread____str__7, 4);
   (AddrAUS.d_gzread____str__8, 14); (AddrAUS.d_gzwrite____str, 37); (AddrAUS.d_gzwrite____str__1, 33); (AddrAUS.d_gzwrite____str__2, 34);
   (AddrAUS.d_gzwrite____str__3, 26); (AddrAUS.d_gzwrite____str__4, 14); (AddrAUS.d_gzwrite____str__5, 4); (AddrAUS.d_gzwrite____str__6, 39);
   (AddrAUS.d_inflate__order, 38); (AddrAUS.d_inflate____str__1, 23); (AddrAUS.d_inflate____str__2, 27); (AddrAUS.d_inflate____str__3, 20);
   (AddrAUS.d_inflate____str__4, 25); (AddrAUS.d_inflate____str__5, 20); (AddrAUS.d_inflate____str__6, 19); (AddrAUS.d_inflate____str__7, 29);
   (AddrAUS.d_inflate____str__8, 36); (AddrAUS.d_inflate____str__9, 25); (AddrAUS.d_inflate____str__10, 26); (AddrAUS.d_inflate____str__11, 37);
   (AddrAUS.d_inflate____str__12, 28); (AddrAUS.d_inflate____str__13, 22); (AddrAUS.d_inflate____str__14, 28); (AddrAUS.d_inflate____str__15, 22);
   (AddrAUS.d_inflate____str__16, 30); (AddrAUS.d_inflate____str__17, 21); (AddrAUS.d_inflate____str__18, 23); (AddrAUS.d_inflateBack__order, 38);
   (AddrAUS.d_infback____str__1, 19); (AddrAUS.d_infback____str__2, 29); (AddrAUS.d_infback____str__3, 36); (AddrAUS.d_infback____str__4, 25);
   (AddrAUS.d_infback____str__5, 26); (AddrAUS.d_infback____str__6, 37); (AddrAUS.d_infback____str__7, 28); (AddrAUS.d_infback____str__8, 22);
   (AddrAUS.d_infback____str__9, 28); (AddrAUS.d_infback____str__10, 22); (AddrAUS.d_infback____str__11, 30); (AddrAUS.d_inflate_table__lbase, 62);
   (AddrAUS.d_inflate_table__lext, 62); (AddrAUS.d_inflate_table__dbase, 64); (AddrAUS.d_inflate_table__dext, 64); (AddrAUS.d_lenfix, 2048);
   (AddrAUS.d_distfix, 128); (AddrAUS.d_inffast____str, 30); (AddrAUS.d_inffast____str__1, 22); (AddrAUS.d_inffast____str__2, 28);
   (AddrAUS.d__dist_code, 512); (AddrAUS.d__length_code, 256); (AddrAUS.d_static_ltree, 1152); (AddrAUS.d_static_dtree, 120);
   (AddrAUS.d_extra_lbits, 116); (AddrAUS.d_extra_dbits, 120); (AddrAUS.d_extra_blbits, 76); (AddrAUS.d_bl_order, 19);
   (AddrAUS.d_base_length, 116); (AddrAUS.d_base_dist, 120); (AddrAUS.d_uncompr____str, 4); (AddrAUS.d_lit_zerr_need_dictionary, 16);
   (AddrAUS.d_lit_zerr_stream_end, 11); (AddrAUS.d_zutil____str__2, 1); (AddrAUS.d_lit_zerr_file_error, 11); (AddrAUS.d_lit_zerr_stream_error, 13);
   (AddrAUS.d_lit_zerr_data_error, 11); (AddrAUS.d_lit_zerr_insufficient_memory, 20); (AddrAUS.d_lit_zerr_buffer_error, 13); (AddrAUS.d_lit_zerr_incompatible_version, 21);
   (AddrAUS.d_zutil____str__9, 4); (AddrAUS.d_switch__table__dsl_op_name, 392); (AddrAUS.d_configuration_table, 160); (AddrAUS.d_static_l_desc, 32);
   (AddrAUS.d_static_d_desc, 32); (AddrAUS.d_static_bl_desc, 32); (AddrAUS.d_z_errmsg, 80); (AddrAUS.d_fa_n, 4);
   (AddrAUS.d_dsl_alloc_armed, 1); (AddrAUS.d_ser_win, 32768); (AddrAUS.d_fa_ready, 1); (AddrAUS.d_ihdr, 48);
   (AddrAUS.d_sc_in, 8); (AddrAUS.d_sc_out, 8); (AddrAUS.d_sc_dict, 8); (AddrAUS.d_sc_win, 8);
   (AddrAUS.d_sc_file, 65536); (AddrAUS.d_sc_io, 32769); (AddrAUS.d_sc_astr, 40001)].

Lemma ASAN_GLOBALS_A_length : length ASAN_GLOBALS_A = 291%nat.
Proof. reflexivity. Qed.

Lemma asan_globals_rowsA : Forall (fun g => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo <= fst g /\ fst g + snd g <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi
                                            /\ fst g mod 32 = 0 /\ 0 < snd g) ASAN_GLOBALS_A.
Proof.
  assert (B : forallb (fun g => (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo <=? fst g) && (fst g + snd g <=? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi)
                              && (fst g mod 32 =? 0) && (0 <? snd g)) ASAN_GLOBALS_A = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in B. apply Forall_forall. intros g I. specialize (B g I).
  repeat rewrite Bool.andb_true_iff in B. destruct B as (((B1 & B2) & B3) & B4).
  apply Z.leb_le in B1. apply Z.leb_le in B2. apply Z.eqb_eq in B3. apply Z.ltb_lt in B4. tauto.
Qed.

Lemma row_in_of_existsb : forall p,
  existsb (fun q => (fst q =? fst p) && (snd q =? snd p)) ASAN_GLOBALS_A = true -> In p ASAN_GLOBALS_A.
Proof.
  intros [a n] H. apply existsb_exists in H as ([b k] & HI & HE). cbn [fst snd] in HE.
  apply Bool.andb_true_iff in HE as [E1 E2]. apply Z.eqb_eq in E1. apply Z.eqb_eq in E2. subst. exact HI.
Qed.
Ltac row_in := apply row_in_of_existsb; vm_compute; reflexivity.

Definition relro_globA (P : Z) : Prop := AddrAUS.d_switch__table__dsl_op_name <= P < AddrAUS.d_z_errmsg + AddrAUS.dz_z_errmsg.

Lemma asan_globals_whereA : Forall (fun g => (AddrAUS.seg0_lo <= fst g /\ fst g + snd g <= (AddrAUS.seg0_hi + 0x1000))
                                             \/ ((AddrAUS.d_fa_n - 32) <= fst g /\ fst g + snd g <= (AddrAUS.d_sc_astr + 50048))
                                             \/ relro_globA (fst g)) ASAN_GLOBALS_A.
Proof.
  assert (B : forallb (fun g => ((AddrAUS.seg0_lo <=? fst g) && (fst g + snd g <=? AddrAUS.seg0_hi + 0x1000))
                              || ((AddrAUS.d_fa_n - 32 <=? fst g) && (fst g + snd g <=? AddrAUS.d_sc_astr + 50048))
                              || ((AddrAUS.d_switch__table__dsl_op_name <=? fst g) && (fst g <? AddrAUS.d_z_errmsg + AddrAUS.dz_z_errmsg)))
                    ASAN_GLOBALS_A = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in B. apply Forall_forall. intros g I. specialize (B g I). unfold relro_globA.
  repeat rewrite Bool.orb_true_iff in B. repeat rewrite Bool.andb_true_iff in B.
  repeat rewrite Z.leb_le in B. repeat rewrite Z.ltb_lt in B. tauto.
Qed.

Section G. Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Definition glob_shz_tabA (m : word -> option byte) : Prop :=
    Forall (fun g => relro_globA (fst g) \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (fst g) (snd g)) ASAN_GLOBALS_A
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowWrA.shw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m AddrAUS.seg0_lo ((AddrAUS.seg0_hi + 0x1000) - AddrAUS.seg0_lo) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowWrA.shw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (AddrAUS.d_fa_n - 32) ((AddrAUS.d_sc_astr + 50048) - (AddrAUS.d_fa_n - 32))

    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowWrA.shw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m AddrAUS.sec_asan_globals_lo (AddrAUS.sec_asan_globals_hi - AddrAUS.sec_asan_globals_lo).

  Lemma shz0_of_shz8A : forall m P len, 0 <= P -> P mod 8 = 0 -> len mod 8 = 0 -> 0 < len ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m P len -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m P len.
  Proof.
    intros m P len H0 HP HL Hl (r & Hr & Hb). unfold shz0. destruct Hr as [-> | (R1 & R2)].
    - rewrite shz_bytes_zero in Hb by lia. exact Hb.
    - exfalso. assert (E : (P + len - 1) mod 8 = 7) by (Z.div_mod_to_equations; lia). lia.
  Qed.

  Lemma glob_okA : forall m P n, glob_shz_tabA m -> In (P, n) ASAN_GLOBALS_A -> ~ relro_globA P ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m P n /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m P n.
  Proof.
    intros m P n (F & W1 & W2 & _) I NR. pose proof asan_globals_rowsA as R. pose proof asan_globals_whereA as WH.
    rewrite Forall_forall in F, R, WH.
    destruct (R (P, n) I) as (R1 & R2 & R3 & R4). cbn [fst snd] in R1, R2, R3, R4.
    split; [destruct (F (P, n) I) as [X|X]; [exfalso; exact (NR X)| exact X]|].
    unfold Callee6a.asan_win. split; [unfold amem_rng, SHB; left; lia|]. split; [lia|].
    destruct (WH (P, n) I) as [(H1 & H2)|[(H1 & H2)|H3]]; cbn [fst snd] in *.
    - exists AddrAUS.seg0_lo, (AddrAUS.seg0_hi + 0x1000). split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|]. exact W1.
    - exists (AddrAUS.d_fa_n - 32), (AddrAUS.d_sc_astr + 50048). split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|]. exact W2.
    - exfalso. exact (NR H3).
  Qed.

  Lemma glob_shz0A : forall m P n, glob_shz_tabA m -> In (P, n) ASAN_GLOBALS_A -> ~ relro_globA P -> n mod 8 = 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m P n.
  Proof.
    intros m P n G I NR HL. pose proof asan_globals_rowsA as R. rewrite Forall_forall in R.
    destruct (R (P, n) I) as (R1 & R2 & R3 & R4). cbn [fst snd] in R1, R2, R3, R4.
    apply shz0_of_shz8A; [lia| Z.div_mod_to_equations; lia| exact HL| exact R4|].
    exact (proj1 (glob_okA m P n G I NR)).
  Qed.

  Lemma trees_tab_shz_bodyA : forall m, glob_shz_tabA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.artcells m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_ltree 1152 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_dtree 120
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d__dist_code 512 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d__length_code 256
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_base_length 116 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_base_dist 120
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_extra_lbits 116 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_extra_dbits 120
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_extra_blbits 76 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_bl_order 19
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_l_desc 32 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_d_desc 32
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_bl_desc 32.
  Proof.
    intros m G AC. pose proof (GlobRelroA.relro_desc_shz_artA m AC) as (DL & DD & DB).
    change s6a_segs with psegsAUS in DL, DD, DB |- *.
    repeat match goal with |- _ /\ _ => split end;
      first [ exact DL | exact DD | exact DB
            | apply glob_shz0A; [exact G| row_in| unfold relro_globA; lia| reflexivity]
            | eapply proj1; apply (glob_okA m); [exact G| row_in| unfold relro_globA; lia] ].
  Qed.

  Lemma glob_windowsA : forall m, glob_shz_tabA m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (addr! (shadow_of AddrAUS.seg0_lo)) (addr! (Z.of_nat (nshz AddrAUS.seg0_lo (AddrAUS.seg0_hi + 0x1000 - AddrAUS.seg0_lo)))) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (addr! (shadow_of (AddrAUS.d_fa_n - 32))) (addr! (Z.of_nat (nshz (AddrAUS.d_fa_n - 32) (AddrAUS.d_sc_astr + 50048 - (AddrAUS.d_fa_n - 32))))) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (addr! (shadow_of AddrAUS.sec_asan_globals_lo)) (addr! (Z.of_nat (nshz AddrAUS.sec_asan_globals_lo (AddrAUS.sec_asan_globals_hi - AddrAUS.sec_asan_globals_lo)))).
  Proof.
    intros m (_ & W1 & W2 & W3). unfold shw in W1, W2, W3.
    replace (shadow_of AddrAUS.seg0_lo) with (addr! (shadow_of AddrAUS.seg0_lo)) in W1 by (vm_compute; reflexivity).
    replace (Z.of_nat (nshz AddrAUS.seg0_lo ((AddrAUS.seg0_hi + 0x1000) - AddrAUS.seg0_lo))) with (addr! (Z.of_nat (nshz AddrAUS.seg0_lo (AddrAUS.seg0_hi + 0x1000 - AddrAUS.seg0_lo)))) in W1 by (vm_compute; reflexivity).
    replace (shadow_of (AddrAUS.d_fa_n - 32)) with (addr! (shadow_of (AddrAUS.d_fa_n - 32))) in W2 by (vm_compute; reflexivity).
    replace (Z.of_nat (nshz (AddrAUS.d_fa_n - 32) ((AddrAUS.d_sc_astr + 50048) - (AddrAUS.d_fa_n - 32)))) with (addr! (Z.of_nat (nshz (AddrAUS.d_fa_n - 32) (AddrAUS.d_sc_astr + 50048 - (AddrAUS.d_fa_n - 32))))) in W2 by (vm_compute; reflexivity).
    replace (shadow_of AddrAUS.sec_asan_globals_lo) with (addr! (shadow_of AddrAUS.sec_asan_globals_lo)) in W3 by (vm_compute; reflexivity).
    replace (Z.of_nat (nshz AddrAUS.sec_asan_globals_lo (AddrAUS.sec_asan_globals_hi - AddrAUS.sec_asan_globals_lo))) with (addr! (Z.of_nat (nshz AddrAUS.sec_asan_globals_lo (AddrAUS.sec_asan_globals_hi - AddrAUS.sec_asan_globals_lo)))) in W3 by (vm_compute; reflexivity).
    split; [exact W1|]. split; [exact W2| exact W3].
  Qed.
End G.
