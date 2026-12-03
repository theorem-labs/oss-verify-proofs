(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a DeflPremA GlobRelroA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
Import ListNotations.
Local Open Scope Z_scope.

Definition ASAN_GLOBALS_A : list (Z * Z) :=
  [(AddrAS.d_dsl____str__1, 85); (AddrAS.d_dsl____str__2, 13); (AddrAS.d_dsl____str__3, 25); (AddrAS.d_dsl____str__4, 13); (AddrAS.d_dsl____str__5, 26); (AddrAS.d_dsl____str__6, 43); (AddrAS.d_dsl____str__7, 5); (AddrAS.d_dsl____str__8, 5); (AddrAS.d_dsl____str__9, 25); (AddrAS.d_dsl____str__10, 34); (AddrAS.d_dsl____str__11, 41); (AddrAS.d_dsl____str__12, 24); (AddrAS.d_dsl____str__13, 34); (AddrAS.d_dsl____str__14, 31); (AddrAS.d_dsl____str__15, 24); (AddrAS.d_dsl____str__16, 32); (AddrAS.d_dsl____str__17, 39); (AddrAS.d_dsl____str__18, 24); (AddrAS.d___str__19, 32); (AddrAS.d___str__20, 39); (AddrAS.d___str__21, 23); (AddrAS.d___str__22, 31); (AddrAS.d___str__23, 30); (AddrAS.d___str__24, 50); (AddrAS.d___str__25, 45); (AddrAS.d___str__26, 66); (AddrAS.d___str__27, 7); (AddrAS.d___str__28, 1); (AddrAS.d___str__29, 25); (AddrAS.d___str__30, 34); (AddrAS.d___str__31, 28); (AddrAS.d___str__32, 71); (AddrAS.d___str__33, 28); (AddrAS.d___str__34, 40); (AddrAS.d___str__35, 40); (AddrAS.d___str__36, 78); (AddrAS.d___str__37, 29); (AddrAS.d___str__38, 10); (AddrAS.d___str__39, 24); (AddrAS.d___str__40, 6); (AddrAS.d___str__41, 18); (AddrAS.d___str__42, 41); (AddrAS.d___str__43, 4); (AddrAS.d___str__44, 49); (AddrAS.d___str__45, 47); (AddrAS.d___str__46, 36); (AddrAS.d___str__47, 37); (AddrAS.d___str__48, 24); (AddrAS.d___str__49, 7); (AddrAS.d___str__50, 62); (AddrAS.d___str__51, 49); (AddrAS.d_dsl_step__flushes, 28); (AddrAS.d___str__52, 55); (AddrAS.d___str__53, 68); (AddrAS.d___str__54, 16); (AddrAS.d___str__55, 29); (AddrAS.d___str__56, 30); (AddrAS.d___str__57, 32); (AddrAS.d___str__58, 25); (AddrAS.d___str__59, 24); (AddrAS.d___str__60, 48); (AddrAS.d___str__61, 32); (AddrAS.d_dsl_step__flushes__62, 20); (AddrAS.d___str__63, 55); (AddrAS.d___str__64, 4); (AddrAS.d___str__65, 20); (AddrAS.d___str__66, 40); (AddrAS.d___str__67, 16); (AddrAS.d___str__68, 27); (AddrAS.d___str__69, 43); (AddrAS.d___str__70, 43); (AddrAS.d___str__71, 24); (AddrAS.d___str__72, 4); (AddrAS.d___str__73, 4); (AddrAS.d___str__74, 55); (AddrAS.d___str__75, 46); (AddrAS.d___str__76, 63); (AddrAS.d___str__77, 58); (AddrAS.d___str__78, 5); (AddrAS.d___str__79, 4); (AddrAS.d___str__80, 9); (AddrAS.d___str__81, 36); (AddrAS.d___str__82, 30); (AddrAS.d___str__83, 8); (AddrAS.d___str__84, 26); (AddrAS.d___str__85, 77); (AddrAS.d___str__86, 40); (AddrAS.d___str__87, 29); (AddrAS.d___str__88, 39); (AddrAS.d___str__89, 37); (AddrAS.d_dsl_step__sizes, 84); (AddrAS.d___str__90, 32); (AddrAS.d___str__91, 40); (AddrAS.d___str__92, 36); (AddrAS.d___str__93, 7); (AddrAS.d___str__94, 52); (AddrAS.d___str__95, 33); (AddrAS.d___str__96, 29); (AddrAS.d___str__97, 38); (AddrAS.d___str__98, 7); (AddrAS.d___str__99, 37); (AddrAS.d___str__100, 46); (AddrAS.d___str__101, 27); (AddrAS.d___str__102, 28); (AddrAS.d___str__103, 3); (AddrAS.d___str__104, 3); (AddrAS.d___str__105, 3); (AddrAS.d___str__106, 3); (AddrAS.d___str__107, 3); (AddrAS.d___str__108, 13); (AddrAS.d___str__109, 5); (AddrAS.d___str__110, 5); (AddrAS.d___str__111, 8); (AddrAS.d___str__112, 36); (AddrAS.d___str__113, 29); (AddrAS.d___str__114, 43); (AddrAS.d___str__115, 24); (AddrAS.d___str__116, 17); (AddrAS.d___str__117, 26); (AddrAS.d___str__118, 14); (AddrAS.d___str__119, 24); (AddrAS.d___str__120, 27); (AddrAS.d___str__121, 17); (AddrAS.d___str__122, 6); (AddrAS.d___str__123, 38); (AddrAS.d___str__134, 9); (AddrAS.d___str__135, 10); (AddrAS.d___str__136, 9); (AddrAS.d___str__137, 10); (AddrAS.d___str__138, 8); (AddrAS.d___str__139, 10); (AddrAS.d___str__140, 12); (AddrAS.d___str__141, 12); (AddrAS.d___str__142, 11); (AddrAS.d___str__143, 10); (AddrAS.d___str__144, 9); (AddrAS.d___str__145, 10); (AddrAS.d___str__146, 9); (AddrAS.d___str__147, 9); (AddrAS.d___str__148, 9); (AddrAS.d___str__149, 4); (AddrAS.d___str__150, 9); (AddrAS.d___str__151, 7); (AddrAS.d___str__152, 9); (AddrAS.d___str__153, 9); (AddrAS.d___str__154, 12); (AddrAS.d___str__155, 9); (AddrAS.d___str__156, 8); (AddrAS.d___str__157, 9); (AddrAS.d___str__158, 8); (AddrAS.d___str__159, 9); (AddrAS.d___str__160, 10); (AddrAS.d___str__161, 13); (AddrAS.d___str__162, 8); (AddrAS.d___str__163, 9); (AddrAS.d___str__164, 8); (AddrAS.d___str__165, 10); (AddrAS.d___str__166, 8); (AddrAS.d___str__167, 9); (AddrAS.d___str__168, 10); (AddrAS.d___str__169, 8); (AddrAS.d___str__170, 8); (AddrAS.d___str__171, 10); (AddrAS.d___str__172, 9); (AddrAS.d___str__173, 8); (AddrAS.d___str__174, 10); (AddrAS.d___str__175, 8); (AddrAS.d___str__176, 10); (AddrAS.d___str__177, 7); (AddrAS.d___str__178, 10); (AddrAS.d___str__179, 12); (AddrAS.d___str__180, 9); (AddrAS.d___str__181, 9); (AddrAS.d___str__182, 2); (AddrAS.d___str__183, 26); (AddrAS.d___str__184, 12); (AddrAS.d___str__185, 41); (AddrAS.d___str__186, 41); (AddrAS.d___str__187, 22); (AddrAS.d___str__188, 59); (AddrAS.d___str__189, 12); (AddrAS.d___str__190, 11); (AddrAS.d___str__191, 11); (AddrAS.d_build_mode__base, 5); (AddrAS.d_build_mode__extra, 22); (AddrAS.d_switch__table__dsl_step, 28); (AddrAS.d_compress____str, 4); (AddrAS.d_crc_table, 1024); (AddrAS.d_crc_braid_table, 4096); (AddrAS.d_x2n_table, 128); (AddrAS.d_gzlib____str, 8); (AddrAS.d_gzlib____str__1, 14); (AddrAS.d_gzlib____str__2, 1); (AddrAS.d_gzlib____str__3, 7); (AddrAS.d_gzlib____str__4, 3); (AddrAS.d_gzlib____str__5, 3); (AddrAS.d_gzread____str, 31); (AddrAS.d_gzread____str__1, 33); (AddrAS.d_gzread____str__2, 31); (AddrAS.d_gzread____str__3, 23); (AddrAS.d_gzread____str__4, 39); (AddrAS.d_gzread____str__5, 14); (AddrAS.d_gzread____str__6, 22); (AddrAS.d_gzread____str__7, 4); (AddrAS.d_gzread____str__8, 14); (AddrAS.d_gzwrite____str, 37); (AddrAS.d_gzwrite____str__1, 33); (AddrAS.d_gzwrite____str__2, 34); (AddrAS.d_gzwrite____str__3, 26); (AddrAS.d_gzwrite____str__4, 14); (AddrAS.d_gzwrite____str__5, 4); (AddrAS.d_gzwrite____str__6, 39); (AddrAS.d_inflate__order, 38); (AddrAS.d_inflate____str__1, 23); (AddrAS.d_inflate____str__2, 27); (AddrAS.d_inflate____str__3, 20); (AddrAS.d_inflate____str__4, 25); (AddrAS.d_inflate____str__5, 20); (AddrAS.d_inflate____str__6, 19); (AddrAS.d_inflate____str__7, 29); (AddrAS.d_inflate____str__8, 36); (AddrAS.d_inflate____str__9, 25); (AddrAS.d_inflate____str__10, 26); (AddrAS.d_inflate____str__11, 37); (AddrAS.d_inflate____str__12, 28); (AddrAS.d_inflate____str__13, 22); (AddrAS.d_inflate____str__14, 28); (AddrAS.d_inflate____str__15, 22); (AddrAS.d_inflate____str__16, 30); (AddrAS.d_inflate____str__17, 21); (AddrAS.d_inflate____str__18, 23); (AddrAS.d_inflateBack__order, 38); (AddrAS.d_infback____str__1, 19); (AddrAS.d_infback____str__2, 29); (AddrAS.d_infback____str__3, 36); (AddrAS.d_infback____str__4, 25); (AddrAS.d_infback____str__5, 26); (AddrAS.d_infback____str__6, 37); (AddrAS.d_infback____str__7, 28); (AddrAS.d_infback____str__8, 22); (AddrAS.d_infback____str__9, 28); (AddrAS.d_infback____str__10, 22); (AddrAS.d_infback____str__11, 30); (AddrAS.d_inflate_table__lbase, 62); (AddrAS.d_inflate_table__lext, 62); (AddrAS.d_inflate_table__dbase, 64); (AddrAS.d_inflate_table__dext, 64); (AddrAS.d_lenfix, 2048); (AddrAS.d_distfix, 128); (AddrAS.d_inffast____str, 30); (AddrAS.d_inffast____str__1, 22); (AddrAS.d_inffast____str__2, 28); (AddrAS.d__dist_code, 512); (AddrAS.d__length_code, 256); (AddrAS.d_static_ltree, 1152); (AddrAS.d_static_dtree, 120); (AddrAS.d_extra_lbits, 116); (AddrAS.d_extra_dbits, 120); (AddrAS.d_extra_blbits, 76); (AddrAS.d_bl_order, 19); (AddrAS.d_base_length, 116); (AddrAS.d_base_dist, 120); (AddrAS.d_uncompr____str, 4); (AddrAS.d_lit_zerr_need_dictionary, 16); (AddrAS.d_lit_zerr_stream_end, 11); (AddrAS.d_zutil____str__2, 1); (AddrAS.d_lit_zerr_file_error, 11); (AddrAS.d_lit_zerr_stream_error, 13); (AddrAS.d_lit_zerr_data_error, 11); (AddrAS.d_lit_zerr_insufficient_memory, 20); (AddrAS.d_lit_zerr_buffer_error, 13); (AddrAS.d_lit_zerr_incompatible_version, 21); (AddrAS.d_zutil____str__9, 4); (AddrAS.d_switch__table__dsl_op_name, 392); (AddrAS.d_configuration_table, 160); (AddrAS.d_static_l_desc, 32); (AddrAS.d_static_d_desc, 32); (AddrAS.d_static_bl_desc, 32); (AddrAS.d_z_errmsg, 80); (AddrAS.d_fa_n, 4); (AddrAS.d_dsl_alloc_armed, 1); (AddrAS.d_ser_win, 32768); (AddrAS.d_fa_ready, 1); (AddrAS.d_ihdr, 48); (AddrAS.d_sc_in, 8); (AddrAS.d_sc_out, 8); (AddrAS.d_sc_dict, 8); (AddrAS.d_sc_win, 8); (AddrAS.d_sc_file, 65536); (AddrAS.d_sc_io, 32769); (AddrAS.d_sc_astr, 40001)].

Lemma ASAN_GLOBALS_A_length : length ASAN_GLOBALS_A = 291%nat.
Proof. reflexivity. Qed.

Lemma asan_globals_rowsA : Forall (fun g => AddrAS.img_lo <= fst g /\ fst g + snd g <= AddrAS.img_hi
                                            /\ fst g mod 32 = 0 /\ 0 < snd g) ASAN_GLOBALS_A.
Proof.
  apply Forall_forall. intros g I.
  assert (H : forallb (fun g => andb (andb (andb (Z.leb AddrAS.img_lo (fst g)) (Z.leb (fst g + snd g) AddrAS.img_hi))
                                             (Z.eqb (fst g mod 32) 0)) (Z.ltb 0 (snd g))) ASAN_GLOBALS_A = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in H. specialize (H g I). cbv beta in H.
  apply andb_true_iff in H as [H H4]. apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2. apply Z.eqb_eq in H3. apply Z.ltb_lt in H4.
  split; [exact H1|]. split; [exact H2|]. split; [exact H3| exact H4].
Qed.

Lemma in_globals_of_checkA : forall P n,
  existsb (fun g => Z.eqb (fst g) P && Z.eqb (snd g) n) ASAN_GLOBALS_A = true -> In (P, n) ASAN_GLOBALS_A.
Proof.
  intros P n H. apply existsb_exists in H as ([a b] & I & E). apply andb_true_iff in E as [E1 E2].
  apply Z.eqb_eq in E1, E2. cbn [fst snd] in E1, E2. subst a b. exact I.
Qed.
Ltac row_in := apply in_globals_of_checkA; vm_compute; reflexivity.

Definition relro_globA (P : Z) : Prop := AddrAS.d_switch__table__dsl_op_name <= P < AddrAS.d__ZTVN9libunwind12UnwindCursorINS_17LocalAddressSpaceENS_15Registers_riscvEEE.

Lemma asan_globals_whereA : Forall (fun g => (AddrAS.img_lo <= fst g /\ fst g + snd g <= (AddrAS.seg1_lo + 0x1000))
                                             \/ ((AddrAS.d_read_stage + 0xfff0) <= fst g /\ fst g + snd g <= (AddrAS.d_tramp_ext + 0x1c))
                                             \/ relro_globA (fst g)) ASAN_GLOBALS_A.
Proof.
  apply Forall_forall. intros g I.
  assert (H : forallb (fun g => orb (andb (Z.leb AddrAS.img_lo (fst g)) (Z.leb (fst g + snd g) (AddrAS.seg1_lo + 0x1000)))
                                   (orb (andb (Z.leb (AddrAS.d_read_stage + 0xfff0) (fst g))
                                              (Z.leb (fst g + snd g) (AddrAS.d_tramp_ext + 0x1c)))
                                        (andb (Z.leb AddrAS.d_switch__table__dsl_op_name (fst g)) (Z.ltb (fst g) AddrAS.d__ZTVN9libunwind12UnwindCursorINS_17LocalAddressSpaceENS_15Registers_riscvEEE))))
                      ASAN_GLOBALS_A = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in H. specialize (H g I). cbv beta in H.
  apply orb_true_iff in H as [H|H].
  - left. apply andb_true_iff in H as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2. split; [exact H1| exact H2].
  - right. apply orb_true_iff in H as [H|H].
    + left. apply andb_true_iff in H as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2. split; [exact H1| exact H2].
    + right. unfold relro_globA. apply andb_true_iff in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2.
      split; [exact H1| exact H2].
Qed.

Section G. Context {rc : runConstT}.
  Definition glob_shz_tabA (m : word -> option byte) : Prop :=
    Forall (fun g => relro_globA (fst g) \/ shz psegsAS m (fst g) (snd g)) ASAN_GLOBALS_A
    /\ shw psegsAS m AddrAS.img_lo ((AddrAS.seg1_lo + 0x1000) - AddrAS.img_lo) /\ shw psegsAS m (AddrAS.d_read_stage + 0xfff0) ((AddrAS.d_tramp_ext + 0x1c) - (AddrAS.d_read_stage + 0xfff0))

    /\ shw psegsAS m AddrAS.sec_asan_globals_lo (AddrAS.sec_asan_globals_hi - AddrAS.sec_asan_globals_lo).

  Lemma shz0_of_shz8A : forall m P len, 0 <= P -> P mod 8 = 0 -> len mod 8 = 0 -> 0 < len ->
    shz psegsAS m P len -> shz0 psegsAS m P len.
  Proof.
    intros m P len H0 HP HL Hl (r & Hr & Hb). unfold shz0. destruct Hr as [-> | (R1 & R2)].
    - rewrite shz_bytes_zero in Hb by lia. exact Hb.
    - exfalso. assert (E : (P + len - 1) mod 8 = 7) by (Z.div_mod_to_equations; lia). lia.
  Qed.

  Lemma glob_okA : forall m P n, glob_shz_tabA m -> In (P, n) ASAN_GLOBALS_A -> ~ relro_globA P ->
    shz psegsAS m P n /\ Callee6a.asan_win m P n.
  Proof.
    intros m P n (F & W1 & W2 & _) I NR. pose proof asan_globals_rowsA as R. pose proof asan_globals_whereA as WH.
    rewrite Forall_forall in F, R, WH.
    destruct (R (P, n) I) as (R1 & R2 & R3 & R4). cbn [fst snd] in R1, R2, R3, R4.
    split; [destruct (F (P, n) I) as [X|X]; [exfalso; exact (NR X)| exact X]|].
    unfold Callee6a.asan_win. split; [unfold amem_rng, SHB; left; lia|]. split; [lia|].
    destruct (WH (P, n) I) as [(H1 & H2)|[(H1 & H2)|H3]]; cbn [fst snd] in *.
    - exists AddrAS.img_lo, (AddrAS.seg1_lo + 0x1000). split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|]. exact W1.
    - exists (AddrAS.d_read_stage + 0xfff0), (AddrAS.d_tramp_ext + 0x1c). split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|]. exact W2.
    - exfalso. exact (NR H3).
  Qed.

  Lemma glob_shz0A : forall m P n, glob_shz_tabA m -> In (P, n) ASAN_GLOBALS_A -> ~ relro_globA P -> n mod 8 = 0 ->
    shz0 psegsAS m P n.
  Proof.
    intros m P n G I NR HL. pose proof asan_globals_rowsA as R. rewrite Forall_forall in R.
    destruct (R (P, n) I) as (R1 & R2 & R3 & R4). cbn [fst snd] in R1, R2, R3, R4.
    apply shz0_of_shz8A; [lia| Z.div_mod_to_equations; lia| exact HL| exact R4|].
    exact (proj1 (glob_okA m P n G I NR)).
  Qed.

  Lemma trees_tab_shz_bodyA : forall m, glob_shz_tabA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.artcells m ->
    shz0 s6a_segs m AddrAS.d_static_ltree 1152 /\ shz0 s6a_segs m AddrAS.d_static_dtree 120
    /\ shz0 s6a_segs m AddrAS.d__dist_code 512 /\ shz0 s6a_segs m AddrAS.d__length_code 256
    /\ shz s6a_segs m AddrAS.d_base_length 116 /\ shz0 s6a_segs m AddrAS.d_base_dist 120
    /\ shz s6a_segs m AddrAS.d_extra_lbits 116 /\ shz0 s6a_segs m AddrAS.d_extra_dbits 120
    /\ shz s6a_segs m AddrAS.d_extra_blbits 76 /\ shz s6a_segs m AddrAS.d_bl_order 19
    /\ shz0 s6a_segs m AddrAS.d_static_l_desc 32 /\ shz0 s6a_segs m AddrAS.d_static_d_desc 32
    /\ shz0 s6a_segs m AddrAS.d_static_bl_desc 32.
  Proof.
    intros m G AC. pose proof (GlobRelroA.relro_desc_shz_artA m AC) as (DL & DD & DB).
    change s6a_segs with psegsAS in DL, DD, DB |- *.
    repeat match goal with |- _ /\ _ => split end;
      first [ exact DL | exact DD | exact DB
            | apply glob_shz0A; [exact G| row_in| unfold relro_globA; lia| reflexivity]
            | eapply proj1; apply (glob_okA m); [exact G| row_in| unfold relro_globA; lia] ].
  Qed.

  Lemma glob_windowsA : forall m, glob_shz_tabA m ->
    Mem.wr_at psegsAS m (ShadowA.shadow_of AddrAS.img_lo) 0x5600 /\ Mem.wr_at psegsAS m (ShadowA.shadow_of (AddrAS.d_read_stage + 0xfff0)) 0x68a0 /\ Mem.wr_at psegsAS m (ShadowA.shadow_of AddrAS.sec_asan_globals_lo) 2328.
  Proof.
    intros m (_ & W1 & W2 & W3). unfold shw in W1, W2, W3.
    replace (shadow_of AddrAS.img_lo) with (ShadowA.shadow_of AddrAS.img_lo) in W1 by (vm_compute; reflexivity).
    replace (Z.of_nat (nshz AddrAS.img_lo ((AddrAS.seg1_lo + 0x1000) - AddrAS.img_lo))) with 0x5600 in W1 by (vm_compute; reflexivity).
    replace (shadow_of (AddrAS.d_read_stage + 0xfff0)) with (ShadowA.shadow_of (AddrAS.d_read_stage + 0xfff0)) in W2 by (vm_compute; reflexivity).
    replace (Z.of_nat (nshz (AddrAS.d_read_stage + 0xfff0) ((AddrAS.d_tramp_ext + 0x1c) - (AddrAS.d_read_stage + 0xfff0)))) with 0x68a0 in W2 by (vm_compute; reflexivity).
    replace (shadow_of AddrAS.sec_asan_globals_lo) with (ShadowA.shadow_of AddrAS.sec_asan_globals_lo) in W3 by (vm_compute; reflexivity).
    replace (Z.of_nat (nshz AddrAS.sec_asan_globals_lo (AddrAS.sec_asan_globals_hi - AddrAS.sec_asan_globals_lo))) with 2328 in W3 by (vm_compute; reflexivity).
    split; [exact W1|]. split; [exact W2| exact W3].
  Qed.
End G.
