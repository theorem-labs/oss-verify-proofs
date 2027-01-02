(*                      (claim                   ,             ): r2 port of         D17b/D6A/GlobShzA.v from
             's e11 base (relabel/e11, its AUTO names and paths), with r2's own __asan_global table (171 rows, read
   from the r2 ELF: the 4 CHANGED strings by content, d___str__64 new, d___str__65 40 bytes), its length and its
   descriptor shadow window (1368); names kept.                         *)
(* reloc14 c017cc6cb9dc004a0a5e2b4e7abc5827 *)
(* S17 (         ,           , the D2 rebase): every image constant in this file is set 17's, moved from set 16 by
                     over the measured s16 -> s17 bands (.rodata +0, code +0x30 / +0x44 / +0x1d4 around dsl_step's
   D2 change and dslp_params_d2, .init/.fini_array +0x1d0, the rest of RELRO and all data +0x1c0, shadows with them;
   checked: ASAN_GLOBALS_A and UDESCS_A equal the s17 ELF's tables, artcells' static cells the s17 ELF's .data).
   'set-16' / 's16' in the comments below name the build they were first written for. *)
(*           (ASan layer, r0           , note next1031 (b)): the descriptor-table form of ArmStmtA's glob_shzA. s16
   has one asan_globals section, 174 descriptors of 64 bytes at [a1115] (read from the ELF by                    ):
   the module ctors register every one at start-up, so each global's bytes [begin, begin + size) are unpoisoned (its
   shadow is 0 for the full granules and size mod 8 for a partial last one, `shz`), and its redzone is not. Nothing an
   arm does writes the image's shadow (__asan_unregister_globals runs only at exit), so the table holds at every arm.
   [glob_shz_tabA] is that fact plus the image's shadow being writable (what Callee6a.asan_win's window needs), and
   every per-global law the walks took as a Section hypothesis is a lemma here:
     [glob_okA]: any row: shz and asan_win (crc_table, the version string, z_errmsg's strings:        's GS_CRC / GS_VER
       / GS_ZERR);
     [cfg_shz_ofA]: configuration_table's 160 bytes, shz0 (H26's GS_CFG, DeflPremA.dcfg_okA's second half);
     [zerrmsg_shz_ofA]: z_errmsg's 10 slots (RELRO), shz0;
     [trees_tab_shz_bodyA]: the body of TreesApiF6a.trees_tab_shz, word for word (`exact` closes trees_tab_shz with it).
   Statements and proofs only; the start-up cert owes glob_shz_tabA at dtarget_run's entry.
   r1 (          , fix3 of note defect1220): glob_shzA's law GS_ACI rebuilds it from the kept shadow of the aci ranges
   only, so glob_shz_tabA now holds what lies there: the shz of every row but the five RELRO globals [[a1115],
   [a1115]), and shw over the two aci ranges the other rows sit in ([[a1115], [a1115]) and [[a1115], [a1115])), not
   the whole image. The RELRO globals' shadow comes from ABase.artcells (D6A/GlobRelroA): cfg_shz_ofA /
   zerrmsg_shz_ofA moved there (cfg_shz_artA / zerrmsg_shz_artA), and trees_tab_shz_bodyA takes artcells for the
   three static tree descriptors.
   r2 (          ,        ekit       ): one more conjunct, LAST: shw over the descriptors [[a1115], [a1115]) (inside
   the aci range ([a1115], [a1115]), so GS_ACI still rebuilds it), the shadow ExitA's UPRE poisons back at exit
   (UnregA.UPRE_A's third window, [a1115] for 1392); [glob_windowsA] gives UPRE_A's three windows, so the exit kit
   is kept between arms from presFA and glob_shzA (D6A/EkitPresA). *)
(* zlib 1.4 (                 ; STATEMENT CHANGE on image facts, s4's       on the board       ): the 1.4 ASan image
   has 172 descriptors at [[a1115], [a1115]) (1.3.1: 174, to [a1115]), so the descriptors' shadow window is 1376 bytes
   (1.3.1: 1392). ASAN_GLOBALS_A below is the 1.4 ELF's table, read by                       (the 64 bytes after
   [a1115] are zero): against the relocated 1.3.1 table 24 rows left and 22 came (the version string is 4 bytes, the
   two 2048 + 128 pairs are one pair at [a1115] / [a1115], the strings at [a1115] .. [a1115] sit 0x40 lower). The
   comments above name the 1.3.1 numbers. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a DeflPremA GlobRelroA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.   (* r2: Mem.wr_at, qualified *)
Import ListNotations.
Local Open Scope Z_scope.

(** r2's __asan_global table as (begin, size), in section order (read from the r2 ASan ELF's asan_globals
    section, 171 descriptors of 64 bytes;                              ) *)
Definition ASAN_GLOBALS_A : list (Z * Z) :=
  [(AddrA.d_dsl____str__1, 85); (AddrA.d_dsl____str__2, 5); (AddrA.d_dsl____str__3, 25); (AddrA.d_dsl____str__4, 13);
   (AddrA.d_dsl____str__5, 26); (AddrA.d_dsl____str__6, 43); (AddrA.d_dsl____str__7, 5); (AddrA.d_dsl____str__8, 5);
   (AddrA.d_dsl____str__9, 25); (AddrA.d_dsl____str__10, 34); (AddrA.d_dsl____str__11, 41); (AddrA.d_dsl____str__12, 24);
   (AddrA.d_dsl____str__13, 34); (AddrA.d_dsl____str__14, 31); (AddrA.d_dsl____str__15, 24); (AddrA.d_dsl____str__16, 32);
   (AddrA.d_dsl____str__17, 39); (AddrA.d_dsl____str__18, 24); (AddrA.d___str__19, 32); (AddrA.d___str__20, 39);
   (AddrA.d___str__21, 23); (AddrA.d___str__22, 31); (AddrA.d___str__23, 30); (AddrA.d___str__24, 50);
   (AddrA.d___str__25, 45); (AddrA.d___str__26, 66); (AddrA.d___str__27, 7); (AddrA.d___str__28, 1);
   (AddrA.d___str__29, 25); (AddrA.d___str__30, 34); (AddrA.d___str__31, 28); (AddrA.d___str__32, 71);
   (AddrA.d___str__33, 28); (AddrA.d___str__34, 40); (AddrA.d___str__35, 40); (AddrA.d___str__36, 29);
   (AddrA.d___str__37, 10); (AddrA.d___str__38, 24); (AddrA.d___str__39, 6); (AddrA.d___str__40, 18);
   (AddrA.d___str__41, 41); (AddrA.d___str__42, 4); (AddrA.d___str__43, 49); (AddrA.d___str__44, 47);
   (AddrA.d___str__45, 36); (AddrA.d___str__46, 37); (AddrA.d___str__47, 24); (AddrA.d___str__48, 7);
   (AddrA.d___str__49, 62); (AddrA.d___str__50, 49); (AddrA.d_dsl_step__flushes, 28); (AddrA.d___str__51, 55);
   (AddrA.d___str__52, 68); (AddrA.d___str__53, 16); (AddrA.d___str__54, 29); (AddrA.d___str__55, 30);
   (AddrA.d___str__56, 32); (AddrA.d___str__57, 25); (AddrA.d___str__58, 24); (AddrA.d___str__59, 48);
   (AddrA.d___str__60, 32); (AddrA.d_dsl_step__flushes__61, 20); (AddrA.d___str__62, 55); (AddrA.d___str__63, 4);
   (AddrA.d___str__64, 20); (AddrA.d___str__65, 40); (AddrA.d___str__66, 16); (AddrA.d___str__67, 27);
   (AddrA.d___str__68, 43); (AddrA.d___str__69, 43); (AddrA.d___str__70, 24); (AddrA.d___str__71, 4);
   (AddrA.d___str__72, 4); (AddrA.d___str__73, 55); (AddrA.d___str__74, 46); (AddrA.d___str__75, 63);
   (AddrA.d___str__76, 58); (AddrA.d___str__77, 5); (AddrA.d___str__78, 4); (AddrA.d___str__79, 26);
   (AddrA.d___str__80, 6); (AddrA.d___str__81, 12); (AddrA.d___str__82, 41); (AddrA.d___str__93, 9);
   (AddrA.d___str__103, 9); (AddrA.d___str__112, 41); (AddrA.d___str__113, 22); (AddrA.d___str__114, 59);
   (AddrA.d___str__115, 12); (AddrA.d___str__116, 11); (AddrA.d___str__117, 11); (AddrA.d_switch__table__target_run, 28);
   (AddrA.d_compress____str, 4); (AddrA.d_crc_table, 1024); (AddrA.d_crc_braid_table, 4096); (AddrA.d_x2n_table, 128);
   (AddrA.d_inflate__order, 38); (AddrA.d_inflate____str__1, 23); (AddrA.d_inflate____str__2, 27); (AddrA.d_inflate____str__3, 20);
   (AddrA.d_inflate____str__4, 25); (AddrA.d_inflate____str__5, 20); (AddrA.d_inflate____str__6, 19); (AddrA.d_inflate____str__7, 29);
   (AddrA.d_inflate____str__8, 36); (AddrA.d_inflate____str__9, 25); (AddrA.d_inflate____str__10, 26); (AddrA.d_inflate____str__11, 37);
   (AddrA.d_inflate____str__12, 28); (AddrA.d_inflate____str__13, 22); (AddrA.d_inflate____str__14, 28); (AddrA.d_inflate____str__15, 22);
   (AddrA.d_inflate____str__16, 30); (AddrA.d_inflate____str__17, 21); (AddrA.d_inflate____str__18, 23); (AddrA.d_inflateBack__order, 38);
   (AddrA.d_infback____str__1, 19); (AddrA.d_infback____str__2, 29); (AddrA.d_infback____str__3, 36); (AddrA.d_infback____str__4, 25);
   (AddrA.d_infback____str__5, 26); (AddrA.d_infback____str__6, 37); (AddrA.d_infback____str__7, 28); (AddrA.d_infback____str__8, 22);
   (AddrA.d_infback____str__9, 28); (AddrA.d_infback____str__10, 22); (AddrA.d_infback____str__11, 30); (AddrA.d_inflate_table__lbase, 62);
   (AddrA.d_inflate_table__lext, 62); (AddrA.d_inflate_table__dbase, 64); (AddrA.d_inflate_table__dext, 64); (AddrA.d_lenfix, 2048);
   (AddrA.d_distfix, 128); (AddrA.d_inffast____str, 30); (AddrA.d_inffast____str__1, 22); (AddrA.d_inffast____str__2, 28);
   (AddrA.d__dist_code, 512); (AddrA.d__length_code, 256); (AddrA.d_static_ltree, 1152); (AddrA.d_static_dtree, 120);
   (AddrA.d_extra_lbits, 116); (AddrA.d_extra_dbits, 120); (AddrA.d_extra_blbits, 76); (AddrA.d_bl_order, 19);
   (AddrA.d_base_length, 116); (AddrA.d_base_dist, 120); (AddrA.d_uncompr____str, 4); (AddrA.d_zutil____str, 16);
   (AddrA.d_zutil____str__1, 11); (AddrA.d_zutil____str__2, 1); (AddrA.d_zutil____str__3, 11); (AddrA.d_zutil____str__4, 13);
   (AddrA.d_zutil____str__5, 11); (AddrA.d_zutil____str__6, 20); (AddrA.d_zutil____str__7, 13); (AddrA.d_zutil____str__8, 21);
   (AddrA.d_zutil____str__9, 4); (AddrA.d_configuration_table, 160); (AddrA.d_static_l_desc, 32); (AddrA.d_static_d_desc, 32);
   (AddrA.d_static_bl_desc, 32); (AddrA.d_z_errmsg, 80); (AddrA.d_fa_n, 4); (AddrA.d_dsl_alloc_armed, 1);
   (AddrA.d_ser_win, 32768); (AddrA.d_fa_ready, 1); (AddrA.d_ihdr, 48); (AddrA.d_sc_in, 8);
   (AddrA.d_sc_out, 8); (AddrA.d_sc_dict, 8); (AddrA.d_sc_win, 8)].

Lemma ASAN_GLOBALS_A_length : length ASAN_GLOBALS_A = 171%nat.
Proof. reflexivity. Qed.

(** every row lies in the image, starts 32-aligned and is not empty *)
Lemma asan_globals_rowsA : Forall (fun g => AddrA.img_lo <= fst g /\ fst g + snd g <= AddrA.img_hi
                                            /\ fst g mod 32 = 0 /\ 0 < snd g) ASAN_GLOBALS_A.
Proof. unfold ASAN_GLOBALS_A. repeat constructor; cbn [fst snd]; lia. Qed.

(** membership of a literal row: one boolean check (          r2, for speed; was a search over the rows) *)
Lemma in_globals_of_checkA : forall P n,
  existsb (fun g => Z.eqb (fst g) P && Z.eqb (snd g) n) ASAN_GLOBALS_A = true -> In (P, n) ASAN_GLOBALS_A.
Proof.
  intros P n H. apply existsb_exists in H as ([a b] & I & E). apply andb_true_iff in E as [E1 E2].
  apply Z.eqb_eq in E1, E2. cbn [fst snd] in E1, E2. subst a b. exact I.
Qed.
Ltac row_in := apply in_globals_of_checkA; vm_compute; reflexivity.

(** r1: the five RELRO globals (rows 160 .. 164) *)
Definition relro_globA (P : Z) : Prop := AddrA.d_configuration_table <= P < AddrA.d__ZTVN9libunwind12UnwindCursorINS_17LocalAddressSpaceENS_15Registers_riscvEEE.

(** r1: every row lies in the R segment's aci range, in the .bss aci range, or among the RELRO globals *)
Lemma asan_globals_whereA : Forall (fun g => (AddrA.img_lo <= fst g /\ fst g + snd g <= (AddrA.seg1_lo + 0x1000))
                                             \/ ((AddrA.d_read_stage + 0xfff0) <= fst g /\ fst g + snd g <= (AddrA.d_tramp_ext + 0x1c))
                                             \/ relro_globA (fst g)) ASAN_GLOBALS_A.
Proof.
  unfold ASAN_GLOBALS_A, relro_globA.
  repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil.
Qed.

Section G. Context {rc : runConstT}.
  Definition glob_shz_tabA (m : word -> option byte) : Prop :=
    Forall (fun g => relro_globA (fst g) \/ shz psegs m (fst g) (snd g)) ASAN_GLOBALS_A
    /\ shw psegs m AddrA.img_lo ((AddrA.seg1_lo + 0x1000) - AddrA.img_lo) /\ shw psegs m (AddrA.d_read_stage + 0xfff0) ((AddrA.d_tramp_ext + 0x1c) - (AddrA.d_read_stage + 0xfff0))
    (* r2: the descriptors' shadow, writable (exit's PoisonShadow of asan_globals) *)
    /\ shw psegs m AddrA.sec_asan_globals_lo (AddrA.sec_asan_globals_hi - AddrA.sec_asan_globals_lo).

  (** a shz over whole granules is a shz0 *)
  Lemma shz0_of_shz8A : forall m P len, 0 <= P -> P mod 8 = 0 -> len mod 8 = 0 -> 0 < len ->
    shz psegs m P len -> shz0 psegs m P len.
  Proof.
    intros m P len H0 HP HL Hl (r & Hr & Hb). unfold shz0. destruct Hr as [-> | (R1 & R2)].
    - rewrite shz_bytes_zero in Hb by lia. exact Hb.
    - exfalso. assert (E : (P + len - 1) mod 8 = 7) by (Z.div_mod_to_equations; lia). lia.
  Qed.

  (** any global but the RELRO ones: unpoisoned, and in a window the runtime accepts *)
  Lemma glob_okA : forall m P n, glob_shz_tabA m -> In (P, n) ASAN_GLOBALS_A -> ~ relro_globA P ->
    shz psegs m P n /\ Callee6a.asan_win m P n.
  Proof.
    intros m P n (F & W1 & W2 & _) I NR. pose proof asan_globals_rowsA as R. pose proof asan_globals_whereA as WH.
    rewrite Forall_forall in F, R, WH.
    destruct (R (P, n) I) as (R1 & R2 & R3 & R4). cbn [fst snd] in R1, R2, R3, R4.
    split; [destruct (F (P, n) I) as [X|X]; [exfalso; exact (NR X)| exact X]|].
    unfold Callee6a.asan_win. split; [unfold amem_rng, SHB; left; lia|]. split; [lia|].
    destruct (WH (P, n) I) as [(H1 & H2)|[(H1 & H2)|H3]]; cbn [fst snd] in *.
    - exists AddrA.img_lo, (AddrA.seg1_lo + 0x1000). split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|]. exact W1.
    - exists (AddrA.d_read_stage + 0xfff0), (AddrA.d_tramp_ext + 0x1c). split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|]. exact W2.
    - exfalso. exact (NR H3).
  Qed.

  (** a whole-granule global but the RELRO ones: shz0 *)
  Lemma glob_shz0A : forall m P n, glob_shz_tabA m -> In (P, n) ASAN_GLOBALS_A -> ~ relro_globA P -> n mod 8 = 0 ->
    shz0 psegs m P n.
  Proof.
    intros m P n G I NR HL. pose proof asan_globals_rowsA as R. rewrite Forall_forall in R.
    destruct (R (P, n) I) as (R1 & R2 & R3 & R4). cbn [fst snd] in R1, R2, R3, R4.
    apply shz0_of_shz8A; [lia| Z.div_mod_to_equations; lia| exact HL| exact R4|].
    exact (proj1 (glob_okA m P n G I NR)).
  Qed.

  (** TreesApiF6a.trees_tab_shz's body, word for word (r1: the three static tree descriptors are RELRO globals, their
      shadow from artcells) *)
  Lemma trees_tab_shz_bodyA : forall m, glob_shz_tabA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.artcells m ->
    shz0 s6a_segs m AddrA.d_static_ltree 1152 /\ shz0 s6a_segs m AddrA.d_static_dtree 120
    /\ shz0 s6a_segs m AddrA.d__dist_code 512 /\ shz0 s6a_segs m AddrA.d__length_code 256
    /\ shz s6a_segs m AddrA.d_base_length 116 /\ shz0 s6a_segs m AddrA.d_base_dist 120
    /\ shz s6a_segs m AddrA.d_extra_lbits 116 /\ shz0 s6a_segs m AddrA.d_extra_dbits 120
    /\ shz s6a_segs m AddrA.d_extra_blbits 76 /\ shz s6a_segs m AddrA.d_bl_order 19
    /\ shz0 s6a_segs m AddrA.d_static_l_desc 32 /\ shz0 s6a_segs m AddrA.d_static_d_desc 32
    /\ shz0 s6a_segs m AddrA.d_static_bl_desc 32.
  Proof.
    intros m G AC. pose proof (GlobRelroA.relro_desc_shz_artA m AC) as (DL & DD & DB).
    change s6a_segs with psegs in DL, DD, DB |- *.
    repeat match goal with |- _ /\ _ => split end;
      first [ exact DL | exact DD | exact DB
            | apply glob_shz0A; [exact G| row_in| unfold relro_globA; lia| reflexivity]
            | eapply proj1; apply (glob_okA m); [exact G| row_in| unfold relro_globA; lia] ].
  Qed.
  (** r2: the three shadow windows UnregA.UPRE_A asks writable *)
  Lemma glob_windowsA : forall m, glob_shz_tabA m ->
    Mem.wr_at psegs m (ShadowA.shadow_of AddrA.img_lo) 0x5000 /\ Mem.wr_at psegs m (ShadowA.shadow_of (AddrA.d_read_stage + 0xfff0)) 0x1430 /\ Mem.wr_at psegs m (ShadowA.shadow_of AddrA.sec_asan_globals_lo) 1368.
  Proof.
    intros m (_ & W1 & W2 & W3). unfold shw in W1, W2, W3.
    replace (shadow_of AddrA.img_lo) with (ShadowA.shadow_of AddrA.img_lo) in W1 by (vm_compute; reflexivity).
    replace (Z.of_nat (nshz AddrA.img_lo ((AddrA.seg1_lo + 0x1000) - AddrA.img_lo))) with 0x5000 in W1 by (vm_compute; reflexivity).
    replace (shadow_of (AddrA.d_read_stage + 0xfff0)) with (ShadowA.shadow_of (AddrA.d_read_stage + 0xfff0)) in W2 by (vm_compute; reflexivity).
    replace (Z.of_nat (nshz (AddrA.d_read_stage + 0xfff0) ((AddrA.d_tramp_ext + 0x1c) - (AddrA.d_read_stage + 0xfff0)))) with 0x1430 in W2 by (vm_compute; reflexivity).
    replace (shadow_of AddrA.sec_asan_globals_lo) with (ShadowA.shadow_of AddrA.sec_asan_globals_lo) in W3 by (vm_compute; reflexivity).
    replace (Z.of_nat (nshz AddrA.sec_asan_globals_lo (AddrA.sec_asan_globals_hi - AddrA.sec_asan_globals_lo))) with 1368 in W3 by (vm_compute; reflexivity).
    split; [exact W1|]. split; [exact W2| exact W3].
  Qed.
End G.
