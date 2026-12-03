(*                      (           ,                       ; api r2         , ASAN+UBSAN pin                     , lps         ):
                               ,                 11-15 ASan+UBSan text                          (            unreplayed edition, md5                                 ) by
                       module paths only (           's              rules, kits keeping their sub-folder: Both/D6A/X ->
   DUAU/Tr2/D6A/X; AddrA -> AddrAU, DAImg -> DAUImg), 11-15 addresses in comments shown as [a1115].
   RETARGET r1 (                    +                                         ; the values agreed with                   ):
   - ASAN_GLOBALS_A is the r2 AU ELF's asan_globals table, 171 records in section order (read by            's
                         ), every begin written as the AddrAU d_ name at that address (all 171 resolve exactly). 11-15 had
     172: r2's dsl.c changed its string set, five 11-15 .rodata strings are gone (sizes 50, 44, 9, 37, 62) and four are new
     (40, 29, 29, 20), so one string fewer; the five RELRO globals and the nine data / bss globals are the same objects with
     the same sizes. ASAN_GLOBALS_A_length: 172 -> 171.
   - relro_globA: [AddrAU.d_configuration_table, AddrAU.d_z_errmsg + AddrAU.dz_z_errmsg) (11-15: the same two objects).
   - the client ranges (no AU ADslRanges yet; whoever ports it cites these): the R row [AddrAU.seg0_lo, AddrAU.seg0_hi + 0x1000)
     (as 11-15: the R segment and the first text page); the bss row [AddrAU.d_fa_n - 32, AddrAU.d_sc_win + 64) (as 11-15:
     the nine bss globals' hull rounded out to 64 bytes, which Callee6a.asan_win's RLO / RHI mod 64 needs).
   - the descriptors: [AddrAU.sec_asan_globals_lo, AddrAU.sec_asan_globals_hi) (171 x 64 bytes).
   - glob_windowsA's three shadow windows are written as (addr! (shadow_of ..)) / (addr! (Z.of_nat (nshz ..))) of those
     ranges, elaborated literals as the 11-15 literals were, and proved by the 11-15 replace / vm_compute steps.
   Statement shapes unchanged; only image values moved. *)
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
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require GlobRelroA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.   (* r2: Mem.wr_at, qualified *)
Import ListNotations.
Local Open Scope Z_scope.

(** s16's __asan_global table as (begin, size), in section order *)
Definition ASAN_GLOBALS_A : list (Z * Z) :=
  [(AddrAU.d_dsl____str__1, 85); (AddrAU.d_dsl____str__2, 5); (AddrAU.d_dsl____str__3, 25); (AddrAU.d_dsl____str__4, 13);
   (AddrAU.d_dsl____str__5, 26); (AddrAU.d_dsl____str__6, 43); (AddrAU.d_dsl____str__7, 5); (AddrAU.d_dsl____str__8, 5);
   (AddrAU.d_dsl____str__9, 25); (AddrAU.d_dsl____str__10, 34); (AddrAU.d_dsl____str__11, 41); (AddrAU.d_dsl____str__12, 24);
   (AddrAU.d_dsl____str__13, 34); (AddrAU.d_dsl____str__14, 31); (AddrAU.d_dsl____str__15, 24); (AddrAU.d_dsl____str__16, 32);
   (AddrAU.d_dsl____str__17, 39); (AddrAU.d_dsl____str__18, 24); (AddrAU.d___str__19, 32); (AddrAU.d___str__20, 39);
   (AddrAU.d___str__21, 23); (AddrAU.d___str__22, 31); (AddrAU.d___str__23, 30); (AddrAU.d___str__24, 50);
   (AddrAU.d___str__25, 45); (AddrAU.d___str__26, 66); (AddrAU.d___str__27, 7); (AddrAU.d___str__28, 1);
   (AddrAU.d___str__29, 25); (AddrAU.d___str__30, 34); (AddrAU.d___str__31, 28); (AddrAU.d___str__32, 71);
   (AddrAU.d___str__33, 28); (AddrAU.d___str__34, 40); (AddrAU.d___str__36, 40); (AddrAU.d___str__37, 29);
   (AddrAU.d___str__38, 10); (AddrAU.d___str__39, 24); (AddrAU.d___str__40, 6); (AddrAU.d___str__41, 18);
   (AddrAU.d___str__42, 41); (AddrAU.d___str__43, 4); (AddrAU.d___str__44, 49); (AddrAU.d___str__45, 47);
   (AddrAU.d___str__46, 36); (AddrAU.d___str__47, 37); (AddrAU.d___str__48, 24); (AddrAU.d___str__49, 7);
   (AddrAU.d___str__50, 62); (AddrAU.d___str__51, 49); (AddrAU.d_dsl_step__flushes, 28); (AddrAU.d___str__52, 55);
   (AddrAU.d___str__53, 68); (AddrAU.d___str__54, 16); (AddrAU.d___str__55, 29); (AddrAU.d___str__56, 30);
   (AddrAU.d___str__57, 32); (AddrAU.d___str__58, 25); (AddrAU.d___str__59, 24); (AddrAU.d___str__60, 48);
   (AddrAU.d___str__61, 32); (AddrAU.d_dsl_step__flushes__62, 20); (AddrAU.d___str__63, 55); (AddrAU.d___str__64, 4);
   (AddrAU.d___str__65, 20); (AddrAU.d___str__66, 40); (AddrAU.d___str__67, 16); (AddrAU.d___str__68, 27);
   (AddrAU.d___str__69, 43); (AddrAU.d___str__70, 43); (AddrAU.d___str__71, 24); (AddrAU.d___str__72, 4);
   (AddrAU.d___str__73, 4); (AddrAU.d___str__74, 55); (AddrAU.d___str__75, 46); (AddrAU.d___str__76, 63);
   (AddrAU.d___str__77, 58); (AddrAU.d___str__78, 5); (AddrAU.d___str__79, 4); (AddrAU.d___str__80, 26);
   (AddrAU.d___str__81, 6); (AddrAU.d___str__82, 12); (AddrAU.d___str__83, 41); (AddrAU.d___str__94, 9);
   (AddrAU.d___str__104, 9); (AddrAU.d___str__113, 41); (AddrAU.d___str__114, 22); (AddrAU.d___str__115, 59);
   (AddrAU.d___str__116, 12); (AddrAU.d___str__117, 11); (AddrAU.d___str__118, 11); (AddrAU.d_switch__table__target_run, 28);
   (AddrAU.d_compress____str, 4); (AddrAU.d_crc_table, 1024); (AddrAU.d_crc_braid_table, 4096); (AddrAU.d_x2n_table, 128);
   (AddrAU.d_inflate__order, 38); (AddrAU.d_inflate____str__1, 23); (AddrAU.d_inflate____str__2, 27); (AddrAU.d_inflate____str__3, 20);
   (AddrAU.d_inflate____str__4, 25); (AddrAU.d_inflate____str__5, 20); (AddrAU.d_inflate____str__6, 19); (AddrAU.d_inflate____str__7, 29);
   (AddrAU.d_inflate____str__8, 36); (AddrAU.d_inflate____str__9, 25); (AddrAU.d_inflate____str__10, 26); (AddrAU.d_inflate____str__11, 37);
   (AddrAU.d_inflate____str__12, 28); (AddrAU.d_inflate____str__13, 22); (AddrAU.d_inflate____str__14, 28); (AddrAU.d_inflate____str__15, 22);
   (AddrAU.d_inflate____str__16, 30); (AddrAU.d_inflate____str__17, 21); (AddrAU.d_inflate____str__18, 23); (AddrAU.d_inflateBack__order, 38);
   (AddrAU.d_infback____str__1, 19); (AddrAU.d_infback____str__2, 29); (AddrAU.d_infback____str__3, 36); (AddrAU.d_infback____str__4, 25);
   (AddrAU.d_infback____str__5, 26); (AddrAU.d_infback____str__6, 37); (AddrAU.d_infback____str__7, 28); (AddrAU.d_infback____str__8, 22);
   (AddrAU.d_infback____str__9, 28); (AddrAU.d_infback____str__10, 22); (AddrAU.d_infback____str__11, 30); (AddrAU.d_inflate_table__lbase, 62);
   (AddrAU.d_inflate_table__lext, 62); (AddrAU.d_inflate_table__dbase, 64); (AddrAU.d_inflate_table__dext, 64); (AddrAU.d_lenfix, 2048);
   (AddrAU.d_distfix, 128); (AddrAU.d_inffast____str, 30); (AddrAU.d_inffast____str__1, 22); (AddrAU.d_inffast____str__2, 28);
   (AddrAU.d__dist_code, 512); (AddrAU.d__length_code, 256); (AddrAU.d_static_ltree, 1152); (AddrAU.d_static_dtree, 120);
   (AddrAU.d_extra_lbits, 116); (AddrAU.d_extra_dbits, 120); (AddrAU.d_extra_blbits, 76); (AddrAU.d_bl_order, 19);
   (AddrAU.d_base_length, 116); (AddrAU.d_base_dist, 120); (AddrAU.d_uncompr____str, 4); (AddrAU.d_zutil____str, 16);
   (AddrAU.d_zutil____str__1, 11); (AddrAU.d_zutil____str__2, 1); (AddrAU.d_zutil____str__3, 11); (AddrAU.d_zutil____str__4, 13);
   (AddrAU.d_zutil____str__5, 11); (AddrAU.d_zutil____str__6, 20); (AddrAU.d_zutil____str__7, 13); (AddrAU.d_zutil____str__8, 21);
   (AddrAU.d_zutil____str__9, 4); (AddrAU.d_configuration_table, 160); (AddrAU.d_static_l_desc, 32); (AddrAU.d_static_d_desc, 32);
   (AddrAU.d_static_bl_desc, 32); (AddrAU.d_z_errmsg, 80); (AddrAU.d_fa_n, 4); (AddrAU.d_dsl_alloc_armed, 1);
   (AddrAU.d_ser_win, 32768); (AddrAU.d_fa_ready, 1); (AddrAU.d_ihdr, 48); (AddrAU.d_sc_in, 8);
   (AddrAU.d_sc_out, 8); (AddrAU.d_sc_dict, 8); (AddrAU.d_sc_win, 8)].

Lemma ASAN_GLOBALS_A_length : length ASAN_GLOBALS_A = 171%nat.
Proof. reflexivity. Qed.

(** every row lies in the image, starts 32-aligned and is not empty *)
Lemma asan_globals_rowsA : Forall (fun g => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo <= fst g /\ fst g + snd g <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi
                                            /\ fst g mod 32 = 0 /\ 0 < snd g) ASAN_GLOBALS_A.
Proof. unfold ASAN_GLOBALS_A. repeat constructor; cbn [fst snd]; lia. Qed.

(** membership of a literal row, by search *)
(* r2 (   , proof only): a row's membership by a boolean search decided by vm_compute, in place of the 11-15 left / right
   search (8.5 s + a 3.8 s Qed over the 171 rows in trees_tab_shz_bodyA) *)
Lemma row_in_of_existsb : forall p,
  existsb (fun q => (fst q =? fst p) && (snd q =? snd p)) ASAN_GLOBALS_A = true -> In p ASAN_GLOBALS_A.
Proof.
  intros [a n] H. apply existsb_exists in H as ([b k] & HI & HE). cbn [fst snd] in HE.
  apply Bool.andb_true_iff in HE as [E1 E2]. apply Z.eqb_eq in E1. apply Z.eqb_eq in E2. subst. exact HI.
Qed.
Ltac row_in := apply row_in_of_existsb; vm_compute; reflexivity.

(** r1: the five RELRO globals (rows 160 .. 164) *)
Definition relro_globA (P : Z) : Prop := AddrAU.d_configuration_table <= P < AddrAU.d_z_errmsg + AddrAU.dz_z_errmsg.

(** r1: every row lies in the R segment's aci range, in the .bss aci range, or among the RELRO globals *)
Lemma asan_globals_whereA : Forall (fun g => (AddrAU.seg0_lo <= fst g /\ fst g + snd g <= (AddrAU.seg0_hi + 0x1000))
                                             \/ ((AddrAU.d_fa_n - 32) <= fst g /\ fst g + snd g <= (AddrAU.d_sc_win + 64))
                                             \/ relro_globA (fst g)) ASAN_GLOBALS_A.
Proof.
  unfold ASAN_GLOBALS_A, relro_globA.
  repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil.
Qed.

Section G. Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Definition glob_shz_tabA (m : word -> option byte) : Prop :=
    Forall (fun g => relro_globA (fst g) \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (fst g) (snd g)) ASAN_GLOBALS_A
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m AddrAU.seg0_lo ((AddrAU.seg0_hi + 0x1000) - AddrAU.seg0_lo) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (AddrAU.d_fa_n - 32) ((AddrAU.d_sc_win + 64) - (AddrAU.d_fa_n - 32))
    (* r2: the descriptors' shadow, writable (exit's PoisonShadow of asan_globals) *)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m AddrAU.sec_asan_globals_lo (AddrAU.sec_asan_globals_hi - AddrAU.sec_asan_globals_lo).

  (** a shz over whole granules is a shz0 *)
  Lemma shz0_of_shz8A : forall m P len, 0 <= P -> P mod 8 = 0 -> len mod 8 = 0 -> 0 < len ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P len.
  Proof.
    intros m P len H0 HP HL Hl (r & Hr & Hb). unfold shz0. destruct Hr as [-> | (R1 & R2)].
    - rewrite shz_bytes_zero in Hb by lia. exact Hb.
    - exfalso. assert (E : (P + len - 1) mod 8 = 7) by (Z.div_mod_to_equations; lia). lia.
  Qed.

  (** any global but the RELRO ones: unpoisoned, and in a window the runtime accepts *)
  Lemma glob_okA : forall m P n, glob_shz_tabA m -> In (P, n) ASAN_GLOBALS_A -> ~ relro_globA P ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m P n.
  Proof.
    intros m P n (F & W1 & W2 & _) I NR. pose proof asan_globals_rowsA as R. pose proof asan_globals_whereA as WH.
    rewrite Forall_forall in F, R, WH.
    destruct (R (P, n) I) as (R1 & R2 & R3 & R4). cbn [fst snd] in R1, R2, R3, R4.
    split; [destruct (F (P, n) I) as [X|X]; [exfalso; exact (NR X)| exact X]|].
    unfold Callee6a.asan_win. split; [unfold amem_rng, SHB; left; lia|]. split; [lia|].
    destruct (WH (P, n) I) as [(H1 & H2)|[(H1 & H2)|H3]]; cbn [fst snd] in *.
    - exists AddrAU.seg0_lo, (AddrAU.seg0_hi + 0x1000). split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|]. exact W1.
    - exists (AddrAU.d_fa_n - 32), (AddrAU.d_sc_win + 64). split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|]. exact W2.
    - exfalso. exact (NR H3).
  Qed.

  (** a whole-granule global but the RELRO ones: shz0 *)
  Lemma glob_shz0A : forall m P n, glob_shz_tabA m -> In (P, n) ASAN_GLOBALS_A -> ~ relro_globA P -> n mod 8 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P n.
  Proof.
    intros m P n G I NR HL. pose proof asan_globals_rowsA as R. rewrite Forall_forall in R.
    destruct (R (P, n) I) as (R1 & R2 & R3 & R4). cbn [fst snd] in R1, R2, R3, R4.
    apply shz0_of_shz8A; [lia| Z.div_mod_to_equations; lia| exact HL| exact R4|].
    exact (proj1 (glob_okA m P n G I NR)).
  Qed.

  (** TreesApiF6a.trees_tab_shz's body, word for word (r1: the three static tree descriptors are RELRO globals, their
      shadow from artcells) *)
  Lemma trees_tab_shz_bodyA : forall m, glob_shz_tabA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.artcells m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_ltree 1152 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_dtree 120
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__dist_code 512 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__length_code 256
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_base_length 116 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_base_dist 120
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_extra_lbits 116 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_extra_dbits 120
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_extra_blbits 76 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_bl_order 19
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc 32 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc 32
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc 32.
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
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (addr! (shadow_of AddrAU.seg0_lo)) (addr! (Z.of_nat (nshz AddrAU.seg0_lo (AddrAU.seg0_hi + 0x1000 - AddrAU.seg0_lo)))) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (addr! (shadow_of (AddrAU.d_fa_n - 32))) (addr! (Z.of_nat (nshz (AddrAU.d_fa_n - 32) (AddrAU.d_sc_win + 64 - (AddrAU.d_fa_n - 32))))) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (addr! (shadow_of AddrAU.sec_asan_globals_lo)) (addr! (Z.of_nat (nshz AddrAU.sec_asan_globals_lo (AddrAU.sec_asan_globals_hi - AddrAU.sec_asan_globals_lo)))).
  Proof.
    intros m (_ & W1 & W2 & W3). unfold shw in W1, W2, W3.
    replace (shadow_of AddrAU.seg0_lo) with (addr! (shadow_of AddrAU.seg0_lo)) in W1 by (vm_compute; reflexivity).
    replace (Z.of_nat (nshz AddrAU.seg0_lo ((AddrAU.seg0_hi + 0x1000) - AddrAU.seg0_lo))) with (addr! (Z.of_nat (nshz AddrAU.seg0_lo (AddrAU.seg0_hi + 0x1000 - AddrAU.seg0_lo)))) in W1 by (vm_compute; reflexivity).
    replace (shadow_of (AddrAU.d_fa_n - 32)) with (addr! (shadow_of (AddrAU.d_fa_n - 32))) in W2 by (vm_compute; reflexivity).
    replace (Z.of_nat (nshz (AddrAU.d_fa_n - 32) ((AddrAU.d_sc_win + 64) - (AddrAU.d_fa_n - 32)))) with (addr! (Z.of_nat (nshz (AddrAU.d_fa_n - 32) (AddrAU.d_sc_win + 64 - (AddrAU.d_fa_n - 32))))) in W2 by (vm_compute; reflexivity).
    replace (shadow_of AddrAU.sec_asan_globals_lo) with (addr! (shadow_of AddrAU.sec_asan_globals_lo)) in W3 by (vm_compute; reflexivity).
    replace (Z.of_nat (nshz AddrAU.sec_asan_globals_lo (AddrAU.sec_asan_globals_hi - AddrAU.sec_asan_globals_lo))) with (addr! (Z.of_nat (nshz AddrAU.sec_asan_globals_lo (AddrAU.sec_asan_globals_hi - AddrAU.sec_asan_globals_lo)))) in W3 by (vm_compute; reflexivity).
    split; [exact W1|]. split; [exact W2| exact W3].
  Qed.
End G.
