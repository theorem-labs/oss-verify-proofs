(*                             (          for           ): D17b/DUA/Tr2/PenvA.v = 11-15 D17b/DslSpec/PenvA.v (md5         ) for the
   r2 ASan pin         , from           's relabel e3. Hand reads: every A_SPINE_STRS row re-checked against the pin's bytes
   (                   90 rows, 0 mismatches): r2 renumbers dsl.c's .str.36 .. .str.117 (e3's relabel was off for 44 rows; each
   now names the r2 symbol whose bytes are its string); the formats of the CHANGED ops 0, 13, 21, 22 are r2's bytes, written as
   lists (to align with sites/ops/Op<k>_r2's format names); op 0's "  zerror" string is not in r2 (row dropped); A6A_RO_HI
   (11-15         = its _start) is AddrA.f__start (every row ends below it); the printf prefix is AddrA.a_printf_core_3. *)
(* reloc14 2d8758d8b39a63af30198dd31d3d7191 *)
(*        (statement only,           ;                   item 3,                  item 2): the runtime facts the spine's
   snprintf / vsnprintf / fwrite calls read (D6A/CalleeSnp6a, D6A/CalleeFw6a), set before target_run and written by no
   spine fragment: ASan's runtime cells (ashenv), the stack protector's cells, stdout's clean buffer region, and every
   string S0 / U0 / VOP hand to snprintf and dsl_vnote (dsl.c's .str.1 .. .str.35, without their NUL).
   - penvA_m: the memory facts alone (for invariants without a footprint argument, e.g. DUA/Sp/ASpInv.BaseA);
   - penvA RNG m: with the footprint facts (CalleeSnp6a.astr_ok's win_shad_rng, CalleeFw6a's rrng RBstdout).
   Each address is the dsl.c .str symbol whose bytes are that string followed by NUL in the s16 ASan ELF's .rodata
   (                         , read-only); .str.28 ([a1115]) is the "" snap_slot's %s takes.
   r2 (      , mmap-port       ): the last entry is musl's printf prefix "-+   0X0x" at [a1115] (CalleeSnp6a.A6A_PFX),
   which printf_core copies its sign / 0x prefix from through ASan's memcpy; its entry gives CalleeSnp6a.pfx_ok;
   and every other dsl.c string (.str.36 .. .str.118: the formats and %s strings the arms hand to dsl_note and
   dsl_report, Common/PrintfL/Printf_zfmts's ZF_ / ZW_ where one has those bytes), for the arms' note site
   (DUA/Sp/A_nsiteS). Every AddrA row is checked against the ELF's bytes by       's       P_penv2. *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Mem SysStep Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_fmts Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW Require Import StdioFiles Stdio_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A Require Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require Import DAImg.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** CalleeSnp6a.astr_ok without its footprint conjunct ([a1115] = CalleeSnp6a.A6A_RO_HI) *)
Definition astr_memA (m : mem) (a : Z) (s : list Z) : Prop :=
  bytes_at psegs m a (zb s ++ [Z_to_bv 8 0]) /\ Forall (fun c => 0 < c < 256) s
  /\ 65536 <= a /\ a + zlength s + 8 <= AddrA.f__start   (* 11-15:         = its _start (= .text start); r2: _start *)
  /\ unpoisoned m a (a + zlength s + 1) /\ Callee6a.asan_win m a (zlength s + 1).

(** the strings the spine hands to snprintf and dsl_vnote: (address, bytes without the NUL) *)
Definition A_SPINE_STRS : list (Z * list Z) :=
  [ (AddrA.d_dsl____str__1, removelast FMT_summary); (AddrA.d_dsl____str__2, [122; 108; 105; 98]);
    (AddrA.d_dsl____str__3, removelast FMT_expect_short); (AddrA.d_dsl____str__4, removelast FMT_allocs);
    (AddrA.d_dsl____str__5, removelast FMT_expect_digest_short); (AddrA.d_dsl____str__6, removelast FMT_expect_digest);
    (AddrA.d_dsl____str__7, [112; 97; 115; 115]); (AddrA.d_dsl____str__8, [70; 65; 73; 76]);
    (AddrA.d_dsl____str__9, removelast FMT_expect_count_short); (AddrA.d_dsl____str__10, removelast FMT_expect_count_unknown);
    (AddrA.d_dsl____str__11, removelast FMT_expect_count); (AddrA.d_dsl____str__12, removelast FMT_expect_last_short);
    (AddrA.d_dsl____str__13, removelast FMT_expect_last_unknown); (AddrA.d_dsl____str__14, removelast FMT_expect_last);
    (AddrA.d_dsl____str__15, removelast FMT_expect_live_short); (AddrA.d_dsl____str__16, removelast FMT_expect_live_range);
    (AddrA.d_dsl____str__17, removelast FMT_expect_live); (AddrA.d_dsl____str__18, removelast FMT_expect_slot_short);
    (AddrA.d___str__19, removelast FMT_expect_slot_range); (AddrA.d___str__20, removelast FMT_expect_slot);
    (AddrA.d___str__21, removelast FMT_expect_obj_short); (AddrA.d___str__22, removelast FMT_expect_obj_range);
    (AddrA.d___str__23, removelast FMT_expect_obj_dead); (AddrA.d___str__24, removelast FMT_expect_obj_kind);
    (AddrA.d___str__25, removelast FMT_expect_obj_unsupported); (AddrA.d___str__26, removelast FMT_expect_obj);
    (AddrA.d___str__27, [32; 116; 114; 117; 110; 99]); (AddrA.d___str__28, []);
    (AddrA.d___str__29, removelast FMT_expect_alloc_short); (AddrA.d___str__30, removelast FMT_expect_alloc);
    (AddrA.d___str__31, removelast FMT_expect_unknown); (AddrA.d___str__32, removelast FMT_snap_digest);
    (AddrA.d___str__33, removelast FMT_snap_slot_noser); (AddrA.d___str__34, removelast FMT_snap_slot);
    (AddrA.d___str__35, removelast FMT_expect_unreached);
    (* r2: the arms' formats and %s strings (dsl_note, dsl_report): dsl.c's .str.36 .. .str.118 *)
    (* r2 op 0 (sites/ops/Op0_r2): "info flags=%08lx cbound=%lu\n" (no crctab field); to align with its format name *)
    (AddrA.d___str__36, [105; 110; 102; 111; 32; 102; 108; 97; 103; 115; 61; 37; 48; 56; 108; 120; 32; 99; 98; 111; 117; 110; 100; 61; 37; 108; 117; 10]);
    (AddrA.d___str__37, removelast ZW_version);
    (* r2 op 0 makes no zError report: the 11-15 "  zerror" string is not in the r2 pin (row dropped) *)
    (AddrA.d___str__38, removelast ZF_compress_lvl);
    (AddrA.d___str__39, removelast ZW_out);
    (AddrA.d___str__40, removelast ZF_rc);
    (AddrA.d___str__41, removelast ZF_uncompress_two);
    (AddrA.d___str__42, [49; 46; 52]);   (* zlib 1.4 (      ,           ): ZLIB_VERSION is "1.4" in the 1.4 image
                                            ([a1115]: 31 2e 34 00); 1.3.1 had "1.3.1" = [49; 46; 51; 46; 49] *)
    (AddrA.d___str__43, removelast ZF_def_new_lvl);
    (AddrA.d___str__44, removelast ZF_def_params_lvl);
    (AddrA.d___str__45, removelast ZF_def_tune_g);
    (AddrA.d___str__46, removelast ZF_def_setdict_n);
    (AddrA.d___str__47, removelast ZF_def_getdict_rc);
    (AddrA.d___str__48, removelast ZW_dict);
    (AddrA.d___str__49, removelast ZF_def_header_wb);
    (AddrA.d___str__50, removelast ZF_def_prime_bits);
    (AddrA.d___str__51, removelast ZF_def_push_wb);
    (AddrA.d___str__52, removelast ZF_def_query_wb);
    (AddrA.d___str__53, removelast ZF_def_copy_rc);
    (* r2 op 13 (sites/ops/Op13_r2): "def_reset rc=%d adler=%08lx\n"; to align with its format name *)
    (AddrA.d___str__54, [100; 101; 102; 95; 114; 101; 115; 101; 116; 32; 114; 99; 61; 37; 100; 32; 97; 100; 108; 101; 114; 61; 37; 48; 56; 108; 120; 10]);
    (AddrA.d___str__55, removelast ZF_inf_new_wb);
    (AddrA.d___str__56, removelast ZF_inf_reset_which);
    (AddrA.d___str__57, removelast ZF_inf_setdict_n);
    (AddrA.d___str__58, removelast ZF_inf_getdict_rc);
    (AddrA.d___str__59, removelast ZF_inf_header_wb);
    (AddrA.d___str__60, removelast ZF_inf_prime_bits);
    (AddrA.d___str__62, removelast ZF_inf_push_wb);
    (AddrA.d___str__63, [104; 100; 114]);
    (* r2 op 21 (sites/ops/Op21_r2): "inf_query mark=%ld\n"; to align with its format name *)
    (AddrA.d___str__64, [105; 110; 102; 95; 113; 117; 101; 114; 121; 32; 109; 97; 114; 107; 61; 37; 108; 100; 10]);
    (* r2 op 22 (sites/ops/Op22_r2): "inf_sync in=%lu rc=%d left=%lu tin=%lu\n"; to align with its format name *)
    (AddrA.d___str__65, [105; 110; 102; 95; 115; 121; 110; 99; 32; 105; 110; 61; 37; 108; 117; 32; 114; 99; 61; 37; 100; 32; 108; 101; 102; 116; 61; 37; 108; 117; 32; 116; 105; 110; 61; 37; 108; 117; 10]);
    (AddrA.d___str__66, removelast ZF_inf_copy_rc);
    (AddrA.d___str__67, removelast ZF_inf_back_init_wb);
    (AddrA.d___str__68, removelast ZF_inf_back_wb);
    (AddrA.d___str__69, removelast ZF_outn);
    (AddrA.d___str__70, removelast ZF_end_kind);
    (AddrA.d___str__71, [100; 101; 102]);
    (AddrA.d___str__72, [105; 110; 102]);
    (AddrA.d___str__73, removelast ZF_checksum_n);
    (AddrA.d___str__74, removelast ZF_adler_z);
    (AddrA.d___str__75, removelast ZF_crc_z);
    (AddrA.d___str__76, removelast ZF_mutate_kind);
    (AddrA.d___str__77, [122; 98; 117; 102]);
    (AddrA.d___str__78, [114; 97; 119]);
    (AddrA.d___str__79, [37; 115; 32; 114; 99; 61; 37; 100; 32; 110; 61; 37; 108; 117; 32; 104; 61; 37; 48; 49; 54; 108; 108; 120; 10]);
    (AddrA.d___str__80, removelast ZW_msg);
    (AddrA.d___str__81, removelast ZF_msg_none);
    (AddrA.d___str__82, removelast ZF_want_def_lvl);
    (AddrA.d___str__93, [100; 101; 102; 95; 112; 117; 115; 104]);
    (AddrA.d___str__103, [105; 110; 102; 95; 112; 117; 115; 104]);
    (AddrA.d___str__112, removelast ZF_tin);
    (AddrA.d___str__113, removelast ZF_want_inf_wb);
    (AddrA.d___str__114, removelast ZF_done);
    (AddrA.d___str__115, removelast ZW_hdr_extra);
    (AddrA.d___str__116, removelast ZW_hdr_name);
    (AddrA.d___str__117, removelast ZW_hdr_comm);
    (AddrA.a_printf_core_3, [45; 43; 32; 32; 32; 48; 88; 48; 120]) ].   (* musl's printf prefix (CalleeSnp6a.A6A_PFX) *)

(** the memory facts *)
Definition penvA_m (m : mem) : Prop :=
  ashenv m /\ (exists canary, ssp_cells m canary) /\ rclean m RBstdout
  /\ Forall (fun p => astr_memA m (fst p) (snd p)) A_SPINE_STRS.

(** the footprint facts: stdout's buffer window and every string's 64-aligned shadow window *)
Definition penvA_rng (RNG : footprint) : Prop :=
  rrng RNG RBstdout /\ Forall (fun p => CalleeF6a.win_shad_rng RNG (fst p) (zlength (snd p) + 1)) A_SPINE_STRS.

Definition penvA (RNG : footprint) (m : mem) : Prop := penvA_m m /\ penvA_rng RNG.
