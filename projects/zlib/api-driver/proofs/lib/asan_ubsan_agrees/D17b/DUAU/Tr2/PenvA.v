(*                        (api r2         , ASAN+UBSAN pin                     , lps         ):                      ,                
   11-15 ASan+UBSan text D17b/Both/DslSpec/PenvA.v (            unreplayed edition, md5                                 ) by                    e1: module paths
   only (D17b/Both -> D17b/DUAU/Tr2, AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USpFrame, USpInv -> DU/Tr2/PSpFrame, PSpInv). Image values: see
   the RETARGET notes below this header (none yet = the 11-15 values). *)
(* RETARGET r1 (             for            ,           , group STDIO;            's word        for the entry changes).
   Image values: astr_memA's bound, the start of .text -> AddrAU.sec_text_lo (11-15 sec_text_lo = f__start =        ;
   AU sec_text_lo = f__start); musl's printf prefix "-+   0X0x" (no symbol) -> (addr! (AddrAU.sec_rodata_lo + 0x8e8)), found
   by content in the AU unstripped pin's .rodata (one occurrence).
   A_SPINE_STRS, checked entry by entry against the AU pin's bytes (                                   the NUL-terminated
   bytes at each AddrAU name equal the entry's list; AddrAU's .str sizes include ASan's redzone, so size >= len + 1):
   - unchanged (85 entries' bytes equal as they stand or after the renames below): d_dsl____str__1 .. 18, d___str__19 .. 34,
     36, 38;
   - RENAMED by content (r2 has no "  zerror" string, so every dsl.c .str after .str.38 is numbered one lower; text unchanged):
     40..55 -> 39..54 (ZF_compress_lvl .. ZF_def_copy_rc), 57..62 -> 56..61 (ZF_inf_new_wb .. ZF_inf_prime_bits),
     64 -> 63 (ZF_inf_push_wb), 65 -> 64 ("hdr"), 68..84 -> 67..83 (ZF_inf_copy_rc .. ZF_want_def_lvl), 95 -> 94 ("def_push"),
     105 -> 104 ("inf_push"), 114..119 -> 113..118 (ZF_tin .. ZW_hdr_comm);
   - DROPPED: (d___str__39, ZW_zerror): r2 does not call zError and reports no "  zerror" (api-driver.dsl.c fa6ddf48
     l.777-784; sites/ops/Op0_r2.v);
   - NEW TEXT (r2 changed the format; written as explicit byte lists, see below):
     d___str__37 "info flags=%08lx cbound=%lu" + LF (dsl.c l.783; Op0_r2.v; was ZF_info_flags with " crctab=%016llx"),
     d___str__55 "def_reset rc=%d adler=%08lx" + LF (dsl.c l.1190; Op13_r2.v; was ZF_def_reset_full with "full=%d "),
     d___str__65 "inf_query mark=%ld" + LF (dsl.c l.1395; Op21_r2.v; was ZF_inf_query_mark with codes / syncpt / val / und),
     d___str__66 "inf_sync in=%lu rc=%d left=%lu tin=%lu" + LF (dsl.c l.1413; Op22_r2.v; was ZF_inf_sync_in with " syncpt=%d").
     Byte lists, not str "..." ++ [10]: a string literal has no interpretation in this file's import context (no String
     import; checked by              src/au_strtest.v); each list equals str "<text>" ++ [10] and the AU bytes (au_strtest2 /
                   ).
   - Completeness: the AU pin's code references exactly 89 dsl.c .str symbols (                                 over the whole
     disassembly): target_run 83 (           's                ), dsl_report .str.80, note_msg .str.81 / .82, note_counters
     .str.113, want_def .str.43 / .83, want_inf .str.43 / .114, dsl_take .str.28. All 89 are in this table; none is missing. *)
(* b6 DRAFT, UNBUILT: both twin of                 (template md5         ); made by                         *)
(* reloc14 2d8758d8b39a63af30198dd31d3d7191 *)
(*        (statement only,           ;                   item 3,                  item 2): the runtime facts the spine's
   snprintf / vsnprintf / fwrite calls read (D6A/CalleeSnp6a, D6A/CalleeFw6a), set before target_run and written by no
   spine fragment: ASan's runtime cells (ashenv), the stack protector's cells, stdout's clean buffer region, and every
   string S0 / U0 / VOP hand to snprintf and dsl_vnote (dsl.c's .str.1 .. .str.35, without their NUL).
   - penvA_m: the memory facts alone (for invariants without a footprint argument, e.g. DUA/Sp/ASpInv.BaseA);
   - penvA RNG m: with the footprint facts (CalleeSnp6a.astr_ok's win_shad_rng, CalleeFw6a's rrng RBstdout).
   Each address is the dsl.c .str symbol whose bytes are that string followed by NUL in the s16 ASan ELF's .rodata
   (                         , read-only); .str.28 (       ) is the "" snap_slot's %s takes.
   r2 (      , mmap-port       ): the last entry is musl's printf prefix "-+   0X0x" at         (CalleeSnp6a.A6A_PFX),
   which printf_core copies its sign / 0x prefix from through ASan's memcpy; its entry gives CalleeSnp6a.pfx_ok;
   and every other dsl.c string (.str.36 .. .str.118: the formats and %s strings the arms hand to dsl_note and
   dsl_report, Common/PrintfL/Printf_zfmts's ZF_ / ZW_ where one has those bytes), for the arms' note site
   (DUA/Sp/A_nsiteS). Every AddrA row is checked against the ELF's bytes by       's       P_penv2. *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Mem SysStep Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_fmts Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import Stdio_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** CalleeSnp6a.astr_ok without its footprint conjunct: the string lies in the image's read-only part, from the image's
    first byte AddrAU.img_lo up to the start of .text AddrAU.sec_text_lo (11-15: CalleeSnp6a.A6A_RO_HI, the start of
    .text of that image).     (                             ): the lower bound was the decimal 65536, which is the
    image's first byte; it now reads AddrAU.img_lo (the same term: img_lo is a parsing-only notation for that value). *)
Definition astr_memA (m : mem) (a : Z) (s : list Z) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.F_fmt_fp_lib.zb s ++ [Z_to_bv 8 0]) /\ Forall (fun c => 0 < c < 256) s
  /\ AddrAU.img_lo <= a /\ a + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength s + 8 <= AddrAU.sec_text_lo
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.unpoisoned m a (a + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength s + 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m a (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength s + 1).

(** the strings the spine hands to snprintf and dsl_vnote: (address, bytes without the NUL) *)
Definition A_SPINE_STRS : list (Z * list Z) :=
  [ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl____str__1, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_summary); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl____str__2, [122; 108; 105; 98]);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl____str__3, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_short); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl____str__4, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_allocs);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl____str__5, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_digest_short); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl____str__6, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_digest);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl____str__7, [112; 97; 115; 115]); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl____str__8, [70; 65; 73; 76]);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl____str__9, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_count_short); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl____str__10, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_count_unknown);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl____str__11, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_count); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl____str__12, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_last_short);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl____str__13, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_last_unknown); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl____str__14, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_last);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl____str__15, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_live_short); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl____str__16, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_live_range);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl____str__17, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_live); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl____str__18, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_slot_short);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__19, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_slot_range); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__20, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_slot);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__21, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_obj_short); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__22, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_obj_range);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__23, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_obj_dead); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__24, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_obj_kind);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__25, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_obj_unsupported); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__26, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_obj);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__27, [32; 116; 114; 117; 110; 99]); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__28, []);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__29, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_alloc_short); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__30, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_alloc);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__31, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_unknown); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__32, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_snap_digest);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__33, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_snap_slot_noser); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__34, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_snap_slot);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__36, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_unreached);
    (* r2: the arms' formats and %s strings (dsl_note, dsl_report): dsl.c's .str.36 .. .str.118 *)
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__37, [105; 110; 102; 111; 32; 102; 108; 97; 103; 115; 61; 37; 48; 56; 108; 120; 32; 99; 98; 111; 117; 110; 100; 61; 37; 108; 117; 10]);   (* r2: info flags=%08lx cbound=%lu + LF (dsl.c l.783, Op0_r2) *)
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__38, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZW_version);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__39, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_compress_lvl);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__40, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZW_out);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__41, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_rc);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__42, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_uncompress_two);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__43, [49; 46; 52]);   (* zlib 1.4 (      ,           ): ZLIB_VERSION is "1.4" in the 1.4 image
                                            (       : 31 2e 34 00); 1.3.1 had "1.3.1" = [49; 46; 51; 46; 49] *)
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__44, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_def_new_lvl);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__45, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_def_params_lvl);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__46, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_def_tune_g);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__47, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_def_setdict_n);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__48, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_def_getdict_rc);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__49, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZW_dict);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__50, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_def_header_wb);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__51, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_def_prime_bits);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__52, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_def_push_wb);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__53, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_def_query_wb);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__54, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_def_copy_rc);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__55, [100; 101; 102; 95; 114; 101; 115; 101; 116; 32; 114; 99; 61; 37; 100; 32; 97; 100; 108; 101; 114; 61; 37; 48; 56; 108; 120; 10]);   (* r2: def_reset rc=%d adler=%08lx + LF (dsl.c l.1190, Op13_r2) *)
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__56, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_inf_new_wb);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__57, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_inf_reset_which);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__58, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_inf_setdict_n);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__59, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_inf_getdict_rc);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__60, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_inf_header_wb);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__61, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_inf_prime_bits);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__63, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_inf_push_wb);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__64, [104; 100; 114]);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__65, [105; 110; 102; 95; 113; 117; 101; 114; 121; 32; 109; 97; 114; 107; 61; 37; 108; 100; 10]);   (* r2: inf_query mark=%ld + LF (dsl.c l.1395, Op21_r2) *)
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__66, [105; 110; 102; 95; 115; 121; 110; 99; 32; 105; 110; 61; 37; 108; 117; 32; 114; 99; 61; 37; 100; 32; 108; 101; 102; 116; 61; 37; 108; 117; 32; 116; 105; 110; 61; 37; 108; 117; 10]);   (* r2: inf_sync in=%lu rc=%d left=%lu tin=%lu + LF (dsl.c l.1413, Op22_r2) *)
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__67, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_inf_copy_rc);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__68, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_inf_back_init_wb);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__69, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_inf_back_wb);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__70, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_outn);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__71, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_end_kind);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__72, [100; 101; 102]);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__73, [105; 110; 102]);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__74, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_checksum_n);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__75, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_adler_z);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__76, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_crc_z);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__77, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_mutate_kind);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__78, [122; 98; 117; 102]);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__79, [114; 97; 119]);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__80, [37; 115; 32; 114; 99; 61; 37; 100; 32; 110; 61; 37; 108; 117; 32; 104; 61; 37; 48; 49; 54; 108; 108; 120; 10]);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__81, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZW_msg);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__82, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_msg_none);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__83, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_want_def_lvl);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__94, [100; 101; 102; 95; 112; 117; 115; 104]);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__104, [105; 110; 102; 95; 112; 117; 115; 104]);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__113, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_tin);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__114, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_want_inf_wb);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__115, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_done);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__116, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZW_hdr_extra);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__117, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZW_hdr_name);
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__118, removelast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZW_hdr_comm);
    ((addr! (AddrAU.sec_rodata_lo + 0x8e8)), [45; 43; 32; 32; 32; 48; 88; 48; 120]) ].

(** the memory facts *)
Definition penvA_m (m : mem) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.ashenv m /\ (exists canary, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.StdioFiles.ssp_cells m canary) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.rclean m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.RBstdout
  /\ Forall (fun p => astr_memA m (fst p) (snd p)) A_SPINE_STRS.

(** the footprint facts: stdout's buffer window and every string's 64-aligned shadow window *)
Definition penvA_rng (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.rrng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.RBstdout /\ Forall (fun p => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG (fst p) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (snd p) + 1)) A_SPINE_STRS.

Definition penvA (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) : Prop := penvA_m m /\ penvA_rng RNG.
