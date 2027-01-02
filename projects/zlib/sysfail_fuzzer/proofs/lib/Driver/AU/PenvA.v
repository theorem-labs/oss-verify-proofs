(* Machine-generated data computed from the task's compiled program image. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Image.
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem SysStep Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_fmts Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import StdioFiles. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import Stdio_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import Shadow ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Definition astr_memA (m : mem) (a : Z) (s : list Z) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m a (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb s ++ [Z_to_bv 8 0]) /\ Forall (fun c => 0 < c < 256) s
  /\ AddrAUS.img_lo <= a /\ a + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength s + 8 <= AddrAUS.sec_text_lo
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.unpoisoned m a (a + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength s + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m a (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength s + 1).

Definition A_SPINE_STRS : list (Z * list Z) :=
  [ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl____str__1, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_summary); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl____str__2, [122; 108; 105; 98; 45; 115; 121; 115; 102; 97; 105; 108]);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl____str__3, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_expect_short); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl____str__4, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_allocs);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl____str__5, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_expect_digest_short); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl____str__6, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_expect_digest);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl____str__7, [112; 97; 115; 115]); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl____str__8, [70; 65; 73; 76]);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl____str__9, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_expect_count_short); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl____str__10, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_expect_count_unknown);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl____str__11, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_expect_count); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl____str__12, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_expect_last_short);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl____str__13, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_expect_last_unknown); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl____str__14, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_expect_last);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl____str__15, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_expect_live_short); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl____str__16, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_expect_live_range);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl____str__17, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_expect_live); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl____str__18, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_expect_slot_short);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__19, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_expect_slot_range); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__20, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_expect_slot);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__21, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_expect_obj_short); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__22, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_expect_obj_range);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__23, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_expect_obj_dead); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__24, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_expect_obj_kind);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__25, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_expect_obj_unsupported); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__26, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_expect_obj);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__27, [32; 116; 114; 117; 110; 99]); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__28, []);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__29, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_expect_alloc_short); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__30, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_expect_alloc);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__31, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_expect_unknown); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__32, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_snap_digest);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__33, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_snap_slot_noser); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__34, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_snap_slot);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__36, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_expect_unreached);

    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__38, [105; 110; 102; 111; 32; 102; 108; 97; 103; 115; 61; 37; 48; 56; 108; 120; 32; 99; 98; 111; 117; 110; 100; 61; 37; 108; 117; 10]);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__39, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZW_version);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__40, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_compress_lvl);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__41, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZW_out);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__42, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_rc);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__43, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_uncompress_two);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__44, [49; 46; 52]);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__45, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_def_new_lvl);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__46, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_def_params_lvl);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__47, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_def_tune_g);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__48, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_def_setdict_n);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__49, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_def_getdict_rc);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__50, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZW_dict);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__51, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_def_header_wb);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__52, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_def_prime_bits);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__53, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_def_push_wb);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__54, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_def_query_wb);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__55, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_def_copy_rc);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__56, [100; 101; 102; 95; 114; 101; 115; 101; 116; 32; 114; 99; 61; 37; 100; 32; 97; 100; 108; 101; 114; 61; 37; 48; 56; 108; 120; 10]);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__57, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_inf_new_wb);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__58, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_inf_reset_which);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__59, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_inf_setdict_n);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__60, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_inf_getdict_rc);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__61, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_inf_header_wb);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__62, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_inf_prime_bits);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__64, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_inf_push_wb);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__65, [104; 100; 114]);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__66, [105; 110; 102; 95; 113; 117; 101; 114; 121; 32; 109; 97; 114; 107; 61; 37; 108; 100; 10]);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__67, [105; 110; 102; 95; 115; 121; 110; 99; 32; 105; 110; 61; 37; 108; 117; 32; 114; 99; 61; 37; 100; 32; 108; 101; 102; 116; 61; 37; 108; 117; 32; 116; 105; 110; 61; 37; 108; 117; 10]);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__68, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_inf_copy_rc);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__69, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_inf_back_init_wb);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__70, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_inf_back_wb);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__71, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_outn);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__72, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_end_kind);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__73, [100; 101; 102]);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__74, [105; 110; 102]);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__75, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_checksum_n);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__76, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_adler_z);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__77, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_crc_z);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__78, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_mutate_kind);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__79, [122; 98; 117; 102]);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__80, [114; 97; 119]);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__184, [37; 115; 32; 114; 99; 61; 37; 100; 32; 110; 61; 37; 108; 117; 32; 104; 61; 37; 48; 49; 54; 108; 108; 120; 10]);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__123, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZW_msg);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__185, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_msg_none);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__186, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_want_def_lvl);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__135, [100; 101; 102; 95; 112; 117; 115; 104]);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__145, [105; 110; 102; 95; 112; 117; 115; 104]);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__187, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_tin);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__188, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_want_inf_wb);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__189, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_done);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__190, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZW_hdr_extra);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__191, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZW_hdr_name);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__192, removelast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZW_hdr_comm);
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.a_printf_core_3, [45; 43; 32; 32; 32; 48; 88; 48; 120]) ].

Definition penvA_m (m : mem) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.ashenv m /\ (exists canary, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.StdioFiles.ssp_cells m canary) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.rclean m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout
  /\ Forall (fun p => astr_memA m (fst p) (snd p)) A_SPINE_STRS.

Definition penvA_rng (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.rrng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout /\ Forall (fun p => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG (fst p) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength (snd p) + 1)) A_SPINE_STRS.

Definition penvA (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (m : mem) : Prop := penvA_m m /\ penvA_rng RNG.



Definition spine_row_img_ok (q : Z * list Z) : bool :=
  match OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Image.image_bytes OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS (fst q) (S (length (snd q))) with
  | Some bs => Nat.eqb (length bs) (S (length (snd q)))
               && forallb (fun p : byte * Z => Z.eqb (bv_unsigned (fst p)) (snd p)) (combine bs (snd q ++ (0%Z :: nil)))
  | None => false
  end.
Definition spine_row_static_ok (q : Z * list Z) : bool :=
  forallb (fun c : Z => Z.ltb 0 c && Z.ltb c 256) (snd q)
  && Z.leb AddrAUS.img_lo (fst q)
  && Z.leb (fst q + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength (snd q) + 8) AddrAUS.sec_text_lo.
Example A_SPINE_STRS_img_ok : forallb spine_row_img_ok A_SPINE_STRS = true.
Proof. vm_compute. reflexivity. Qed.
Example A_SPINE_STRS_static_ok : forallb spine_row_static_ok A_SPINE_STRS = true.
Proof. vm_compute. reflexivity. Qed.
Example A_SPINE_STRS_rows : length A_SPINE_STRS = 90%nat.
Proof. vm_compute. reflexivity. Qed.



Definition astr_imgA (m : mem) (a : Z) (s : list Z) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m a (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb s ++ [Z_to_bv 8 0]) /\ Forall (fun c => 0 < c < 256) s
  /\ AddrAUS.img_lo <= a /\ a + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength s + 8 <= AddrAUS.sec_text_lo.
Lemma astr_memA_imgA : forall (m : mem) (a : Z) (s : list Z), astr_memA m a s -> astr_imgA m a s.
Proof.
  intros m a s H. unfold astr_memA in H. destruct H as (H1 & H2 & H3 & H4 & _).
  unfold astr_imgA. exact (conj H1 (conj H2 (conj H3 H4))).
Qed.
Definition spine_row_ro_ok (q : Z * list Z) : bool :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Image.ro_bytes_b OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS (fst q) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb (snd q) ++ [Z_to_bv 8 0])
  && Z.leb 0 (fst q)
  && Z.leb (fst q + Z.of_nat (length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb (snd q) ++ [Z_to_bv 8 0]))) (2^64).
Example A_SPINE_STRS_ro_ok : forallb spine_row_ro_ok A_SPINE_STRS = true.
Proof. vm_compute. reflexivity. Qed.
Lemma A_SPINE_STRS_imgA : forall m : mem, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ->
  Forall (fun p => astr_imgA m (fst p) (snd p)) A_SPINE_STRS.
Proof.
  intros m Hinv. apply Forall_forall. intros p Hp.
  pose proof (proj1 (forallb_forall _ _) A_SPINE_STRS_ro_ok p Hp) as H1.
  pose proof (proj1 (forallb_forall _ _) A_SPINE_STRS_static_ok p Hp) as H2.
  unfold spine_row_ro_ok in H1. unfold spine_row_static_ok in H2.
  apply andb_prop in H1. destruct H1 as [H1 H1c]. apply andb_prop in H1. destruct H1 as [H1a H1b].
  apply andb_prop in H2. destruct H2 as [H2 H2c]. apply andb_prop in H2. destruct H2 as [H2a H2b].
  apply Z.leb_le in H1b. apply Z.leb_le in H1c. apply Z.leb_le in H2b. apply Z.leb_le in H2c.
  unfold astr_imgA. refine (conj _ (conj _ (conj H2b H2c))).
  - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.ro_bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS); [exact Hinv | exact H1b | exact H1c |].
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Image.ro_bytes_b_sound OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS). exact H1a.
  - apply Forall_forall. intros c Hc. pose proof (proj1 (forallb_forall _ _) H2a c Hc) as H3.
    apply andb_prop in H3. destruct H3 as [H3 H4]. apply Z.ltb_lt in H3. apply Z.ltb_lt in H4. split; assumption.
Qed.
 
Example spine_old_row1_fails : spine_row_img_ok (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl____str__2, [122; 108; 105; 98]%Z) = false.
Proof. vm_compute. reflexivity. Qed.
Example spine_old_row1_ro_fails : spine_row_ro_ok (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl____str__2, [122; 108; 105; 98]%Z) = false.
Proof. vm_compute. reflexivity. Qed.
Example spine_old_row89_fails : spine_row_img_ok ((addr! (AddrAUS.sec_rodata_lo + 0x8e8)), [45; 43; 32; 32; 32; 48; 88; 48; 120]%Z) = false.
Proof. vm_compute. reflexivity. Qed.
Example spine_old_row89_ro_fails : spine_row_ro_ok ((addr! (AddrAUS.sec_rodata_lo + 0x8e8)), [45; 43; 32; 32; 32; 48; 88; 48; 120]%Z) = false.
Proof. vm_compute. reflexivity. Qed.
