(* Machine-generated data computed from the task's compiled program image. *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem SysStep Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_fmts Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require Import StdioFiles Stdio_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import Shadow ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

 
Definition astr_memA (m : mem) (a : Z) (s : list Z) : Prop :=
  bytes_at psegs m a (zb s ++ [Z_to_bv 8 0]) /\ Forall (fun c => 0 < c < 256) s
  /\ 65536 <= a /\ a + zlength s + 8 <= AddrA.f__start    
  /\ unpoisoned m a (a + zlength s + 1) /\ Callee6a.asan_win m a (zlength s + 1).

 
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
     
     
    (AddrA.d___str__36, [105; 110; 102; 111; 32; 102; 108; 97; 103; 115; 61; 37; 48; 56; 108; 120; 32; 99; 98; 111; 117; 110; 100; 61; 37; 108; 117; 10]);
    (AddrA.d___str__37, removelast ZW_version);
     
    (AddrA.d___str__38, removelast ZF_compress_lvl);
    (AddrA.d___str__39, removelast ZW_out);
    (AddrA.d___str__40, removelast ZF_rc);
    (AddrA.d___str__41, removelast ZF_uncompress_two);
    (AddrA.d___str__42, [49; 46; 52]);   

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
     
    (AddrA.d___str__54, [100; 101; 102; 95; 114; 101; 115; 101; 116; 32; 114; 99; 61; 37; 100; 32; 97; 100; 108; 101; 114; 61; 37; 48; 56; 108; 120; 10]);
    (AddrA.d___str__55, removelast ZF_inf_new_wb);
    (AddrA.d___str__56, removelast ZF_inf_reset_which);
    (AddrA.d___str__57, removelast ZF_inf_setdict_n);
    (AddrA.d___str__58, removelast ZF_inf_getdict_rc);
    (AddrA.d___str__59, removelast ZF_inf_header_wb);
    (AddrA.d___str__60, removelast ZF_inf_prime_bits);
    (AddrA.d___str__62, removelast ZF_inf_push_wb);
    (AddrA.d___str__63, [104; 100; 114]);
     
    (AddrA.d___str__64, [105; 110; 102; 95; 113; 117; 101; 114; 121; 32; 109; 97; 114; 107; 61; 37; 108; 100; 10]);
     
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
    (AddrA.a_printf_core_3, [45; 43; 32; 32; 32; 48; 88; 48; 120]) ].    

 
Definition penvA_m (m : mem) : Prop :=
  ashenv m /\ (exists canary, ssp_cells m canary) /\ rclean m RBstdout
  /\ Forall (fun p => astr_memA m (fst p) (snd p)) A_SPINE_STRS.

 
Definition penvA_rng (RNG : footprint) : Prop :=
  rrng RNG RBstdout /\ Forall (fun p => CalleeF6a.win_shad_rng RNG (fst p) (zlength (snd p) + 1)) A_SPINE_STRS.

Definition penvA (RNG : footprint) (m : mem) : Prop := penvA_m m /\ penvA_rng RNG.
