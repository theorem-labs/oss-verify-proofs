(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: the names that the walks for any image use, with the section variable segs in
   place of the ASan image asegs, one module per source file, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AKit.v (lines 73-74, 77-96: land_ones_l,
   sel_mask_true, bytes_at_read8, bytes_at_agree), into the module ZAKit;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AKitQ.v (lines 29-42, 60-70, 90-115:
   rw_C1x4_to_C4, rw_C4_to_C1x4, stk_cb, stk_of_cb, u64arr_snoc, u64arr_nil, u64arr_one), into the module ZAKitQ;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/MonadF.v (lines 113-114, 119-120,
   127-128, 134-135, 171-177, 207-221, 249: M, implAM, implAM_ret, implAM_unr, implAM_evt, implAM_from_evt,
   implAM_sysk), into the module SymMonadF, with implAM renamed implAMg and segs as its first argument, at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; and copied from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AKit2.v (lines 34-36, 38-53 at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67: snapshot, xport and carry, which that file keeps), into the module
   WalkLtac, with the image read from the goal and from the type of the wmono hypothesis in place of asegs; lia's entry
   points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof
   using lines that clear unused section variables on 16 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the instance of the class p2env for the builds with shadow memory, and its 2
   comments, are new; the proofs of its two laws follow implAM_ret and implAM_unr of the module SymMonadF of
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/KitCore.v, sha256
   da58d857c41d27c1a32c88fadfb7aed240173427753b857ac7c77faf189ab57f. *)
(* Modified by Theorem Labs, 2026-12: comments that gave a merged file's path give its new place. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/zshared/PrintfCoreAsanEnv.v,
   SHA-256 84e09eb0b28c30d5126cd6df377cfca5bca6b94592bcd78ab7fc8421d123d605; offsets and lengths of one binary became
   fields of the record, or went to the build's own file; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/PrintfCoreAsanEnv.v, SHA-256
   98e6b5ee7fbc28fc0f1820840e5548233a13f173218f2bf508ec4a5971054fa8; with the module paths of this target. *)
(** What the ASan and the ASan+UBSan build give the shared walks of printf_core (modules PrintfCoreWalk1..5). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac ITree Nodes
  MemAnd3More.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes MemAnd3More.Exec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require StdioAnd5More.
Import StdioAnd5More.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF
  Shadow
  ITreeA.
Import StepFAndExecF.ExecF Shadow ITreeA.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require printf_core_c.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require PrintfCoreKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require PrintfCoreKit_general.
Open Scope Z_scope.
(** The record of the shared walks of printf_core for a build with shadow memory: the monadic goal of the ASan models,
    the facts on the shadow bytes of a region, the lowest stack bound and the address between the constant strings and
    the writable data. *)
Definition asan_env (segs : list Segment) (split : Z) (St : Type) : PrintfCoreKit_general.PCore_3.p2env segs St.
Proof.
  refine {|
    PrintfCoreKit_general.PCore_3.p2_implAM := fun (A : Type) RNG (c : StdioAnd5More.Monad.M St A) s Q ms =>
      printf_core_c.S_PRO.implAM segs RNG c s Q ms;
    PrintfCoreKit_general.PCore_3.p2_rclean := printf_core_c.S_PRO.rclean segs;
    PrintfCoreKit_general.PCore_3.p2_shclean := printf_core_c.S_PRO.shclean segs;
    PrintfCoreKit_general.PCore_3.p2_khi := KHIGH;
    PrintfCoreKit_general.PCore_3.p2_split := split |}.
  - intros A RNG a s Q ms H. unfold printf_core_c.S_PRO.implAM. apply implF_ret_ok. cbn.
    eapply evtF_mono; [exact H|]. intros; split; auto.
  - intros A RNG s Q ms. unfold printf_core_c.S_PRO.implAM. apply implF_ret_unr.
Defined.
