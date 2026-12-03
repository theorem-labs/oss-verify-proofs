(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                           md5                                  *)
(*                    (          s1; unit-d's hdr17 list row 15): NEW. The B form of A's W5AD/AI/Zg_infl_hdr_okA
   (73b91a2a): hdr_arms_okA, the 12-way conjunction of the header arms the B inflate loop leaves open, in A's order
   (HEAD's gzip branch; the gzip header arms FLAGS .. HCRC and BAD at PATGz; the header window 0's HEAD and BAD at
   PATG0), over W5BR.AI.Zg_infl_defsLA at RT-both.
   FINAL edition (3): every conjunct closes by exact from the packaged header texts, as A's text closes it:
   HEAD's gzip branch and the window-0 HEAD (       's rows 11 / 12), FLAGS / TIME (mine, rows 10 / 9), OS / EXLEN
   (            's rows 8 / 7), EXTRA / NAME / COMMENT / HCRC (unit-d's rows 6 / 5 / 4 / 3), BAD (mine, row 14).
   Only RT / AF are Section premises, as in A. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_headA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_defsLA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface InflateState InflateArms Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_headgzA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_flagsA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_timeA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_osA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_exlenA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_extraA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_nameA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_commentA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_hcrcA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_badA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_head0A.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Section HDR.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma hdr_arms_okA :
  headA_gz_stmt RT
  /\ (forall fl, arm_stmtzA RT fl FLAGS PC_FLAGS arm_FLAGS)
  /\ (forall fl, arm_stmtzA RT fl TIME PC_TIME arm_TIME)
  /\ (forall fl, arm_stmtzA RT fl OS PC_OS arm_OS)
  /\ (forall fl, arm_stmtzA RT fl EXLEN PC_EXLEN arm_EXLEN)
  /\ (forall fl, arm_stmtzA RT fl EXTRA PC_EXTRA arm_EXTRA)
  /\ (forall fl, arm_stmtzA RT fl NAME PC_NAME arm_NAME)
  /\ (forall fl, arm_stmtzA RT fl COMMENT PC_COMMENT arm_COMMENT)
  /\ (forall fl, arm_stmtzA RT fl HCRC PC_HCRC arm_HCRC)
  /\ (forall fl, arm_stmtzA RT fl BAD PC_BAD arm_BAD)
  /\ (forall fl, arm_stmt0A RT fl HEAD PC_HEAD (arm_HEAD ivar_ref))
  /\ (forall fl, arm_stmt0A RT fl BAD PC_BAD arm_BAD).
Proof using RT AF.
  split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_headgzA.headA_gz RT AF)|].
  split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_flagsA.arm_FLAGS_okzA RT AF)|].
  split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_timeA.arm_TIME_okzA RT AF)|].
  split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_osA.arm_OS_okzB RT AF)|].
  split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_exlenA.arm_EXLEN_okzB RT AF)|].
  split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_extraA.arm_EXTRA_okzA RT AF)|].
  split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_nameA.arm_NAME_okzA RT AF)|].
  split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_commentA.arm_COMMENT_okzA RT AF)|].
  split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_hcrcA.arm_HCRC_okzA RT AF)|].
  split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_badA.arm_BAD_okzA RT)|].   (* the BAD arms do not use AF *)
  split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_head0A.arm_HEAD_ok0A RT AF)|].
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_badA.arm_BAD_ok0A RT).
Qed.
End HDR.
