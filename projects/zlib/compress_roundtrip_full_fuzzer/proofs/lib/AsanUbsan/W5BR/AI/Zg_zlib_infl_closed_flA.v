(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR twin (       ,           ;           s1 (a)):                    MERGE3 from                                   md5                                 , A_D                                   md5                                 , A_R                                   md5                                  *)
(* mmap-port            r2 (          s6: every header row has a final edition): the B form of A's
   W5AD/AI/Zg_zlib_infl_closed_flA (pkg-w5ad-a6-r2, f1460276) over the FINAL B header texts, where        's
   W5BC.AI.Zg_infl_hdr_okA.hdr_arms_okA closes every conjunct by exact and takes only RT and AF. So HDR is A's line at
   B names, and the 10 named walk hypotheses of r1 (       ,         ) are gone; r1's proof already reduced to this
   form (its apply fallback), so the signatures are r1's at the final edition: loopL_closed_all RT RCV SMVF2.
   The body is pc-inflate's B carry gd/both/t1-out/W5BR/AI/Zg_zlib_infl_closed_flA.v (        ), unchanged below. *)
(*               (          ): W5B/AI/Zg_zlib_infl_closed_flA.v from W5A/AI/Zg_zlib_infl_closed_flA.v, stage md5                                  *)
(* At the test program's allocator. *)
(* pc-inflate            r2 ((B),          ): the CLOSED A region top over        's W5N-tier A tree r9b. The loop is
          's
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_loop_closedA.inf_loopL_closed
            (LINV, every flush 0..6, closed under the runtime contracts). Its
   open header arms stay ONE named hypothesis here, hdr_arms_ok (HEAD's gzip branch, the gzip header arms FLAGS..HCRC
   and BAD at PATGz, and the header window 0's HEAD / BAD at PATG0:        's and             's), until they land.
   The C-form flush top (inflate_closedG_fl over Zg_inflate_top_flA) is not carried: no citer outside this text and
   my        (census            over my views and g-residue's tree). r1 is kept at gd/parked/wb1--W5A__A__Zg_zlib_infl_closed_flA.v.*

   pc-inflate            (route W, the flush layer F) r1 header: the CLOSED A inflate top at every flush 0..6, against
   the frozen statement W5A/A/Zg_infl_iface_flA (        /         region form). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_zriA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_itabA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_t_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zg_adler32_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zg_adler32A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.AI.Zg_updwA3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_a_headA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_defsLA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_loopLA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_loop_closedA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateFast ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zg_infl_iface_flA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.Zg_infl_iface_flA_e3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_ifaceVF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5BR.AI.Zg_inflate_top_rgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5BC.AI.Zg_infl_hdr_okA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
#[local] Existing Instance harness_allocator.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section WithRT.
Variable RT : rt_sig.
Hypothesis RCV : rt_contractsV RT.
(*         resolution (g2): A_R's `Hypothesis RCI : rt_contractsVI RT` is not carried: no proof here uses it (B_D's
   SMVF0 / SMVF2 form, as        's fin2 fit), and no RTCA prover of rt_contractsVI exists *)
Hypothesis MALLOCV : malloc_contractV_gen RT.
Hypothesis SMVF0 :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_ifaceVF.stack_malloc_contractVF RT 0.
Hypothesis SMVF2 :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_ifaceVF.stack_malloc_contractVF RT 2.

(** the open header arms of
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_loop_closedA.inf_loopL_closed, in
  its hypotheses' order *)
Definition hdr_arms_ok : Prop :=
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

Lemma HDR : hdr_arms_ok.
Proof.
  first [ exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_hdr_okA.hdr_arms_okA
    RT (rcv_facts RT RCV))
        | exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_hdr_okA.hdr_arms_okA
          RT) ].
Qed.

(** the A loop at every flush, closed *)
Lemma loopL_closed_all : forall fl, 0 <= fl <= 6 -> loopL_okA RT fl.
Proof.
  destruct HDR as (HGZ & Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & O1 & O2).
  exact (inf_loopL_closed RT RCV SMVF2 HGZ Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8 Z9 O1 O2).
Qed.

(* the REGION top, closed, at any 64-bit totals and P > 0
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BR.AI.Zg_inflate_top_rgA.inflate_cpsG_rgP) *)
Theorem inflate_closedG_rgP : forall R : zrepsA, Zlib_iface.zr_iA R =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_zriA.zr_iA ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BR.AI.Zg_inflate_top_rgA.inflate_cpsG_rgP RT R.
Proof.
  exact
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BR.AI.Zg_inflate_top_rgA.inflate_proofG_rgP RT
    (rcv_facts RT RCV) SMVF0
           (updatewindow_proofG RT (rcv_facts RT RCV) MALLOCV (rcv_asan_memcpy RT RCV)) adler32_gA
           loopL_closed_all).
Qed.

(* the REGION top, closed, against the locked text exactly (next_in = NULL included) *)
Theorem inflate_closedG_rg : forall R : zrepsA, Zlib_iface.zr_iA R =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_zriA.zr_iA ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.Zg_infl_iface_flA_e3.inflate_cpsG_rgR RT R.
Proof.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BR.AI.Zg_inflate_top_rgA.inflate_proofG_rg
    RT (rcv_facts RT RCV) SMVF0
           (updatewindow_proofG RT (rcv_facts RT RCV) MALLOCV (rcv_asan_memcpy RT RCV)) adler32_gA
           loopL_closed_all).
Qed.
End WithRT.
