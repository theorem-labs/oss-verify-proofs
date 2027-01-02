(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                              md5                                  *)
(*                         (layer 2, the n = 0 port at B): A's n = 0 delta on this text (my A clone n6/v4        ->
   pkg-w5ad-a6-r2) merged into the B clone below by                    (BASE / THEIRS the two A clones, A -> B tokens
   normalised by                 ; OURS bx/w5bd/g3's B clone); conflicts resolved as noted in bx/w5bd/m3/<name>/.
   NOT tool output any more: the merged text is the source of record. *)
(* For each allocator (W5BC/ZAllocator.v). *)
(* [N4a]                     c14
  W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_arms_haveA.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (3) *)
(* w5b-carry P4 (          ):
  W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_arms_haveA.v from
  cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_arms_haveA.v, source md5
  *)
(* [comment removed for export] *)
(* [N6a]         P4             the section is r9b's W5A arms_haveA (the flush layer fl 0..6 and the LINV loop assembly), verbatim; the header and Requires are the W5B text's *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_ienv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_t_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_t_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zg_adler32_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_armsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_a_termA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_a_typeA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_a_type2A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_a_litA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_a_dictA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_a_dictidA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_a_head1A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_a_headA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_a_checkA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_a_lengthA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_a_storedA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_a_tableA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_a_lenlens1A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_a_lenlensA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_defsLA.   (*
  [N6a]         P4: r9b l.44, W5B twin *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_loopLA.   (*
  [N6a] r9b l.45, unit-d's W5B twin *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** [N6a] + [F] (pc-inflate f-r2, the flush layer, merged by                   ): the LINV loop's arms at ANY flush
    fl 0..6 (Zg_infl_loopLA): the PATG arms (widened by F in type2A / dictA / dictidA / storedA / codelensA for the
    Z_BLOCK / Z_TREES leaves), weakened to post LINV; HEAD with post LINV (arm_HEAD_okL, its gzip branch HGZ a
    hypothesis until             's hbuf crc kit); the gzip header's arms at PATGz and the header window 0's HEAD / BAD
    at PATG0 are             's (hypotheses until they land). F's arms_okG_0 / arms_okG_fl (post PATG) are retired:
    HEAD's post is LINV. *)
Section HAVE.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Hypothesis ITAB : inflate_table_cpsA RT.
Hypothesis ADLER32 : adler32_specA.

Variable fl : Z.
Hypothesis RFL : 0 <= fl <= 6.
Hypothesis CLCORE : codelens_coreG RT fl.
Hypothesis CPCORE : copy_coreG RT fl.
Hypothesis A_LEN_ : arm_cpsg RT fl LEN_ PC_LEN_ (arm_LEN_ ivar_ref) 0.
Hypothesis A_LEN : arm_cpsg RT fl LEN PC_LEN (arm_LEN ivar_ref) 0.
Hypothesis A_LENEXT : arm_cpsg RT fl LENEXT PC_LENEXT (arm_LENEXT ivar_ref) 0.
Hypothesis A_DIST : arm_cpsg RT fl DIST PC_DIST (arm_DIST ivar_ref) 0.
Hypothesis A_DISTEXT : arm_cpsg RT fl DISTEXT PC_DISTEXT (arm_DISTEXT ivar_ref) 0.
Hypothesis A_MATCH : arm_cpsg RT fl MATCH PC_MATCH (arm_MATCH ivar_ref) 0.

Let LLCORE : lenlens_coreG RT fl := lenlensA_core RT AF fl CLCORE ITAB.

Lemma aG_CODELENS_ok : arm_cpsg RT fl CODELENS PC_CODELENS (arm_CODELENS ivar_ref fl) 0.
Proof.
  intros X w Σ PMc x11 x12 ms FDO MST EF HL XO HS HW HT HP HM CR.
  (* [N4a]         P4: W5B's codelens_coreG takes ILOOPh and a one-premise CLE_of_hhome (the both lineage's close) *)
  destruct (ILOOPh_of_ILOOP RT X w Σ _ _ _ _ _ _ ms HL) as (q & HK & _ & _ & _ & _ & _ & HH).
  exact (CLCORE X w Σ PMc q ms FDO MST EF HK (CLE_of_hhome _ _ _ HH) XO HS HW HT HP HM CR).
Qed.

Hypothesis HGZ : headA_gz_stmt RT.
Hypothesis Z_FLAGS : arm_stmtzA RT fl FLAGS PC_FLAGS arm_FLAGS.
Hypothesis Z_TIME : arm_stmtzA RT fl TIME PC_TIME arm_TIME.
Hypothesis Z_OS : arm_stmtzA RT fl OS PC_OS arm_OS.
Hypothesis Z_EXLEN : arm_stmtzA RT fl EXLEN PC_EXLEN arm_EXLEN.
Hypothesis Z_EXTRA : arm_stmtzA RT fl EXTRA PC_EXTRA arm_EXTRA.
Hypothesis Z_NAME : arm_stmtzA RT fl NAME PC_NAME arm_NAME.
Hypothesis Z_COMMENT : arm_stmtzA RT fl COMMENT PC_COMMENT arm_COMMENT.
Hypothesis Z_HCRC : arm_stmtzA RT fl HCRC PC_HCRC arm_HCRC.
Hypothesis Z_BAD : arm_stmtzA RT fl BAD PC_BAD arm_BAD.
Hypothesis O_HEAD : arm_stmt0A RT fl HEAD PC_HEAD (arm_HEAD ivar_ref).
Hypothesis O_BAD : arm_stmt0A RT fl BAD PC_BAD arm_BAD.

Local Notation P H := (arm_cpsJP_of_cpsg RT _ _ _ _ _ (arm_cpsg_of_stmtg RT AF _ _ _ _ H)).
Local Notation PCg H := (arm_cpsJP_of_cpsg RT _ _ _ _ _ H).
Local Notation PJ H := (arm_cpsJP_of_cpsJg RT _ _ _ _ _ H).
Local Notation PZ H := (arm_cpsJP_of_stmtzA RT AF _ _ _ _ H).
Local Notation P0 H := (arm_cpsJP_of_stmt0A RT AF _ _ _ _ H).

Definition inf_loopL_fl : loopL_okA RT fl :=
  inf_loopL_ok RT AF fl
    (arm_cpsJP_of_stmtgLA RT AF _ _ _ _ (arm_HEAD_okL RT AF fl HGZ))
    (P (arm_DICTID_okG (ALLOC := ALLOC) RT AF fl ltac:(lia)))
    (P (arm_DICT_okG (ALLOC := ALLOC) RT AF fl ltac:(lia)))
    (P (arm_TYPE_okG (ALLOC := ALLOC) RT AF fl ltac:(lia)))
    (P (arm_TYPEDO_okG (ALLOC := ALLOC) RT AF fl ltac:(lia)))
    (PJ (arm_STORED_okG (ALLOC := ALLOC) RT AF fl CPCORE ltac:(lia)))
    (PJ (arm_COPY__okG RT AF fl CPCORE))
    (PJ (arm_COPY_okG RT fl CPCORE))
    (PCg (arm_TABLE_okG RT AF fl LLCORE))
    (PCg (arm_LENLENS_okG RT AF fl CLCORE ITAB))
    (PCg aG_CODELENS_ok)
    (PCg A_LEN_) (PCg A_LEN) (PCg A_LENEXT) (PCg A_DIST) (PCg A_DISTEXT) (PCg A_MATCH)
    (P (arm_LIT_okG RT AF fl))
    (P (arm_CHECK_okG RT AF ADLER32 fl))
    (P (arm_LENGTH_okG RT AF fl))
    ltac:(first [exact (P (arm_DONE_okG RT AF fl)) | exact (P (arm_DONE_okG RT fl))])
    ltac:(first [exact (P (arm_BAD_okG RT AF fl)) | exact (P (arm_BAD_okG RT fl))])
    ltac:(first [exact (P (arm_MEM_okG RT AF fl)) | exact (P (arm_MEM_okG RT fl))])
    (PZ Z_FLAGS) (PZ Z_TIME) (PZ Z_OS) (PZ Z_EXLEN) (PZ Z_EXTRA) (PZ Z_NAME) (PZ Z_COMMENT) (PZ Z_HCRC) (PZ Z_BAD)
    (P0 O_HEAD) (P0 O_BAD).
End HAVE.
