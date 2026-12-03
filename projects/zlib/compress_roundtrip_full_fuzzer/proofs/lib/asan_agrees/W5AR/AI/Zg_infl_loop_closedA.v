(*                              DEV: codelensG_core takes the K504 len core (               s3); INFFAST504 =         inflate_fast_proofA504. *)
(* TWIN at the round-trip allocator words, e3 V class (pc-inflate                        ): from                              md5                                 ; global table                     (3 hits); per-file table                                                                                                       TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N6a] + [F]                     NEW. The A inflate loop (Zg_infl_loopLA, invariant LINV) CLOSED at every flush
   0..6 under the runtime contracts: OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_infl_arms_haveA.inf_loopL_fl with the arm cores closed exactly as
   Zg_zlib_infl_closedA closes them (its arms_okG_closed_fl, f-r2), but WITHOUT the old non-region top: this text does
   not Require Zg_inflate_topA, so the region top's closure can cite the loop without citing the old top (       
          census,           s2). HEAD's gzip branch and             's header arms / header-window-0 arms stay
   hypotheses until they land. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Z_zriA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Z_infl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Z_itabA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_infl_t_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_infl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zg_adler32_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zg_adler32A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_infl_a_storedA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_infl_armsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_infl_arms_haveA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_infl_arms_codeA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_infl_a_codelensA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_infl_a_copyA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_inffastA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_infl_a_headA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_infl_defsLA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_infl_loopLA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_infl_a_lenA504.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_infl_a_lenfastA504.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_infl_a_distA504.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_infl_a_matchA504.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface InflateFast InflateState InflateArms Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceVF.  (* kit at zero: stack_malloc_contractF *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section WithRT.
Variable RT : rt_sig.
Hypothesis RCV : rt_contractsV RT.
Hypothesis RCI : rt_contractsVI RT.

Let AF : art_facts RT := rcv_facts RT RCV.
Let INFFAST : inflate_fast_specA RT := inflate_fast_proofA RT AF.
Let INFFAST504 := inflate_fast_proofA504 RT AF.  (* v2: no ascription; the spec name lives in Zg_infl_iface504A, not imported here *)
(** kit at zero (pc-inflate           ): inflate_table's frame by the credit-free contract, a named premise until
                  's runtime instances prove RT_ifaceF (          s1) *)
Hypothesis SMF2 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceVF.stack_malloc_contractVF RT 2.
Let ITAB : inflate_table_cpsA RT := inflate_table_proofA RT AF SMF2 (rcv_asan_memset RT RCV).

(** HEAD's gzip branch (       , after             's hbuf crc kit) and             's arms *)
Hypothesis HGZ : headA_gz_stmt RT.
Hypothesis Z_FLAGS : forall fl, arm_stmtzA RT fl FLAGS PC_FLAGS arm_FLAGS.
Hypothesis Z_TIME : forall fl, arm_stmtzA RT fl TIME PC_TIME arm_TIME.
Hypothesis Z_OS : forall fl, arm_stmtzA RT fl OS PC_OS arm_OS.
Hypothesis Z_EXLEN : forall fl, arm_stmtzA RT fl EXLEN PC_EXLEN arm_EXLEN.
Hypothesis Z_EXTRA : forall fl, arm_stmtzA RT fl EXTRA PC_EXTRA arm_EXTRA.
Hypothesis Z_NAME : forall fl, arm_stmtzA RT fl NAME PC_NAME arm_NAME.
Hypothesis Z_COMMENT : forall fl, arm_stmtzA RT fl COMMENT PC_COMMENT arm_COMMENT.
Hypothesis Z_HCRC : forall fl, arm_stmtzA RT fl HCRC PC_HCRC arm_HCRC.
Hypothesis Z_BAD : forall fl, arm_stmtzA RT fl BAD PC_BAD arm_BAD.
Hypothesis O_HEAD : forall fl, arm_stmt0A RT fl HEAD PC_HEAD (arm_HEAD ivar_ref).
Hypothesis O_BAD : forall fl, arm_stmt0A RT fl BAD PC_BAD arm_BAD.

Definition inf_loopL_closed (fl : Z) (RFL : 0 <= fl <= 6) : loopL_okA RT fl :=
  inf_loopL_fl RT AF ITAB adler32_gA fl RFL
    (codelensG_core RT AF fl RFL ITAB (lenG__core504 RT AF (distG_core504 RT AF (matchG_core504 RT AF)) (lenfastG504 RT AF INFFAST504))) (copy_coreG_ok RT AF (rcv_asan_memcpy RT RCV) fl)
    (aG_LEN__ok RT AF INFFAST fl) (aG_LEN_ok RT AF INFFAST fl) (aG_LENEXT_ok RT AF fl)
    (aG_DIST_ok RT AF fl) (aG_DISTEXT_ok RT AF fl) (aG_MATCH_ok RT AF fl)
    HGZ (Z_FLAGS fl) (Z_TIME fl) (Z_OS fl) (Z_EXLEN fl) (Z_EXTRA fl) (Z_NAME fl) (Z_COMMENT fl) (Z_HCRC fl) (Z_BAD fl)
    (O_HEAD fl) (O_BAD fl).
End WithRT.
