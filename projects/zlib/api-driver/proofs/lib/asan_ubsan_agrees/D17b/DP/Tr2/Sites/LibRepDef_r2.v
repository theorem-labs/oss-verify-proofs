(*                              LIBREP FACTS, theme Def (           ,    ): K_DEF slot facts the 11-15 arm proofs took from the
   concrete librepP that are not arm_machP fields, stated generically over the FREE librep, named after their role.
   Proof owner:        (each at the concrete librepP). The composition gets them as hypotheses.
   - LR_DEF_UNUSED : a K_DEF slot whose n has DEF_USED clear holds a stream at INIT or GZIP. 11-15: arm 9 P_dprimeO_r.v
     l.162-166 (LibRepP.lux_ztinv, ztinv_slot, zt_slot_ok_defhdr: the third conjunct of DU/ZtInvU.v l.48-51 def_hdr_ok).
   - LR_DEF_HN_CLEAR : clearing DEF_USED in a K_DEF slot's n is invisible to the representation when the stream is at INIT or
     GZIP (the arms' inlined dsl_hset after a Z_OK deflateReset: arm 9 target_run+0x1c1c, dsl.c fa6ddf48 l.1076; arm 13
     l.1189; arm 8 l.1017). 11-15: arm 9 P_dprimeO_rs (A_sitesHP.minvc_reframe_h with LibRepP.lu_same, lux_slot_ok,
     A_deffU.wb_clear_used, dho_set_n: def_hdr_ok's three conjuncts survive the cleared bit; WB_OF n is kept).
   - LR_WORDS_APART : two different live slots hold different address words (the inlined dsl_hset's scan hits the slot
     want_def returned and no earlier one). 11-15: P_dprimeO_rs (LibRepP.lux_words_apart, lux_ps16).
   [def_slot_set] = the body of ZArmsGen.hstore slot K_DEF (ZO_def z ds) n; deflateReset_siteO_r2 and deflatePrime_siteO_r2
   state their posts with it. Use as Section Hypotheses LR_DEF_UNUSED : LR_DEF_UNUSED_stmt librep, LR_DEF_HN_CLEAR :
   LR_DEF_HN_CLEAR_stmt librep, LR_WORDS_APART : LR_WORDS_APART_stmt librep. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep ArmSpec.
Open Scope Z_scope.
Import ListNotations.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** the D-state with slot [slot] re-filed as a K_DEF stream (z, ds) under n (= the body of ZArmsGen.hstore slot K_DEF (ZO_def z ds) n) *)
Definition def_slot_set (d : DS) (slot : N) (z : zstrm) (ds : deflate_state) (n : Z) : DS :=
  sd_h d (set_nthN slot (d_h d) {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |}).

Section LibRepDef.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.

  Definition LR_DEF_UNUSED_stmt : Prop :=
    forall m d ps LA LBL (slot : N) z ds n, librep m d ps LA LBL -> (slot < 16)%N ->
      nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |} ->
      Z.land n DEF_USED = 0 -> ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE.

  Definition LR_DEF_HN_CLEAR_stmt : Prop :=
    forall m d ps LA LBL (slot : N) z ds n, librep m d ps LA LBL -> (slot < 16)%N ->
      nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |} -> 0 <= n < 2^64 ->
      (ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE) ->
      librep m (def_slot_set d slot z ds (Z.land n (Z.lnot DEF_USED))) ps LA LBL.

  Definition LR_WORDS_APART_stmt : Prop :=
    forall m d ps LA LBL (i j : N), librep m d ps LA LBL -> (i < 16)%N -> (j < 16)%N -> i <> j ->
      h_p (nthN i (d_h d) h_empty) <> None -> h_p (nthN j (d_h d) h_empty) <> None -> nthN i ps 0 <> nthN j ps 0.
End LibRepDef.
