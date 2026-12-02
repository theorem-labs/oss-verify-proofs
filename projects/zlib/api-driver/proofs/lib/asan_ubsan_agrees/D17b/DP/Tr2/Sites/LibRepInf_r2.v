(*                              LIBREP FACTS, theme Inf (           ,    ,    ): K_INF slot facts the 11-15 arm proofs took from
   the concrete librepP that are not arm_machP fields, stated generically over the FREE librep, named after their role.
   Proof owner:        (at the concrete librepP). The composition gets them as hypotheses.
   - LR_INF_HN_SET : re-filing a K_INF slot's n (the same stream object, the same address word) is invisible to the
     representation: the arm's inlined dsl_hset after a Z_OK inflateReset2 (r2 arm 15, target_run+0x31f8 .. +0x39d8; dsl.c
     fa6ddf48 l.1243 dsl_hset(V, K_INF, s, s, nwb + WB_BIAS)). 11-15: arm 15 D17b/DP/Sp/P_resetO2.v l.516-542: LibRepP.lu_same at
     the re-filed handle e2 = {K_INF, ZO_inf z' ist', nwb + 64}, whose slot_rep (l.522-524) and zt_slot_ok (l.534-535) are
     those of e1 = {.., hnv} word for word (a K_INF slot's representation does not read h_n), then librepPx_ext_R0 (l.539).
     The twin of          's LR_DEF_HN_CLEAR (                    ), which needs a status premise because a K_DEF slot's
     representation reads DEF_USED; a K_INF slot's does not.
   [inf_slot_set] = the body of ZArmsGen.hstore slot K_INF (ZO_inf z st) n.
   Use as the Section Hypothesis  LR_INF_HN_SET : LR_INF_HN_SET_stmt librep. *)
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

(** the D-state with slot [slot] re-filed as a K_INF stream (z, st) under n (= the body of ZArmsGen.hstore slot K_INF (ZO_inf z st) n) *)
Definition inf_slot_set (d : DS) (slot : N) (z : zstrm) (st : inflate_state) (n : Z) : DS :=
  sd_h d (set_nthN slot (d_h d) {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := n |}).

Section LibRepInf.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.

  Definition LR_INF_HN_SET_stmt : Prop :=
    forall m d ps LA LBL (slot : N) z st n n', librep m d ps LA LBL -> (slot < 16)%N ->
      nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := n |} -> 0 <= n' < 2^64 ->
      librep m (inf_slot_set d slot z st n') ps LA LBL.
End LibRepInf.
