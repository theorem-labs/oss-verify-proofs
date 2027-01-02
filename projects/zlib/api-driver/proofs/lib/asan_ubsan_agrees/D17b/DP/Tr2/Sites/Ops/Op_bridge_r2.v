(*                             (             's assignment       ,                     ; RULING    ): the bridge between the op
   constants the PROVED arms state their Z<k> over and the r2 model constants of      's                  (         's r2 arms,
   l.915-1051, dispatched by z_stepD_all l.1074-1083 for k = 0, 4, 7, 10, 13, 15, 21, 22).
   - EQUAL (by reflexivity, for all arguments), and so at the instance z_stepD_allP: op 0 (sites/ops/Op0_r2.op_info_r2,
             ), op 10 (Op10_r2.op_def_push_r2,          ), op 13 (Op13_r2.op_def_reset_r2,         ), op 15
     (Op15_r2.op_inf_reset_r2,          ), op 21 (Op21_r2.op_inf_query_r2,          ), op 22 (Op22_r2.op_inf_sync_r2,          ).
     The [Z<k>_inst] lemmas below are each proved arm's Z<k> premise at [zstepD := z_stepD_allP], for the composition (I).
   - NOT EQUAL (checked, not stated here): op 4 (11-15 ZArmsGen.op_def_params, refusals D2 / 14x / C1) vs op_def_params_r2, and
     op 7 (11-15 ZArmsGen.op_def_getdict, refusal 13x) vs op_def_getdict_r2: the r2 constants drop the refusal branches.
     Reported to the            ; arms 4 and 7 need the lead's decision.
   Image-free. Tree path: D17b/DP/Tr2/Sites/Ops/Op_bridge_r2.v (module ...D17b.DP.Tr2.Sites.Ops.Op_bridge_r2,    ). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DslMonad ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.Ops Require Op0_r2 Op10_r2 Op13_r2 Op15_r2 Op21_r2 Op22_r2.   (* qualified only *)

Section Bridge.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).

  Lemma op0_bridge_r2 : @Op0_r2.op_info_r2 St ptr get_so set_so = @ZArmsGen.op_info_r2 St ptr get_so set_so.
  Proof. unfold Op0_r2.op_info_r2, ZArmsGen.op_info_r2. reflexivity. Qed.   (* heads unfolded on purpose: no model evaluation *)
  Lemma op10_bridge_r2 : Op10_r2.op_def_push_r2 dmalloc dfree get_so set_so = ZArmsGen.op_def_push_r2 dmalloc dfree get_so set_so.
  Proof. reflexivity. Qed.
  Lemma op13_bridge_r2 : Op13_r2.op_def_reset_r2 dmalloc dfree get_so set_so = ZArmsGen.op_def_reset_r2 dmalloc dfree get_so set_so.
  Proof. reflexivity. Qed.
  Lemma op15_bridge_r2 : Op15_r2.op_inf_reset_r2 dmalloc dfree get_so set_so = ZArmsGen.op_inf_reset_r2 dmalloc dfree get_so set_so.
  Proof. reflexivity. Qed.
  Lemma op21_bridge_r2 : Op21_r2.op_inf_query_r2 dmalloc dfree get_so set_so = ZArmsGen.op_inf_query_r2 dmalloc dfree get_so set_so.
  Proof. reflexivity. Qed.
  Lemma op22_bridge_r2 : Op22_r2.op_inf_sync_r2 dmalloc dfree get_so set_so = ZArmsGen.op_inf_sync_r2 dmalloc dfree get_so set_so.
  Proof. reflexivity. Qed.
End Bridge.

(** the proved arms' Z<k> premises at the instance [zstepD := ZArmsGen.z_stepD_allP] (for P_C_COMPOSE's I layer) *)
Lemma Z0_inst_r2 : ZArmsGen.z_stepD_allP 0%N = @Op0_r2.op_info_r2 PState bptr ps_so set_so_ps.
Proof. change (ZArmsGen.z_stepD_allP 0%N) with (@ZArmsGen.op_info_r2 PState bptr ps_so set_so_ps). symmetry. apply op0_bridge_r2. Qed.
Lemma Z10_inst_r2 : ZArmsGen.z_stepD_allP 10%N = Op10_r2.op_def_push_r2 raw_malloc raw_free ps_so set_so_ps.
Proof. change (ZArmsGen.z_stepD_allP 10%N) with (ZArmsGen.op_def_push_r2 raw_malloc raw_free ps_so set_so_ps). symmetry. apply op10_bridge_r2. Qed.
Lemma Z13_inst_r2 : ZArmsGen.z_stepD_allP 13%N = Op13_r2.op_def_reset_r2 raw_malloc raw_free ps_so set_so_ps.
Proof. change (ZArmsGen.z_stepD_allP 13%N) with (ZArmsGen.op_def_reset_r2 raw_malloc raw_free ps_so set_so_ps). symmetry. apply op13_bridge_r2. Qed.
Lemma Z15_inst_r2 : ZArmsGen.z_stepD_allP 15%N = Op15_r2.op_inf_reset_r2 raw_malloc raw_free ps_so set_so_ps.
Proof. change (ZArmsGen.z_stepD_allP 15%N) with (ZArmsGen.op_inf_reset_r2 raw_malloc raw_free ps_so set_so_ps). symmetry. apply op15_bridge_r2. Qed.
Lemma Z21_inst_r2 : ZArmsGen.z_stepD_allP 21%N = Op21_r2.op_inf_query_r2 raw_malloc raw_free ps_so set_so_ps.
Proof. change (ZArmsGen.z_stepD_allP 21%N) with (ZArmsGen.op_inf_query_r2 raw_malloc raw_free ps_so set_so_ps). symmetry. apply op21_bridge_r2. Qed.
Lemma Z22_inst_r2 : ZArmsGen.z_stepD_allP 22%N = Op22_r2.op_inf_sync_r2 raw_malloc raw_free ps_so set_so_ps.
Proof. change (ZArmsGen.z_stepD_allP 22%N) with (ZArmsGen.op_inf_sync_r2 raw_malloc raw_free ps_so set_so_ps). symmetry. apply op22_bridge_r2. Qed.
