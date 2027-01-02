(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_defl_pend.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 2 of its 30 lines of code are new or changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_model Z_slow_kit Z_defl_kit Z_flushpend Z_defl_arms Z_ukit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate FillWinModel DeflateSafe RefDeflFastM.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Z_defl_pend () := "C5ARocqVerifyHarness?AgentSubmission1Z6ZIface3arrC47Corelib4Init5Logic8eq_ind_rC5ARocqVerifyHarness?AgentSubmission1Z5Trees=tr_flush_bitsC5ARocqVerifyHarness?AgentSubmission1Z<RefDeflFastM6fp_lenC56Stdlib6ZArith6BinInt1Z3eqbC5ARocqVerifyHarness?AgentSubmission1Z<RefDeflFastM7fp_tailC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState7ds_strmC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState<cs_avail_outC5ARocqVerifyHarness?AgentSubmission1U<Z_slow_modelCtr_flush_bits_strm'I47Corelib4Init5Logic2eq00C5ARocqVerifyHarness?AgentSubmission1Z<DeflateState:ds_pendingC5ARocqVerifyHarness?AgentSubmission1Z6ZIface6wrap32C56Stdlib6ZArith6BinInt1Z3ltbC5ARocqVerifyHarness?AgentSubmission1Z6ZIface<wrap32_rangeK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z8ltb_specC56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init9Datatypes8BoolSpec00C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega5Tauto8GFormula03I47Corelib4Init5Logic3and00C5ARocqVerifyHarness?AgentSubmission1Z<DeflateState7cs_emitC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState>cset_avail_outC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState>cset_total_outC56Stdlib6ZArith6BinInt1Z3subC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState>ds_pending_bufC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState>ds_pending_outC5ARocqVerifyHarness?AgentSubmission1Z6ZIface9arr_sliceC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState8set_strmC56Stdlib6ZArith6BinInt1Z3addC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState?set_pending_outC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState<cs_total_outC5ARocqVerifyHarness?AgentSubmission1Z6ZIface6wrap64C5ARocqVerifyHarness?AgentSubmission1Z<DeflateState;set_pendingK46Stdlib9micromega7EnvRing5PExpr04C5ARocqVerifyHarness?AgentSubmission1Z9DeflateLz=flush_pendingC5ARocqVerifyHarness?AgentSubmission1Z<RefDeflFastM@flush_pending_eqK46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula08K47Corelib7Numbers7BinNums1Z01I47Corelib7Numbers7BinNums1Z00K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I5ARocqVerifyHarness?AgentSubmission1Z<DeflateState=deflate_state00I47Corelib4Init9Datatypes4bool00I5ARocqVerifyHarness?AgentSubmission1Z<DeflateState5cstrm00K47Corelib7Numbers7BinNums8positive03I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00I46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib4Init9Datatypes4bool01".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma fp_avail_out : forall s, 0 <= cs_avail_out (ds_strm s) ->
  0 <= cs_avail_out (ds_strm (flush_pending s)) <= cs_avail_out (ds_strm s).
Proof.
  intros s RA. rewrite flush_pending_eq. cbv zeta. pose proof (tr_flush_bits_strm' s) as ES.
  assert (EL : 0 <= fp_len (tr_flush_bits s) <= cs_avail_out (ds_strm s)).
  { unfold fp_len. rewrite ES. pose proof (wrap32_range (ds_pending (tr_flush_bits s))).
    destruct (Z.ltb_spec (cs_avail_out (ds_strm s)) (wrap32 (ds_pending (tr_flush_bits s)))); lia. }
  destruct (fp_len (tr_flush_bits s) =? 0); [rewrite ES; lia|].
  unfold fp_tail. cbv zeta.
  assert (EA : forall c l v w, cs_avail_out (cset_total_out (cset_avail_out (cs_emit c l) v) w) = v) by (intros [] l v w; reflexivity).
  destruct (_ - _ =? 0); dsred; rewrite ?EA, ?ES; lia.
Qed.

Section PEND.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctx L inp rest0 lo r me.
Hypothesis HTFB : tr_flush_bits_stmt.

End PEND.
