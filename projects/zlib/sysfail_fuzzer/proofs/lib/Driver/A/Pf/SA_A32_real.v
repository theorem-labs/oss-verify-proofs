(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_keepWA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A32_spills SA_A32_marshal.
Import ListNotations.
Open Scope Z_scope.



Lemma stat_real_frameSA : forall F FB lo mid sv m mf sy k2 k3 k4 k5,
  let B := ac_s1 F in
  let mN := stat_pack (stat_spill_mem m B sy) (B-32) k2 k3 k4 k5 in
  dframeA F FB lo mid sv m -> 32 <= B -> ac_lo F <= B -> B+88 <= ac_sp F ->
  stk psegsAS mf (ac_lo F) (ac_sp F) ->
  (forall x, B-32 <= x < 2^64 -> mf (wa x) = mN (wa x)) ->
  exists lo', dframeA F FB lo' mid sv mf.
Proof.
  intros F FB lo mid sv m mf sy k2 k3 k4 k5 B mN DF B0 LO HI STACK EQ.
  pose proof STACK as (_ & SP64 & _).
  set (tail := C8 (Z_to_bv 64 FB) :: C8 (Z_to_bv 64 FB) :: CB 16 mid :: map C8 sv).
  change (rw_cells psegsAS m B ([CB 88 lo] ++ tail)) in DF.
  apply rw_cells_app in DF as [_ T]. change (rw_cells psegsAS m (B+88) tail) in T.
  assert (TN : rw_cells psegsAS mN (B+88) tail).
  { unfold mN, stat_pack, stat_sd, stat_spill_mem.
    do 6 (apply rw_cells_frame; [|lia|rewrite length_le8; lia|right; rewrite length_le8; lia]). exact T. }
  assert (TF : rw_cells psegsAS mf (B+88) tail).
  { eapply A_keepWA.rw_cells_agreeK; [exact TN|]. intros x HX.
    pose proof (rw_cells_bound psegsAS _ _ _ TN). apply EQ; lia. }
  destruct (stk_split psegsAS mf (ac_lo F) (B+88) (ac_sp F) STACK ltac:(lia)) as [LOW _].
  destruct (stk_carve psegsAS mf (ac_lo F) (B+88) 88 LOW ltac:(lia)) as [_ (bytes & RW)].
  replace (B+88-Z.of_nat 88) with B in RW by lia. exists bytes.
  change (rw_cells psegsAS mf B ([CB 88 bytes] ++ tail)).
  apply rw_cells_app; split; [exact RW | exact TF].
Qed.
