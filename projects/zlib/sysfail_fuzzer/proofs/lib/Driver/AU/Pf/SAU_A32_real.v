(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A32_spills SAU_A32_marshal.
Import ListNotations.
Open Scope Z_scope.

Lemma rw_cells_agreeK : forall (m m' : word -> option byte) A cs, rw_cells psegsAUS m A cs ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> m' (Mem.wa a) = m (Mem.wa a)) -> rw_cells psegsAUS m' A cs.
Proof.
  intros m m' A cs [[Hwf (H0 & H1 & HB)] HW] EQ. pose proof (cells_bytes_length cs Hwf) as CL.
  split; [split; [exact Hwf|]|].
  - split; [exact H0|]. split; [exact H1|]. intros i Hi. rewrite <- (HB i Hi). unfold mrd.
    rewrite EQ by (rewrite CL in Hi; lia). reflexivity.
  - destruct HW as (W0 & W1 & WW). split; [exact W0|]. split; [exact W1|]. intros i Hi.
    assert (E : m' (Mem.wa (A + i)) = m (Mem.wa (A + i))) by (apply EQ; lia).
    specialize (WW i Hi). unfold wview in *. rewrite E. exact WW.
Qed.



Lemma stat_real_frameSA : forall F FB lo mid sv m mf sy k2 k3 k4 k5,
  let B := ac_s1 F in
  let mN := stat_pack (stat_spill_all m B sy) (B-32) k2 k3 k4 k5 in
  dframeA F FB lo mid sv m -> 32 <= B -> ac_lo F <= B -> B+96 <= ac_sp F ->
  stk psegsAUS mf (ac_lo F) (ac_sp F) ->
  (forall x, B-32 <= x < 2^64 -> mf (wa x) = mN (wa x)) ->
  exists lo', dframeA F FB lo' mid sv mf.
Proof.
  intros F FB lo mid sv m mf sy k2 k3 k4 k5 B mN DF B0 LO HI STACK EQ.
  pose proof STACK as (_ & SP64 & _).
  set (tail := C8 (Z_to_bv 64 FB) :: CB 16 mid :: map C8 sv).
  change (rw_cells psegsAUS m B ([CB 96 lo] ++ tail)) in DF.
  apply rw_cells_app in DF as [_ T]. change (rw_cells psegsAUS m (B+96) tail) in T.
  assert (TN : rw_cells psegsAUS mN (B+96) tail).
  { unfold mN, stat_pack, stat_sd, stat_spill_all, stat_spill_mem.
    do 7 (apply rw_cells_frame; [|lia|rewrite length_le8; lia|right; rewrite length_le8; lia]). exact T. }
  assert (TF : rw_cells psegsAUS mf (B+96) tail).
  { eapply rw_cells_agreeK; [exact TN|]. intros x HX.
    pose proof (rw_cells_bound psegsAUS _ _ _ TN). apply EQ; lia. }
  destruct (stk_split psegsAUS mf (ac_lo F) (B+96) (ac_sp F) STACK ltac:(lia)) as [LOW _].
  destruct (stk_carve psegsAUS mf (ac_lo F) (B+96) 96 LOW ltac:(lia)) as [_ (bytes & RW)].
  replace (B+96-Z.of_nat 96) with B in RW by lia. exists bytes.
  change (rw_cells psegsAUS mf B ([CB 96 bytes] ++ tail)).
  apply rw_cells_app; split; [exact RW | exact TF].
Qed.
