(*                      (             ;            's YES        for     copies, no whole-kit port): image-free helpers of the
   AU arm-24 proof. RULING     copies, same names, credited:
   -                   11-15 Both D17b/Both/DUA/Zi/A_i2wKitA.v l.68-78 (the     cells ride through a munch that misses
     them); r2 edit: the extension's CB 4096 size is computed by vm_compute before the arithmetic (      cbn over the unary
     4096 was the slow sentence of U_A24 e9956dae, RECHECK r49b);
   - mod64_mod32CT: 11-15 Both D17b/Both/DUA/Sp/A_copyTA.v l.102-106 (pure).
   (rt_cellsA_munch of the 11-15 A_updwinF is NOT copied: the placed AU                              serves.)
   Symbol plus offset only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Cells Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST: PAEF_BLOCK / PAEF_EXT *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr
                               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).

(** 11-15 A_copyTA.v:102 *)
Lemma mod64_mod32CT : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof.
  intros x. rewrite (Z.mod_eq x (2^64)) by lia.
  replace (x - 2^64 * (x / 2^64)) with (x + (- (x / 2^64) * 2^32) * 2^32) by lia. apply Z.mod_add. lia.
Qed.

(** 11-15 A_i2wKitA.v:68 *)
Lemma aef_cells_munchA : forall W (m m' : word -> option byte) (d : DS),
  aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> munch W m m' -> wmono psegs m m' ->
  (forall X n, (PAEF_BLOCK <= X /\ X + n <= PAEF_BLOCK + 24) \/ (PAEF_EXT <= X /\ X + n <= PAEF_EXT + 4096) -> disjoint_from W X n) ->
  aef_cells psegs PAEF_BLOCK PAEF_EXT m' d.
Proof.
  intros W m m' d (A1 & A2 & A3 & (rest & RL & A4)) MU WM DJ.
  split; [eapply rw_cells_transport; [exact A1| exact MU| exact WM| apply DJ; left; cbn; lia]|].
  split; [eapply rw_cells_transport; [exact A2| exact MU| exact WM| apply DJ; left; cbn; lia]|].
  split; [eapply rw_cells_transport; [exact A3| exact MU| exact WM| apply DJ; left; cbn; lia]|].
  exists rest. split; [exact RL|].
  assert (SZX : Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size
                            [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 4096
                               (map (Z_to_bv 8) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.sched_ext
                                                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d)) ++ rest)]) = 4096)
    by (vm_compute; reflexivity).
  eapply rw_cells_transport; [exact A4| exact MU| exact WM|].
  rewrite SZX. apply DJ. right. lia.
Qed.
