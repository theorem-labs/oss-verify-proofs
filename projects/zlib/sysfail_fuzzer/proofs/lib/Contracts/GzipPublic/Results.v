(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzWrite_m GzErrorS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPublic Require Import Spec.
Local Open Scope Z_scope.

Definition writable g :=
  (GzStateS.gz_mode g =? GzStateS.GZ_WRITE) &&
  ((GzStateS.gz_err g =? ZIface.Z_OK) || negb (GzStateS.gz_again g =? 0)).

Lemma rejected g n src addr hooks env :
  writable g = false ->
  model (write g n src) addr hooks env = Prog.MRet ((0, g), env).
Proof.
  unfold writable, model, GzWrite_m.gzwrite_m. cbn [handle].
  destruct (GzStateS.gz_mode g =? GzStateS.GZ_WRITE),
    (GzStateS.gz_err g =? ZIface.Z_OK), (GzStateS.gz_again g =? 0);
    intro E; try discriminate; reflexivity.
Qed.

Lemma accepted g n src addr hooks :
  writable g = true -> n < 2147483648 ->
  model (write g n src) addr hooks =
  ZIface.sbind (GzErrorS.gz_error_h hooks g ZIface.Z_OK None)
    (fun cleared => GzipWrite.Spec.model (write cleared n src) addr hooks).
Proof.
  unfold writable, model, GzWrite_m.gzwrite_m. cbn [handle length source].
  intros OK N. rewrite (proj2 (Z.leb_gt _ _) N).
  destruct (GzStateS.gz_mode g =? GzStateS.GZ_WRITE),
    (GzStateS.gz_err g =? ZIface.Z_OK), (GzStateS.gz_again g =? 0);
    try discriminate; reflexivity.
Qed.

Lemma clears g n src addr hooks env :
  GzStateS.gz_mode g = GzStateS.GZ_WRITE ->
  GzStateS.gz_err g = ZIface.Z_OK \/ GzStateS.gz_again g <> 0 ->
  n < 2147483648 ->
  model (write g n src) addr hooks env =
  ZIface.sbind (GzErrorS.gz_error_h hooks g ZIface.Z_OK None)
    (fun cleared => GzipWrite.Spec.model (write cleared n src) addr hooks) env.
Proof.
  intros Mode Good Len. assert (W : writable g = true).
  { unfold writable. rewrite Mode, Z.eqb_refl.
    destruct Good as [OK | Again].
    - rewrite OK, Z.eqb_refl. reflexivity.
    - rewrite (proj2 (Z.eqb_neq _ _) Again), Bool.orb_true_r. reflexivity. }
  rewrite (accepted g n src addr hooks W Len). reflexivity.
Qed.
