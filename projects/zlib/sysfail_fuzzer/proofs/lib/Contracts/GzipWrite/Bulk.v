(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzPut_m GzErrorS GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipWrite Require Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipFwrite Require Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPuts Require Spec.
Local Open Scope Z_scope.

Lemma permitted g :
  GzStateS.gz_mode g = GzStateS.GZ_WRITE ->
  GzStateS.gz_err g = ZIface.Z_OK \/ GzStateS.gz_again g <> 0 ->
  GzPut_m.gz_guard_w g = true.
Proof.
  intros Mode [OK|Again]; unfold GzPut_m.gz_guard_w; rewrite Mode, Z.eqb_refl.
  - rewrite OK, Z.eqb_refl. reflexivity.
  - rewrite (proj2 (Z.eqb_neq _ _) Again), orb_true_r. reflexivity.
Qed.

Lemma denied g :
  GzStateS.gz_mode g <> GzStateS.GZ_WRITE \/
  (GzStateS.gz_err g <> ZIface.Z_OK /\ GzStateS.gz_again g = 0) ->
  GzPut_m.gz_guard_w g = false.
Proof.
  intros [Mode|[Err Again]]; unfold GzPut_m.gz_guard_w.
  - rewrite (proj2 (Z.eqb_neq _ _) Mode). reflexivity.
  - rewrite (proj2 (Z.eqb_neq _ _) Err), Again, Z.eqb_refl, andb_false_r. reflexivity.
Qed.

Lemma no_items g size count src addr hooks env :
  GzPut_m.gz_guard_w g = false ->
  GzipFwrite.Spec.model (GzipFwrite.Spec.fwrite g size count src) addr hooks env =
    Prog.MRet ((0, g), env).
Proof.
  intro Reject. unfold GzipFwrite.Spec.model, GzPut_m.gzfwrite_m.
  cbn [GzipFwrite.Spec.handle]. rewrite Reject. reflexivity.
Qed.

Lemma no_string g src addr hooks env :
  GzPut_m.gz_guard_w g = false ->
  GzipPuts.Spec.model (GzipPuts.Spec.puts g src) addr hooks env =
    Prog.MRet ((-1, g), env).
Proof.
  intro Reject. unfold GzipPuts.Spec.model, GzPut_m.gzputs_m.
  cbn [GzipPuts.Spec.handle]. rewrite Reject. reflexivity.
Qed.

Lemma item_count g size count src addr hooks :
  GzPut_m.gz_guard_w g = true ->
  0 < size * count < GzPut_m.SIZE_T_MOD ->
  GzipFwrite.Spec.model (GzipFwrite.Spec.fwrite g size count src) addr hooks =
    ZIface.sbind (GzErrorS.gz_error_h hooks g ZIface.Z_OK None) (fun cleared =>
      ZIface.sbind (GzipWrite.Spec.model (GzipWrite.Spec.write cleared (size * count) src) addr hooks)
        (fun out => let '(written, final) := out in ZIface.sret (written / size, final))).
Proof.
  intros H [Lo Hi]. unfold GzipFwrite.Spec.model, GzPut_m.gzfwrite_m.
  cbn [GzipFwrite.Spec.handle GzipFwrite.Spec.item_size GzipFwrite.Spec.items].
  rewrite H, (proj2 (Z.leb_gt _ _) Hi), andb_false_r,
    (proj2 (Z.eqb_neq (size * count) 0) ltac:(lia)).
  reflexivity.
Qed.

Lemma string_count g src addr hooks :
  GzPut_m.gz_guard_w g = true ->
  GzWrite_m.zlen src < 2147483648 ->
  GzipPuts.Spec.model (GzipPuts.Spec.puts g src) addr hooks =
    ZIface.sbind (GzErrorS.gz_error_h hooks g ZIface.Z_OK None) (fun cleared =>
      let n := GzWrite_m.zlen src in
      ZIface.sbind (GzipWrite.Spec.model (GzipWrite.Spec.write cleared n src) addr hooks)
        (fun out => let '(written, final) := out in
          ZIface.sret ((if negb (n =? 0) && (written =? 0) then -1 else written), final))).
Proof.
  intros H Hi. unfold GzipPuts.Spec.model, GzPut_m.gzputs_m.
  cbn [GzipPuts.Spec.handle GzipPuts.Spec.data]. cbv zeta.
  rewrite H, (proj2 (Z.leb_gt _ _) Hi). reflexivity.
Qed.
