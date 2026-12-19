(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdOpsM GzReadM ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipRead Require Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipFread Require Import Spec.
Local Open Scope Z_scope.

Definition items size (r : list Z * gzst) : result :=
  (Z.of_nat (length (fst r)) / size, fst r, snd r).

Lemma ordinary g size n f sf hooks :
  gz_mode g = GZ_READ -> gz_again g = 0 ->
  (GzReadM.gz_serious g = false \/ 0 < gz_have g) ->
  0 < size * n < 2^64 ->
  model (read g size n) f sf hooks =
    ZIface.sbind (GzipRead.Spec.model (GzipRead.Spec.read g (size * n)) f sf hooks)
      (fun r => @ZIface.sret ZHooksS.zgS _ (items size r)).
Proof.
  intros Mode Again Ready Bound. unfold model, GzRdOpsM.gzfread_m, GzRdOpsM.gz_again_clear.
  cbn [handle width count]. rewrite Mode, Again, !Z.eqb_refl.
  assert (Allowed : (GzReadM.gz_serious g && true && (gz_have g =? 0))%bool = false).
  { destruct Ready as [OK|Live].
    - rewrite OK. reflexivity.
    - rewrite (proj2 (Z.eqb_neq (gz_have g) 0) ltac:(lia)). apply andb_false_r. }
  rewrite Allowed. cbn [negb ZIface.sbind ZIface.sret Prog.mbind fst snd].
  rewrite (proj2 (Z.leb_gt (2^64) (size*n)) ltac:(lia)), andb_false_r,
    (proj2 (Z.eqb_neq (size*n) 0) ltac:(lia)). reflexivity.
Qed.

Lemma partial_item size bytes g :
  0 < size ->
  let '(n, _, _) := items size (bytes, g) in
  n * size <= Z.of_nat (length bytes) < (n+1) * size.
Proof.
  intros Size. cbn [items fst].
  pose proof (Z.div_mod (Z.of_nat (length bytes)) size ltac:(lia)).
  pose proof (Z.mod_pos_bound (Z.of_nat (length bytes)) size Size). nia.
Qed.
