(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdOpsM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipUngetc Require Import Spec.
Local Open Scope Z_scope.

Lemma wrong_mode g c f sf hooks env :
  gz_mode g <> GZ_READ ->
  model (push g c) f sf hooks env = Prog.MRet ((-1, g), env).
Proof.
  intro H. unfold model, GzRdOpsM.gzungetc_m. cbn [handle].
  rewrite (proj2 (Z.eqb_neq _ _) H). reflexivity.
Qed.

Lemma buffered g c f sf hooks env :
  gz_mode g = GZ_READ -> 0 < gz_have g < 2 * gz_size g ->
  gz_again g = 0 -> gz_skip g = 0 -> 0 <= c ->
  model (push g c) f sf hooks env =
    Prog.MRet ((c, GzRdOpsM.gz_push c (if gz_next g =? 0 then GzRdOpsM.gz_slide g else g)), env).
Proof.
  intros Mode Room Again Skip Byte.
  unfold model, GzRdOpsM.gzungetc_m. cbn [handle character].
  assert (Have : (gz_have g =? 0) = false) by (apply Z.eqb_neq; lia).
  rewrite Mode, Z.eqb_refl, Have, andb_false_r.
  cbv beta iota zeta delta [ZIface.sbind ZIface.sret Prog.mbind fst snd negb].
  rewrite (proj2 (Z.eqb_neq (gz_size g) 0) ltac:(lia)), andb_false_r.
  unfold GzRdOpsM.gz_again_clear. rewrite Again, Z.eqb_refl.
  cbv beta iota zeta delta [ZIface.sbind ZIface.sret Prog.mbind fst snd negb].
  rewrite Skip, Z.eqb_refl.
  cbv beta iota zeta delta [ZIface.sbind ZIface.sret Prog.mbind fst snd negb].
  rewrite (proj2 (Z.ltb_ge c 0) Byte), Have,
    (proj2 (Z.eqb_neq (gz_have g) (2 * gz_size g)) ltac:(lia)).
  reflexivity.
Qed.
