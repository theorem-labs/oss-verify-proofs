(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzGetsM StrError GzErrorS GzReadFuel ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipGets Require Import Spec.
Import ListNotations.
Local Open Scope Z_scope.

Lemma rejected g n inflate fetch skip (hooks : ZHooksS.gzhooks ZHooksS.zgS) env :
  n <= 0 \/ gz_mode g <> GZ_READ ->
  GzGetsM.gzgets_m StrError.strerror_m (@GzErrorS.gz_error_h)
    (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m inflate)
    hooks skip fetch n g env = Prog.MRet ((None, g), env).
Proof.
  intro Reject. unfold GzGetsM.gzgets_m. destruct (Z.ltb_spec n 1); [reflexivity|].
  destruct Reject as [Short|Mode]; [lia|].
  rewrite (proj2 (Z.eqb_neq _ _) Mode). reflexivity.
Qed.

Lemma no_space g n f sf hooks env :
  n < 1 -> model (read g n) f sf hooks env = Prog.MRet ((None, g), env).
Proof. intro Short. apply (rejected g n f f sf hooks env). left. lia. Qed.

Lemma terminator_only g f sf hooks env :
  gz_mode g = GZ_READ -> gz_err g = ZIface.Z_OK -> gz_again g = 0 -> gz_skip g = 0 ->
  model (read g 1) f sf hooks env = Prog.MRet ((Some [0], g), env).
Proof.
  intros Mode OK Again Skip.
  unfold model, GzGetsM.gzgets_m. cbn [handle limit].
  rewrite Mode, OK, Again, !Z.eqb_refl.
  cbv beta iota zeta delta [ZIface.sbind ZIface.sret Prog.mbind fst snd negb andb].
  rewrite Skip. reflexivity.
Qed.
