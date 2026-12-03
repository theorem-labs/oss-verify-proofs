(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFuel GzReadFuelSPf GzErrorS StrError SysState ZHooksS GzipBufferedRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
Import ListNotations. Local Open Scope Z_scope.

Definition skipped g :=
  GzReadM.gz_set_xfer (gz_have g-gz_skip g) (gz_next g+gz_skip g) (SysState.s64 (gz_pos g+gz_skip g)) 0 g.

Lemma skip_have g : gz_skip g<=gz_have g -> GzReadM.gz_skip_have_m g=skipped g.
Proof. intro size;unfold GzReadM.gz_skip_have_m,skipped;rewrite Z.min_r,Z.sub_diag by lia;reflexivity. Qed.

Lemma invariant g : GzReadM.gz_rhinv g -> 0<gz_skip g<=gz_have g -> GzReadM.gz_rhinv (skipped g).
Proof. intros rh take;rewrite <-skip_have by lia;apply GzReadFuelSPf.skip_have_rhinv;[exact rh|lia]. Qed.

Theorem read {G} (hk:ZHooksS.gzhooks G) g n f sf ff inf gs :
  GzReadM.gz_rhinv g -> 0<gz_skip g -> 0<n<=4294967295 -> gz_skip g+n<=gz_have g ->
  GzReadM.gz_read_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m inf) hk (S f) (S sf) ff n g gs =
  Prog.MRet ((GzipBufferedRead.bytes (skipped g) n,GzipBufferedRead.consumed (skipped g) n),gs).
Proof.
  intros rh pending width bound.
  pose proof (GzipBufferedRead.read hk (skipped g) n f (S sf) ff inf gs (invariant g rh ltac:(lia))
    eq_refl ltac:(change (0<n<=gz_have g-gz_skip g);lia) ltac:(lia)) as after.
  assert (pos:(n=?0)=false) by (apply Z.eqb_neq;lia).
  assert (sk:(gz_skip g=?0)=false) by (apply Z.eqb_neq;lia).
  assert (out:(gz_have g=?0)=false) by (apply Z.eqb_neq;lia).
  unfold GzReadM.gz_read_m in after |- *. rewrite pos,sk. rewrite pos in after. change (gz_skip (skipped g)) with 0 in after.
  cbn [GzReadM.gz_skip_m GzReadM.gz_skip_loop]. rewrite out,skip_have by lia.
  change (gz_skip (skipped g)) with 0. exact after.
Qed.
