(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS ZHooksS SysState StrError GzErrorS GzReadM
  GzReadFuel GzRdSFuel GzBytesL GzBytesLC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadBytes40.
Import ListNotations.
Open Scope Z_scope.

 
Lemma errno_rng_of_ztinv {bptr : Type} : forall (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj),
  ZtInvU.ztinv d -> - 2^31 <= DslZlibS.zt_errno (DState.d_t d) < 2^31.
Proof.
  intros d H. unfold ZtInvU.ztinv in H.
  destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H). exact H.
Qed.



Lemma gzread_bytes39 : forall (g : GzStateS.gzst) (len : Z) (gh : ZHooksS.zgS) (r : Z) (bytes : list Z) (g' : GzStateS.gzst)
    (gh' : ZHooksS.zgS),
  GzBytesL.RB GzBytesLC.WBc g -> GzBytesLC.Ib gh ->
  GzReadM.gzread_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL) (ZHooksS.hooksS ZHooksD.G0)
    GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL len g gh = Prog.MRet ((r, bytes, g'), gh') ->
  Forall (fun b => 0 <= b < 256) bytes.
Proof.
  intros g len gh r bytes g' gh' HRB HIb E.
  exact (proj1 (GzReadBytes40.gzread40 GzReadM.GZ_RD_FUEL GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL
                  len g HRB gh (r, bytes, g') gh' HIb E)).
Qed.
