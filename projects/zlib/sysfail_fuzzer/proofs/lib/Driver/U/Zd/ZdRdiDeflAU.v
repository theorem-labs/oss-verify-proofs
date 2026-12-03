(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface GzHeader DeflateState Deflate DeflateInv DeflateGz RefDeflateRel DeflInvCore DeflInvMain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require ZtKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeflInvGU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdDeflInvG3U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeflInvG7U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdDeflInvG11U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdDeflInvG12U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiDefl0U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRdiDeflLfU.
Import ListNotations.
Local Open Scope Z_scope.

 
Lemma gzhead_gm : forall gzh ds zc flush, ds_gzhead (fst (deflate_gm gzh ds zc flush)) = ds_gzhead ds.
Proof.
  intros gzh ds zc flush.
  pose proof (ZtKeepD.gzk_deflate_core_g gzh (set_strm ds (cstrm_of_call zc)) flush) as GK. unfold ZtKeepD.gzk in GK.
  unfold deflate_gm. cbv zeta.
  destruct (deflate_core_g gzh (set_strm ds (cstrm_of_call zc)) flush) as [X r]. cbn [fst] in *.
  rewrite GK. destruct ds; reflexivity.
Qed.

 
Lemma adler_gz : forall gzh ds zc f, ZdDeflInvG3U.bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
  ZdDeflInvGU.DIG ds -> ds_gzhead ds <> 0 -> (ds_status ds <> FINISH_STATE -> ds_wrap ds = 2) ->
  512 <= ds_lit_bufsize ds * 4 -> zcall_ok zc -> DADLER2 (ds_wrap ds) (zs_adler (zc_strm zc)) ->
  0 <= zs_adler (zr_strm (snd (deflate_gm gzh ds zc f))) < 2 ^ 32.
Proof.
  intros gzh ds zc f BY DG G W HP ZC AD.
  rewrite ZdRdiDefl0U.adler_gm.
  pose proof (ZdDeflInvG12U.DIG_entry ds zc DG ZC AD) as Hc.
  pose proof (ZdDeflInvG11U.DIGc_core_g _ _ _ _ _ _ tfb_safe_holds tfb_room_holds HP f gzh
                (set_strm ds (cstrm_of_call zc)) BY Hc ltac:(destruct ds; exact G) ltac:(destruct ds; exact W)) as (R & _).
  unfold deflate_gm. cbv zeta.
  destruct (deflate_core_g gzh (set_strm ds (cstrm_of_call zc)) f) as [t rc]. cbn [fst] in *.
  destruct R as (D & _).
  pose proof (dc_ad _ _ _ _ (co_call _ _ _ _ _ _ _ D)) as A.
  assert (E : ds_strm (ZdDeflInvGU.hn t) = ds_strm t).
  { unfold ZdDeflInvGU.hn, ZdDeflInvGU.hs. destruct (ZdDeflInvGU.hz t); unfold ZdDeflInvGU.zb, ZdDeflInvGU.sg;
      destruct t; reflexivity. }
  rewrite E in A. exact A.
Qed.

 
Lemma lf2_frame : forall (P : deflate_state -> Prop) gzh ds zc f, 0 <= f ->
  (forall a b, ZdRdiDeflLfU.lff a = ZdRdiDeflLfU.lff b -> P a -> P b) ->
  (ds_last_flush ds = -2 -> P ds) ->
  ds_last_flush (fst (deflate_gm gzh ds zc f)) = -2 -> P (fst (deflate_gm gzh ds zc f)).
Proof.
  intros P gzh ds zc f F0 PL LF2 L.
  pose proof (ZdRdiDeflLfU.lf_deflate_gm gzh ds zc f F0 L) as E.
  apply (PL ds); [symmetry; exact E |]. apply LF2.
  unfold ZdRdiDeflLfU.lff in E. injection E as _ _ _ _ _ _ E7 _. rewrite <- E7. exact L.
Qed.
