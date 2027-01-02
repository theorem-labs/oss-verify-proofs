(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadLfrS GzReadRunPf GzErrorRun GzErrorS
  ZHooksS DslZlibS StrError GzPathS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLiftSeqA ZliftTblA GzOpenSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A39_steps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcRefillModelAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation hz := (ZHooksS.gzhooks ZHooksS.zgS).
Local Notation err g e msg := (fun hk:hz=>GzErrorS.gz_error_h hk g e msg).
Local Notation cleared g := (gz_error_m g 0 None None).

Section Model.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation lift := (ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0).

Theorem zero R g d st ms (E:_ -> _ -> _ -> _ -> Prop) Q :
  let e:=DslZlibS.zt_errno (d_t d) in let msg:=Some (StrError.strerror_m e) in
  gz_mode g=GZ_READ -> gz_again g<>0 -> (gz_err g=ZIface.Z_MEM_ERROR -> gz_msg g=GzNoMsg) ->
  GzPathS.gz_path_ok g -> SysState.sys_wf (DslZlibS.zt_sys (d_t d)) ->
  impl R (GzOpenSAU.gz_error_zA resv g 0 None d) st E ms ->
  (forall h d1 s1 R1 ms1,E (h,d1) s1 R1 ms1 ->
     impl R1 (GzOpenSAU.gz_error_zA resv h (-1) msg d1) s1 (fun r=>Q ((-1,[]:list Z,fst r),snd r)) ms1) ->
  impl R (SA_A39_steps.rd39_mRD resv 0 g d) st Q ms.
Proof.
  intros e msg mode retry msgok path wf first second.
  set (calls:=fun hk:hz=>ZIface.sbind (GzErrorS.gz_error_h hk g 0 None) (fun h=>GzErrorS.gz_error_h hk h (-1) msg)).
  set (finish:=fun h:gzst=>@ZIface.sret ZHooksS.zgS _ (-1,[]:list Z,h)).
  eapply ZliftTblA.zliftS_eqrunA with (m1:=fun hk=>ZIface.sbind (calls hk) finish).
  - unfold calls,finish,GzReadM.gzread_m. rewrite mode,Z.eqb_refl,(proj2 (Z.eqb_neq _ _) retry).
    rewrite Bool.andb_false_r. unfold GzErrorS.gz_error_h,GzErrorS.gz_msg_free_h,ZIface.sbind.
    destruct (gz_msg_freed g);cbn [GzReadM.gz_read_m GzReadM.gz_serious gz_error_m gz_set_errmsg gz_err gz_again
      ZIface.sret Prog.mbind fst snd ZHooksS.hooksS ZHooksS.gh_free ZHooksS.tramp_free ZHooksS.gh_errno
      ZHooksS.gs0 ZHooksS.gs_errno negb andb orb Z.eqb Nat.eqb length ZIface.Z_OK].
    all: rewrite (proj2 (Z.eqb_neq _ _) retry);reflexivity.
  - eapply (GzipGetcRefillModelAU.map_result resv R _ _ (fun h=>(-1,[]:list Z,h)) finish).
    + intros;reflexivity.
    + unfold calls. eapply (GzLiftSeqA.gzl_seqA (amallocD resv) afreeD R _ _ ZHooksD.G0
        (err g 0 None) (fun h=>err h (-1) msg) d 0 0 1 1 (gz_blks g) _ gz_blks (fun h g2 kept=>Permutation (gz_blks g2) kept /\ exists alloc,g2=gz_error_m h (-1) msg alloc) st E).
      * exact wf.
      * exact (GzErrorRun.gz_error_none_runL ZHooksD.G0 g 0 (gz_blks g) msgok (Permutation_refl _)).
      * intros h kept [perm ->]. apply GzErrorRun.gz_error_runL.
        -- intros;reflexivity.
        -- apply Permutation_refl.
        -- intros s same b. unfold msg in same. injection same as <-.
           apply GzReadRunPf.req_ok_msg;[exact path|apply GzReadRunPf.strerror_short].
      * intros h;apply GzReadLfrS.gz_error_h_lfr.
      * exact first.
      * exact second.
Qed.
End Model.
