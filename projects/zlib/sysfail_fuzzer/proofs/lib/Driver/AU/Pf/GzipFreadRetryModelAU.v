(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadFieldsAU.
From Stdlib Require Import List ZArith Lia Bool Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzRdOpsM GzRdSFuel GzReadLfrS GzReadRun
  GzErrorS GzErrorRun ZHooksS GzRunFacts DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadRunW2PfS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzGetcAgainP GzGetcBytesP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipFreadModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzOpenSAU GzWriteSAU GzRepsCAU GzLiftSeqA ZliftTblA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFreadReadResultAU GzipGetcRefillModelAU GzipGetcInvokeAU GzipGetcReadTraceAU
  GzipReadCallFrameAU.
Local Open Scope Z_scope.
Module RF := GzRunFacts.
Module Read := GzipGetcReadTraceAU.
Module Result := GzipFreadReadResultAU.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation fuel := GzReadM.GZ_RD_FUEL.
Local Notation cleared g := (gz_error_m g 0 None None).
Definition tail size count sf g (hk:ZHooksS.gzhooks ZHooksS.zgS) :=
  ZIface.sbind (Read.read_n (size*count) g fuel sf hk) (fun r=>ZIface.sret (Result.items size r)).
Lemma model size count g hk : gz_mode g=GZ_READ -> gz_again g<>0 -> 0<size*count<2^64 ->
  GzipFreadModel.fread size count g hk = ZIface.sbind (GzErrorS.gz_error_h hk g 0 None) (fun h=>tail size count (GzRdSFuel.GZ_RD_SFUEL g) h hk).
Proof.
  intros mode retry extent. unfold GzipFreadModel.fread,GzRdOpsM.gzfread_m,GzRdOpsM.gz_again_clear.
  rewrite mode,Z.eqb_refl,(proj2 (Z.eqb_neq _ _) retry),Bool.andb_false_r;cbn [andb negb].
  rewrite (proj2 (Z.leb_gt (2^64) (size*count)) ltac:(lia)),Bool.andb_false_r,(proj2 (Z.eqb_neq (size*count) 0) ltac:(lia));reflexivity.
Qed.
Lemma cleared_read n m d lib p g sf :
  0<=n<2^64 -> handle m d lib p g -> gz_mode g=GZ_READ ->
  RF.gz_runL 8 8 ZHooksD.G0 (Read.read_n n (cleared g) fuel sf) (gz_blks (cleared g))
    (fun a ks=>GzReadRun.rrelW (cleared g) a ks /\ Forall (fun b=>0<=b<256) (fst a)).
Proof.
  intros extent hand mode. destruct ((proj1 (proj2 (proj1 hand))) mode) as (rh & wq & ui & wb & _).
  destruct (GzipReadFieldsAU.status_fields m _ p g (proj1 (proj1 hand))) as (ranges & _).
  assert (bytes:gz_bytes_ok g) by (unfold gz_ranges in ranges;tauto).
  destruct bytes as (path & _ & ib & ob).
  assert (bytes':gz_bytes_ok (cleared g)) by (exact (conj path (conj I (conj ib ob)))).
  pose proof (GzGetcAgainP.ag_rhinv0 g rh) as rh'.
  eapply GzGetcBytesP.gz_read_runL_bytes;[exact (GzGetcBytesP.rd_rbc_of (cleared g) bytes' wb rh')|].
  apply GzReadRunW2PfS.gz_read_runW2C;[exact extent|split;[exact rh'|unfold GzReadRun.gz_msgok;intros;reflexivity]|exact (conj wb (conj wq ui))].
Qed.
Lemma facts size count g m d lib p v bs gx gh :
  gz_mode g=GZ_READ -> gz_again g<>0 -> 0<size*count<2^64 -> handle m d lib p g -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  GzipFreadModel.fread size count g (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=Prog.MRet ((v,bs,gx),gh) ->
  gz_mode gx=GZ_READ /\ GzReadRun.gz_rdWB gx /\ Forall (fun b=>0<=b<256) bs.
Proof.
  intros mode retry extent hand wf run. rewrite model in run by assumption.
  destruct (GzErrorRun.gz_error_none_runL ZHooksD.G0 g 0 (gz_blks g) (GzipGetcInvokeAU.msgok m d lib p g hand)
    (Permutation_refl _) (ZHooksS.gs0 d) wf) as (h & gh1 & es1 & clear & _ & _ & _ & _ & _ & _ & _ & _ & wf1 & _ & ->).
  destruct (cleared_read (size*count) m d lib p g (GzRdSFuel.GZ_RD_SFUEL g) ltac:(lia) hand mode gh1 wf1)
    as ([data h1] & gh2 & es2 & read & _ & _ & _ & _ & _ & _ & _ & _ & _ & (((rh & _) & _) & wb & _) & octets).
  unfold tail,ZIface.sbind in run. rewrite clear in run;cbn [Prog.mbind] in run. rewrite read in run. injection run as _ <- <- _.
  exact (conj (proj1 rh) (conj wb octets)).
Qed.
Definition after_clear size count sf g (hk:ZHooksS.gzhooks ZHooksS.zgS) :=
  if size*count=?0 then @ZIface.sret ZHooksS.zgS _ (0,nil,g) else tail size count sf g hk.
Lemma request size count g hk : gz_mode g=GZ_READ -> gz_again g<>0 -> 0<=size*count<2^64 ->
  GzipFreadModel.fread size count g hk = ZIface.sbind (GzErrorS.gz_error_h hk g 0 None) (fun h=>after_clear size count (GzRdSFuel.GZ_RD_SFUEL g) h hk).
Proof.
  intros mode retry extent. unfold GzipFreadModel.fread,GzRdOpsM.gzfread_m,GzRdOpsM.gz_again_clear,after_clear.
  rewrite mode,Z.eqb_refl,(proj2 (Z.eqb_neq _ _) retry),Bool.andb_false_r;cbn [andb negb].
  rewrite (proj2 (Z.leb_gt (2^64) (size*count)) ltac:(lia)),Bool.andb_false_r;reflexivity.
Qed.
Lemma empty_facts size count g m d lib p v bs gx gh :
  gz_mode g=GZ_READ -> gz_again g<>0 -> size*count=0 -> handle m d lib p g -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  GzipFreadModel.fread size count g (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=Prog.MRet ((v,bs,gx),gh) ->
  gz_mode gx=GZ_READ /\ GzReadRun.gz_rdWB gx /\ Forall (fun b=>0<=b<256) bs.
Proof.
  intros mode retry zero hand wf run. rewrite request in run by (assumption || lia).
  destruct (GzErrorRun.gz_error_none_runL ZHooksD.G0 g 0 (gz_blks g) (GzipGetcInvokeAU.msgok m d lib p g hand)
    (Permutation_refl _) (ZHooksS.gs0 d) wf) as (h & gh1 & es1 & clear & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ->).
  unfold after_clear,ZIface.sbind in run. rewrite zero,Z.eqb_refl,clear in run. injection run as _ <- <- _.
  destruct ((proj1 (proj2 (proj1 hand))) mode) as (_ & _ & _ & wb & _). exact (conj mode (conj wb (Forall_nil _))).
Qed.
Section Model.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Lemma enter_request R m d lib p g size count st ms (E:_ -> _ -> _ -> _ -> Prop) Q :
  handle m d lib p g -> gz_mode g=GZ_READ -> gz_again g<>0 -> 0<=size*count<2^64 -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  impl R (GzOpenSAU.gz_error_zA resv g 0 None d) st E ms ->
  (forall h d1 s1 R1 ms1,E (h,d1) s1 R1 ms1 -> impl R1 (lift (after_clear size count (GzRdSFuel.GZ_RD_SFUEL g) h) d1) s1 Q ms1) ->
  impl R (GzipFreadModel.read resv size count g d) st Q ms.
Proof.
  intros hand mode retry extent wf first second.
  eapply ZliftTblA.zliftS_eqrunA with (m1:=fun hk=>ZIface.sbind (GzErrorS.gz_error_h hk g 0 None) (fun h=>after_clear size count (GzRdSFuel.GZ_RD_SFUEL g) h hk)).
  - symmetry;rewrite request by assumption;reflexivity.
  - eapply (GzLiftSeqA.gzl_seqA (ModelA.amallocD resv) ModelA.afreeD R _ _ ZHooksD.G0 (fun hk=>GzErrorS.gz_error_h hk g 0 None)
       (after_clear size count (GzRdSFuel.GZ_RD_SFUEL g)) d 0 0 8 8 (gz_blks g) _ gz_blks (fun _ _ _=>True) st E Q ms);try assumption.
    + exact (GzErrorRun.gz_error_none_runL ZHooksD.G0 g 0 (gz_blks g) (GzipGetcInvokeAU.msgok m d lib p g hand) (Permutation_refl _)).
    + intros h ks [_ ->]. unfold after_clear. destruct (size*count=?0);[apply RF.gz_runL_ret;auto;lia|]. unfold tail. eapply (RF.gz_runL_bind 8 8 0 0 ZHooksD.G0
        (Read.read_n (size*count) (cleared g) fuel (GzRdSFuel.GZ_RD_SFUEL g))
        (fun r _=>ZIface.sret (Result.items size r)));[lia|eapply cleared_read;eassumption || lia|].
      intros;apply RF.gz_runL_ret;auto;lia.
    + intros h;unfold after_clear;destruct (size*count=?0);[apply RF.gz_lfr_ret|]. unfold tail;apply RF.gz_lfr_bind;[apply GzReadLfrS.gz_read_m_lfr_rd|intros;apply RF.gz_lfr_ret].
Qed.
Lemma enter R m d lib p g size count st ms (E:_ -> _ -> _ -> _ -> Prop) Q :
  handle m d lib p g -> gz_mode g=GZ_READ -> gz_again g<>0 -> 0<size*count<2^64 -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  impl R (GzOpenSAU.gz_error_zA resv g 0 None d) st E ms ->
  (forall h d1 s1 R1 ms1,E (h,d1) s1 R1 ms1 -> impl R1 (lift (tail size count (GzRdSFuel.GZ_RD_SFUEL g) h) d1) s1 Q ms1) ->
  impl R (GzipFreadModel.read resv size count g d) st Q ms.
Proof.
  intros hand mode retry extent wf first second. eapply (enter_request R m d lib p g size count st ms E Q);
    first [assumption|lia|unfold after_clear;rewrite (proj2 (Z.eqb_neq (size*count) 0) ltac:(lia));exact second].
Qed.
Lemma read R size count sf g d s ms Q :
  impl R (lift (Read.read_n (size*count) g fuel sf) d) s (fun r=>Q (Result.items size (fst r),snd r)) ms ->
  impl R (lift (tail size count sf g) d) s Q ms.
Proof. unfold tail. eapply GzipGetcRefillModelAU.map_result;intros;reflexivity. Qed.
End Model.
