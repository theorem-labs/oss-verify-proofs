(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateState Inflate InflateSync InflateHead GzHeader InflateInvCall.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState ZHooksS GzErrorS StrError GzReadM GzReadCarS GzBytesL GzBytesZ.
Import ListNotations.
Open Scope Z_scope.

Definition WBc (z : zstrm) (st : InflateState.inflate_state) : Prop := GzReadCarS.wb st /\ GzReadCarS.zrng z.
Definition Ib (gh : ZHooksS.zgS) : Prop := Forall (fun c => 0 <= c < 256) (SysState.s_bytes (ZHooksS.gs_sys gh)).

Lemma zcall_ok_of : forall inp ao z, Forall (fun c => 0 <= c < 256) inp -> Z.of_nat (length inp) <= 65536 ->
  0 <= ao < 4294967296 -> GzReadCarS.zrng z -> InflateInvCall.zcall_ok (mkZCall inp ao z).
Proof.
  intros inp ao z HB HL HA (Z1 & Z2 & Z3 & Z4). unfold InflateInvCall.zcall_ok. cbn [zc_input zc_avail_out zc_strm].
  unfold zlength. repeat split; try assumption; try lia.
Qed.

Lemma hini_hooksS : GzReadCarS.gz_init2_wb_stmt -> GzReadCarS.gz_init2_zrng_stmt -> GzReadCarS.gz_init2_sys_stmt ->
  forall garb z, GzBytesL.sm_postI Ib
    (fun r => match fst r with Some st => WBc (zr_strm (snd r)) st | None => True end)
    (Inflate.inflateInit2_m InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS garb)) (mkZCall [] 0 z) 31).
Proof.
  intros HW HZ HS garb z gh [ost zr] gh' HI E. split.
  - cbn [fst snd]. destruct ost as [st|]; [| exact Logic.I].
    split; [exact (HW _ _ z gh st zr gh' E)| exact (HZ _ _ z gh st zr gh' E)].
  - unfold Ib. rewrite (HS garb z gh _ gh' E). exact HI.
Qed.

Lemma hrst_hooksS : GzReadCarS.gz_resetH_wb_stmt -> GzReadCarS.gz_resetH_zrng_stmt -> GzReadCarS.gz_resetH_sys_stmt ->
  forall garb st z, WBc z st -> GzBytesL.sm_postI Ib (fun r => WBc (snd (fst r)) (fst (fst r)))
    (InflateSync.inflateResetH_m (ZHooksS.gh_z (ZHooksS.hooksS garb)) st z).
Proof.
  intros HW HZ HS garb st z [Hwb Hzr] gh [[st' z'] rc] gh' HI E. split.
  - cbn [fst snd]. split; [exact (HW _ _ st z gh st' z' rc gh' Hwb E)| exact (HZ _ _ st z gh st' z' rc gh' Hzr E)].
  - unfold Ib. rewrite (HS garb st z gh _ gh' E). exact HI.
Qed.

Lemma hinf_hooksS : GzReadCarS.gz_inflate_hm_wb_zc_stmt -> GzReadCarS.gz_inflate_hm_olen_stmt ->
  GzReadCarS.gz_inflate_hm_zrng_stmt -> GzReadCarS.gz_inflate_hm_sys_stmt ->
  forall garb st inp ao z, WBc z st -> Forall (fun c => 0 <= c < 256) inp -> Z.of_nat (length inp) <= 65536 ->
    0 <= ao < 4294967296 ->
    GzBytesL.sm_postI Ib
      (fun ri => Forall (fun c => 0 <= c < 256) (zr_output (snd (fst ri))) /\ WBc (zr_strm (snd (fst ri))) (fst (fst ri))
                 /\ Z.of_nat (length (zr_output (snd (fst ri)))) <= ao)
      (InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS garb)) st (mkZCall inp ao z) Z_NO_FLUSH
         GzHeader.gz_header_zero).
Proof.
  intros HW HO HZ HS garb st inp ao z [Hwb Hzr] HB HL HA gh [[st' zr] hd'] gh' HI E.
  pose proof (zcall_ok_of inp ao z HB HL HA Hzr) as ZC.
  destruct (HW _ _ st inp ao z gh st' zr hd' gh' Hwb HL ZC E) as [Hout Hwb'].
  pose proof (HO _ _ st inp ao z gh st' zr hd' gh' (proj1 Hwb) HL ZC E) as Hlen.
  pose proof (HZ _ _ st inp ao z gh st' zr hd' gh' (proj1 Hwb) HL ZC E) as Hzr'.
  split.
  - cbn [fst snd]. split; [exact Hout| split; [split; assumption| exact Hlen]].
  - unfold Ib. rewrite (HS garb st inp ao z gh _ gh' E). exact HI.
Qed.

 



Ltac discharge_read garb Hg HIw HIz HIs HRw HRz HRs HFw HFo HFz HFs :=
  first
  [ intros ? ? ? ? ?; apply GzBytesL.rb_gz_error_h;
      [ intros ?; apply (GzBytesL.hooksS_free_keep (fun s => Forall (fun c => 0 <= c < 256) (SysState.s_bytes s)))
      | intros ?; apply (GzBytesL.hooksS_malloc_keep (fun s => Forall (fun c => 0 <= c < 256) (SysState.s_bytes s)))
      | assumption | assumption ]
  | exact GzBytesL.cb_strerror
  | exact GzBytesZ.cb_zmsg
  | exact (GzBytesL.hooksS_read_bytes garb)
  | intros ?; exact (GzBytesL.hooksS_malloc_bytes (fun s => Forall (fun c => 0 <= c < 256) (SysState.s_bytes s)) garb _ Hg)
  | intros ?; exact (GzBytesL.hooksS_free_keep (fun s => Forall (fun c => 0 <= c < 256) (SysState.s_bytes s)) garb _)
  | intros ?; exact (GzBytesL.hooksS_set_errno_keep (fun s => Forall (fun c => 0 <= c < 256) (SysState.s_bytes s)) garb _)
  | exact (GzBytesL.hooksS_errno_keep (fun s => Forall (fun c => 0 <= c < 256) (SysState.s_bytes s)) garb)
  | exact (hini_hooksS HIw HIz HIs garb)
  | exact (hrst_hooksS HRw HRz HRs garb)
  | exact (hinf_hooksS HFw HFo HFz HFs garb) ].

Theorem gbo_gz_decomp_m_hooksS :
  GzReadCarS.gz_init2_wb_stmt -> GzReadCarS.gz_init2_zrng_stmt -> GzReadCarS.gz_init2_sys_stmt ->
  GzReadCarS.gz_resetH_wb_stmt -> GzReadCarS.gz_resetH_zrng_stmt -> GzReadCarS.gz_resetH_sys_stmt ->
  GzReadCarS.gz_inflate_hm_wb_zc_stmt -> GzReadCarS.gz_inflate_hm_olen_stmt -> GzReadCarS.gz_inflate_hm_zrng_stmt ->
  GzReadCarS.gz_inflate_hm_sys_stmt ->
  forall garb, (forall t k, 0 <= garb t k < 256) ->
  forall fuel g tgt n, GzBytesL.RB WBc g -> 0 <= n < 4294967296 ->
    GzBytesL.sm_postI Ib (fun r => GzBytesL.RB WBc (snd r))
      (GzReadM.gz_decomp_m StrError.strerror_m (@GzErrorS.gz_error_h) (ZHooksS.hooksS garb) fuel g tgt n).
Proof.
  intros HIw HIz HIs HRw HRz HRs HFw HFo HFz HFs garb Hg fuel g tgt n H Hn.
  apply (GzBytesL.gbo_gz_decomp_m StrError.strerror_m (@GzErrorS.gz_error_h) (ZHooksS.hooksS garb) Ib WBc);
    try exact H; try exact Hn; discharge_read garb Hg HIw HIz HIs HRw HRz HRs HFw HFo HFz HFs.
Qed.

Theorem gbo_gz_look_m_hooksS :
  GzReadCarS.gz_init2_wb_stmt -> GzReadCarS.gz_init2_zrng_stmt -> GzReadCarS.gz_init2_sys_stmt ->
  GzReadCarS.gz_resetH_wb_stmt -> GzReadCarS.gz_resetH_zrng_stmt -> GzReadCarS.gz_resetH_sys_stmt ->
  GzReadCarS.gz_inflate_hm_wb_zc_stmt -> GzReadCarS.gz_inflate_hm_olen_stmt -> GzReadCarS.gz_inflate_hm_zrng_stmt ->
  GzReadCarS.gz_inflate_hm_sys_stmt ->
  forall garb, (forall t k, 0 <= garb t k < 256) ->
  forall g, GzBytesL.RB WBc g ->
    GzBytesL.sm_postI Ib (fun r => GzBytesL.RB WBc (snd r))
      (GzReadM.gz_look_m StrError.strerror_m (@GzErrorS.gz_error_h) (ZHooksS.hooksS garb) g).
Proof.
  intros HIw HIz HIs HRw HRz HRs HFw HFo HFz HFs garb Hg g H.
  apply (GzBytesL.gbo_gz_look_m StrError.strerror_m (@GzErrorS.gz_error_h) (ZHooksS.hooksS garb) Ib WBc);
    try exact H; discharge_read garb Hg HIw HIz HIs HRw HRz HRs HFw HFo HFz HFs.
Qed.
