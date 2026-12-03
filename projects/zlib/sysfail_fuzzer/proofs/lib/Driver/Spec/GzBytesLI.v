(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzBytesS GzBytesW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState ZHooksS GzErrorS StrError GzWrite_m GzSetparamsM GzReadM
  GzReadCarS GzBytesL GzBytesLC.
Import ListNotations.
Open Scope Z_scope.
Import GzBytesL.

Ltac discharge_w hk := first [ exact (GzBytesL.pm_gz_error_h hk) | exact GzBytesL.cb_strerror | assumption ].

 
 

Theorem pm_write0_I : forall {G : Type} (hk : ZHooksS.gzhooks G),
  forall g bs, PM g -> sm_post (fun r => PM (snd r)) (GzWrite_m.write0 hk g bs).
Proof. intros G hk. intros. eapply GzBytesL.pm_write0; discharge_w hk. Qed.

Theorem pm_wr_out_I : forall {G : Type} (hk : ZHooksS.gzhooks G),
  forall fuel g, PM g -> sm_post (fun r => PM (snd r)) (GzWrite_m.wr_out hk fuel g).
Proof. intros G hk. intros. eapply GzBytesL.pm_wr_out; discharge_w hk. Qed.

Theorem pm_wr_direct_I : forall {G : Type} (hk : ZHooksS.gzhooks G),
  forall fuel g ext, PM g -> sm_post (fun r => PM (snd (fst r))) (GzWrite_m.wr_direct hk fuel g ext).
Proof. intros G hk. intros. eapply GzBytesL.pm_wr_direct; discharge_w hk. Qed.

Theorem pm_dloop_I : forall {G : Type} (hk : ZHooksS.gzhooks G),
  forall fuel g ext flush ret, PM g -> sm_post (fun r => PM (snd (fst r))) (GzWrite_m.dloop hk fuel g ext flush ret).
Proof. intros G hk. intros. eapply GzBytesL.pm_dloop; discharge_w hk. Qed.

Theorem pm_werr_I : forall {G : Type} (hk : ZHooksS.gzhooks G),
  forall g, PM g -> sm_post PM (GzWrite_m.werr hk (GzErrorS.gz_error_h hk) StrError.strerror_m g).
Proof. intros G hk. intros. eapply GzBytesL.pm_werr; discharge_w hk. Qed.

Theorem pm_gz_init_m_I : forall {G : Type} (hk : ZHooksS.gzhooks G),
  forall g, PM g -> sm_post (fun r => PM (snd r)) (GzWrite_m.gz_init_m hk (GzErrorS.gz_error_h hk) g).
Proof. intros G hk. intros. eapply GzBytesL.pm_gz_init_m; discharge_w hk. Qed.

Theorem pm_gz_comp_tail_I : forall {G : Type} (hk : ZHooksS.gzhooks G),
  forall g ext flush, PM g -> sm_post (fun r => PM (snd (fst r))) (GzWrite_m.gz_comp_tail hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ext flush).
Proof. intros G hk. intros. eapply GzBytesL.pm_gz_comp_tail; discharge_w hk. Qed.

Theorem pm_gz_comp_x_I : forall {G : Type} (hk : ZHooksS.gzhooks G),
  forall g ext flush, PM g -> sm_post (fun r => PM (snd (fst r))) (GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ext flush).
Proof. intros G hk. intros. eapply GzBytesL.pm_gz_comp_x; discharge_w hk. Qed.

Theorem pm_gz_comp_m_I : forall {G : Type} (hk : ZHooksS.gzhooks G),
  forall g flush, PM g -> sm_post (fun r => PM (snd r)) (GzWrite_m.gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g flush).
Proof. intros G hk. intros. eapply GzBytesL.pm_gz_comp_m; discharge_w hk. Qed.

Theorem pm_zero_loop_I : forall {G : Type} (hk : ZHooksS.gzhooks G),
  forall fuel first g, PM g -> sm_post (fun r => PM (snd r)) (GzWrite_m.zero_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m fuel first g).
Proof. intros G hk. intros. eapply GzBytesL.pm_zero_loop; discharge_w hk. Qed.

Theorem pm_gz_zero_m_I : forall {G : Type} (hk : ZHooksS.gzhooks G),
  forall g, PM g -> sm_post (fun r => PM (snd r)) (GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g).
Proof. intros G hk. intros. eapply GzBytesL.pm_gz_zero_m; discharge_w hk. Qed.

Theorem pm_wbuf_loop_I : forall {G : Type} (hk : ZHooksS.gzhooks G),
  forall fuel g src len put, PM g -> sm_post (fun r => PM (snd r)) (GzWrite_m.wbuf_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m fuel g src len put).
Proof. intros G hk. intros. eapply GzBytesL.pm_wbuf_loop; discharge_w hk. Qed.

Theorem pm_wdir_loop_I : forall {G : Type} (hk : ZHooksS.gzhooks G),
  forall fuel g src len put, PM g -> sm_post (fun r => PM (snd r)) (GzWrite_m.wdir_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m fuel g src len put).
Proof. intros G hk. intros. eapply GzBytesL.pm_wdir_loop; discharge_w hk. Qed.

Theorem pm_gz_write_m_I : forall {G : Type} (hk : ZHooksS.gzhooks G),
  forall g a src len, PM g -> sm_post (fun r => PM (snd r)) (GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len).
Proof. intros G hk. intros. eapply GzBytesL.pm_gz_write_m; discharge_w hk. Qed.

Theorem pm_gzwrite_m_I : forall {G : Type} (hk : ZHooksS.gzhooks G),
  forall g a src len, PM g -> sm_post (fun r => PM (snd r)) (GzWrite_m.gzwrite_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len).
Proof. intros G hk. intros. eapply GzBytesL.pm_gzwrite_m; discharge_w hk. Qed.

Theorem pm_gzsetparams_m_I : forall {G : Type} (hk : ZHooksS.gzhooks G),
  forall g level strategy, PM g -> sm_post (fun r => PM (snd r)) (GzSetparamsM.gzsetparams_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g level strategy).
Proof. intros G hk. intros. eapply GzBytesL.pm_gzsetparams_m; discharge_w hk. Qed.


 
 

Ltac discharge_r2 garb Hg HIw HIz HIs HRw HRz HRs HFw HFo HFz HFs :=
  first
  [ intros ? ? ? ? ?; apply GzBytesL.rb_gz_error_h;
      [ intros ?; apply (GzBytesL.hooksS_free_keep (fun s => Forall (fun c => 0 <= c < 256) (SysState.s_bytes s)))
      | intros ?; apply (GzBytesL.hooksS_malloc_keep (fun s => Forall (fun c => 0 <= c < 256) (SysState.s_bytes s)))
      | assumption | assumption ]
  | exact GzBytesL.cb_strerror
  | exact (GzBytesL.hooksS_read_bytes garb)
  | intros ?; exact (GzBytesL.hooksS_set_errno_keep (fun s => Forall (fun c => 0 <= c < 256) (SysState.s_bytes s)) garb _)
  | exact (GzBytesL.hooksS_errno_keep (fun s => Forall (fun c => 0 <= c < 256) (SysState.s_bytes s)) garb)
  | exact (GzBytesLC.gbo_gz_look_m_hooksS HIw HIz HIs HRw HRz HRs HFw HFo HFz HFs garb Hg)
  | intros ? ? ? ? ?; eapply (GzBytesLC.gbo_gz_decomp_m_hooksS HIw HIz HIs HRw HRz HRs HFw HFo HFz HFs garb Hg);
      assumption ].

Theorem gbo_gz_fetch_m_hooksS :
  GzReadCarS.gz_init2_wb_stmt -> GzReadCarS.gz_init2_zrng_stmt -> GzReadCarS.gz_init2_sys_stmt ->
  GzReadCarS.gz_resetH_wb_stmt -> GzReadCarS.gz_resetH_zrng_stmt -> GzReadCarS.gz_resetH_sys_stmt ->
  GzReadCarS.gz_inflate_hm_wb_zc_stmt -> GzReadCarS.gz_inflate_hm_olen_stmt -> GzReadCarS.gz_inflate_hm_zrng_stmt ->
  GzReadCarS.gz_inflate_hm_sys_stmt ->
  forall garb, (forall t k, 0 <= garb t k < 256) ->
  forall dfuel fuel g, GzBytesL.RB GzBytesLC.WBc g ->
    GzBytesL.sm_postI GzBytesLC.Ib (fun r => GzBytesL.RB GzBytesLC.WBc (snd r))
      (GzReadM.gz_fetch_m StrError.strerror_m (@GzErrorS.gz_error_h)
         (@GzReadM.gz_look_m StrError.strerror_m (@GzErrorS.gz_error_h))
         (fun G hk => @GzReadM.gz_decomp_m StrError.strerror_m (@GzErrorS.gz_error_h) G hk dfuel)
         (ZHooksS.hooksS garb) fuel g).
Proof.
  intros HIw HIz HIs HRw HRz HRs HFw HFo HFz HFs garb Hg dfuel fuel g H.
  apply (GzBytesL.gbo_gz_fetch_m StrError.strerror_m (@GzErrorS.gz_error_h)
           (@GzReadM.gz_look_m StrError.strerror_m (@GzErrorS.gz_error_h))
           (fun G hk => @GzReadM.gz_decomp_m StrError.strerror_m (@GzErrorS.gz_error_h) G hk dfuel)
           (ZHooksS.hooksS garb) GzBytesLC.Ib GzBytesLC.WBc);
    try exact H; discharge_r2 garb Hg HIw HIz HIs HRw HRz HRs HFw HFo HFz HFs.
Qed.

Theorem gbo_gz_fetch_loop_hooksS :
  GzReadCarS.gz_init2_wb_stmt -> GzReadCarS.gz_init2_zrng_stmt -> GzReadCarS.gz_init2_sys_stmt ->
  GzReadCarS.gz_resetH_wb_stmt -> GzReadCarS.gz_resetH_zrng_stmt -> GzReadCarS.gz_resetH_sys_stmt ->
  GzReadCarS.gz_inflate_hm_wb_zc_stmt -> GzReadCarS.gz_inflate_hm_olen_stmt -> GzReadCarS.gz_inflate_hm_zrng_stmt ->
  GzReadCarS.gz_inflate_hm_sys_stmt ->
  forall garb, (forall t k, 0 <= garb t k < 256) ->
  forall dfuel fuel g, GzBytesL.RB GzBytesLC.WBc g ->
    GzBytesL.sm_postI GzBytesLC.Ib (fun r => GzBytesL.RB GzBytesLC.WBc (snd r))
      (GzReadM.gz_fetch_loop StrError.strerror_m (@GzErrorS.gz_error_h)
         (@GzReadM.gz_look_m StrError.strerror_m (@GzErrorS.gz_error_h))
         (fun G hk => @GzReadM.gz_decomp_m StrError.strerror_m (@GzErrorS.gz_error_h) G hk dfuel)
         (ZHooksS.hooksS garb) fuel g).
Proof.
  intros HIw HIz HIs HRw HRz HRs HFw HFo HFz HFs garb Hg dfuel fuel g H.
  apply (GzBytesL.gbo_gz_fetch_loop StrError.strerror_m (@GzErrorS.gz_error_h)
           (@GzReadM.gz_look_m StrError.strerror_m (@GzErrorS.gz_error_h))
           (fun G hk => @GzReadM.gz_decomp_m StrError.strerror_m (@GzErrorS.gz_error_h) G hk dfuel)
           (ZHooksS.hooksS garb) GzBytesLC.Ib GzBytesLC.WBc);
    try exact H; discharge_r2 garb Hg HIw HIz HIs HRw HRz HRs HFw HFo HFz HFs.
Qed.
