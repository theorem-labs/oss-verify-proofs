(*              (Part D, C1p,           ): ZdNormTP.srep_at_normTP at P's zc hooks (HK_ZC), for C1p's DFACTS: the
   normal twin has the same representation as the twin. The proof is ZdNormTP's with the zc _hz instance. NEW. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import ZdNormTP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdNormT.

Lemma srep_at_normTP : forall (m : word -> option byte) L HA pv z X S p gh,
  ZdRepP.srep_at_hz AddrP.f_zcalloc AddrP.f_zcfree 0 m L HA pv z X S p gh ->
  ZdRepP.srep_at_hz AddrP.f_zcalloc AddrP.f_zcfree 0 m L HA pv z (normT X) S p gh.
Proof.
  intros m L HA pv z X S p gh H. unfold ZdRepP.srep_at_hz in *.
  destruct H as (ZS & PS & S0 & S8 & SH & GZ & SC & AR & TL & RG & SZ & BY & WA & PA & HDA & PBA & BL & WR & AP & IV).
  split; [exact ZS|]. split; [exact PS|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|].
  split; [rewrite nT_gzhead; exact GZ|].
  split; [exact (scalars_normTP m S p X gh SC)|].
  split; [exact (arrays_normTP m S X AR)|].
  split; [exact (tl_normTP X TL)|].
  split; [exact (rg_normTP X RG)|].
  split; [exact (sz_normTP X SZ)|].
  split; [exact (by_normTP X BY)|].
  split; [exact (wa_normTP m p X WA)|].
  split; [exact (prevA_normTP m p X PA)|].
  split; [exact (headA_normTP m p X HDA)|].
  split; [exact (pba_normTP m p X PBA)|].
  split; [exact (bl_normTP _ L X S p BL)|].
  split; [exact (wr_normTP m X S p WR)|].
  split; [exact (ap_normTP pv S p X AP)|].
  exact (iv_normTP X S p IV).
Qed.
