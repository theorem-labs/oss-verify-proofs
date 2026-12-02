(*              (Part D, C1,           ): ZdNormT.srep_at_normT at the zc hooks (HK_ZC), for C1's DFACTS: the normal
   twin has the same representation as the twin. The proof is ZdNormT's with the zc _hz instance. NEW. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdNormT.

Lemma srep_at_normT : forall (m : word -> option byte) L HA pv z X S p gh,
  ZdRepU.srep_at_hz AddrU.f_zcalloc AddrU.f_zcfree 0 m L HA pv z X S p gh ->
  ZdRepU.srep_at_hz AddrU.f_zcalloc AddrU.f_zcfree 0 m L HA pv z (normT X) S p gh.
Proof.
  intros m L HA pv z X S p gh H. unfold ZdRepU.srep_at_hz in *.
  destruct H as (ZS & PS & S0 & S8 & SH & GZ & SC & AR & TL & RG & SZ & BY & WA & PA & HDA & PBA & BL & WR & AP & IV).
  split; [exact ZS|]. split; [exact PS|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|].
  split; [rewrite nT_gzhead; exact GZ|].
  split; [exact (scalars_normT m S p X gh SC)|].
  split; [exact (arrays_normT m S X AR)|].
  split; [exact (tl_normT X TL)|].
  split; [exact (rg_normT X RG)|].
  split; [exact (sz_normT X SZ)|].
  split; [exact (by_normT X BY)|].
  split; [exact (wa_normT m p X WA)|].
  split; [exact (prevA_normT m p X PA)|].
  split; [exact (headA_normT m p X HDA)|].
  split; [exact (pba_normT m p X PBA)|].
  split; [exact (bl_normT _ L X S p BL)|].
  split; [exact (wr_normT m X S p WR)|].
  split; [exact (ap_normT pv S p X AP)|].
  exact (iv_normT X S p IV).
Qed.
