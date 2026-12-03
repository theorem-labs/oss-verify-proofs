(*         (the PBL threading,           ): DEQ_PBL_SMALL on U, PROVED. Under the threading (       's form (b), weaken
   in place), ZdDeflSplitRU's dfacts_g0R / dfacts_gnR take `512 <= PBL`, and DI's cf_lbs (lit_bufsize =
   2^(hash_bits - 1), hash_bits >= 8) gives that at every state: the union's small branch is its big branch.
   pbl_small0_U / pbl_smallG_U discharge ZdDeflUnionU's PBLS0 / PBLSG (ZdLib3DUok); pbl_small0_Zc discharges C1's
   PBLS0 at the zc hooks (ZdC1U.pbl_small0_stmtZc, from ZdDeflSplitR0ZcU.dfacts_g0R). NEW. *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvGU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflSplitRU ZdDeflUnionU ZdDeflSplitR0ZcU ZdC1U.
Local Open Scope Z_scope.

(** DI's configuration: lit_bufsize = 2^(hash_bits - 1) >= 128, so PBL >= 512 *)
Lemma DI_pbl512 : forall ds, DI ds -> 512 <= ds_lit_bufsize ds * 4.
Proof.
  intros ds [C _]. rewrite (cf_lbs _ C). pose proof (cf_hbits _ C) as H.
  assert (P : 2 ^ 7 <= 2 ^ (ds_hash_bits ds - 1)) by (apply Z.pow_le_mono_r; lia).
  change (2 ^ 7) with 128 in P. lia.
Qed.

(** hn touches the status, the record and the bit buffer only *)
Lemma hn_lit_bufsize : forall ds, ds_lit_bufsize (hn ds) = ds_lit_bufsize ds.
Proof. intros ds. unfold hn, hs, zb, sg. destruct (hz ds); destruct ds; reflexivity. Qed.

Lemma DIG_pbl512 : forall ds, DIG ds -> 512 <= ds_lit_bufsize ds * 4.
Proof. intros ds [D _]. rewrite <- hn_lit_bufsize. exact (DI_pbl512 _ D). Qed.

Theorem pbl_small0_U : ZdDeflUnionU.pbl_small0_stmtU.
Proof.
  intros m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD G0 DW DI0 HW _ AD BSL IBV.
  exact (ZdDeflSplitRU.dfacts_g0R m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD G0
           DW DI0 HW (DI_pbl512 ds DI0) AD BSL IBV).
Qed.

Theorem pbl_smallG_U : ZdDeflUnionU.pbl_smallG_stmtU.
Proof.
  intros m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD G1 DG W HW _ AD BY.
  exact (ZdDeflSplitRU.dfacts_gnR m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD G1
           DG W HW (DIG_pbl512 ds DG) AD BY).
Qed.

Theorem pbl_small0_Zc : ZdC1U.pbl_small0_stmtZc.
Proof.
  intros m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD G0 DW DI0 HW _ AD BSL IBV.
  exact (ZdDeflSplitR0ZcU.dfacts_g0R m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD G0
           DW DI0 HW (DI_pbl512 ds DI0) AD BSL IBV).
Qed.
