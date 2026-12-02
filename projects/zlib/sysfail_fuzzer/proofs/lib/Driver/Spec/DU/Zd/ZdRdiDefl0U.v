(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader DeflateState Deflate DeflateInv
  DeflateGz RefDeflateRel DeflInvCore DeflInvMain DeflateDeq DeflateDeqLz DeflateDeqCore DeflateDeqHarness.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateDeqAny.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdDeqDeflate2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcHwlU.
Local Open Scope Z_scope.

 
Lemma pbl_DI : forall s, DI s -> 512 <= ds_lit_bufsize s * 4.
Proof.
  intros s [C _]. rewrite (cf_lbs _ C). pose proof (cf_hbits _ C) as H.
  assert (128 <= 2 ^ (ds_hash_bits s - 1)) by (change 128 with (2 ^ 7); apply Z.pow_le_mono_r; lia). lia.
Qed.

 
Lemma adler_gm : forall gzh ds zc f,
  zs_adler (zr_strm (snd (deflate_gm gzh ds zc f))) = cs_adler (ds_strm (fst (deflate_gm gzh ds zc f))).
Proof. intros gzh ds zc f. unfold deflate_gm. cbv zeta. destruct (deflate_core_g gzh _ f) as [X r]. reflexivity. Qed.



Theorem rdi0_deflate : forall gzh ds zc f, ds_gzhead ds = 0 ->
  ds_status ds <> EXTRA_STATE -> ds_status ds <> NAME_STATE -> ds_status ds <> COMMENT_STATE -> ds_status ds <> HCRC_STATE ->
  dwf ds -> DI ds -> HWI ds -> zcall_ok zc -> 0 <= f < 16 -> DADLER2 (ds_wrap ds) (zs_adler (zc_strm zc)) ->
  dwf (fst (deflate_gm gzh ds zc f)) /\ DI (fst (deflate_gm gzh ds zc f)) /\ HWI (fst (deflate_gm gzh ds zc f))
  /\ DADLER2 (ds_wrap (fst (deflate_gm gzh ds zc f))) (zs_adler (zr_strm (snd (deflate_gm gzh ds zc f)))).
Proof.
  intros gzh ds zc f G N1 N2 N3 N4 DW DI0 HW ZC HF AD.
  pose proof (pbl_DI ds DI0) as HP.
  rewrite adler_gm.
  rewrite (ZdDeqDeflate2U.deflate_gm_m gzh ds zc f G N1 N2 N3 N4).
  destruct (DeflateDeqAny.deflate_m_rel_any tfb_safe_holds tfb_room_holds smatch_mid_holds slit_mid_holds
              stail_mid_holds ds ds zc f HP (conj DW (conj ZC (conj HF (conj AD DI0))))
              (conj (ZcHwlU.DREL_refl_DI ds DI0) HW)) as (_ & _ & HW1).
  rewrite ZdDeqDeflate2U.deflate_m_fst in HW1 |- *.
  pose proof (deflate_DI ds zc f HP DW DI0 ZC HF AD) as X. cbv zeta in X. destruct X as (OK & D1 & AD1).
  unfold deflate_okG in OK. cbv zeta in OK. destruct OK as (_ & DW1 & _).
  revert DW1 D1 AD1 HW1.
  generalize (deflate_core (set_strm ds (cstrm_of_call zc)) f) as r. intros [s1 rc] DW1 D1 AD1 HW1. cbn [fst snd] in *.
  exact (conj DW1 (conj D1 (conj HW1 AD1))).
Qed.
