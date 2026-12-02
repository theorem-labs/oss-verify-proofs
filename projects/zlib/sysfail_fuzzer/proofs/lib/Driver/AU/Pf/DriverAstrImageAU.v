(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU SAU_fr_RK.
Local Open Scope Z_scope.

Lemma preserved {rc : runConstT} window m m' :
  munch window m m' -> wmono DAUSImg.psegsAUS m m' ->
  disjoint_from window AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  KeepDefsSAU.astr_okSAU m -> KeepDefsSAU.astr_okSAU m'.
Proof.
  intros frame writable apart valid. eapply SAU_fr_RK.astr_ok_keepSAU;[|exact valid].
  intros x in_buffer. change (AddrAUS.d_sc_astr<=x<AddrAUS.d_sc_astr+40001) in in_buffer.
  split;[|apply writable]. apply frame. rewrite Mem.wa_unsigned by lia.
  eapply disjoint_outside;[exact apart|lia].
Qed.
