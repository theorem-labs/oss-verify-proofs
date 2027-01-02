(*                         (                                        ,            's YES       ): PROOF of the AU site
                             (                                             , placed).             green, placed ASan twin
   D17b/DUA/Tr2/Sp/A_allocinjF.v          (             ; the 11-15 A_allocinjF relabelled), lemma                       , whose
   statement is the site statement over the ASan image. Carried to the AU image by names only: AddrA -> AddrAU, DAImg ->
   DAUImg, D17b/DUA/Tr2 -> D17b/DUAU/Tr2; the proof text unchanged except the extension-length address, named here by
   AddrAU.d_tramp_ext_len (= PAEF_BLOCK + 16, checked by value). The r2 AU tramp_alloc_extend is the same 22 instructions
   (checked by disassembly when the site was stated). The NULL path skips the memcpy call. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import A_allocinj_extend_null_spec_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Theorem A_aef_extend_null_spec_r2_proof : A_aef_extend_null_spec_r2_stmt.
Proof.
  unfold A_aef_extend_null_spec_r2_stmt.
  intros until ext. intros ST LO LOI EL EXT MI SZS SHS -> -> RSTK RIMG.
  unfold paef_extend_entry, PAEF_BLOCK, PAEF_EXT, AEF_EXT_STK in *.
  match type of EL with rw_cells _ _ ?A _ => replace A with AddrAU.d_tramp_ext_len%Z in EL by reflexivity end.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  unfold stk_shz0, shz0 in SZS.
  assert (SZL : shadow_of (bv_unsigned sp - (16 + 4096)) + Z.of_nat (length (repeat (Z_to_bv 8 0) (nshz (bv_unsigned sp - (16 + 4096)) (16 + 4096))))
                <= shadow_of (bv_unsigned sp) + 1).
  { rewrite repeat_length. unfold shadow_of, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
  assert (SZ0 : AddrAU.img_hi <= shadow_of (bv_unsigned sp - (16 + 4096))).
  { unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
  pose proof (munch_refl [(bv_unsigned sp - (16 + 4096), bv_unsigned sp);
                          (shadow_of (bv_unsigned sp - (16 + 4096)), shadow_of (bv_unsigned sp));
                          (AddrAU.d_tramp_ext, AddrAU.d_tramp_ext + 4096); (AddrAU.d_tramp_armed + 16, AddrAU.d_tramp_armed + 24)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. zstep. zstep. if_true.
  carve_frame 16%nat ST.
  zstep. zstep. zstep. zstep. zstep.
  match goal with |- context [Z_to_bv 64 (Z.land ?x 0)] => replace (Z.land x 0) with 0%Z by (rewrite Z.land_0_r; reflexivity) end.
  zstep. if_true.
  zstep. zstep.
  zstep. zstep. zstep. release_frame FR ST (bv_unsigned sp). zstep.
  apply evtF_done. unfold A_aef_extend_post, PAEF_BLOCK, PAEF_EXT, AEF_EXT_STK.
  do 16 eexists. split; [reflexivity|].
  repeat (split; [eassumption|]). eassumption.
Qed.
