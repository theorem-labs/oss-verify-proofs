(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import A_u16 ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import A_flag A_u16f.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require Import U_u32. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require Import H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
Lemma u32_u16 : forall fe payload pc0,
  u32_fun fe payload pc0
  = (fst (u16_fun fe payload pc0) + 65536 * fst (u16_fun fe payload (snd (u16_fun fe payload pc0))),
     snd (u16_fun fe payload (snd (u16_fun fe payload pc0)))).
Proof.
  intros fe payload pc0. unfold u32_fun, u16_fun.
  destruct (obyte fe payload pc0) as [a pc1]. destruct (obyte fe payload pc1) as [b pc2].
  simpl. destruct (obyte fe payload pc2) as [c pc3]. destruct (obyte fe payload pc3) as [d pc4].
  simpl. f_equal. lia.
Qed.

 
Lemma u32_combine : forall v payload, mv_pc v <= mv_frame_end v ->
  Z.lor (Z.shiftl (u16_val (set_pc v (u16_pc v payload)) payload mod 18446744073709551616) 16 mod 18446744073709551616)
        (u16_val v payload mod 18446744073709551616) mod 4294967296 = u32_val v payload.
Proof.
  intros v payload LE.
  pose proof (u16_bounds (mv_frame_end v) payload (mv_pc v) LE) as [RA PA].
  set (pc1 := snd (u16_fun (mv_frame_end v) payload (mv_pc v))) in *.
  pose proof (u16_bounds (mv_frame_end v) payload pc1 ltac:(lia)) as [RB _].
  unfold u32_val. rewrite u32_u16. cbn [fst]. fold pc1.
  unfold u16_val, u16_pc in *. cbn [mv_frame_end mv_pc set_pc]. fold pc1.
  set (a := fst (u16_fun (mv_frame_end v) payload (mv_pc v))) in *.
  set (b := fst (u16_fun (mv_frame_end v) payload pc1)) in *.
  rewrite (Z.mod_small a) by lia. rewrite (Z.mod_small b) by lia.
  rewrite shl_mod64_small by lia. rewrite lor_pow2 by lia. rewrite Z.mod_small by lia. lia.
Qed.

 
Lemma shz0_munch : forall segs W m m' P len, 0 <= P -> P + len <= 2 ^ 47 -> 0 < len ->
  (forall x, SHB <= x < HIGHMEM_LO -> outside W x) ->
  shz0 segs m P len -> munch W m m' -> shz0 segs m' P len.
Proof.
  intros segs W m m' P len HP HE HL HW H MU. unfold shz0, u8ro in *.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact H| exact MU|].
  intros i Hi. rewrite repeat_length in Hi. apply HW. unfold nshz, shadow_of, SHB, HIGHMEM_LO in *.
  rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia.
Qed.

Lemma shz_munch : forall segs W m m' P len, 0 <= P -> P + len <= 2 ^ 47 -> 0 < len ->
  (forall x, SHB <= x < HIGHMEM_LO -> outside W x) ->
  shz segs m P len -> munch W m m' -> shz segs m' P len.
Proof.
  intros segs W m m' P len HP HE HL HW (r & LAST & H) MU. exists r. split; [exact LAST|]. unfold u8ro in *.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact H| exact MU|].
  intros i Hi. unfold shz_bytes in Hi. rewrite length_app, repeat_length in Hi. cbn [length] in Hi.
  apply HW. unfold nshz, shadow_of, SHB, HIGHMEM_LO in *.
  rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia.
Qed.
