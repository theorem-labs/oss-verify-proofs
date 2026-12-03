(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require F_strerror.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AImg RtCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import ErrorStringTableAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
Section Walk.
Context {rc : runConstT}.
Lemma lookup RNG Q
      (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (e : Z) (locale : word) :
  -2^31 <= e < 2^31 -> 48 <= bv_unsigned tp ->
  ro_cells asegs m (bv_unsigned tp - 48) [C8 locale] ->
  ro_cells asegs m (bv_unsigned locale + 40) [C8 (Z_to_bv 64 0)] ->
  mem_inv asegs m -> rng_aimg RNG ->
  rng RNG (bv_unsigned tp - 48) 8 -> rng RNG (bv_unsigned locale + 40) 8 ->
  (forall ptr tmp : word,
    AddrAUS.d_errmsgstr <= bv_unsigned ptr ->
    bv_unsigned ptr + Z.of_nat (length (StrError.strerror_m e)) + 1 <= AddrAUS.d_errmsgstr + AddrAUS.dz_errmsgstr ->
    bytes_at asegs m (bv_unsigned ptr) (map (Z_to_bv 8) (StrError.strerror_m e ++ [0])) ->
    evtF asegs RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 ptr (Z_to_bv 64 0) tmp a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 AddrAUS.f___lctrans_impl) fc None m (seg_rom asegs))) ->
  evtF asegs RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 e) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 AddrAUS.f_strerror) fc None m (seg_rom asegs)).
Proof.
  intros HE TP RL RC MI IMG TPF LF K.
  unfold rng_aimg in IMG.
  replace (bv_unsigned tp - 48) with (bv_unsigned tp + -48) in RL,TPF by lia.
  do 9 zstep.
  rewrite (F_strerror.idx_code e HE). pose proof (F_strerror.strerror_idx_range e) as IR.
  rewrite (Z.shiftl_mul_pow2 _ 1) by lia. change (2 ^ 1) with 2.
  rewrite (Z.add_comm AddrAUS.d_errmsgidx).
  destruct (idx_cell m _ MI IR) as (h & EH & IC).
  remember (StrError.strerror_idx e) as i eqn:EI.
  assert (RI : rng RNG (i * 2 + AddrAUS.d_errmsgidx) 2).
  { eapply rng_sub; [exact IMG| |]; clear - IR; lia. }
  change (ro_cells asegs m (i * 2 + AddrAUS.d_errmsgidx) [C2 h]) in IC.
  do 7 zstep.
  set (ptr := Z_to_bv 64 (AddrAUS.d_errmsgstr + bv_unsigned (zx16 h))).
  assert (result : AddrAUS.d_errmsgstr <= bv_unsigned ptr /\
    bv_unsigned ptr + Z.of_nat (length (StrError.strerror_m e)) + 1 <= AddrAUS.d_errmsgstr + AddrAUS.dz_errmsgstr /\
    bytes_at asegs m (bv_unsigned ptr) (map (Z_to_bv 8) (StrError.strerror_m e ++ [0]))).
  { unfold ptr.
    destruct (tab_at i IR) as (I0 & IB & _ & IS).
    assert (HZ : bv_unsigned (zx16 h) = idx_v i).
    { unfold zx16. rewrite Z_to_bv_unsigned, bv_wrap_small.
      - rewrite EH. apply Z.mod_small. lia.
      - change (bv_modulus 64) with (2 ^ 64). pose proof (Z.mod_pos_bound (bv_unsigned h) (2 ^ 16)). lia. }
    assert (EA : bv_unsigned (Z_to_bv 64 (AddrAUS.d_errmsgstr + bv_unsigned (zx16 h))) = AddrAUS.d_errmsgstr + idx_v i).
    { rewrite Z_to_bv_unsigned, bv_wrap_small, HZ; [reflexivity |]. rewrite HZ.
      change (bv_modulus 64) with (2 ^ 64). lia. }
    rewrite EA.
    assert (MB : msg_b (Z.to_nat i) = map (Z_to_bv 8) (StrError.strerror_m e ++ [0%Z]))
      by (unfold msg_b, StrError.strerror_m; rewrite <- EI; reflexivity).
    assert (LM : length (msg_b (Z.to_nat i)) = (length (StrError.strerror_m e) + 1)%nat)
      by (rewrite MB, length_map, length_app; reflexivity).
    split; [lia | split; [rewrite LM in IB; lia |]].
    pose proof (ro_cells_image psegsAUS m _ _ MI IS) as RS.
    assert (RS' : ro_cells psegsAUS m (AddrAUS.d_errmsgstr + idx_v i)
                    [CB (length (msg_b (Z.to_nat i))) (msg_b (Z.to_nat i))]) by (apply RS; lia).
    unfold ro_cells, cells_at in RS'. destruct RS' as [_ Hb]. cbn [cells_bytes cbytes] in Hb.
    rewrite app_nil_r, MB in Hb. exact Hb.
  }
  destruct result as (low & high & bytes). apply K; assumption.
Qed.
End Walk.
