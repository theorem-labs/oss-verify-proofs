(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma A_aef_count_spec : forall (RNG : footprint)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (bits : word) (n : Z),
  rw_cells psegsAUS m (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 n)] -> 0 <= n < 2^31 ->
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  evtF psegsAUS RNG
    (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (ret_pc ra) fc None m (seg_rom psegsAUS))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 paef_count_entry) fc None m (seg_rom psegsAUS)).
Proof.
  intros until n. intros NC Hn RIMG.
  unfold paef_count_entry, PAEF_BLOCK in *.
  match type of NC with rw_cells _ _ ?A _ => replace A with AddrAUS.d_tramp_bits32%Z in NC by reflexivity end.
  zstep. zstep.
  replace (sx32 (Z_to_bv 64 n)) with (Z_to_bv 64 n : word)
    by (unfold sx32; f_equal; rewrite unsigned_lit by lia; rewrite swrap32_id by lia; reflexivity).
  zstep. apply evtF_done. reflexivity.
Qed.

Definition AEF_EXT_STK : Z := 16 + 4096.

Definition A_aef_extend_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo n' : Z) (ext' : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAUS)
    /\ munch [(bv_unsigned sp - AEF_EXT_STK, bv_unsigned sp);
              (shadow_of (bv_unsigned sp - AEF_EXT_STK), shadow_of (bv_unsigned sp));
              (PAEF_EXT, PAEF_EXT + 4096); (PAEF_BLOCK + 16, PAEF_BLOCK + 24)] m m'
    /\ wmono psegsAUS m m' /\ mem_inv psegsAUS m'
    /\ stk psegsAUS m' lo (bv_unsigned sp) /\ stk_shz0 psegsAUS m' (bv_unsigned sp) AEF_EXT_STK
    /\ rw_cells psegsAUS m' (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 n')]
    /\ rw_cells psegsAUS m' PAEF_EXT [CB 4096 ext'].

Lemma A_aef_extend_null_spec : forall (RNG : footprint)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z) (el : word) (ext : list byte),
  stk psegsAUS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - AEF_EXT_STK -> AddrAUS.img_hi <= lo ->
  rw_cells psegsAUS m (PAEF_BLOCK + 16) [C8 el] -> rw_cells psegsAUS m PAEF_EXT [CB 4096 ext] ->
  mem_inv psegsAUS m -> stk_shz0 psegsAUS m (bv_unsigned sp) AEF_EXT_STK ->
  shadow_of (bv_unsigned sp) + 1 <= bv_unsigned sp - AEF_EXT_STK ->
  a0 = Z_to_bv 64 0 -> a1 = Z_to_bv 64 0 ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  evtF psegsAUS RNG (A_aef_extend_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo 0 ext m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 paef_extend_entry) fc None m (seg_rom psegsAUS)).
Proof.
  intros until ext. intros ST LO LOI EL EXT MI SZS SHS -> -> RSTK RIMG.
  unfold paef_extend_entry, PAEF_BLOCK, PAEF_EXT, AEF_EXT_STK in *.
  match type of EL with rw_cells _ _ ?A _ => replace A with AddrAUS.d_tramp_ext_len%Z in EL by reflexivity end.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  unfold stk_shz0, shz0 in SZS.
  assert (SZL : shadow_of (bv_unsigned sp - (16 + 4096)) + Z.of_nat (length (repeat (Z_to_bv 8 0) (nshz (bv_unsigned sp - (16 + 4096)) (16 + 4096))))
                <= shadow_of (bv_unsigned sp) + 1).
  { rewrite repeat_length. unfold shadow_of, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
  assert (SZ0 : AddrAUS.img_hi <= shadow_of (bv_unsigned sp - (16 + 4096))).
  { unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
  pose proof (munch_refl [(bv_unsigned sp - (16 + 4096), bv_unsigned sp);
                          (shadow_of (bv_unsigned sp - (16 + 4096)), shadow_of (bv_unsigned sp));
                          (AddrAUS.d_tramp_ext, AddrAUS.d_tramp_ext + 4096); (AddrAUS.d_tramp_armed + 16, AddrAUS.d_tramp_armed + 24)]%Z m) as MU.
  pose proof (wmono_refl psegsAUS m) as WM.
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
