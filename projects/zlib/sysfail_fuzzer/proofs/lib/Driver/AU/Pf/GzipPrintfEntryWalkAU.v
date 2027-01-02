(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.
#[local] Ltac zs_idioms ::=
  match goal with
  | |- context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) by (first [lia | zrange_nonneg])
  end.
#[local] Ltac zs_idioms_in H ::=
  match type of H with
  | context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) in H by (first [lia | zrange_nonneg])
  end.

#[local] Abbreviation mem := (word -> option byte).

 
Local Lemma wordE : forall (a : word) v, bv_unsigned a = v -> a = Z_to_bv 64 v.
Proof. intros a v H. rewrite <- H. symmetry. apply Z_to_bv_bv_unsigned. Qed.

 
Local Ltac wvalA :=
  first [ reflexivity
        | rewrite unsigned_lit by lia; lia
        | rewrite unsigned_lit_wrap; rewrite Z.mod_small by lia; lia
        | rewrite unsigned_lit_wrap; reflexivity ].

 
 
 
Local Lemma shr3_off : forall x k r, x mod 8 = 0 -> 0 <= x -> 0 <= k -> 0 <= r < 8 ->
  Z.shiftr (x + (8 * k + r)) 3 = Z.shiftr x 3 + k.
Proof.
  intros x k r Hm Hx Hk Hr. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

 
Local Lemma shr3_field : forall x c k r, x mod 8 = 0 -> 0 <= x -> c = 8 * k + r -> 0 <= k -> 0 <= r < 8 ->
  Z.shiftr (x + c) 3 = Z.shiftr x 3 + k.
Proof. intros x c k r Hm Hx Hc Hk Hr. subst c. apply shr3_off; lia. Qed.

Local Lemma zeros_nth : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.

 
Local Lemma ret_m1_iff : forall r, - 2 ^ 31 <= r < 2 ^ 31 -> (r mod 2 ^ 64 = 2 ^ 64 - 1 <-> r = -1).
Proof. intros r Hr. split; intro H; [Z.div_mod_to_equations; lia | subst r; reflexivity]. Qed.



Local Ltac vsh x c SV ESV :=
  let k := eval vm_compute in (c / 8) in
  let r := eval vm_compute in (c mod 8) in
  replace (Z.shiftr (x + c) 3) with (Z.shiftr x 3 + k) by (rewrite <- (shr3_off x k r) by lia; reflexivity);
  replace (Z.shiftr x 3 + k + SHB) with (SV + k) by (unfold id in ESV; lia).

 
Local Ltac shz_rd H k :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) H
                  (zeros_nth n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

 
Local Ltac blk_shadow p AL SZ RV FPS :=
  let N31 := fresh "N31" in
  pose proof (nshz_248 p ltac:(lia) AL) as N31;
  unfold shz0 in SZ; rewrite N31 in SZ; unfold shadow_of in SZ;
  rewrite N31 in FPS; unfold shadow_of in FPS; change (Z.of_nat 31) with 31 in FPS;
  assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity);
  assert (SV0 : 0 <= Z.shiftr p 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia);
  assert (SVH : Z.shiftr p 3 + SHB + 31 <= 2 ^ 47)
    by (unfold amem_rng, SHB, HIGHMEM_LO in RV |- *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia);
  assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB)
    by (unfold amem_rng, SHB, HIGHMEM_LO in RV |- *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).

 
Local Ltac sh_reg p c H :=
  let k := eval vm_compute in (c / 8) in
  let r := eval vm_compute in (c mod 8) in
  unfold shadow_of in H; rewrite (shr3_field p c k r) in H by lia;
  replace (Z.shiftr p 3 + k + SHB) with (Z.shiftr p 3 + SHB + k) in H by lia.

 
Local Ltac sh_val p c k ESV :=
  rewrite unsigned_lit by lia; unfold shadow_of; unfold id in ESV; rewrite ESV;
  rewrite (shr3_field p c k 0) by lia; lia.

Section GzipPrintfEntryWalkAU.
  Context {rc : runConstT}.

   
  

   
  Lemma gzv_epilogue_walkA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (rac s0c s1c s2c s3c s4c s5c s6c s7c s8c s9c s10c s11c : word) (j24 : list byte)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    rw_cells psegsAUS m (bv_unsigned sp - 128)
      [CB 24 j24; C8 s11c; C8 s10c; C8 s9c; C8 s8c; C8 s7c; C8 s6c; C8 s5c; C8 s4c; C8 s3c; C8 s2c; C8 s1c; C8 s0c;
       C8 rac] ->
    stk psegsAUS m lo (bv_unsigned sp - 128) -> ATOP <= lo -> lo + 128 <= bv_unsigned sp -> bv_unsigned sp <= 2 ^ 47 ->
    rng RNG lo (bv_unsigned sp - lo) -> mem_inv psegsAUS m ->
    (stk psegsAUS m lo (bv_unsigned sp) ->
       evtF psegsAUS RNG Q
         (MS (mkR rac sp gp tp t0 t1 t2 s0c s1c a0 a1 a2 a3 a4 a5 a6 a7 s2c s3c s4c s5c s6c s7c s8c s9c s10c s11c
                  t3 t4 t5 t6)
             F (ret_pc rac) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR rax (Z_to_bv 64 (bv_unsigned sp - 128)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
               s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0x434)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until lo. intros FR ST LOA LOS SPHI FSTK MI K.
    pose proof (@ATOP_lo rc) as ALO. pose proof ST as (LO0 & SPH & _).
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    release_frame FR ST (bv_unsigned sp).
     
    zstep. zstep.
    try (replace (Z_to_bv 64 (bv_unsigned sp - 128 + 128)) with sp
           by (apply bv_eq; rewrite unsigned_lit; [lia | pose proof (bv_unsigned_in_range 64 sp) as R;
               unfold bv_modulus in R; change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R; lia])).
    apply K. exact ST.
  Qed.

   
   
   
  Lemma gzv_ret_err_walkA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (rac s0c s1c s2c s3c s4c s5c s6c s7c s8c s9c s10c s11c : word) (j24 : list byte)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p e : Z),
    0 < p -> p + 248 <= 2 ^ 64 -> bv_unsigned s8 = p + 120 -> - 2 ^ 31 <= e < 2 ^ 31 ->
    rw_cells psegsAUS m (p + 120) [C4 (Z_to_bv 64 e)] -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAUS m (bv_unsigned sp - 128)
      [CB 24 j24; C8 s11c; C8 s10c; C8 s9c; C8 s8c; C8 s7c; C8 s6c; C8 s5c; C8 s4c; C8 s3c; C8 s2c; C8 s1c; C8 s0c;
       C8 rac] ->
    stk psegsAUS m lo (bv_unsigned sp - 128) -> ATOP <= lo -> lo + 128 <= bv_unsigned sp -> bv_unsigned sp <= 2 ^ 47 ->
    rng RNG lo (bv_unsigned sp - lo) -> mem_inv psegsAUS m ->
    (forall a0' : word, bv_unsigned a0' = e mod 2 ^ 64 -> stk psegsAUS m lo (bv_unsigned sp) ->
       evtF psegsAUS RNG Q
         (MS (mkR rac sp gp tp t0 t1 t2 s0c s1c a0' a1 a2 a3 a4 a5 a6 a7 s2c s3c s4c s5c s6c s7c s8c s9c s10c s11c
                  t3 t4 t5 t6)
             F (ret_pc rac) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR rax (Z_to_bv 64 (bv_unsigned sp - 128)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
               s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0x2c8)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until e. intros Hp Hp2 Hs0 Re C120 (AL & SZ & RV) (FP & FPS) FR ST LOA LOS SPHI FSTK MI K.
    apply wordE in Hs0. subst s8.
     
    zstep. rewrite (sx32_small e) by lia || idtac.
    zstep. eapply gzv_epilogue_walkA; [exact FR | exact ST | exact LOA | exact LOS | exact SPHI | exact FSTK | exact MI |].
    intros ST'. eapply K; [wvalA | exact ST'].
  Qed.

   
  

   
  Lemma gzv_refuse_walkA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p md e ag : Z),
    bv_unsigned a0 = p -> 0 < p -> p + 248 <= 2 ^ 64 ->
    - 2 ^ 31 <= md < 2 ^ 31 -> - 2 ^ 31 <= e < 2 ^ 31 -> - 2 ^ 31 <= ag < 2 ^ 31 ->
    rw_cells psegsAUS m (p + 24) [C4 (Z_to_bv 64 md)] -> rw_cells psegsAUS m (p + 120) [C4 (Z_to_bv 64 e)] ->
    rw_cells psegsAUS m (p + 76) [C4 (Z_to_bv 64 ag)] ->
    (md <> 31153 \/ (e <> 0 /\ ag = 0)) ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + 128 <= bv_unsigned sp ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    shbase_ok psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= bv_unsigned sp - 128 \/ bv_unsigned sp <= p) ->
    (forall (s0' s1' a0' a1' a2' s2' s3' s8' s9' : word) (j24 : list byte) (m' : mem),
       bv_unsigned a0' = 2 ^ 64 - 2 ->
       munch [(bv_unsigned sp - 128, bv_unsigned sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       stk psegsAUS m' lo (bv_unsigned sp - 128) ->
       rw_cells psegsAUS m' (bv_unsigned sp - 128)
         [CB 24 j24; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
       evtF psegsAUS RNG Q
         (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp - 128)) gp tp t0 t1 t2 s0' s1' a0' a1' a2' a3 a4 a5 a6 a7 s2' s3' s4 s5 s6
                  s7 s8' s9' s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0x434)) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzvprintf) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until ag. intros Ha0 Hp Hp2 Rmd Re Rag C24 C120 C76 HC MI ST LOA LOS FSTK FIMG (GOT & SHV) (AL & SZ & RV)
      (FP & FPS) SEP K.
    apply wordE in Ha0. subst a0. pose proof (@ATOP_lo rc) as ALO. pose proof ST as (LO0 & SPH & _).
    pose proof (munch_refl [(bv_unsigned sp - 128, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    unfold A_SHGOT, A_SHVAR in GOT, SHV.
    blk_shadow p AL SZ RV FPS.
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned sp - 128).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. carve_frame 128%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. brF_f B0. clear B0.
     
    assert (L7 : Z.land p 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; exact AL).
    zstep. zstep. zstep. brF_f B0. clear B0. zstep. zstep. zstep. zstep.
     
    zstep. zstep. zstep. vsh p 24 SV ESV. shz_rd SZ 3. zstep. zstep. if_false.
     
    zstep. rewrite (sx32_small md) by lia || idtac. zstep. zstep. zstep.
    destruct (Z.eq_dec md 31153) as [EM | NM].
    - brF_f B0. clear B0.
      destruct HC as [HC | [HE HA]]; [exfalso; exact (HC EM) |].
      

      zstep. zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15. zstep. zstep. if_false.
      zstep. rewrite (sx32_small e) by lia || idtac. zstep. brF_f B1. clear B1.
      

      zstep. zstep. zstep. vsh p 76 SV ESV. shz_rd SZ 9. zstep. zstep. if_false.
      zstep. rewrite (sx32_small ag) by lia || idtac. zstep. brF_t B2. clear B2.
      eapply K; [wvalA | exact MU | exact WM | exact MI | exact ST | exact FR].
    - brF_t B0. clear B0.
      eapply K; [wvalA | exact MU | exact WM | exact MI | exact ST | exact FR].
  Qed.

   
  

   
  Lemma gzv_to_error_walkA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p md e ag : Z),
    bv_unsigned a0 = p -> 0 < p -> p + 248 <= 2 ^ 64 ->
    - 2 ^ 31 <= md < 2 ^ 31 -> - 2 ^ 31 <= e < 2 ^ 31 -> - 2 ^ 31 <= ag < 2 ^ 31 ->
    rw_cells psegsAUS m (p + 24) [C4 (Z_to_bv 64 md)] -> rw_cells psegsAUS m (p + 120) [C4 (Z_to_bv 64 e)] ->
    rw_cells psegsAUS m (p + 76) [C4 (Z_to_bv 64 ag)] ->
    md = 31153 -> (e = 0 \/ ag <> 0) ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + 128 <= bv_unsigned sp ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    shbase_ok psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= bv_unsigned sp - 128 \/ bv_unsigned sp <= p) ->
    (forall (s0' s1' a0' a1' a2' s8' s9' : word) (j24 : list byte) (m' : mem),
       bv_unsigned s0' = shadow_of (p + 120) -> bv_unsigned s1' = p -> bv_unsigned a0' = p -> bv_unsigned a1' = 0 ->
       bv_unsigned a2' = 0 -> bv_unsigned s8' = p + 120 -> bv_unsigned s9' = SHB ->
       munch [(bv_unsigned sp - 128, bv_unsigned sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       stk psegsAUS m' lo (bv_unsigned sp - 128) ->
       rw_cells psegsAUS m' (bv_unsigned sp - 128)
         [CB 24 j24; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
       evtF psegsAUS RNG Q
         (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0xcc)) (Z_to_bv 64 (bv_unsigned sp - 128)) gp tp t0 t1 t2 s0' s1'
                  a0' a1' a2' a3 a4 a5 a6 a7 a2 a1 s4 s5 s6 s7 s8' s9' s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 AddrAUS.f_gz_error) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzvprintf) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until ag. intros Ha0 Hp Hp2 Rmd Re Rag C24 C120 C76 HM HC MI ST LOA LOS FSTK FIMG (GOT & SHV) (AL & SZ & RV)
      (FP & FPS) SEP K.
    apply wordE in Ha0. subst a0 md. pose proof (@ATOP_lo rc) as ALO. pose proof ST as (LO0 & SPH & _).
    pose proof (munch_refl [(bv_unsigned sp - 128, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    unfold A_SHGOT, A_SHVAR in GOT, SHV.
    blk_shadow p AL SZ RV FPS.
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned sp - 128).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. carve_frame 128%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. brF_f B0. clear B0.
     
    assert (L7 : Z.land p 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; exact AL).
    zstep. zstep. zstep. brF_f B0. clear B0. zstep. zstep. zstep. zstep.
     
    zstep. zstep. zstep. vsh p 24 SV ESV. shz_rd SZ 3. zstep. zstep. if_false.
     
    zstep. zstep. zstep. zstep. if_false.
    

    zstep. zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15. zstep. zstep. if_false.
    zstep. rewrite (sx32_small e) by lia || idtac. zstep.
    destruct (Z.eq_dec e 0) as [E0 | N0].
    -  
      brF_t B1. clear B1.
       
      zstep. zstep. zstep. zstep.
      eapply K; [sh_val p 120 15 ESV | wvalA | wvalA | wvalA | wvalA | wvalA | wvalA
                | exact MU | exact WM | exact MI | exact ST | exact FR].
    - brF_f B1. clear B1.
      destruct HC as [HC | HA]; [exfalso; exact (N0 HC) |].
      

      zstep. zstep. zstep. vsh p 76 SV ESV. shz_rd SZ 9. zstep. zstep. if_false.
      zstep. rewrite (sx32_small ag) by lia || idtac. zstep. brF_f B2. clear B2.
       
      zstep. zstep. zstep. zstep.
      eapply K; [sh_val p 120 15 ESV | wvalA | wvalA | wvalA | wvalA | wvalA | wvalA
                | exact MU | exact WM | exact MI | exact ST | exact FR].
  Qed.

   
  

   
  Lemma gzv_size_walkA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p sz : Z),
    0 < p -> p + 248 <= 2 ^ 64 -> bv_unsigned s1 = p -> bv_unsigned s9 = SHB -> 0 <= sz < 2 ^ 31 ->
    rw_cells psegsAUS m (p + 40) [C4 (Z_to_bv 64 sz)] -> mem_inv psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (sz = 0 -> forall (a0' s5' s10' : word),
       bv_unsigned a0' = p -> bv_unsigned s5' = p + 40 -> bv_unsigned s10' = shadow_of (p + 40) ->
       evtF psegsAUS RNG Q
         (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0xf0)) sp gp tp t0 t1 t2 s0 s1 a0' a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5'
                  s6 s7 s8 s9 s10' s11 t3 t4 t5 t6)
             F (Z_to_bv 64 AddrAUS.f_gz_init) fc None m (seg_rom psegsAUS))) ->
    (sz <> 0 -> forall (a0' s5' s10' : word),
       bv_unsigned a0' = sz -> bv_unsigned s5' = p + 40 -> bv_unsigned s10' = shadow_of (p + 40) ->
       evtF psegsAUS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5' s6 s7 s8 s9 s10' s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0xf8)) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0xcc)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until sz. intros Hp Hp2 Hs1 H9 Rsz C40 MI (AL & SZ & RV) (FP & FPS) KZ KN.
    blk_shadow p AL SZ RV FPS.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    apply wordE in Hs1, H9. subst s1 s9.
     
    zstep. zstep. zstep. vsh p 40 SV ESV. shz_rd SZ 5. zstep. zstep. if_false.
     
    zstep. rewrite (sx32_small sz) by lia || idtac. zstep.
    destruct (Z.eq_dec sz 0) as [Z0 | N0].
    - brF_f B0. clear B0.
       
      zstep. zstep.
      eapply KZ; [exact Z0 | wvalA | wvalA | sh_val p 40 5 ESV].
    - brF_t B0. clear B0.
      eapply KN; [exact N0 | wvalA | wvalA | sh_val p 40 5 ESV].
  Qed.

   
  

   
  Lemma gzv_after_init_walkA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p r : Z),
    0 < p -> p + 248 <= 2 ^ 64 -> bv_unsigned a0 = r mod 2 ^ 64 -> - 2 ^ 31 <= r < 2 ^ 31 ->
    bv_unsigned s0 = shadow_of (p + 120) -> mem_inv psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (r = -1 -> forall a0' a1' : word,
       evtF psegsAUS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0x2c8)) fc None m (seg_rom psegsAUS))) ->
    (r <> -1 -> forall a1' : word,
       evtF psegsAUS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0xf8)) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0xf0)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until r. intros Hp Hp2 Ha0 Rr H8 MI (AL & SZ & RV) (FP & FPS) KM KN.
    blk_shadow p AL SZ RV FPS.
    sh_reg p 120 H8.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    apply wordE in H8. subst s0.
    pose proof (ret_m1_iff r Rr) as RM.
     
    zstep. zstep.
    destruct (Z.eq_dec r (-1)) as [M1 | N1].
    - assert (A1 : bv_unsigned a0 = 2 ^ 64 - 1) by (rewrite Ha0; apply RM; exact M1).
      brF_t B0. clear B0.
       
      shz_rd SZ 15. zstep. zstep. if_true.
      apply (KM M1).
    - assert (A1 : bv_unsigned a0 <> 2 ^ 64 - 1) by (rewrite Ha0; intro HX; apply N1; apply RM; exact HX).
      brF_f B0. clear B0.
      apply (KN N1).
  Qed.

   
  

   
  Lemma gzv_skip_walkA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p sk : Z),
    0 < p -> p + 248 <= 2 ^ 64 -> bv_unsigned s1 = p -> bv_unsigned s9 = SHB -> 0 <= sk < 2 ^ 63 ->
    rw_cells psegsAUS m (p + 112) [C8 (Z_to_bv 64 sk)] -> mem_inv psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (sk <> 0 -> forall (a0' a1' : word), bv_unsigned a0' = p ->
       evtF psegsAUS RNG Q
         (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0x11c)) sp gp tp t0 t1 t2 s0 s1 a0' a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
                  s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 AddrAUS.f_gz_zero) fc None m (seg_rom psegsAUS))) ->
    (sk = 0 -> forall (a0' a1' : word), bv_unsigned a0' = 0 ->
       evtF psegsAUS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0x124)) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0xf8)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until sk. intros Hp Hp2 Hs1 H9 Rsk C112 MI (AL & SZ & RV) (FP & FPS) KN KZ.
    blk_shadow p AL SZ RV FPS.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    apply wordE in Hs1, H9. subst s1 s9.
     
    zstep. zstep. zstep. vsh p 112 SV ESV. shz_rd SZ 14. zstep. zstep. if_false.
     
    zstep. zstep.
    destruct (Z.eq_dec sk 0) as [Z0 | N0].
    - brF_t B0. clear B0.
      eapply KZ; [exact Z0 | wvalA].
    - brF_f B0. clear B0.
       
      zstep. zstep.
      eapply KN; [exact N0 | wvalA].
  Qed.

   
  

   
  Lemma gzv_after_zero_walkA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p r : Z),
    0 < p -> p + 248 <= 2 ^ 64 -> bv_unsigned a0 = r mod 2 ^ 64 -> - 2 ^ 31 <= r < 2 ^ 31 ->
    bv_unsigned s0 = shadow_of (p + 120) -> mem_inv psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (r = -1 -> forall a0' a1' : word,
       evtF psegsAUS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0x2c8)) fc None m (seg_rom psegsAUS))) ->
    (r <> -1 -> forall a1' : word,
       evtF psegsAUS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0x124)) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0x11c)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until r. intros Hp Hp2 Ha0 Rr H8 MI (AL & SZ & RV) (FP & FPS) KM KN.
    blk_shadow p AL SZ RV FPS.
    sh_reg p 120 H8.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    apply wordE in H8. subst s0.
    pose proof (ret_m1_iff r Rr) as RM.
     
    zstep. zstep.
    destruct (Z.eq_dec r (-1)) as [M1 | N1].
    - assert (A1 : bv_unsigned a0 = 2 ^ 64 - 1) by (rewrite Ha0; apply RM; exact M1).
      brF_t B0. clear B0.
       
      shz_rd SZ 15. zstep. zstep. if_true.
      apply (KM M1).
    - assert (A1 : bv_unsigned a0 <> 2 ^ 64 - 1) by (rewrite Ha0; intro HX; apply N1; apply RM; exact HX).
      brF_f B0. clear B0.
      apply (KN N1).
  Qed.
End GzipPrintfEntryWalkAU.
