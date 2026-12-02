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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzInitPfAU.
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

 
 
 
Local Lemma shr3_off : forall x k r, x mod 8 = 0 -> 0 <= x -> 0 <= k -> 0 <= r < 8 ->
  Z.shiftr (x + (8 * k + r)) 3 = Z.shiftr x 3 + k.
Proof.
  intros x k r Hm Hx Hk Hr. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Local Lemma zeros_nth : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.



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



Local Ltac gea_shadow p AL SZ RV FPS SV ESV :=
  let N31 := fresh "N31" in let HN31 := fresh "HN31" in let SV0 := fresh "SV0" in let SVP := fresh "SVP" in
  pose proof (nshz_248 p ltac:(lia) AL) as N31;
  unfold shz0 in SZ; rewrite N31 in SZ; unfold shadow_of in SZ;
  rewrite N31 in FPS; unfold shadow_of in FPS; change (Z.of_nat 31) with 31 in FPS;
  assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity);
  assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia);
  assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).

Section GzErrorWalkSAU.
  Context {rc : runConstT}.

   
  

   
  Lemma gea_entry_nomsgA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p : Z),
    a0 = Z_to_bv 64 p -> 0 < p -> p + 248 <= 2 ^ 64 ->
    rw_cells psegsAUS m (p + 128) [C8 (Z_to_bv 64 0)] ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp) -> lo + 80 <= bv_unsigned sp -> ATOP <= lo ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    shbase_ok psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= p) ->
    (forall (m' : mem) (j8 : list byte),
       munch [(bv_unsigned sp - 80, bv_unsigned sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       stk psegsAUS m' lo (bv_unsigned sp - 80) ->
       rw_cells psegsAUS m' (bv_unsigned sp + -80) [CB 8 j8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
       rw_cells psegsAUS m' (p + 128) [C8 (Z_to_bv 64 0)] ->
       u8ro psegsAUS m' (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) ->
       evtF psegsAUS RNG Q
         (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 a2 (Z_to_bv 64 (p + 120)) a0 a1 (Z_to_bv 64 0)
                  a3 a4 a5 a6 a7 (Z_to_bv 64 (p + 128)) s3 (Z_to_bv 64 SHB) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 16)) s6 s7
                  s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAUS.f_gz_error + 164)) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gz_error) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until p. intros Ha0 Hp Hp2 CM MI ST LO LOA FSTK FIMG (GOT & SHV) (AL & SZ & RV) (FP & FPS) SEP K.
    subst a0. pose proof (@ATOP_lo rc) as ALO. pose proof ST as (LO0 & SPH & _).
    pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    unfold A_SHGOT, A_SHVAR in GOT, SHV.
    gea_shadow p AL SZ RV FPS SV ESV.
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned sp - 80).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. carve_frame 80%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. brF_f B0. clear B0. zstep. zstep. rewrite (GzInitPfAU.land7_mod8 p ltac:(lia) AL).
    zstep. brF_f B0. clear B0. zstep. zstep. zstep.
     
    zstep. zstep. zstep. vsh p 128 SV ESV. shz_rd SZ 16. zstep. zstep. if_false.
    zstep. zstep. zstep. if_true.
    unfold id in ESV. subst SV.
    replace (bv_unsigned sp + -80) with (bv_unsigned sp - 80) in ST by lia.
    eapply K; [exact MU | exact WM | exact MI | exact ST | exact FR | exact CM | exact SZ].
  Qed.

   
  

   


   
  

   
  Lemma gea_entry_freeA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p ma e0 : Z),
    a0 = Z_to_bv 64 p -> 0 < p -> p + 248 <= 2 ^ 64 -> 0 < ma < 2 ^ 64 -> - 2 ^ 31 <= e0 < 2 ^ 31 -> e0 <> -4 ->
    rw_cells psegsAUS m (p + 128) [C8 (Z_to_bv 64 ma)] -> rw_cells psegsAUS m (p + 120) [C4 (Z_to_bv 64 e0)] ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp) -> lo + 80 <= bv_unsigned sp -> ATOP <= lo ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    shbase_ok psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= p) ->
    (forall (m' : mem) (j8 : list byte),
       munch [(bv_unsigned sp - 80, bv_unsigned sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       stk psegsAUS m' lo (bv_unsigned sp - 80) ->
       rw_cells psegsAUS m' (bv_unsigned sp + -80) [CB 8 j8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
       rw_cells psegsAUS m' (p + 128) [C8 (Z_to_bv 64 ma)] -> rw_cells psegsAUS m' (p + 120) [C4 (Z_to_bv 64 e0)] ->
       u8ro psegsAUS m' (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) ->
       evtF psegsAUS RNG Q
         (MS (mkR (Z_to_bv 64 (AddrAUS.f_gz_error + 144)) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 a2
                  (Z_to_bv 64 (p + 120)) (Z_to_bv 64 ma) a1 (Z_to_bv 64 ma) (Z_to_bv 64 e0) (Z_to_bv 64 (-4)) a5 a6 a7
                  (Z_to_bv 64 (p + 128)) a0 (Z_to_bv 64 SHB) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 16)) a1 s7
                  s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 AddrAUS.f___interceptor_trampoline_free) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gz_error) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until e0. intros Ha0 Hp Hp2 Hma ER EN CM CE MI ST LO LOA FSTK FIMG (GOT & SHV) (AL & SZ & RV) (FP & FPS) SEP K.
    subst a0. pose proof (@ATOP_lo rc) as ALO. pose proof ST as (LO0 & SPH & _).
    pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    unfold A_SHGOT, A_SHVAR in GOT, SHV.
    gea_shadow p AL SZ RV FPS SV ESV.
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned sp - 80).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    zstep. carve_frame 80%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. brF_f B0. clear B0. zstep. zstep. rewrite (GzInitPfAU.land7_mod8 p ltac:(lia) AL).
    zstep. brF_f B0. clear B0. zstep. zstep. zstep.
    zstep. zstep. zstep. vsh p 128 SV ESV. shz_rd SZ 16. zstep. zstep. if_false.
    zstep. zstep. zstep. brF_f B0. clear B0.
    zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15. zstep. zstep. if_false.
    zstep. rewrite (sx32_small e0) by lia || idtac. zstep. zstep. brF_f B0. clear B0.
     
    zstep. zstep. zstep. zstep.
    unfold id in ESV. subst SV.
    replace (bv_unsigned sp + -80) with (bv_unsigned sp - 80) in ST by lia.
    eapply K; [exact MU | exact WM | exact MI | exact ST | exact FR | exact CM | exact CE | exact SZ].
  Qed.

   
   
   
  Lemma gea_from_freeA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (w128 : word),
    0 < p -> p + 248 <= 2 ^ 64 ->
    mem_inv psegsAUS m -> rw_cells psegsAUS m (p + 128) [C8 w128] -> gz_blkA m p -> gz_fpA RNG p ->
    (forall (m' : mem),
       munch [(p + 128, p + 136)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (p + 128) [C8 (Z_to_bv 64 0)] ->
       u8ro psegsAUS m' (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) ->
       evtF psegsAUS RNG Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) x22 (Z_to_bv 64 0) x13 x14 x15 x16 x17 (Z_to_bv 64 (p + 128))
                  (Z_to_bv 64 p) x20 (Z_to_bv 64 (Z.shiftr p 3 + SHB + 16)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 (AddrAUS.f_gz_error + 164)) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 (p + 128)) (Z_to_bv 64 p) x20
               (Z_to_bv 64 (Z.shiftr p 3 + SHB + 16)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (AddrAUS.f_gz_error + 144)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until w128. intros Hp Hp2 MI CM (AL & SZ & RV) (FP & FPS) K.
    pose proof (munch_refl [(p + 128, p + 136)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gea_shadow p AL SZ RV FPS SV ESV.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. zstep. shz_rd SZ 16. zstep. zstep. if_false. zstep.
    unfold id in ESV. subst SV.
    eapply K; [exact MU | exact WM | exact MI | exact CM | exact SZ].
  Qed.

   
  

   
  Lemma gea_set_retA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 q a0 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (rra r0 r1 r2 r3 r4 r5 r6 r7 : word) (j8 : list byte)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p err : Z) (w120 : word),
    0 < p -> p + 248 <= 2 ^ 64 -> - 2 ^ 31 <= err < 2 ^ 31 -> (err = -4 \/ bv_unsigned q = 0) ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp - 80) ->
    rw_cells psegsAUS m (bv_unsigned sp + -80) [CB 8 j8; C8 r7; C8 r6; C8 r5; C8 r4; C8 r3; C8 r2; C8 r1; C8 r0; C8 rra] ->
    lo + 80 <= bv_unsigned sp -> ATOP <= lo -> bv_unsigned sp <= 2 ^ 47 ->
    rng RNG lo (bv_unsigned sp - lo) ->
    rw_cells psegsAUS m (p + 120) [C4 w120] -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= p) ->
    (forall (m' : mem),
       munch [(p + 120, p + 124)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo (bv_unsigned sp) ->
       rw_cells psegsAUS m' (p + 120) [C4 (Z_to_bv 64 err)] ->
       u8ro psegsAUS m' (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) ->
       evtF psegsAUS RNG Q
         (MS (mkR rra sp gp tp t0 t1 t2 r0 r1 a0 (Z_to_bv 64 err) (Z_to_bv 64 (-4)) a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7
                  s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc rra) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 q (Z_to_bv 64 (p + 120)) a0 (Z_to_bv 64 err) a2 a3 a4
               a5 a6 a7 s2 s3 (Z_to_bv 64 SHB) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gz_error + 164)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until w120. intros Hp Hp2 ER HC MI ST FR LO LOA SPHI FSTK CE (AL & SZ & RV) (FP & FPS) SEP K.
    pose proof (@ATOP_lo rc) as ALO.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) = bv_unsigned sp - 80)
      by (rewrite unsigned_lit by lia; lia).
    pose proof (munch_refl [(p + 120, p + 124)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gea_shadow p AL SZ RV FPS SV ESV.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) in ST by lia.
     
    zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15. zstep. zstep. if_false.
    zstep. zstep. zstep.
    destruct (Z.eq_dec err (-4)) as [E|E].
    - subst err. first [brF_t G; try clear G | if_true].
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      release_frame FR ST (bv_unsigned sp). zstep. zstep.
      unfold id in ESV. subst SV.
      eapply K; [exact MU | exact WM | exact MI | exact ST | exact CE | exact SZ].
    - destruct HC as [HC|HC]; [contradiction|].
      first [brF_f G; try clear G | if_false].
      zstep. first [brF_t G; try clear G | if_true].
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      release_frame FR ST (bv_unsigned sp). zstep. zstep.
      unfold id in ESV. subst SV.
      eapply K; [exact MU | exact WM | exact MI | exact ST | exact CE | exact SZ].
  Qed.
End GzErrorWalkSAU.
