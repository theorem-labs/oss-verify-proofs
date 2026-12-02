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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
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

 
Local Lemma seqz_dir : forall d, - 2 ^ 31 <= d < 2 ^ 31 ->
  Z.b2z ((d + -1) mod 18446744073709551616 <? 1) = (if d =? 1 then 1 else 0).
Proof.
  intros d H. destruct (Z.eqb_spec d 1) as [->|N]; [reflexivity|].
  destruct (Z.ltb_spec ((d + -1) mod 18446744073709551616) 1) as [L|L]; [exfalso | reflexivity].
  Z.div_mod_to_equations. lia.
Qed.

 
Local Lemma zx32_id : forall v, 0 <= v < 2 ^ 32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof.
  intros v H. apply bv_eq. unfold zx32. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. Z.div_mod_to_equations. lia.
Qed.
Local Lemma lts_nn : forall a b, 0 <= a < 2 ^ 63 -> 0 <= b < 2 ^ 63 -> bv_lts (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b).
Proof.
  intros a b Ha Hb. unfold bv_lts.
  assert (U1 : bv_unsigned (Z_to_bv 64 a) = a) by (apply unsigned_lit; lia).
  assert (U2 : bv_unsigned (Z_to_bv 64 b) = b) by (apply unsigned_lit; lia).
  rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.bv_signed_small by (rewrite ?U1, ?U2; lia).
  rewrite U1, U2. reflexivity.
Qed.

 
Local Lemma c4_swrap : forall x,
  bv_unsigned (Z_to_bv 64 (bv_swrap 32 x)) mod 2 ^ 32 = bv_unsigned (Z_to_bv 64 x) mod 2 ^ 32.
Proof.
  intros x. rewrite !Z_to_bv_unsigned. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (2 ^ Z.of_N 32) with 4294967296.
  change (2 ^ 32) with 4294967296. Z.div_mod_to_equations. lia.
Qed.

 
Local Ltac sx32s v := rewrite (sx32_small v) by lia || idtac.

 
Local Lemma land7_mod8U : forall p, 0 <= p -> p mod 8 = 0 -> Z.land p 7 = 0.
Proof. intros p H0 H8. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. exact H8. Qed.
 
Local Lemma lxs64 : forall a, - 2 ^ 63 <= a < 2 ^ 63 ->
  Z.lxor (a mod 18446744073709551616) 9223372036854775808 = a + 9223372036854775808.
Proof.
  intros a Ha. change 18446744073709551616 with (2 ^ 64). change 9223372036854775808 with (2 ^ 63).
  rewrite zb_lxor_sign by (apply Z.mod_pos_bound; lia). rewrite Zplus_mod_idemp_l. apply Z.mod_small. lia.
Qed.
Local Lemma lxs64p : forall a, 0 <= a < 2 ^ 63 -> Z.lxor a 9223372036854775808 = a + 9223372036854775808.
Proof. intros a Ha. change 9223372036854775808 with (2 ^ 63). apply zb_lxor_pow2_small; lia. Qed.
 
Local Lemma ltu_small : forall a b, 0 <= a < 2 ^ 64 -> 0 <= b < 2 ^ 64 ->
  bv_ltu (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b).
Proof. intros a b Ha Hb. unfold bv_ltu. rewrite !unsigned_lit by lia. reflexivity. Qed.
 
Local Lemma neqb_same : forall b : bool, negb (bv_eqb (Z_to_bv 64 (Z.b2z b)) (Z_to_bv 64 (Z.b2z b))) = false.
Proof. intros [|]; vm_compute; reflexivity. Qed.

Section GzDirectWalkSAU.
  Context {rc : runConstT}.

   
   
   
  Local Lemma gzd_tailAU : forall (RNG : footprint) (Q : machine_state -> Prop) (p direct : Z) (M : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra0 s00 s10' s20 s30 : word) (j8 : list byte),
    0 < p -> p + 248 <= 2 ^ 64 -> p mod 8 = 0 -> - 2 ^ 31 <= direct < 2 ^ 31 -> 48 <= bv_unsigned sp ->
    rw_cells psegsAUS M (p + 64) [C4 (Z_to_bv 64 direct)] ->
    u8ro psegsAUS M (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) ->
    rw_cells psegsAUS M (bv_unsigned sp + -48) [CB 8 j8; C8 s30; C8 s20; C8 s10'; C8 s00; C8 ra0] ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (bv_unsigned sp + -48) 48 ->
    rng RNG p 248 -> rng RNG (Z.shiftr p 3 + SHB) 31 ->
    (forall a1' : word,
       evtF psegsAUS RNG Q
         (MS (mkR ra0 sp gp tp t0 t1 t2 s00 s10' (Z_to_bv 64 (if direct =? 1 then 1 else 0)) a1' a2 a3 a4 a5 a6 a7
                  s20 s30 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra0) fc None M (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 s0 (Z_to_bv 64 SHB) (Z_to_bv 64 p) a1 a2 a3 a4
               a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrAUS.f_gzdirect + 360))) fc None M (seg_rom psegsAUS)).
  Proof.
    intros RNG Q p direct M F fc ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      ra0 s00 s10' s20 s30 j8 P1 P2 AL DR SP32 CD SZ FR FIMG FFR FP FPS K.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. zstep. zstep. vsh p 64 SV ESV. shz_rd SZ 8. zstep. zstep. if_false.
    zstep. sx32s direct. zstep. zstep.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite (seqz_dir direct) by lia. apply K.
  Qed.

   
  Local Ltac gzd_setup p sp :=
    lazymatch goal with
    | ST : stk _ ?m ?lo _, AL : p mod 8 = 0, SZ : shz0 _ _ p 248, FPS : rng _ (shadow_of p) _ |- _ =>
        pose proof (nshz_248 p ltac:(lia) AL) as N31;
        unfold shz0 in SZ; rewrite N31 in SZ; unfold shadow_of in SZ;
        rewrite N31 in FPS; unfold shadow_of in FPS; change (Z.of_nat 31) with 31 in FPS
    end.

   
   
   
  Lemma gzd_nolook_machineAU : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p mode how have direct : Z),
    a0 = Z_to_bv 64 p -> 0 < p -> p + 248 <= 2 ^ 64 ->
    (mode <> GZ_READ \/ how <> 0 \/ have <> 0) ->
    - 2 ^ 31 <= mode < 2 ^ 31 -> - 2 ^ 31 <= how < 2 ^ 31 -> - 2 ^ 31 <= have < 2 ^ 31 -> - 2 ^ 31 <= direct < 2 ^ 31 ->
    rw_cells psegsAUS m p [C4 (Z_to_bv 64 have)] -> rw_cells psegsAUS m (p + 24) [C4 (Z_to_bv 64 mode)] ->
    rw_cells psegsAUS m (p + 64) [C4 (Z_to_bv 64 direct)] -> rw_cells psegsAUS m (p + 72) [C4 (Z_to_bv 64 how)] ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp) -> lo + 48 <= bv_unsigned sp -> ATOP <= lo ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    shbase_ok psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= p) ->
    (forall (a1' a2' : word) (m' : mem),
       munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       stk psegsAUS m' lo (bv_unsigned sp) ->
       evtF psegsAUS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (if direct =? 1 then 1 else 0)) a1' a2' a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzdirect) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until direct. intros Ha0 Hp Hp2 NL MO HO HV DR CV CM CD CH MI ST LO LOA FSTK FIMG (GOT & SHV) (AL & SZ & RV)
      (FP & FPS) SEP K.
    subst a0. pose proof (@ATOP_lo rc) as ALO. pose proof ST as (LO0 & SPH & _).
    pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    unfold A_SHGOT, A_SHVAR in GOT, SHV.
    gzd_setup p sp.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned sp - 48).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    assert (L7 : Z.land p 7 = 0) by (apply land7_mod8U; lia).
     
    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. brF_f B0. clear B0.
    zstep. rewrite L7. zstep. if_false.
    zstep. zstep. zstep.
     
    lazymatch goal with
    | |- evtF _ _ _ (MS _ ?F0 _ ?fc0 ?rv0 ?mf ?ro0) =>
        assert (J : forall (y8 y11 y12 y18 y19 : word),
          evtF psegsAUS RNG Q
            (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 y8 (Z_to_bv 64 SHB) (Z_to_bv 64 p) y11 y12
                     a3 a4 a5 a6 a7 y18 y19 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F0 (Z_to_bv 64 (addr! (AddrAUS.f_gzdirect + 360))) fc0 rv0 mf ro0))
    end.
    { intros y8 y11 y12 y18 y19.
      unfold id in ESV. subst SV.
      pose proof FR as FRK. pose proof ST as STK. release_frame FRK STK (bv_unsigned sp).
      eapply (gzd_tailAU RNG Q p direct); try eassumption; try lia;
        [ eapply rng_sub; [exact FSTK | lia | lia]
        | intros a1'; eapply K; [exact MU | exact WM | exact MI | exact STK] ]. }
     
    zstep. zstep. zstep. vsh p 24 SV ESV. shz_rd SZ 3. zstep. zstep. if_false.
    zstep. sx32s mode. zstep. zstep. zstep.
    destruct (Z.eq_dec mode GZ_READ) as [MR|MNR].
    - unfold GZ_READ in MR. brF_f B0. clear B0.
       
      zstep. zstep. zstep. vsh p 72 SV ESV. shz_rd SZ 9. zstep. zstep. if_false.
      zstep. sx32s how. zstep.
      destruct (Z.eq_dec how 0) as [H0|HN0].
      + brF_f B0. clear B0.
         
        zstep. zstep. replace (Z.shiftr p 3 + SHB) with SV by (unfold id in ESV; lia).
        shz_rd SZ 0. match goal with H : context [SV + 0] |- _ => rewrite Z.add_0_r in H end.
        zstep. zstep. if_false.
        zstep. sx32s have. zstep.
        assert (HVN : have <> 0) by (unfold GZ_READ in NL; lia).
        brF_t B0. clear B0. apply J.
      + brF_t B0. clear B0. apply J.
    - unfold GZ_READ in MNR. brF_t B0. clear B0. apply J.
  Qed.

   
  

   
  Lemma gzd_entry_to_lookAU : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p : Z),
    a0 = Z_to_bv 64 p -> 0 < p -> p + 248 <= 2 ^ 64 ->
    rw_cells psegsAUS m p [C4 (Z_to_bv 64 0)] -> rw_cells psegsAUS m (p + 24) [C4 (Z_to_bv 64 GZ_READ)] ->
    rw_cells psegsAUS m (p + 72) [C4 (Z_to_bv 64 0)] ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp) -> lo + 48 <= bv_unsigned sp -> ATOP <= lo ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    shbase_ok psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= p) ->
    (forall (a1' a2' : word) (m2 : mem) (j8 : list byte),
       munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m2 -> wmono psegsAUS m m2 -> mem_inv psegsAUS m2 ->
       stk psegsAUS m2 lo (bv_unsigned sp - 48) ->
       rw_cells psegsAUS m2 (bv_unsigned sp + -48) [CB 8 j8; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
       evtF psegsAUS RNG Q
         (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzdirect + 144)) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2
                  (Z_to_bv 64 p) (Z_to_bv 64 SHB) (Z_to_bv 64 p) a1' a2' a3 a4 a5 a6 a7
                  (Z_to_bv 64 0) (Z_to_bv 64 (Z.shiftr p 3 + SHB)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 AddrAUS.f_gz_look) fc None m2 (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzdirect) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until p. intros Ha0 Hp Hp2 CV CM CH MI ST LO LOA FSTK FIMG (GOT & SHV) (AL & SZ & RV) (FP & FPS) SEP K.
    subst a0. pose proof (@ATOP_lo rc) as ALO. pose proof ST as (LO0 & SPH & _).
    pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    unfold A_SHGOT, A_SHVAR in GOT, SHV. unfold GZ_READ in CM.
    gzd_setup p sp.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned sp - 48).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    assert (L7 : Z.land p 7 = 0) by (apply land7_mod8U; lia).
    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. brF_f B0. clear B0.
    zstep. rewrite L7. zstep. if_false.
    zstep. zstep. zstep.
     
    zstep. zstep. zstep. vsh p 24 SV ESV. shz_rd SZ 3. zstep. zstep. if_false.
    zstep. zstep. zstep. zstep. if_false.
    zstep. zstep. zstep. vsh p 72 SV ESV. shz_rd SZ 9. zstep. zstep. if_false.
    zstep. zstep. if_false.
    zstep. zstep. replace (Z.shiftr p 3 + SHB) with SV by (unfold id in ESV; lia).
    shz_rd SZ 0. match goal with H : context [SV + 0] |- _ => rewrite Z.add_0_r in H end.
    zstep. zstep. if_false.
    zstep. zstep. if_false.
     
    zstep. zstep.
    unfold id in ESV. subst SV.
    replace (bv_unsigned sp + -48) with (bv_unsigned sp - 48) in ST by lia.
    eapply K; [exact MU | exact WM | exact MI | exact ST | exact FR].
  Qed.

   
  

   
  Lemma gzd_from_lookAU : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra0 s00 s10' s20 s30 : word) (j8 : list byte)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p have nx pos skip direct : Z),
    0 < p -> p + 248 <= 2 ^ 64 ->
    0 <= have < 2 ^ 32 -> 0 <= nx < 2 ^ 64 -> - 2 ^ 63 <= pos < 2 ^ 63 -> 0 <= skip < 2 ^ 63 ->
    - 2 ^ 31 <= direct < 2 ^ 31 ->
    (Z.min have skip = 0 \/ 0 < nx) -> nx + Z.min have skip < 2 ^ 64 -> pos + Z.min have skip < 2 ^ 63 ->
    rw_cells psegsAUS m p [C4 (Z_to_bv 64 have)] -> rw_cells psegsAUS m (p + 8) [C8 (Z_to_bv 64 nx)] ->
    rw_cells psegsAUS m (p + 16) [C8 (Z_to_bv 64 pos)] -> rw_cells psegsAUS m (p + 64) [C4 (Z_to_bv 64 direct)] ->
    rw_cells psegsAUS m (p + 112) [C8 (Z_to_bv 64 skip)] ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp - 48) ->
    rw_cells psegsAUS m (bv_unsigned sp + -48) [CB 8 j8; C8 s30; C8 s20; C8 s10'; C8 s00; C8 ra0] ->
    lo + 48 <= bv_unsigned sp -> ATOP <= lo -> bv_unsigned sp <= 2 ^ 47 ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= p) ->
    (forall (a1' a2' a3' a4' a5' a6' a7' t0' t1' : word) (m' : mem),
       munch [(p, p + 4); (p + 8, p + 24); (p + 112, p + 120)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       stk psegsAUS m' lo (bv_unsigned sp) ->
       rw_cells psegsAUS m' p [C4 (Z_to_bv 64 (have - Z.min have skip))] ->
       rw_cells psegsAUS m' (p + 8) [C8 (Z_to_bv 64 (nx + Z.min have skip))] ->
       rw_cells psegsAUS m' (p + 16) [C8 (Z_to_bv 64 (pos + Z.min have skip))] ->
       rw_cells psegsAUS m' (p + 112) [C8 (Z_to_bv 64 (skip - Z.min have skip))] ->
       evtF psegsAUS RNG Q
         (MS (mkR ra0 sp gp tp t0' t1' t2 s00 s10' (Z_to_bv 64 (if direct =? 1 then 1 else 0)) a1' a2' a3' a4' a5' a6'
                  a7' s20 s30 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra0) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 SHB) a0 a1 a2 a3 a4
               a5 a6 a7 (Z_to_bv 64 0) (Z_to_bv 64 (Z.shiftr p 3 + SHB)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzdirect + 144)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until direct. intros Hp Hp2 HV HN HP HS DR NXP NXH PSH CV CN CP CD CS MI ST FR LO LOA SPHI FSTK FIMG
      (AL & SZ & RV) (FP & FPS) SEP K.
    pose proof (@ATOP_lo rc) as ALO.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp - 48)
      by (rewrite unsigned_lit by lia; lia).
    pose proof (munch_refl [(p, p + 4); (p + 8, p + 24); (p + 112, p + 120)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gzd_setup p sp.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned sp - 48).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (bv_unsigned sp - 48) with (bv_unsigned sp + -48) in ST by lia.
     
    shz_rd SZ 0. match goal with H : context [SV + 0] |- _ => rewrite Z.add_0_r in H end.
    zstep. zstep. if_false.
     
    zstep. zstep. zstep. vsh p 112 SV ESV. shz_rd SZ 14. zstep. zstep. if_false.
     
    zstep. zstep. zstep. zstep. zstep.
    rewrite (zx32_id have) by lia. rewrite (lts_nn skip have) by lia.
     
    lazymatch goal with
    | |- evtF _ _ _ (MS _ ?F0 _ ?fc0 ?rv0 ?mf ?ro0) =>
        assert (J : forall (n : Z) (y16 : word), n = Z.min have skip ->
          evtF psegsAUS RNG Q
            (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 SHB)
                     (Z_to_bv 64 p) (Z_to_bv 64 (p + 112)) (Z_to_bv 64 have) (Z_to_bv 64 (SV + 14)) (Z_to_bv 64 skip)
                     (Z_to_bv 64 n) y16 a7 (Z_to_bv 64 0) (Z_to_bv 64 SV) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F0 (Z_to_bv 64 (addr! (AddrAUS.f_gzdirect + 196))) fc0 rv0 mf ro0))
    end.
    { intros n y16 En.
      assert (N0 : 0 <= n <= have) by lia. assert (N1 : n <= skip) by lia.
       
      zstep. zstep. if_false. zstep. zstep. zstep.
       
      zstep. zstep. vsh p 8 SV ESV. shz_rd SZ 1. zstep. zstep. if_false.
       
      zstep. zstep. zstep. zstep. zstep.
      rewrite ?(Z.mod_small n 4294967296) in * by lia.
      rewrite (ltu_small (n + nx) nx) by lia.
      replace (n + nx <? nx) with false by (symmetry; apply Z.ltb_ge; lia).
       
      zstep. zstep. zstep. zstep.
      assert (X1 : Z.lxor (Z.b2z (0 <? nx)) (Z.b2z (n + nx <? 1)) = 1).
      { destruct (Z.ltb_spec 0 nx); destruct (Z.ltb_spec (n + nx) 1); cbn; try reflexivity; exfalso; lia. }
      rewrite X1. if_false.
       
      zstep. zstep. if_false. zstep.
       
      zstep. zstep. zstep. vsh p 16 SV ESV. shz_rd SZ 2. zstep. zstep. if_false.
       
      zstep. zstep. zstep. zstep. zstep.
      rewrite (lxs64p n) by lia. rewrite !lxs64 by lia.
      replace (n + 9223372036854775808 <? 9223372036854775808) with false by (symmetry; apply Z.ltb_ge; lia).
      replace (pos + n + 9223372036854775808 <? pos + 9223372036854775808) with false
        by (symmetry; apply Z.ltb_ge; lia).
      if_false.
      

      zstep. zstep. if_false.
      zstep. zstep. zstep. zstep. zstep.
      rewrite (lxs64p n) by lia. rewrite (lxs64p (skip - n)) by lia. rewrite (lxs64p skip) by lia.
      replace (skip - n + 9223372036854775808 <? skip + 9223372036854775808)
        with (9223372036854775808 <? n + 9223372036854775808)
        by (destruct (Z.ltb_spec 9223372036854775808 (n + 9223372036854775808));
            destruct (Z.ltb_spec (skip - n + 9223372036854775808) (skip + 9223372036854775808)); lia || reflexivity).
      rewrite neqb_same.
       
      shz_rd SZ 14. zstep. zstep. if_false. zstep.
       
      replace (n + nx) with (nx + n) in * by lia.
      lazymatch goal with
      | H : rw_cells _ ?M p [C4 (Z_to_bv 64 (bv_swrap 32 (have - n)))] |- _ =>
          pose proof (Stdio_pure.rw_cells_C4_eq psegsAUS M p [] _ (Z_to_bv 64 (have - n)) [] (c4_swrap (have - n)) H)
            as CV'; cbn [app] in CV'
      end.
      subst n.
       
      unfold id in ESV. subst SV.
      pose proof FR as FRK. pose proof ST as STK. release_frame FRK STK (bv_unsigned sp).
      eapply (gzd_tailAU RNG Q p direct); try eassumption; try lia;
        [ eapply rng_sub; [exact FSTK | lia | lia]
        | intros a1'; eapply K; [exact MU | exact WM | exact MI | exact STK | exact CV' | eassumption | eassumption
                                 | eassumption] ]. }
    destruct (Z.ltb_spec skip have) as [LT|GE].
    - apply (J skip). lia.
    - zstep. apply (J have). lia.
  Qed.
End GzDirectWalkSAU.
