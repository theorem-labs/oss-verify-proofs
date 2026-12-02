(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzCompPfAU GzCompErrAU GzCompPf2AU GzCompPf3AU
  GzCompPf4AU GzCompPf5AU GzCompPf6AU GzCompPf7AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Definition GZC_1532 : Z := (addr! (AddrAUS.f_gz_comp + 1532)).   
Definition GZC_1632 : Z := (addr! (AddrAUS.f_gz_comp + 1632)).   
Definition GZC_1696 : Z := (addr! (AddrAUS.f_gz_comp + 1696)).   

Section GzCompPf8AU.
  Context {rc : runConstT}.

  

  Lemma gzc_p1532AU : forall (RNG : footprint) (Q : machine_state -> Prop) (ea e sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 272) 272 ->
    rng RNG ea 4 -> rng RNG (shadow_of ea) 1 ->
    0 < ea -> ea + 4 <= 2 ^ 47 -> shz psegsAUS m ea 4 ->
    rw_cells psegsAUS m ea [C4 (wz e)] -> 0 <= e < 2 ^ 31 ->
    rw_cells psegsAUS m (sp - 120) [C8 (wz (Z.land ea 7 + 3))] ->
    (forall y11 : word, evtF psegsAUS RNG Q
       (gzc_any (wz GZC_1548) sp gp tp t0 t1 t2 s0 s1 (wz e) y11 a2 a3 a4 a5 a6 a7 (wz ea) s3 s4 s5 s6
          (wz (shadow_of ea)) s8 s9 s10 s11 t3 t4 t5 t6 F AddrAUS.f___interceptor_trampoline_strerror fc m)) ->
    evtF psegsAUS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz ea) s3 s4 s5 s6 (wz (shadow_of ea)) s8 s9 s10 s11
         t3 t4 t5 t6 F GZC_1532 fc m).
  Proof.
    intros RNG Q ea e sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG RSTK RE RES EA0 EH SZE CE ER C152 K.
    unfold gzc_any, GZC_1532, GZC_1548 in *.
    destruct (shz4_first_u8ro psegsAUS m ea ltac:(lia) SZE) as (ks & SZE1 & AOK). clear SZE.
    unfold shadow_of in SZE1, RES, K |- *.
    assert (SQ0 : 0 <= Z.shiftr ea 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    set (SQB := Z.shiftr ea 3 + SHB) in *. assert (EQB : id (SQB = Z.shiftr ea 3 + SHB)) by reflexivity. clearbody SQB.
    replace (sp - 272) with (sp + -272) in * by lia. replace (sp - 120) with (sp + -120) in * by lia.
    errno_rd SZE1.
    destruct (Z.eqb_spec ks 0) as [K0 | KN0].
    -  
      subst ks. zstep. zstep. if_false. zstep. rewrite (sx32_small e) by lia. zstep. exact (K _).
    -  
      assert (KR : 1 <= ks <= 7) by (destruct AOK as [? | (? & ?)]; lia).
      zstep. rewrite (sxb_small ks) by lia. zstep. brF_t B0. clear B0.
      zstep. zstep. rewrite (lts_land7_3 ea ks) by (destruct AOK as [? | (? & ?)]; lia). cbv iota.
      zstep. rewrite (sx32_small e) by lia. zstep. exact (K _).
  Qed.

  

  Lemma gzc_p1696AU : forall (RNG : footprint) (Q : machine_state -> Prop) (ea e sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 272) 272 ->
    rng RNG ea 4 -> rng RNG (shadow_of ea) 1 ->
    0 < ea -> ea + 4 <= 2 ^ 47 -> shz psegsAUS m ea 4 ->
    rw_cells psegsAUS m ea [C4 (wz e)] -> 0 <= e < 2 ^ 31 ->
    (forall y11 : word, evtF psegsAUS RNG Q
       (gzc_any (wz GZC_1712) sp gp tp t0 t1 t2 s0 s1 (wz e) y11 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
          (wz (shadow_of ea)) (wz ea) t3 t4 t5 t6 F AddrAUS.f___interceptor_trampoline_strerror fc m)) ->
    evtF psegsAUS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 (wz (shadow_of ea)) (wz ea)
         t3 t4 t5 t6 F GZC_1696 fc m).
  Proof.
    intros RNG Q ea e sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 t3 t4 t5 t6
      RIMG RSTK RE RES EA0 EH SZE CE ER K.
    unfold gzc_any, GZC_1696, GZC_1712 in *.
    destruct (shz4_first_u8ro psegsAUS m ea ltac:(lia) SZE) as (ks & SZE1 & AOK). clear SZE.
    unfold shadow_of in SZE1, RES, K |- *.
    assert (SQ0 : 0 <= Z.shiftr ea 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    set (SQB := Z.shiftr ea 3 + SHB) in *. assert (EQB : id (SQB = Z.shiftr ea 3 + SHB)) by reflexivity. clearbody SQB.
    replace (sp - 272) with (sp + -272) in * by lia.
    errno_rd SZE1.
    destruct (Z.eqb_spec ks 0) as [K0 | KN0].
    - subst ks. zstep. zstep. if_false. zstep. rewrite (sx32_small e) by lia. zstep. exact (K _).
    - assert (KR : 1 <= ks <= 7) by (destruct AOK as [? | (? & ?)]; lia).
      zstep. rewrite (sxb_small ks) by lia. zstep. brF_t B0. clear B0.
       
      zstep. zstep. zstep. rewrite (lts_land7_3 ea ks) by (destruct AOK as [? | (? & ?)]; lia). cbv iota.
      zstep. rewrite (sx32_small e) by lia. zstep. exact (K _).
  Qed.

   
  Lemma gzc_p1496AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p ea e sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (ag0 : word)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s5 s6 s8 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 272) 272 ->
    rng RNG ea 4 -> rng RNG (shadow_of ea) 1 ->
    mem_inv psegsAUS m -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 272 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 272 \/ sp <= p) ->
    0 < ea -> amem_rng ea 4 -> shz psegsAUS m ea 4 ->
    (ea + 4 <= p \/ p + 248 <= ea) -> (ea + 4 <= sp - 272 \/ sp <= ea) ->
    rw_cells psegsAUS m ea [C4 (wz e)] -> 0 <= e < 2 ^ 31 ->
    rw_cells psegsAUS m (sp - 120) [C8 (wz (Z.land ea 7 + 3))] ->
    rw_cells psegsAUS m (p + 76) [C4 ag0] ->
    (e = 11 -> forall (m' : mem) (y10 y11 : word),
       munch [(p + 76, p + 80)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (p + 76) [C4 (wz 1)] ->
       rw_cells psegsAUS m' ea [C4 (wz e)] ->
       evtF psegsAUS RNG Q
         (gzc_any ra sp gp tp t0 t1 t2 s0 s1 y10 y11 a2 a3 a4 a5 a6 a7 (wz ea) s3 (wz (p + 76)) s5 s6
            (wz (shadow_of ea)) s8 (wz (shadow_of p + 9)) s10 s11 t3 t4 t5 t6 F GZC_1532 fc m')) ->
    (e <> 11 -> forall y10 y11 : word, evtF psegsAUS RNG Q
       (gzc_any ra sp gp tp t0 t1 t2 s0 s1 y10 y11 a2 a3 a4 a5 a6 a7 (wz ea) s3 (wz (p + 76)) s5 s6
          (wz (shadow_of ea)) s8 (wz (shadow_of p + 9)) s10 s11 t3 t4 t5 t6 F GZC_1532 fc m)) ->
    evtF psegsAUS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz ea) s3 (wz (p + 76)) s5 s6 (wz (shadow_of ea))
         s8 (wz (shadow_of p + 9)) s10 s11 t3 t4 t5 t6 F GZC_1496 fc m).
  Proof.
    intros RNG Q p ea e sp m F fc ag0 ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s5 s6 s8 s10 s11 t3 t4 t5 t6
      RIMG RSTK RE RES MI SPH SPL P0 (AL & SZ & RV) (FP & FPS) SEP EA0 EAM SZE APB APF CE ER C152 CAG K11 KN.
    unfold gzc_any, GZC_1496, GZC_1532 in *.
    pose proof (munch_refl [(p + 76, p + 80)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    pose proof (shadow_blk_below p (sp - 272) P0 RV SPL) as SV1.
    destruct (shz4_first_u8ro psegsAUS m ea ltac:(lia) SZE) as (ks & SZE1 & AOK). clear SZE.
    unfold shadow_of in SZE1, RES, K11, KN |- *.
    assert (EH : ea + 4 <= 2 ^ 47) by (unfold amem_rng, SHB in EAM; lia).
    assert (SQ0 : 0 <= Z.shiftr ea 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SQ1 : Z.shiftr ea 3 + SHB + 1 <= sp - 272).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SQP : Z.shiftr ea 3 + SHB + 1 <= p \/ p + 248 <= Z.shiftr ea 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    set (SQB := Z.shiftr ea 3 + SHB) in *. assert (EQB : id (SQB = Z.shiftr ea 3 + SHB)) by reflexivity. clearbody SQB.
    replace (sp - 272) with (sp + -272) in * by lia. replace (sp - 120) with (sp + -120) in * by lia.
    errno_rd SZE1.
     
    assert (J : forall y10 y11 : word,
      evtF psegsAUS RNG Q
        (MS (mkR ra (wz (sp + -272)) gp tp t0 t1 t2 s0 s1 y10 y11 a2 a3 a4 a5 a6 a7 (wz ea) s3 (wz (p + 76)) s5 s6
                 (wz SQB) s8 (wz (SV + 9)) s10 s11 t3 t4 t5 t6)
            F (wz (addr! (AddrAUS.f_gz_comp + 1504))) fc None m (seg_rom psegsAUS))).
    { intros y10 y11.
      zstep. rewrite (sx32_small e) by lia. zstep. zstep.
      destruct (Z.eq_dec e 11) as [E | NE].
      -  
        brF_f B0. clear B0. shz_rd SZ 9. zstep. zstep. if_false. zstep. zstep.
        eapply (K11 E); [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact CAG | exact CE].
      - brF_t B0. clear B0. exact (KN NE _ _). }
    destruct (Z.eqb_spec ks 0) as [K0 | KN0].
    - subst ks. zstep. zstep. if_false. apply J.
    - assert (KR : 1 <= ks <= 7) by (destruct AOK as [? | (? & ?)]; lia).
       
      zstep. rewrite (sxb_small ks) by lia. zstep. brF_t B0. clear B0.
      zstep. zstep. rewrite (lts_land7_3 ea ks) by (destruct AOK as [? | (? & ?)]; lia). cbv iota. apply J.
  Qed.

  

  Lemma gzc_p1572AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p ea e flush sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (ag0 : word)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 272) 272 ->
    rng RNG ea 4 -> rng RNG (shadow_of ea) 1 ->
    mem_inv psegsAUS m -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 272 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 272 \/ sp <= p) ->
    0 < ea -> amem_rng ea 4 -> shz psegsAUS m ea 4 ->
    (ea + 4 <= p \/ p + 248 <= ea) -> (ea + 4 <= sp - 272 \/ sp <= ea) ->
    rw_cells psegsAUS m ea [C4 (wz e)] -> 0 <= e < 2 ^ 31 ->
    rw_cells psegsAUS m (sp - 152) [C8 (wz flush)] ->
    rw_cells psegsAUS m (sp - 144) [C8 (wz p)] ->
    rw_cells psegsAUS m (sp - 224) [C8 (wz (shadow_of p + 13))] ->
    rw_cells psegsAUS m (sp - 216) [C8 (wz (shadow_of p + 13))] ->
    rw_cells psegsAUS m (sp - 120) [C8 (wz (shadow_of p + 9))] ->
    rw_cells psegsAUS m (sp - 112) [C8 (wz (p + 76))] ->
    rw_cells psegsAUS m (p + 76) [C4 ag0] ->
    (e = 11 -> forall (m' : mem) (y10 y11 : word),
       munch [(p + 76, p + 80)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (p + 76) [C4 (wz 1)] ->
       rw_cells psegsAUS m' ea [C4 (wz e)] ->
       evtF psegsAUS RNG Q
         (gzc_any ra sp gp tp t0 t1 t2 (wz p) s1 y10 y11 (wz flush) (wz (shadow_of p + 13)) (wz (shadow_of p + 13)) a5 a6
            a7 s2 s3 s4 s5 s6 s7 s8 s9 (wz (shadow_of ea)) (wz ea) t3 t4 t5 t6 F GZC_1632 fc m')) ->
    (e <> 11 -> forall y10 y11 : word, evtF psegsAUS RNG Q
       (gzc_any ra sp gp tp t0 t1 t2 (wz p) s1 y10 y11 (wz flush) (wz (shadow_of p + 13)) (wz (shadow_of p + 13)) a5 a6 a7
          s2 s3 s4 s5 s6 s7 s8 s9 (wz (shadow_of ea)) (wz ea) t3 t4 t5 t6 F GZC_1632 fc m)) ->
    evtF psegsAUS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 (wz (shadow_of ea)) (wz ea)
         t3 t4 t5 t6 F GZC_1572 fc m).
  Proof.
    intros RNG Q p ea e flush sp m F fc ag0 ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
      t3 t4 t5 t6 RIMG RSTK RE RES MI SPH SPL P0 (AL & SZ & RV) (FP & FPS) SEP EA0 EAM SZE APB APF CE ER C120 C128 C48
      C56 C152 C160 CAG K11 KN.
    unfold gzc_any, GZC_1572, GZC_1632 in *.
    pose proof (munch_refl [(p + 76, p + 80)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    pose proof (shadow_blk_below p (sp - 272) P0 RV SPL) as SV1.
    destruct (shz4_first_u8ro psegsAUS m ea ltac:(lia) SZE) as (ks & SZE1 & AOK). clear SZE.
    unfold shadow_of in SZE1, RES, C48, C56, C152, K11, KN |- *.
    assert (EH : ea + 4 <= 2 ^ 47) by (unfold amem_rng, SHB in EAM; lia).
    assert (SQ0 : 0 <= Z.shiftr ea 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SQ1 : Z.shiftr ea 3 + SHB + 1 <= sp - 272).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SQP : Z.shiftr ea 3 + SHB + 1 <= p \/ p + 248 <= Z.shiftr ea 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    set (SQB := Z.shiftr ea 3 + SHB) in *. assert (EQB : id (SQB = Z.shiftr ea 3 + SHB)) by reflexivity. clearbody SQB.
    replace (sp - 272) with (sp + -272) in * by lia. replace (sp - 152) with (sp + -152) in * by lia.
    replace (sp - 144) with (sp + -144) in * by lia. replace (sp - 224) with (sp + -224) in * by lia.
    replace (sp - 216) with (sp + -216) in * by lia. replace (sp - 120) with (sp + -120) in * by lia.
    replace (sp - 112) with (sp + -112) in * by lia.
    errno_rd SZE1.
     
    assert (J : forall y10 y11 : word,
      evtF psegsAUS RNG Q
        (MS (mkR ra (wz (sp + -272)) gp tp t0 t1 t2 s0 s1 y10 y11 (wz flush) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                 (wz SQB) (wz ea) t3 t4 t5 t6)
            F (wz (addr! (AddrAUS.f_gz_comp + 1584))) fc None m (seg_rom psegsAUS))).
    { intros y10 y11.
      zstep. rewrite (sx32_small e) by lia. zstep. zstep. zstep. zstep. zstep.
      destruct (Z.eq_dec e 11) as [E | NE].
      -  
        brF_f B0. clear B0. zstep. shz_rd SZ 9. zstep. zstep. if_false. zstep. zstep. zstep.
        eapply (K11 E); [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact CAG | exact CE].
      - brF_t B0. clear B0. exact (KN NE _ _). }
     
    destruct (Z.eqb_spec ks 0) as [K0 | KN0].
    - subst ks. zstep. zstep. zstep. if_false. apply J.
    - assert (KR : 1 <= ks <= 7) by (destruct AOK as [? | (? & ?)]; lia).
      zstep. rewrite (sxb_small ks) by lia. zstep. zstep. brF_t B0. clear B0.
       
      zstep. zstep. zstep. rewrite (lts_land7_3 ea ks) by (destruct AOK as [? | (? & ?)]; lia). cbv iota. apply J.
  Qed.

  

  Lemma gzc_p1632AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p flush ret sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (r0 w0 : word)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 272) 272 ->
    mem_inv psegsAUS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 272 \/ sp <= p) ->
    0 <= flush <= 5 ->
    rw_cells psegsAUS m (sp - 160) [C8 (wz ret)] -> - 2 ^ 31 <= ret < 2 ^ 31 ->
    rw_cells psegsAUS m (sp - 240) [C8 (wz (p + 104))] ->
    rw_cells psegsAUS m (sp - 232) [C8 (wz (p + 108))] ->
    rw_cells psegsAUS m (p + 104) [C4 r0] ->
    rw_cells psegsAUS m (p + 108) [C4 w0] ->
    (flush <> 4 -> forall y10 y11 : word, evtF psegsAUS RNG Q
       (gzc_any ra sp gp tp t0 t1 t2 s0 s1 y10 y11 (wz flush) (wz (shadow_of p + 13)) (wz (shadow_of p + 13)) a5 a6 a7
          s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F GZC_1696 fc m)) ->
    (flush = 4 -> ret = 1 -> forall (m' : mem) (y10 y11 y15 : word),
       munch [(p + 104, p + 108); (p + 108, p + 112)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (p + 104) [C4 (wz 1)] ->
       rw_cells psegsAUS m' (p + 108) [C4 w0] ->
       evtF psegsAUS RNG Q
         (gzc_any ra sp gp tp t0 t1 t2 s0 s1 y10 y11 (wz flush) (wz (shadow_of p + 13)) (wz (shadow_of p + 13)) y15 a6
            a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F GZC_1696 fc m')) ->
    (flush = 4 -> ret <> 1 -> forall (m' : mem) (y10 y11 y15 : word),
       munch [(p + 104, p + 108); (p + 108, p + 112)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (p + 104) [C4 r0] ->
       rw_cells psegsAUS m' (p + 108) [C4 (wz 1)] ->
       evtF psegsAUS RNG Q
         (gzc_any ra sp gp tp t0 t1 t2 s0 s1 y10 y11 (wz flush) (wz (shadow_of p + 13)) (wz (shadow_of p + 13)) y15 a6
            a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F GZC_1696 fc m')) ->
    evtF psegsAUS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (wz flush) (wz (shadow_of p + 13)) (wz (shadow_of p + 13)) a5 a6 a7
         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F GZC_1632 fc m).
  Proof.
    intros RNG Q p flush ret sp m F fc r0 w0 ra gp tp t0 t1 t2 s0 s1 a0 a1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 RIMG RSTK MI P0 (AL & SZ & RV) (FP & FPS) SEP FLR C112 RTR C32 C40 CR CW KA KR KW.
    unfold gzc_any, GZC_1632, GZC_1696 in *.
    pose proof (munch_refl [(p + 104, p + 108); (p + 108, p + 112)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in KA, KR, KW |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (sp - 272) with (sp + -272) in * by lia. replace (sp - 160) with (sp + -160) in * by lia.
    replace (sp - 240) with (sp + -240) in * by lia. replace (sp - 232) with (sp + -232) in * by lia.
     
    zstep. zstep.
    destruct (Z.eq_dec flush 4) as [F4 | F4].
    -  
      brF_f B0. clear B0. zstep. zstep. zstep.
      destruct (Z.eq_dec ret 1) as [R1 | R1].
      +  
        brF_f B0. clear B0. shz_rd SZ 13. zstep. zstep. if_false. zstep. zstep. zstep. zstep.
        eapply (KR F4 R1); [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact CR | exact CW].
      + 

        brF_t B0. clear B0. zstep. brF_f B0. clear B0.
        shz_rd SZ 13. zstep. zstep. if_false. zstep. zstep. zstep.
        eapply (KW F4 R1); [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact CR | exact CW].
    -  
      brF_t B0. clear B0. zstep. brF_t B0. clear B0. exact (KA F4 _ _).
  Qed.

End GzCompPf8AU.
