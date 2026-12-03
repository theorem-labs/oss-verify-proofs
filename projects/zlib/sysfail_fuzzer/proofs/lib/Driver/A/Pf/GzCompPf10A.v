(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzWKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzCompPfA GzCompPf2A GzCompPf3A GzCompPf6A GzCompPf7A
  GzCompPf8A GzCompPf9A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Definition GZC_1432 : Z := (addr! (AddrAS.f_gz_comp + 1432)).   
Definition GZC_1600 : Z := (addr! (AddrAS.f_gz_comp + 1600)).   

 
Ltac errno_rd H :=
  lazymatch type of H with u8ro ?segs ?mc ?B (?b :: nil) =>
    let RD := fresh "RDQ" in
    pose proof (u8ro_read segs mc B (b :: nil) 0 b (wa (B + 0)) H eq_refl ltac:(lia) eq_refl) as RD;
    rewrite Z.add_0_r in RD
  end.

Section GzCompPf10A.
  Context {rc : runConstT}.

  

  Lemma gzc_p1432A : forall (RNG : footprint) (Q : machine_state -> Prop) (ea e sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 288) 288 ->
    rng RNG ea 4 -> rng RNG (shadow_of ea) 1 ->
    0 < ea -> ea + 4 <= 2 ^ 47 -> shz psegsAS m ea 4 ->
    rw_cells psegsAS m ea [C4 (wz e)] -> 0 <= e < 2 ^ 31 ->
    rw_cells psegsAS m (sp - 120) [C8 (wz (Z.land ea 7 + 3))] ->
    (forall y11 : word, evtF psegsAS RNG Q
       (gzc_any (wz GZC_1448) sp gp tp t0 t1 t2 s0 s1 (wz e) y11 a2 a3 a4 a5 a6 a7 (wz ea) s3 s4 s5 s6
          (wz (shadow_of ea)) s8 s9 s10 s11 t3 t4 t5 t6 F AddrAS.f___interceptor_trampoline_strerror fc m)) ->
    evtF psegsAS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz ea) s3 s4 s5 s6 (wz (shadow_of ea)) s8 s9 s10 s11
         t3 t4 t5 t6 F GZC_1432 fc m).
  Proof.
    intros RNG Q ea e sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG RSTK RE RES EA0 EH SZE CE ER C168 K.
    unfold gzc_any, GZC_1432, GZC_1448 in *.
    destruct (shz4_first_u8ro psegsAS m ea ltac:(lia) SZE) as (ks & SZE1 & AOK). clear SZE.
    unfold shadow_of in SZE1, RES, K |- *.
    assert (SQ0 : 0 <= Z.shiftr ea 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    set (SQB := Z.shiftr ea 3 + SHB) in *. assert (EQB : id (SQB = Z.shiftr ea 3 + SHB)) by reflexivity. clearbody SQB.
    replace (sp - 288) with (sp + -288) in * by lia. replace (sp - 120) with (sp + -120) in * by lia.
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

  

  Lemma gzc_p1600A : forall (RNG : footprint) (Q : machine_state -> Prop) (ea e sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 288) 288 ->
    rng RNG ea 4 -> rng RNG (shadow_of ea) 1 ->
    0 < ea -> ea + 4 <= 2 ^ 47 -> shz psegsAS m ea 4 ->
    rw_cells psegsAS m ea [C4 (wz e)] -> 0 <= e < 2 ^ 31 ->
    rw_cells psegsAS m (sp - 240) [C8 (wz (Z.land ea 7 + 3))] ->
    (forall y11 : word, evtF psegsAS RNG Q
       (gzc_any (wz GZC_1616) sp gp tp t0 t1 t2 s0 s1 (wz e) y11 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
          (wz (shadow_of ea)) (wz ea) t3 t4 t5 t6 F AddrAS.f___interceptor_trampoline_strerror fc m)) ->
    evtF psegsAS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 (wz (shadow_of ea)) (wz ea)
         t3 t4 t5 t6 F GZC_1600 fc m).
  Proof.
    intros RNG Q ea e sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 t3 t4 t5 t6
      RIMG RSTK RE RES EA0 EH SZE CE ER C48 K.
    unfold gzc_any, GZC_1600, GZC_1616 in *.
    destruct (shz4_first_u8ro psegsAS m ea ltac:(lia) SZE) as (ks & SZE1 & AOK). clear SZE.
    unfold shadow_of in SZE1, RES, K |- *.
    assert (SQ0 : 0 <= Z.shiftr ea 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    set (SQB := Z.shiftr ea 3 + SHB) in *. assert (EQB : id (SQB = Z.shiftr ea 3 + SHB)) by reflexivity. clearbody SQB.
    replace (sp - 288) with (sp + -288) in * by lia. replace (sp - 240) with (sp + -240) in * by lia.
    errno_rd SZE1.
    destruct (Z.eqb_spec ks 0) as [K0 | KN0].
    - subst ks. zstep. zstep. if_false. zstep. rewrite (sx32_small e) by lia. zstep. exact (K _).
    - assert (KR : 1 <= ks <= 7) by (destruct AOK as [? | (? & ?)]; lia).
      zstep. rewrite (sxb_small ks) by lia. zstep. brF_t B0. clear B0.
      zstep. zstep. rewrite (lts_land7_3 ea ks) by (destruct AOK as [? | (? & ?)]; lia). cbv iota.
      zstep. rewrite (sx32_small e) by lia. zstep. exact (K _).
  Qed.

   
  Lemma gzc_p1396A : forall (RNG : footprint) (Q : machine_state -> Prop) (p ea e sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (ag0 : word)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s5 s6 s8 s9 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 288) 288 ->
    rng RNG ea 4 -> rng RNG (shadow_of ea) 1 ->
    mem_inv psegsAS m -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 288 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 288 \/ sp <= p) ->
    0 < ea -> amem_rng ea 4 -> shz psegsAS m ea 4 ->
    (ea + 4 <= p \/ p + 248 <= ea) -> (ea + 4 <= sp - 288 \/ sp <= ea) ->
    rw_cells psegsAS m ea [C4 (wz e)] -> 0 <= e < 2 ^ 31 ->
    rw_cells psegsAS m (sp - 120) [C8 (wz (Z.land ea 7 + 3))] ->
    rw_cells psegsAS m (p + 76) [C4 ag0] ->
    (e = 11 -> forall (m' : mem) (y10 y11 : word),
       munch [(p + 76, p + 80)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
       rw_cells psegsAS m' (p + 76) [C4 (wz 1)] ->
       rw_cells psegsAS m' ea [C4 (wz e)] ->
       evtF psegsAS RNG Q
         (gzc_any ra sp gp tp t0 t1 t2 s0 s1 y10 y11 a2 a3 a4 a5 a6 a7 (wz ea) s3 (wz (p + 76)) s5 s6
            (wz (shadow_of ea)) s8 s9 (wz (shadow_of p + 9)) s11 t3 t4 t5 t6 F GZC_1432 fc m')) ->
    (e <> 11 -> forall y10 y11 : word, evtF psegsAS RNG Q
       (gzc_any ra sp gp tp t0 t1 t2 s0 s1 y10 y11 a2 a3 a4 a5 a6 a7 (wz ea) s3 (wz (p + 76)) s5 s6
          (wz (shadow_of ea)) s8 s9 (wz (shadow_of p + 9)) s11 t3 t4 t5 t6 F GZC_1432 fc m)) ->
    evtF psegsAS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz ea) s3 (wz (p + 76)) s5 s6 (wz (shadow_of ea))
         s8 s9 (wz (shadow_of p + 9)) s11 t3 t4 t5 t6 F GZC_1396 fc m).
  Proof.
    intros RNG Q p ea e sp m F fc ag0 ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s5 s6 s8 s9 s11 t3 t4 t5 t6
      RIMG RSTK RE RES MI SPH SPL P0 (AL & SZ & RV) (FP & FPS) SEP EA0 EAM SZE APB APF CE ER C168 CAG K11 KN.
    unfold gzc_any, GZC_1396, GZC_1432 in *.
    pose proof (munch_refl [(p + 76, p + 80)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    pose proof (shadow_blk_below p (sp - 288) P0 RV SPL) as SV1.
    destruct (shz4_first_u8ro psegsAS m ea ltac:(lia) SZE) as (ks & SZE1 & AOK). clear SZE.
    unfold shadow_of in SZE1, RES, K11, KN |- *.
    assert (EH : ea + 4 <= 2 ^ 47) by (unfold amem_rng, SHB in EAM; lia).
    assert (SQ0 : 0 <= Z.shiftr ea 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SQ1 : Z.shiftr ea 3 + SHB + 1 <= sp - 288).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SQP : Z.shiftr ea 3 + SHB + 1 <= p \/ p + 248 <= Z.shiftr ea 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    set (SQB := Z.shiftr ea 3 + SHB) in *. assert (EQB : id (SQB = Z.shiftr ea 3 + SHB)) by reflexivity. clearbody SQB.
    replace (sp - 288) with (sp + -288) in * by lia. replace (sp - 120) with (sp + -120) in * by lia.
    errno_rd SZE1.
     
    assert (J : forall y10 y11 : word,
      evtF psegsAS RNG Q
        (MS (mkR ra (wz (sp + -288)) gp tp t0 t1 t2 s0 s1 y10 y11 a2 a3 a4 a5 a6 a7 (wz ea) s3 (wz (p + 76)) s5 s6
                 (wz SQB) s8 s9 (wz (SV + 9)) s11 t3 t4 t5 t6)
            F (wz (addr! (AddrAS.f_gz_comp + 1404))) fc None m (seg_rom psegsAS))).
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

End GzCompPf10A.
