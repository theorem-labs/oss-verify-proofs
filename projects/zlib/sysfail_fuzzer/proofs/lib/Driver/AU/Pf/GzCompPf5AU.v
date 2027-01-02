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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzCompPfAU GzCompErrAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Definition GZC_312 : Z := (addr! (AddrAUS.f_gz_comp + 312)).     
Definition GZC_388 : Z := (addr! (AddrAUS.f_gz_comp + 388)).     

 
Definition gzc_frameD (j1 : list byte) (w120 w128 : word) (j2 : list byte) (w144 w152 w160 : word)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : list cell :=
  [CB 120 j1; C8 w120; C8 w128; CB 8 j2; C8 w144; C8 w152; C8 w160;
   C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

Section GzCompPf5AU.
  Context {rc : runConstT}.

  

  Lemma gzc_p196AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p ea sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (fl : word) (j1 j2 : list byte)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 272) 272 ->
    mem_inv psegsAUS m -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 272 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 272 \/ sp <= p) ->
    rw_cells psegsAUS m (sp - 272) (gzc_frameH j1 fl (wz p) j2 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    0 < ea < 2 ^ 47 -> ea mod 4 = 0 ->
    (forall (m' : mem) (j2' : list byte) (y10 y11 y24 b144 b160 : word),
       munch [(sp - 272, sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (sp - 272)
         (gzc_frameD j1 fl (wz p) j2' b144 (wz (Z.land ea 7 + 3)) b160
            x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       evtF psegsAUS RNG Q
         (gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz (p + 136)) y10 y11 (wz SHB) a3 a4 a5 a6 a7 (wz ea)
            (wz (p + 144)) (wz (p + 76)) (wz (p + 28)) (wz (shadow_of p + 3)) (wz (shadow_of ea)) y24
            (wz (shadow_of p + 9)) (wz (shadow_of p + 17)) (wz (2 ^ 31 - 1)) t3 t4 t5 t6 F GZC_312 fc m')) ->
    evtF psegsAUS RNG Q
      (gzc_ms1 ra sp gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz (p + 136)) p (wz ea) a1 a2 a3 a4 a5 a6 a7 s2
         (wz (p + 144)) s5 s9 s10 s11 t3 t4 t5 t6 F GZC_196 fc m).
  Proof.
    intros RNG Q p ea sp m F fc fl j1 j2 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s9 s10 s11 t3 t4 t5 t6
      RIMG RSTK MI SPH SPL P0 (AL & SZ & RV) (FP & FPS) SEP FR EAR EA4 K.
    unfold gzc_ms1, gzc_any, GZC_196, GZC_312, gzc_frameH, gzc_frameD in *.
    assert (L3 : Z.land ea 3 = 0) by (apply land3_mod4; lia).
    pose proof (munch_refl [(sp - 272, sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    pose proof (shadow_blk_below p (sp - 272) P0 RV SPL) as SV1.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (sp - 272) with (sp + -272) in * by lia.
     
    zstep. brF_f B0. clear B0. zstep. zstep. zstep. brF_f B0. clear B0.
    

    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    zstep. vsh p 76 SV ESV. zstep. zstep. zstep. vsh p 28 SV ESV. zstep. zstep. vsh p 136 SV ESV.
    eapply K; [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact FR].
  Qed.

  

  Lemma gzc_p312AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p ea avail nin fd sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (e0 ag0 : word)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 272) 272 ->
    rng RNG ea 4 -> rng RNG (shadow_of ea) 1 ->
    mem_inv psegsAUS m -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 272 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 272 \/ sp <= p) ->
    0 < ea -> amem_rng ea 4 -> shz psegsAUS m ea 4 ->
    (ea + 4 <= p \/ p + 248 <= ea) -> (ea + 4 <= sp - 272 \/ sp <= ea) ->
    rw_cells psegsAUS m ea [C4 e0] ->
    rw_cells psegsAUS m (sp - 120) [C8 (wz (Z.land ea 7 + 3))] ->
    rw_cells psegsAUS m (p + 76) [C4 ag0] ->
    rw_cells psegsAUS m (p + 144) [C4 (wz avail)] -> 0 < avail < 2 ^ 31 ->
    rw_cells psegsAUS m (p + 136) [C8 (wz nin)] ->
    rw_cells psegsAUS m (p + 28) [C4 (wz fd)] -> 0 <= fd < 2 ^ 31 ->
    (forall m' : mem,
       munch [(ea, ea + 4); (p + 76, p + 80)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' ea [C4 (wz 0)] ->
       rw_cells psegsAUS m' (p + 76) [C4 (wz 0)] ->
       rw_cells psegsAUS m' (p + 144) [C4 (wz avail)] ->
       rw_cells psegsAUS m' (p + 136) [C8 (wz nin)] ->
       rw_cells psegsAUS m' (p + 28) [C4 (wz fd)] ->
       evtF psegsAUS RNG Q
         (gzc_any (wz GZC_388) sp gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz (p + 136)) (wz fd) (wz nin)
            (wz (Z.min avail (2 ^ 30))) a3 a4 a5 a6 a7 (wz ea) (wz (p + 144)) (wz (p + 76)) (wz (p + 28))
            (wz (shadow_of p + 3)) (wz (shadow_of ea)) s8 (wz (shadow_of p + 9)) (wz (shadow_of p + 17)) s11
            t3 t4 t5 t6 F AddrAUS.f_tramp_sys_write fc m')) ->
    evtF psegsAUS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz (p + 136)) a0 a1 a2 a3 a4 a5 a6 a7 (wz ea)
         (wz (p + 144)) (wz (p + 76)) (wz (p + 28)) (wz (shadow_of p + 3)) (wz (shadow_of ea)) s8
         (wz (shadow_of p + 9)) (wz (shadow_of p + 17)) s11 t3 t4 t5 t6 F GZC_312 fc m).
  Proof.
    intros RNG Q p ea avail nin fd sp m F fc e0 ag0 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 s11 t3 t4 t5 t6
      RIMG RSTK RE RES MI SPH SPL P0 (AL & SZ & RV) (FP & FPS) SEP EA0 EAM SZE APB APF CE C152 CAG CAV AVR CNI CFD
      FDR K.
    unfold gzc_any, GZC_312, GZC_388 in *.
    pose proof (munch_refl [(ea, ea + 4); (p + 76, p + 80)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    pose proof (shadow_blk_below p (sp - 272) P0 RV SPL) as SV1.
    destruct (shz4_first_u8ro psegsAUS m ea ltac:(lia) SZE) as (ks & SZE1 & AOK). clear SZE.
    unfold shadow_of in SZE1, RES, K |- *.
    assert (EH : ea + 4 <= 2 ^ 47) by (unfold amem_rng, SHB in EAM; lia).
    assert (SQ0 : 0 <= Z.shiftr ea 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SQ1 : Z.shiftr ea 3 + SHB + 1 <= sp - 272).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SVQ : Z.shiftr p 3 + SHB + 31 <= ea \/ ea + 4 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SQQ : Z.shiftr ea 3 + SHB + 1 <= ea \/ ea + 4 <= Z.shiftr ea 3 + SHB).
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
        (MS (mkR ra (wz (sp + -272)) gp tp t0 t1 t2 (wz (SV + 18)) (wz (p + 136)) y10 y11 a2 a3 a4 a5 a6 a7 (wz ea)
                 (wz (p + 144)) (wz (p + 76)) (wz (p + 28)) (wz (SV + 3)) (wz SQB) s8 (wz (SV + 9)) (wz (SV + 17)) s11
                 t3 t4 t5 t6)
            F (wz (addr! (AddrAUS.f_gz_comp + 320))) fc None m (seg_rom psegsAUS))).
    { intros y10 y11.
       
      zstep. shz_rd SZ 9. zstep. zstep. if_false. zstep.
       
      shz_rd SZ 18. zstep. zstep. if_false. zstep. rewrite (sx32_small avail) by lia. zstep. zstep.
      destruct (Z_lt_dec avail (2 ^ 30)) as [LT | GE].
      - brF_t B0. clear B0.
         
        shz_rd SZ 3. zstep. zstep. if_false. shz_rd SZ 17. zstep. zstep. if_false.
        zstep. zstep. rewrite ?(sx32_small fd) by lia. zstep.
        replace (Z.min avail (2 ^ 30)) with avail in K by lia.
        eapply K; [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact CE | exact CAG | exact CAV
                  | exact CNI | exact CFD].
      -  
        brF_f B0. clear B0. zstep.
        shz_rd SZ 3. zstep. zstep. if_false. shz_rd SZ 17. zstep. zstep. if_false.
        zstep. zstep. rewrite ?(sx32_small fd) by lia. zstep.
        replace (Z.min avail (2 ^ 30)) with (2 ^ 30) in K by lia.
        eapply K; [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact CE | exact CAG | exact CAV
                  | exact CNI | exact CFD]. }
    destruct (Z.eqb_spec ks 0) as [K0 | KN0].
    - subst ks. zstep. zstep. if_false. apply J.
    - assert (KR : 1 <= ks <= 7) by (destruct AOK as [? | (? & ?)]; lia).
      zstep. rewrite (sxb_small ks) by lia. zstep. brF_t B0. clear B0.
       
      zstep. zstep. rewrite (lts_land7_3 ea ks) by (destruct AOK as [? | (? & ?)]; lia).
      cbv iota. apply J.
  Qed.

End GzCompPf5AU.
