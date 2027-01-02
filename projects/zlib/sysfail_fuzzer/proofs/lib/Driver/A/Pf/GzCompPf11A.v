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
  GzCompPf8A GzCompPf9A GzCompPf10A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Definition GZC_1528 : Z := (addr! (AddrAS.f_gz_comp + 1528)).   

 
#[local] Abbreviation P30 := (ltac:(let v := eval vm_compute in (2 ^ 30) in exact v)) (only parsing).

Section GzCompPf11A.
  Context {rc : runConstT}.

  

  Lemma gzc_p1000A : forall (RNG : footprint) (Q : machine_state -> Prop) (p ea xn nout fd sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (e0 ag0 : word)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s7 s8 s9 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 288) 288 ->
    rng RNG ea 4 -> rng RNG (shadow_of ea) 1 ->
    mem_inv psegsAS m -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 288 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 288 \/ sp <= p) ->
    0 < ea -> amem_rng ea 4 -> shz psegsAS m ea 4 ->
    (ea + 4 <= p \/ p + 248 <= ea) -> (ea + 4 <= sp - 288 \/ sp <= ea) ->
    rw_cells psegsAS m ea [C4 e0] ->
    rw_cells psegsAS m (sp - 240) [C8 (wz (Z.land ea 7 + 3))] ->
    rw_cells psegsAS m (sp - 120) [C8 (wz (shadow_of p + 9))] ->
    rw_cells psegsAS m (sp - 112) [C8 (wz (p + 76))] ->
    rw_cells psegsAS m (sp - 128) [C8 (wz (p + 28))] ->
    rw_cells psegsAS m (p + 76) [C4 ag0] ->
    rw_cells psegsAS m (p + 28) [C4 (wz fd)] -> 0 <= fd < 2 ^ 31 ->
    0 <= xn -> xn < nout -> nout < 2 ^ 63 ->
    (forall m' : mem,
       munch [(ea, ea + 4); (p + 76, p + 80)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
       rw_cells psegsAS m' ea [C4 (wz 0)] ->
       rw_cells psegsAS m' (p + 76) [C4 (wz 0)] ->
       rw_cells psegsAS m' (p + 28) [C4 (wz fd)] ->
       evtF psegsAS RNG Q
         (gzc_any (wz GZC_1080) sp gp tp t0 t1 t2 s0 s1 (wz fd) (wz xn) (wz (Z.min (nout - xn) (2 ^ 30))) a3 a4 a5 a6
            a7 s2 (wz (shadow_of p + 3)) s4 (wz xn) (wz nout) s7 s8 s9 (wz (shadow_of ea)) (wz ea) t3 t4 t5 t6
            F AddrAS.f_tramp_sys_write fc m')) ->
    evtF psegsAS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (shadow_of p + 3)) s4 (wz xn) (wz nout) s7 s8
         s9 (wz (shadow_of ea)) (wz ea) t3 t4 t5 t6 F GZC_1000 fc m).
  Proof.
    intros RNG Q p ea xn nout fd sp m F fc e0 ag0 ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s7 s8 s9
      t3 t4 t5 t6 RIMG RSTK RE RES MI SPH SPL P0 (AL & SZ & RV) (FP & FPS) SEP EA0 EAM SZE APB APF CE C48 C168 C176
      C160 CAG CFD FDR XN0 XNL NOH K.
    unfold gzc_any, GZC_1000, GZC_1080 in *.
    pose proof (munch_refl [(ea, ea + 4); (p + 76, p + 80)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    pose proof (shadow_blk_below p (sp - 288) P0 RV SPL) as SV1.
    destruct (shz4_first_u8ro psegsAS m ea ltac:(lia) SZE) as (ks & SZE1 & AOK). clear SZE.
    unfold shadow_of in SZE1, RES, C168, K |- *.
    assert (EH : ea + 4 <= 2 ^ 47) by (unfold amem_rng, SHB in EAM; lia).
    assert (SQ0 : 0 <= Z.shiftr ea 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SQ1 : Z.shiftr ea 3 + SHB + 1 <= sp - 288).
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
    replace (sp - 288) with (sp + -288) in * by lia. replace (sp - 240) with (sp + -240) in * by lia.
    replace (sp - 120) with (sp + -120) in * by lia. replace (sp - 112) with (sp + -112) in * by lia.
    replace (sp - 128) with (sp + -128) in * by lia.
    errno_rd SZE1.
     
    assert (J : forall y10 y11 : word,
      evtF psegsAS RNG Q
        (MS (mkR ra (wz (sp + -288)) gp tp t0 t1 t2 s0 s1 y10 y11 a2 a3 a4 a5 a6 a7 s2 (wz (SV + 3)) s4 (wz xn)
                 (wz nout) s7 s8 s9 (wz SQB) (wz ea) t3 t4 t5 t6)
            F (wz (addr! (AddrAS.f_gz_comp + 1008))) fc None m (seg_rom psegsAS))).
    { intros y10 y11.
       
      zstep. zstep. shz_rd SZ 9. zstep. zstep. if_false.
       
      zstep. zstep. zstep. zstep. zstep.
      rewrite (bv_lts_small64 (nout - xn) P30) by lia.
      destruct (Z.ltb_spec (nout - xn) P30) as [LT | GE]; cbv iota.
      -  
        shz_rd SZ 3. zstep. zstep. if_false. zstep. zstep. rewrite ?(sx32_small fd) by lia.
        zstep. zstep. rewrite ?(Z.mod_small (nout - xn)) by lia. zstep. zstep.
        replace (Z.min (nout - xn) (2 ^ 30)) with (nout - xn) in K by lia.
        eapply K; [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact CE | exact CAG | exact CFD].
      -  
        zstep.
        shz_rd SZ 3. zstep. zstep. if_false. zstep. zstep. rewrite ?(sx32_small fd) by lia.
        zstep. zstep. zstep. zstep.
        replace (Z.min (nout - xn) (2 ^ 30)) with (2 ^ 30) in K by lia.
        eapply K; [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact CE | exact CAG | exact CFD]. }
    destruct (Z.eqb_spec ks 0) as [K0 | KN0].
    - subst ks. zstep. zstep. if_false. apply J.
    - assert (KR : 1 <= ks <= 7) by (destruct AOK as [? | (? & ?)]; lia).
      zstep. rewrite (sxb_small ks) by lia. zstep. brF_t B0. clear B0.
      zstep. zstep. rewrite (lts_land7_3 ea ks) by (destruct AOK as [? | (? & ?)]; lia). cbv iota. apply J.
  Qed.

  

  Lemma gzc_p1472A : forall (RNG : footprint) (Q : machine_state -> Prop) (p ea e sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (ag0 : word)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 288) 288 ->
    rng RNG ea 4 -> rng RNG (shadow_of ea) 1 ->
    mem_inv psegsAS m -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 288 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 288 \/ sp <= p) ->
    0 < ea -> amem_rng ea 4 -> shz psegsAS m ea 4 ->
    (ea + 4 <= p \/ p + 248 <= ea) -> (ea + 4 <= sp - 288 \/ sp <= ea) ->
    rw_cells psegsAS m ea [C4 (wz e)] -> 0 <= e < 2 ^ 31 ->
    rw_cells psegsAS m (sp - 240) [C8 (wz (Z.land ea 7 + 3))] ->
    rw_cells psegsAS m (sp - 160) [C8 (wz p)] ->
    rw_cells psegsAS m (sp - 224) [C8 (wz (shadow_of p + 13))] ->
    rw_cells psegsAS m (sp - 216) [C8 (wz (shadow_of p + 13))] ->
    rw_cells psegsAS m (sp - 120) [C8 (wz (shadow_of p + 9))] ->
    rw_cells psegsAS m (sp - 112) [C8 (wz (p + 76))] ->
    rw_cells psegsAS m (p + 76) [C4 ag0] ->
    (e = 11 -> forall (m' : mem) (y10 y11 : word),
       munch [(p + 76, p + 80)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
       rw_cells psegsAS m' (p + 76) [C4 (wz 1)] ->
       rw_cells psegsAS m' ea [C4 (wz e)] ->
       evtF psegsAS RNG Q
         (gzc_any ra sp gp tp t0 t1 t2 (wz p) s1 y10 y11 (wz (shadow_of p + 13)) (wz (shadow_of p + 13)) a4 a5 a6 a7 s2
            s3 s4 s5 s6 s7 s8 s9 (wz (shadow_of ea)) (wz ea) t3 t4 t5 t6 F GZC_1528 fc m')) ->
    (e <> 11 -> forall y10 y11 : word, evtF psegsAS RNG Q
       (gzc_any ra sp gp tp t0 t1 t2 (wz p) s1 y10 y11 (wz (shadow_of p + 13)) (wz (shadow_of p + 13)) a4 a5 a6 a7 s2 s3
          s4 s5 s6 s7 s8 s9 (wz (shadow_of ea)) (wz ea) t3 t4 t5 t6 F GZC_1528 fc m)) ->
    evtF psegsAS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 (wz (shadow_of ea)) (wz ea)
         t3 t4 t5 t6 F GZC_1472 fc m).
  Proof.
    intros RNG Q p ea e sp m F fc ag0 ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
      t3 t4 t5 t6 RIMG RSTK RE RES MI SPH SPL P0 (AL & SZ & RV) (FP & FPS) SEP EA0 EAM SZE APB APF CE ER C48 C128 C64
      C72 C168 C176 CAG K11 KN.
    unfold gzc_any, GZC_1472, GZC_1528 in *.
    pose proof (munch_refl [(p + 76, p + 80)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    pose proof (shadow_blk_below p (sp - 288) P0 RV SPL) as SV1.
    destruct (shz4_first_u8ro psegsAS m ea ltac:(lia) SZE) as (ks & SZE1 & AOK). clear SZE.
    unfold shadow_of in SZE1, RES, C64, C72, C168, K11, KN |- *.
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
    replace (sp - 288) with (sp + -288) in * by lia. replace (sp - 240) with (sp + -240) in * by lia.
    replace (sp - 160) with (sp + -160) in * by lia. replace (sp - 224) with (sp + -224) in * by lia.
    replace (sp - 216) with (sp + -216) in * by lia. replace (sp - 120) with (sp + -120) in * by lia.
    replace (sp - 112) with (sp + -112) in * by lia.
    errno_rd SZE1.
     
    assert (J : forall y10 y11 : word,
      evtF psegsAS RNG Q
        (MS (mkR ra (wz (sp + -288)) gp tp t0 t1 t2 s0 s1 y10 y11 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 (wz SQB)
                 (wz ea) t3 t4 t5 t6)
            F (wz (addr! (AddrAS.f_gz_comp + 1480))) fc None m (seg_rom psegsAS))).
    { intros y10 y11.
      zstep. rewrite (sx32_small e) by lia. zstep. zstep. zstep. zstep. zstep.
      destruct (Z.eq_dec e 11) as [E | NE].
      -  
        brF_f B0. clear B0. zstep. shz_rd SZ 9. zstep. zstep. if_false. zstep. zstep. zstep.
        eapply (K11 E); [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact CAG | exact CE].
      - brF_t B0. clear B0. exact (KN NE _ _). }
    destruct (Z.eqb_spec ks 0) as [K0 | KN0].
    - subst ks. zstep. zstep. if_false. apply J.
    - assert (KR : 1 <= ks <= 7) by (destruct AOK as [? | (? & ?)]; lia).
      zstep. rewrite (sxb_small ks) by lia. zstep. brF_t B0. clear B0.
      zstep. zstep. rewrite (lts_land7_3 ea ks) by (destruct AOK as [? | (? & ?)]; lia). cbv iota. apply J.
  Qed.

  

  Lemma gzc_p1528A : forall (RNG : footprint) (Q : machine_state -> Prop) (p flush ret sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (r0 w0 : word)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 288) 288 ->
    mem_inv psegsAS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 288 \/ sp <= p) ->
    rw_cells psegsAS m (sp - 144) [C8 (wz flush)] -> 0 <= flush <= 5 ->
    rw_cells psegsAS m (sp - 136) [C8 (wz ret)] -> - 2 ^ 31 <= ret < 2 ^ 31 ->
    rw_cells psegsAS m (sp - 248) [C8 (wz (p + 104))] ->
    rw_cells psegsAS m (sp - 232) [C8 (wz (p + 108))] ->
    rw_cells psegsAS m (p + 104) [C4 r0] ->
    rw_cells psegsAS m (p + 108) [C4 w0] ->
    (flush <> 4 -> forall y10 y11 : word, evtF psegsAS RNG Q
       (gzc_any ra sp gp tp t0 t1 t2 s0 s1 y10 y11 (wz (shadow_of p + 13)) (wz (shadow_of p + 13)) a4 a5 a6 a7 s2 s3 s4
          s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F GZC_1600 fc m)) ->
    (flush = 4 -> ret = 1 -> forall (m' : mem) (y10 y11 y14 : word),
       munch [(p + 104, p + 108); (p + 108, p + 112)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
       rw_cells psegsAS m' (p + 104) [C4 (wz 1)] ->
       rw_cells psegsAS m' (p + 108) [C4 w0] ->
       evtF psegsAS RNG Q
         (gzc_any ra sp gp tp t0 t1 t2 s0 s1 y10 y11 (wz (shadow_of p + 13)) (wz (shadow_of p + 13)) y14 a5 a6 a7 s2 s3
            s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F GZC_1600 fc m')) ->
    (flush = 4 -> ret <> 1 -> forall (m' : mem) (y10 y11 y14 : word),
       munch [(p + 104, p + 108); (p + 108, p + 112)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
       rw_cells psegsAS m' (p + 104) [C4 r0] ->
       rw_cells psegsAS m' (p + 108) [C4 (wz 1)] ->
       evtF psegsAS RNG Q
         (gzc_any ra sp gp tp t0 t1 t2 s0 s1 y10 y11 (wz (shadow_of p + 13)) (wz (shadow_of p + 13)) y14 a5 a6 a7 s2 s3
            s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F GZC_1600 fc m')) ->
    evtF psegsAS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (wz (shadow_of p + 13)) (wz (shadow_of p + 13)) a4 a5 a6 a7 s2 s3 s4 s5
         s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F GZC_1528 fc m).
  Proof.
    intros RNG Q p flush ret sp m F fc r0 w0 ra gp tp t0 t1 t2 s0 s1 a0 a1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 RIMG RSTK MI P0 (AL & SZ & RV) (FP & FPS) SEP C144 FLR C152 RTR C40 C56 CR CW KA KR KW.
    unfold gzc_any, GZC_1528, GZC_1600 in *.
    pose proof (munch_refl [(p + 104, p + 108); (p + 108, p + 112)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in KA, KR, KW |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (sp - 288) with (sp + -288) in * by lia. replace (sp - 144) with (sp + -144) in * by lia.
    replace (sp - 136) with (sp + -136) in * by lia. replace (sp - 248) with (sp + -248) in * by lia.
    replace (sp - 232) with (sp + -232) in * by lia.
     
    zstep. zstep. zstep.
    destruct (Z.eq_dec flush 4) as [F4 | F4].
    -  
      brF_f B0. clear B0. zstep. zstep. zstep.
      destruct (Z.eq_dec ret 1) as [R1 | R1].
      +  
        brF_f B0. clear B0. shz_rd SZ 13. zstep. zstep. if_false. zstep. zstep. zstep. zstep.
        eapply (KR F4 R1); [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact CR | exact CW].
      + 

        brF_t B0. clear B0. zstep. zstep. brF_f B0. clear B0.
        shz_rd SZ 13. zstep. zstep. if_false. zstep. zstep. zstep.
        eapply (KW F4 R1); [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact CR | exact CW].
    -  
      brF_t B0. clear B0. zstep. zstep. brF_t B0. clear B0. exact (KA F4 _ _).
  Qed.

End GzCompPf11A.
