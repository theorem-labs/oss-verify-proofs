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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzCompPfAU GzCompErrAU GzCompPf4AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation P30 := (ltac:(let v := eval vm_compute in (2 ^ 30) in exact v)) (only parsing).

Definition GZC_1060 : Z := (addr! (AddrAUS.f_gz_comp + 1060)).   
Definition GZC_1148 : Z := (addr! (AddrAUS.f_gz_comp + 1148)).   

Section GzCompPf6AU.
  Context {rc : runConstT}.

  

  Lemma gzc_p1044AU : forall (RNG : footprint) (Q : machine_state -> Prop) (ea sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    0 < ea < 2 ^ 47 -> ea mod 4 = 0 ->
    (forall y10 : word, evtF psegsAUS RNG Q
       (gzc_any ra sp gp tp t0 t1 t2 s0 s1 y10 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 (wz ea) t3 t4 t5 t6
          F GZC_1060 fc m)) ->
    evtF psegsAUS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 (wz ea) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZC_1044 fc m).
  Proof.
    intros RNG Q ea sp m F fc ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG EAR EA4 K.
    unfold gzc_any, GZC_1044, GZC_1060 in *.
    assert (L3 : Z.land ea 3 = 0) by (apply land3_mod4; lia).
     
    zstep. brF_f B0. clear B0. zstep. zstep. zstep. brF_f B0. clear B0.
    exact (K _).
  Qed.

  

  Lemma gzc_p1060AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p ea xn nout fd sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (e0 ag0 : word)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s7 s8 s9 s10 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 272) 272 ->
    rng RNG ea 4 -> rng RNG (shadow_of ea) 1 ->
    mem_inv psegsAUS m -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 272 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 272 \/ sp <= p) ->
    0 < ea -> amem_rng ea 4 -> shz psegsAUS m ea 4 ->
    (ea + 4 <= p \/ p + 248 <= ea) -> (ea + 4 <= sp - 272 \/ sp <= ea) ->
    rw_cells psegsAUS m ea [C4 e0] ->
    rw_cells psegsAUS m (sp - 120) [C8 (wz (shadow_of p + 9))] ->
    rw_cells psegsAUS m (sp - 112) [C8 (wz (p + 76))] ->
    rw_cells psegsAUS m (sp - 128) [C8 (wz (p + 28))] ->
    rw_cells psegsAUS m (p + 76) [C4 ag0] ->
    rw_cells psegsAUS m (p + 28) [C4 (wz fd)] -> 0 <= fd < 2 ^ 31 ->
    0 <= xn -> xn < nout -> nout < 2 ^ 63 ->
    (forall m' : mem,
       munch [(ea, ea + 4); (p + 76, p + 80)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' ea [C4 (wz 0)] ->
       rw_cells psegsAUS m' (p + 76) [C4 (wz 0)] ->
       rw_cells psegsAUS m' (p + 28) [C4 (wz fd)] ->
       evtF psegsAUS RNG Q
         (gzc_any (wz GZC_1148) sp gp tp t0 t1 t2 s0 s1 (wz fd) (wz xn) (wz (Z.min (nout - xn) (2 ^ 30))) a3 a4 a5 a6
            a7 s2 (wz SHB) (wz nout) (wz xn) (wz (shadow_of p + 3)) s7 s8 s9 (wz (shadow_of ea)) (wz ea) t3 t4 t5 t6
            F AddrAUS.f_tramp_sys_write fc m')) ->
    evtF psegsAUS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz SHB) (wz nout) (wz xn) (wz (shadow_of p + 3))
         s7 s8 s9 s10 (wz ea) t3 t4 t5 t6 F GZC_1060 fc m).
  Proof.
    intros RNG Q p ea xn nout fd sp m F fc e0 ag0 ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s7 s8 s9 s10
      t3 t4 t5 t6 RIMG RSTK RE RES MI SPH SPL P0 (AL & SZ & RV) (FP & FPS) SEP EA0 EAM SZE APB APF CE C152 C160
      C144 CAG CFD FDR XN0 XNL NOH K.
    unfold gzc_any, GZC_1060, GZC_1148 in *.
    pose proof (munch_refl [(ea, ea + 4); (p + 76, p + 80)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    pose proof (shadow_blk_below p (sp - 272) P0 RV SPL) as SV1.
    destruct (shz4_first_u8ro psegsAUS m ea ltac:(lia) SZE) as (ks & SZE1 & AOK). clear SZE.
    unfold shadow_of in SZE1, RES, C152, K |- *.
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
     
    zstep. zstep.
    set (SQB := Z.shiftr ea 3 + SHB) in *. assert (EQB : id (SQB = Z.shiftr ea 3 + SHB)) by reflexivity. clearbody SQB.
    replace (sp - 272) with (sp + -272) in * by lia.
    replace (sp - 120) with (sp + -120) in * by lia. replace (sp - 112) with (sp + -112) in * by lia.
    replace (sp - 128) with (sp + -128) in * by lia.
    errno_rd SZE1.
     
    assert (J : forall y10 y11 : word,
      evtF psegsAUS RNG Q
        (MS (mkR ra (wz (sp + -272)) gp tp t0 t1 t2 s0 s1 y10 y11 a2 a3 a4 a5 a6 a7 s2 (wz SHB) (wz nout) (wz xn)
                 (wz (SV + 3)) s7 s8 s9 (wz SQB) (wz ea) t3 t4 t5 t6)
            F (wz (addr! (AddrAUS.f_gz_comp + 1076))) fc None m (seg_rom psegsAUS))).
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
       
      zstep. zstep. zstep. rewrite (lts_land7_3 ea ks) by (destruct AOK as [? | (? & ?)]; lia). cbv iota. apply J.
  Qed.

End GzCompPf6AU.
