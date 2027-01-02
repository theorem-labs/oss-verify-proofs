(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzWKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzCompPfA GzCompPf2A GzCompPf3A GzCompPf6A GzCompPf7A
  GzCompPf8A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

 
Lemma sxb_small : forall k, 0 <= k < 128 -> sxb (Z_to_bv 8 k) = Z_to_bv 64 k.
Proof.
  intros k Hk. unfold sxb. f_equal. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_wrap. change (bv_modulus 8) with 256. rewrite Z.mod_small by lia.
  apply bv_swrap_small. change (bv_half_modulus 8) with 128. lia.
Qed.

 
Lemma lts_land7_3 : forall x k, 0 <= x < 2 ^ 64 -> 1 <= k <= 7 -> x mod 8 + 3 < k ->
  bv_lts (Z_to_bv 64 (Z.land x 7 + 3)) (Z_to_bv 64 k) = true.
Proof.
  intros x k Hx Hk Hm. unfold bv_lts.
  assert (E : Z.land x 7 = x mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  rewrite E.
  assert (U1 : bv_unsigned (Z_to_bv 64 (x mod 8 + 3)) = x mod 8 + 3)
    by (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64); apply Z.mod_small;
        Z.div_mod_to_equations; lia).
  assert (U2 : bv_unsigned (Z_to_bv 64 k) = k)
    by (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64); apply Z.mod_small; lia).
  rewrite !PropExec.bv_signed_small by (rewrite ?U1, ?U2; Z.div_mod_to_equations; lia).
  rewrite U1, U2. apply Z.ltb_lt. lia.
Qed.

 
Lemma shz4_first : forall segs m q, 0 <= q -> shz segs m q 4 ->
  exists k, mrd segs m (wa (shadow_of q)) = Some (Z_to_bv 8 k) /\ (k = 0 \/ (1 <= k <= 7 /\ q mod 8 + 3 < k)).
Proof.
  intros segs m q Hq (r & Hr & Hu). destruct Hu as (_ & _ & Hu).
  assert (Hil : (0 < length (shz_bytes q 4 r))%nat) by (unfold shz_bytes; rewrite length_app; cbn [length]; lia).
  specialize (Hu 0%nat Hil). change (Z.of_nat 0) with 0 in Hu. rewrite Z.add_0_r in Hu.
  unfold shz_bytes in Hu.
  destruct (Nat.pred (nshz q 4)) as [|n] eqn:E.
  - cbn in Hu. exists r. split; [exact Hu|].
    destruct Hr as [->|(R1 & R2)]; [left; reflexivity|right; split; [exact R1|]].
    unfold nshz in E. rewrite !Z.shiftr_div_pow2 in E by lia. change (2 ^ 3) with 8 in E.
    Z.div_mod_to_equations. lia.
  - cbn in Hu. exists 0. split; [exact Hu| left; reflexivity].
Qed.

 
Lemma shz4_first_u8ro : forall segs m q, 0 <= q -> shz segs m q 4 ->
  exists k, u8ro segs m (shadow_of q) [Z_to_bv 8 k] /\ (k = 0 \/ (1 <= k <= 7 /\ q mod 8 + 3 < k)).
Proof.
  intros segs m q Hq SZ. destruct (shz4_first segs m q Hq SZ) as (k & RD & OK).
  destruct SZ as (r & _ & (B0 & B1 & _)).
  assert (Hil : 1 <= Z.of_nat (length (shz_bytes q 4 r))) by (unfold shz_bytes; rewrite length_app; cbn [length]; lia).
  exists k. split; [| exact OK].
  split; [exact B0|]. split; [cbn [length]; lia|].
  intros i Hi. destruct i as [|i]; [| cbn [length] in Hi; lia].
  change (Z.of_nat 0) with 0. rewrite Z.add_0_r. exact RD.
Qed.

Section GzCompPf9A.
  Context {rc : runConstT}.

  

  Lemma gzc_p288A : forall (RNG : footprint) (Q : machine_state -> Prop) (p ea avail nin fd sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (e0 ag0 : word)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 s9 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 288) 288 ->
    rng RNG ea 4 -> rng RNG (shadow_of ea) 1 ->
    mem_inv psegsAS m -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 288 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 288 \/ sp <= p) ->
    0 < ea -> amem_rng ea 4 -> shz psegsAS m ea 4 ->
    (ea + 4 <= p \/ p + 248 <= ea) -> (ea + 4 <= sp - 288 \/ sp <= ea) ->
    rw_cells psegsAS m ea [C4 e0] ->
    rw_cells psegsAS m (sp - 120) [C8 (wz (Z.land ea 7 + 3))] ->
    rw_cells psegsAS m (p + 76) [C4 ag0] ->
    rw_cells psegsAS m (p + 144) [C4 (wz avail)] -> 0 < avail < 2 ^ 31 ->
    rw_cells psegsAS m (p + 136) [C8 (wz nin)] ->
    rw_cells psegsAS m (p + 28) [C4 (wz fd)] -> 0 <= fd < 2 ^ 31 ->
    (forall m' : mem,
       munch [(ea, ea + 4); (p + 76, p + 80)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
       rw_cells psegsAS m' ea [C4 (wz 0)] ->
       rw_cells psegsAS m' (p + 76) [C4 (wz 0)] ->
       rw_cells psegsAS m' (p + 144) [C4 (wz avail)] ->
       rw_cells psegsAS m' (p + 136) [C8 (wz nin)] ->
       rw_cells psegsAS m' (p + 28) [C4 (wz fd)] ->
       evtF psegsAS RNG Q
         (gzc_any (wz GZC_364) sp gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz (p + 136)) (wz fd) (wz nin)
            (wz (Z.min avail (2 ^ 30))) a3 a4 a5 a6 a7 (wz ea) (wz (p + 144)) (wz (p + 76)) (wz (p + 28))
            (wz (shadow_of p + 3)) (wz (shadow_of ea)) s8 s9 (wz (shadow_of p + 9)) (wz (shadow_of p + 17))
            t3 t4 t5 t6 F AddrAS.f_tramp_sys_write fc m')) ->
    evtF psegsAS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz (p + 136)) a0 a1 a2 a3 a4 a5 a6 a7 (wz ea)
         (wz (p + 144)) (wz (p + 76)) (wz (p + 28)) (wz (shadow_of p + 3)) (wz (shadow_of ea)) s8 s9
         (wz (shadow_of p + 9)) (wz (shadow_of p + 17)) t3 t4 t5 t6 F GZC_288 fc m).
  Proof.
    intros RNG Q p ea avail nin fd sp m F fc e0 ag0 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 s9 t3 t4 t5 t6
      RIMG RSTK RE RES MI SPH SPL P0 (AL & SZ & RV) (FP & FPS) SEP EA0 EAM SZE APB APF CE C168 CAG CAV AVR CNI CFD
      FDR K.
    unfold gzc_any, GZC_288, GZC_364 in *.
    pose proof (munch_refl [(ea, ea + 4); (p + 76, p + 80)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    pose proof (shadow_blk_below p (sp - 288) P0 RV SPL) as SV1.
    destruct (shz4_first_u8ro psegsAS m ea ltac:(lia) SZE) as (ks & SZE1 & AOK). clear SZE.
    unfold shadow_of in SZE1, RES, K |- *.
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
    replace (sp - 288) with (sp + -288) in * by lia. replace (sp - 120) with (sp + -120) in * by lia.
    lazymatch type of SZE1 with u8ro ?segs ?mc ?B ?bs =>
      pose proof (u8ro_read segs mc B bs 0 (Z_to_bv 8 ks) (wa (B + 0)) SZE1 eq_refl ltac:(lia) eq_refl) as RDQ
    end.
    rewrite Z.add_0_r in RDQ.
     
    assert (J : forall y10 y11 : word,
      evtF psegsAS RNG Q
        (MS (mkR ra (wz (sp + -288)) gp tp t0 t1 t2 (wz (SV + 18)) (wz (p + 136)) y10 y11 a2 a3 a4 a5 a6 a7 (wz ea)
                 (wz (p + 144)) (wz (p + 76)) (wz (p + 28)) (wz (SV + 3)) (wz SQB) s8 s9 (wz (SV + 9)) (wz (SV + 17))
                 t3 t4 t5 t6)
            F (wz (addr! (AddrAS.f_gz_comp + 296))) fc None m (seg_rom psegsAS))).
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

End GzCompPf9A.
