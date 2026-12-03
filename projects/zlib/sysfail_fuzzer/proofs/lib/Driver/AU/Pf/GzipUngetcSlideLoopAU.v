(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes Cells Frame RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzRdOpsNrLeafPfAU GzipUngetcRoomReturnAU GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzUngetcWalkEmptyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcSlideByteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzUngetcCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzUngetcWalkSlideA GzUngetcShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require SysStep.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation at_pc offset := (wz (addr! (AddrAUS.f_gzungetc+offset))).
Local Ltac shdiv :=
  unfold amem_rng, shadow_of, SHB, HIGHMEM_LO in *;rewrite ?Z.shiftr_div_pow2 by lia;
  change (2^3) with 8 in *;Z.div_mod_to_equations;lia.
Section Slide.
Context {rc:runConstT}.
  Lemma backward : forall (j : nat) (Q : machine_state -> Prop) (RNG : footprint) (spz lo p r : Z) (g : gzst)
      (m mI : mem) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (fb : list byte)
      (o : list byte) (w n k : nat)
      (ra sp gp tp s1 a0 a1 a3 a4 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
    j = (n - k)%nat -> (k < n)%nat -> (n < w)%nat -> length o = w ->
    0 <= spz < 2 ^ 64 -> 0 < p -> 0 < oa -> amem_rng oa (Z.of_nat w) ->
    (oa + Z.of_nat w <= p \/ p + 248 <= oa) -> (oa + Z.of_nat w <= spz - 64 \/ spz <= oa) ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (spz + -64) -> rw_cells psegsAUS m (spz + -64) [CB 64 fb] ->
    nrl_geoA 64 spz lo -> nrl_fpA RNG 64 spz -> (p + 248 <= spz - 64 \/ spz <= p) ->
    gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    rw_cells psegsAUS m oa [CB w (firstn (w - k) o ++ skipn (n - k) (firstn n o))] ->
    rng RNG oa (Z.of_nat w) ->
    shz_last_ok oa (Z.of_nat w) r -> u8ro psegsAUS m (shadow_of oa) (shz_bytes oa (Z.of_nat w) r) ->
    rng RNG (shadow_of oa) (Z.of_nat (nshz oa (Z.of_nat w))) ->
    munch [(oa, oa + Z.of_nat w)] mI m -> wmono psegsAUS mI m ->
    (forall (m' : mem) (y1 y4 y5 y6 : word),
       munch [(oa, oa + Z.of_nat w)] mI m' -> wmono psegsAUS mI m' -> mem_inv psegsAUS m' ->
       stk psegsAUS m' lo (spz + -64) -> rw_cells psegsAUS m' (spz + -64) [CB 64 fb] ->
       gz_blkA m' p ->
       rw_cells psegsAUS m' p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       rw_cells psegsAUS m' oa [CB w (firstn (w - n) o ++ firstn n o)] ->
       u8ro psegsAUS m' (shadow_of oa) (shz_bytes oa (Z.of_nat w) r) ->
       ExecF.evtF psegsAUS RNG Q
         (MS (mkR ra sp gp tp (wz (-Z.of_nat n)) (wz (oa+Z.of_nat w)) (wz (oa+Z.of_nat n-1)) (wz p) y1
        a0 a1 (wz (p+56)) a3 a4 (wz (oa+Z.of_nat w)) (wz (shadow_of p+7)) (wz (oa+Z.of_nat n)) (wz SHB) s3 y4 s5
        s6 s7 s8 s9 s10 s11 (wz (oa+Z.of_nat w-1)) (wz 1) y5 y6) F (at_pc 0x3f8) fc None m' (seg_rom psegsAUS))) ->
    ExecF.evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp (wz (-Z.of_nat k)) (wz (oa+Z.of_nat w)) (wz (oa+Z.of_nat n-1)) (wz p) s1
        a0 a1 (wz (p+56)) a3 a4 (wz (oa+Z.of_nat w)) (wz (shadow_of p+7)) (wz (oa+Z.of_nat n)) (wz SHB) s3 s4 s5
        s6 s7 s8 s9 s10 s11 (wz (oa+Z.of_nat w-1)) (wz 1) t5 t6) F (at_pc 0x37c) fc None m (seg_rom psegsAUS)).
  Proof.
    intros j. induction j as [|j IH];
      intros Q RNG spz lo p r g m mI pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 fb o w n k
             ra sp gp tp s1 a0 a1 a3 a4 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6 F fc
             Hj Hk Hnw Hlo SPR P0 OA0 OAM APO APF MI ST FR GEO FP APART BK FPH Hc C FOB HR SHO FSH MU WM K; [lia|].
    unfold shadow_of in K |- *.
    pose proof GEO as (LO & SP16 & SPH & SPL & IL). pose proof FP as (RIMG & RSTK).
    pose proof BK as (AL & SZ & RV). pose proof FPH as (FPB & FPS).
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (P24 : 0 < p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
    assert (OAR : 0 < oa /\ oa + Z.of_nat w <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in OAM; lia).
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB) by shdiv.
    assert (SVO : Z.shiftr p 3 + SHB + 31 <= oa \/ oa + Z.of_nat w <= Z.shiftr p 3 + SHB) by shdiv.
     
    assert (NSE : Z.of_nat (nshz oa (Z.of_nat w)) = Z.shiftr (oa + Z.of_nat w - 1) 3 - Z.shiftr oa 3 + 1).
    { unfold nshz. rewrite Z2Nat.id; [reflexivity|].
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (HSB : Z.of_nat (length (shz_bytes oa (Z.of_nat w) r)) = Z.of_nat (nshz oa (Z.of_nat w))).
    { unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
      pose proof (nshz_pos oa (Z.of_nat w) ltac:(lia) ltac:(lia)). lia. }
    remember (shz_bytes oa (Z.of_nat w) r) as SB eqn:ESB.
    remember (Z.of_nat (nshz oa (Z.of_nat w))) as NS eqn:ENS.
    assert (SBO : (Z.shiftr oa 3 + SHB + NS <= oa \/ oa + Z.of_nat w <= Z.shiftr oa 3 + SHB)
                  /\ 0 <= Z.shiftr oa 3 + SHB /\ Z.shiftr oa 3 + SHB + NS <= 2 ^ 63 /\ 0 < NS) by (rewrite NSE; shdiv).
    destruct SBO as (SBO1 & SBO2 & SBO3 & SBO4).
     
    remember (oa + Z.of_nat (n - k - 1)) as SA eqn:ESA.
    remember (oa + Z.of_nat (w - k - 1)) as DA eqn:EDA.
    assert (HSZ : shz psegsAUS m oa (Z.of_nat w)) by (exists r; split; [exact HR| rewrite <- ESB; exact SHO]).
    destruct (GzUngetcShadowA.gzua_shz_one psegsAUS m oa (Z.of_nat w) SA ltac:(lia) ltac:(lia) ltac:(lia) HSZ ltac:(lia))
      as (ks & SOS & AOS).
    destruct (GzUngetcShadowA.gzua_shz_one psegsAUS m oa (Z.of_nat w) DA ltac:(lia) ltac:(lia) ltac:(lia) HSZ ltac:(lia))
      as (kd & SOD & AOD).
    assert (FSS : rng RNG (shadow_of SA) 1).
    { apply (rng_sub RNG (shadow_of oa) NS); [exact FSH| shdiv | rewrite NSE; shdiv]. }
    assert (FSD : rng RNG (shadow_of DA) 1).
    { apply (rng_sub RNG (shadow_of oa) NS); [exact FSH| shdiv | rewrite NSE; shdiv]. }
     
    unfold shadow_of in SHO.
    assert (FBS : rng RNG SA 1) by (apply (rng_sub RNG oa (Z.of_nat w)); [exact FOB| lia| lia]).
     
    destruct (gzua_cells_three psegsAUS m oa w _ (n - k - 1) C ltac:(lia)) as (_ & LD & _).
    remember (nth (n - k - 1) (firstn (w - k) o ++ skipn (n - k) (firstn n o)) (Z_to_bv 8 0)) as bt eqn:Ebt.
    rewrite <- ESA in LD.
    eapply (GzipUngetcSlideByteAU.load RNG Q m SA DA (oa+Z.of_nat n) (oa+Z.of_nat w) (-Z.of_nat k) ks kd bt);
      first [exact MI|exact RIMG|exact SOS|exact AOS|exact FSS|exact SOD|exact AOD|exact FSD|exact LD|exact FBS|lia|idtac].
    intros u1 u4. clear SOS SOD HSZ.
    destruct (gzua_cells_three psegsAUS m oa w _ (w-k-1) C ltac:(lia)) as (P1 & P2 & P3).
    clear C LD. rewrite <-EDA in P2,P3. unfold gz_cells,c4,c8 in Hc.
    zstep. rewrite GzUngetcWalkSlideA.le1_ZL. mem_after_store. rewrite ?GzUngetcWalkSlideA.byte_idL in P2.
     
    shz_rd SZ 7.
    zstep. zstep. if_false.
    zstep.
    zstep. zstep. zstep.
    match goal with |- context [MS _ _ _ _ _ ?m1 _] => rename m1 into mS end.
    assert (C1 : rw_cells psegsAUS mS oa [CB w (firstn (w - S k) o ++ skipn (n - S k) (firstn n o))]).
    { rewrite <- (GzUngetcWalkSlideA.gzua_sl_step o w n k (Z_to_bv 8 0)) by lia. rewrite <- (GzUngetcWalkSlideA.gzua_sl_nth o w n k (Z_to_bv 8 0)) by lia.
      rewrite <- Ebt.
      apply (gzua_cells_glue3 psegsAUS mS oa w _ _ _ (w-k-1));[lia|exact P1|subst DA;exact P2|subst DA;exact P3]. }
    clear P1 P2 P3.
    assert (Hcf : rw_cells psegsAUS mS p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2))
      by (unfold gz_cells, c4, c8; exact Hc).
    clear Hc.
    assert (BK' : gz_blkA mS p).
    { split; [exact AL|]. split; [| exact RV]. unfold shz0. rewrite N31. unfold shadow_of. exact SZ. }
    assert (SHO' : u8ro psegsAUS mS (shadow_of oa) SB).
    { exact SHO. }
    destruct (Nat.eq_dec j 0) as [J0|J0].
    -  
      brF_f_by B ltac:(first [lia|Z.div_mod_to_equations;lia]). try clear B.
      zstep.
      replace (- Z.of_nat k + -1) with (- Z.of_nat n) by lia.
      replace (firstn (w - S k) o ++ skipn (n - S k) (firstn n o)) with (firstn (w - n) o ++ firstn n o) in C1
        by (replace (S k) with n by lia; rewrite Nat.sub_diag; reflexivity).
      eapply K;[exact MU|exact WM|exact MI|exact ST|exact FR|exact BK'|exact Hcf|exact C1|exact SHO'].
    -  
      brF_t_by B ltac:(first [lia|Z.div_mod_to_equations;lia]). try clear B.
      replace (- Z.of_nat k + -1) with (- Z.of_nat (S k)) by lia.
      clear SHO. rewrite ENS in FSH. subst SB.
      eapply (IH Q RNG spz lo p r g mS mI pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 fb o w n (S k));
        try eassumption;try lia.
  Qed.

End Slide.
