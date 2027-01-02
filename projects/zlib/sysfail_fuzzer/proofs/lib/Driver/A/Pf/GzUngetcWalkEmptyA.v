(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzRdOpsNrLeafPfA GzUngetcCutsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.
#[local] Abbreviation wz := (Z_to_bv 64).

Local Lemma shr3_offE : forall x k r, x mod 8 = 0 -> 0 <= x -> 0 <= k -> 0 <= r < 8 ->
  Z.shiftr (x + (8 * k + r)) 3 = Z.shiftr x 3 + k.
Proof.
  intros x k r Hm Hx Hk Hr. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Local Lemma zeros_nthE : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.

 
Local Lemma dbl_sizeE : forall s, 0 <= s < 2 ^ 30 -> Z.shiftr (Z.land (Z.shiftl s 33) (Z.ones 64)) 32 = 2 * s.
Proof.
  intros s Hs. rewrite Z.land_ones by lia. rewrite Z.shiftl_mul_pow2 by lia.
  rewrite Z.mod_small by lia. rewrite Z.shiftr_div_pow2 by lia.
  replace (s * 2 ^ 33) with (2 * s * 2 ^ 32) by ring. rewrite Z.div_mul by lia. reflexivity.
Qed.

 
Local Lemma le1_ZE : forall z, le1 (Z_to_bv 64 z) = [Z_to_bv 8 z].
Proof.
  intros z. unfold le1. cbn. f_equal. apply bv_eq.
  rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn.
  Z.div_mod_to_equations. lia.
Qed.

 
Local Lemma sxb_smallE : forall k, 0 <= k < 128 -> sxb (Z_to_bv 8 k) = Z_to_bv 64 k.
Proof.
  intros k R. assert (H256 : 2 ^ Z.of_N 8 = 256) by reflexivity.
  unfold sxb. f_equal. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_wrap, bv_modulus. rewrite H256. rewrite Z.mod_small by lia.
  apply bv_swrap_small. unfold bv_half_modulus, bv_modulus. rewrite H256. lia.
Qed.

Local Lemma land7_modE : forall x, 0 <= x -> Z.land x 7 = x mod 8.
Proof. intros x Hx. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.

 
Local Lemma signed_smallE : forall x, 0 <= x < 2 ^ 63 -> bv_signed (Z_to_bv 64 x) = x.
Proof.
  intros x R. assert (H64 : 2 ^ Z.of_N 64 = 18446744073709551616) by reflexivity.
  unfold bv_signed. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. rewrite H64. rewrite Z.mod_small by lia.
  apply bv_swrap_small. unfold bv_half_modulus, bv_modulus. rewrite H64. lia.
Qed.

Local Ltac vshE x c SV ESV :=
  let k := eval vm_compute in (c / 8) in
  let r := eval vm_compute in (c mod 8) in
  replace (Z.shiftr (x + c) 3) with (Z.shiftr x 3 + k) by (rewrite <- (shr3_offE x k r) by lia; reflexivity);
  replace (Z.shiftr x 3 + k + SHB) with (SV + k) by (unfold id in ESV; lia).

Local Ltac shz_rdE H k :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) H
                  (zeros_nthE n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

 
Local Ltac ob_rdE H :=
  lazymatch type of H with u8ro ?segs ?m ?B [?v] =>
    let RD := fresh "RDO" in
    pose proof (u8ro_read segs m B [v] 0 v (wa (B + 0)) H eq_refl ltac:(lia) eq_refl) as RD;
    replace (B + 0) with B in RD by lia
  end.

Local Ltac pgoal := match goal with |- ?G => idtac G end.
Local Ltac ppc :=
  match goal with |- context [MS _ _ ?PC _ _ _ _] => idtac PC | _ => idtac "no machine state" end.
Local Ltac phandle p :=
  match goal with H : rw_cells _ _ p ?cs |- _ => idtac cs | _ => idtac "no handle cells" end.
Local Ltac brtac B :=
  first [ lia | (Z.div_mod_to_equations; lia)
        | (rewrite !signed_smallE in B by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia)
        | (match type of B with ?T => idtac "BRANCH" T end; fail 1) ].

Section GzUngetcWalkEmptyA.
  Context {rc : runConstT}.

  Lemma gzua_empty : forall (Q : machine_state -> Prop) (RNG : footprint) (spz lo p c k : Z) (g : gzst) (m : mem)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (b0 : byte) (fb : list byte)
      (ra sp gp tp t0 t1 t2 s0 a0 a1 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 : word)
      (F : bvmap 5 word) (fc : bv 32),
    gz_mode g = GZ_READ -> 0 < gz_size g < 2 ^ 30 -> 0 <= c < 2 ^ 31 ->
    0 <= spz < 2 ^ 64 -> 0 < p ->
    mem_inv psegsAS m -> stk psegsAS m lo (spz + -192) -> rw_cells psegsAS m (spz + -192) [CB 192 fb] ->
    nrl_geoA 192 spz lo -> nrl_fpA RNG 192 spz -> (p + 248 <= spz - 192 \/ spz <= p) ->
    gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    

    amem_rng (oa + 2 * gz_size g - 1) 1 ->
    (oa + 2 * gz_size g - 1 + 1 <= p \/ p + 248 <= oa + 2 * gz_size g - 1) ->
    (oa + 2 * gz_size g - 1 + 1 <= spz - 192 \/ spz <= oa + 2 * gz_size g - 1) ->
    rw_cells psegsAS m (oa + 2 * gz_size g - 1) [C1 b0] -> rng RNG (oa + 2 * gz_size g - 1) 1 ->
    u8ro psegsAS m (shadow_of (oa + 2 * gz_size g - 1)) [Z_to_bv 8 k] -> addr_ok (oa + 2 * gz_size g - 1) k ->
    rng RNG (shadow_of (oa + 2 * gz_size g - 1)) 1 ->
    (forall (m' : mem) (u1 u2 : word),
       munch [(p, p + 4); (p + 8, p + 24); (oa + 2 * gz_size g - 1, oa + 2 * gz_size g - 1 + 1)] m m' ->
       wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo (spz + -192) ->
       rw_cells psegsAS m' (spz + -192) [CB 192 fb] ->
       rw_cells psegsAS m' p (gz_cells (gz_set_x 1 (2 * gz_size g - 1) (gz_pos g - 1) g)
                                pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       rw_cells psegsAS m' (oa + 2 * gz_size g - 1) [C1 (Z_to_bv 8 c)] ->
       evtF psegsAS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz p) (wz (p + 92)) u1 u2 a3 a4 a5 a6 a7 (wz SHB) s3 s4 s5 s6 s7 s8
                  s9 s10 s11 t3 t4 t5 (wz c))
             F (wz GZUA_RETC) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz p) a0 a1 (wz (Z.shiftr p 3 + SHB)) a3 a4 a5 a6 a7 (wz SHB) s3 s4 s5 s6 s7 s8
               s9 s10 s11 t3 t4 t5 (wz c))
          F (wz GZUA_EMPTY) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q RNG spz lo p c k g m pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 b0 fb
           ra sp gp tp t0 t1 t2 s0 a0 a1 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 F fc
           Hmode SZR CR SPR P0 MI ST FR GEO FP APART (AL & SZ & RV) (FPB & FPS) Hc
           OUTR APO APF OB FOB SO AOK FSO K.
    remember (oa + 2 * gz_size g - 1) as bb eqn:Ebb.
    destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
    pose proof (munch_refl [(p, p + 4); (p + 8, p + 24); (bb, bb + 1)] m) as MU.
    pose proof (wmono_refl psegsAS m) as WM.
    unfold shadow_of in SO, FSO.
    unfold gz_cells, c4, c8 in Hc. rewrite Hmode in Hc. unfold GZ_READ in Hc.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (HN1 : Z.of_nat (length [Z_to_bv 8 k]) = 1) by reflexivity.
    assert (P24 : 0 < p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
    assert (OBR : 0 <= bb /\ bb + 1 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in OUTR; lia).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= spz - 192).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
     
    assert (SVO : Z.shiftr p 3 + SHB + 31 <= bb \/ bb + 1 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SOP : (Z.shiftr bb 3 + SHB + 1 <= p \/ p + 248 <= Z.shiftr bb 3 + SHB)
                  /\ Z.shiftr bb 3 + SHB + 1 <= spz - 192
                  /\ (Z.shiftr bb 3 + SHB + 1 <= bb \/ bb + 1 <= Z.shiftr bb 3 + SHB)
                  /\ 0 <= Z.shiftr bb 3 + SHB < 2 ^ 63).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    destruct SOP as (SOP1 & SOP2 & SOP3 & SOP4).
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    unfold HIGHMEM_LO in SPL. unfold GZUA_EMPTY, GZUA_RETC in *.
     
    replace SV with (SV + 0) in SZ by lia.
    shz_rdE SZ 0.
    replace (SV + 0 + 0) with SV in * by lia. replace (SV + 0) with SV in * by lia.
    first [ (zstep; zstep; if_false) | idtac "EMPTY_SH0"; ppc; fail 1 ].
     
    zstep. zstep.
    first [ zstep | idtac "EMPTY_SW_HAVE"; ppc; phandle p; fail 1 ].
     
    first [ (zstep; zstep; vshE p 56 SV ESV; shz_rdE SZ 7; zstep; zstep; if_false) | idtac "EMPTY_SH56"; ppc; fail 1 ].
     
    first [ (zstep; zstep; zstep; vshE p 40 SV ESV; shz_rdE SZ 5; zstep; zstep; zstep; if_false)
          | idtac "EMPTY_SH40"; ppc; fail 1 ].
     
    first [ (zstep; zstep; zstep; vshE p 8 SV ESV; shz_rdE SZ 1; zstep; zstep; if_false) | idtac "EMPTY_SH8"; ppc; fail 1 ].
     
    zstep. rewrite (sx32_small (gz_size g)) by lia. zstep. zstep.
    change 18446744073709551615 with (Z.ones 64).
    first [ rewrite (dbl_sizeE (gz_size g)) by lia | idtac "EMPTY_DBL"; pgoal; fail 1 ].
    zstep. zstep.
    first [ replace (oa + 2 * gz_size g + -1) with bb by lia | idtac "EMPTY_BB"; pgoal; fail 1 ].
     
    first [ zstep | idtac "EMPTY_SD_NEXT"; ppc; phandle p; fail 1 ].
     
    zstep. zstep.
    first [ ob_rdE SO | idtac "EMPTY_RDO"; fail 1 ].
    destruct AOK as [K0 | (KR & KM)].
    -  
      subst k.
      first [ (zstep; zstep; if_false) | idtac "EMPTY_K0"; ppc; fail 1 ].
       
      zstep. rewrite le1_ZE. mem_after_store.
       
      first [ (zstep; zstep; zstep; vshE p 16 SV ESV; shz_rdE SZ 2; zstep; zstep; if_false) | idtac "EMPTY_SH16"; ppc; fail 1 ].
      zstep. zstep. zstep.
       
      first [ (zstep; zstep; zstep; vshE p 92 SV ESV; shz_rdE SZ 11; zstep; zstep; if_true) | idtac "EMPTY_SH92"; ppc; fail 1 ].
      unfold id in ESV. subst SV.
      first [ eapply K; [exact MU| exact WM| exact MI| exact ST| exact FR| | exact OB] | idtac "EMPTY_END0"; ppc; phandle p; fail 1 ].
      assert (Hm' : gz_mode (gz_set_x 1 (2 * gz_size g - 1) (gz_pos g - 1) g) = GZ_READ) by exact Hmode.
      assert (Hnl : gz_next_live (gz_set_x 1 (2 * gz_size g - 1) (gz_pos g - 1) g) = true).
      { unfold gz_next_live, gz_rd. rewrite Hm'. reflexivity. }
      unfold gz_cells, c4, c8. rewrite Hnl, Hm'. unfold GZ_READ.
      change (gz_next (gz_set_x 1 (2 * gz_size g - 1) (gz_pos g - 1) g)) with (2 * gz_size g - 1).
      replace (oa + (2 * gz_size g - 1)) with bb by lia.
      first [ exact Hc | idtac "EMPTY_CELLS0"; phandle p; pgoal; fail 1 ].
    -  
      zstep. rewrite (sxb_smallE k) by lia. zstep.
      brF_t_by BB ltac:(brtac BB). try clear BB.
       
      zstep. rewrite (land7_modE bb) by lia. zstep.
      brF_t_by B2 ltac:(brtac B2). try clear B2.
       
      zstep. rewrite le1_ZE. mem_after_store.
      first [ (zstep; zstep; zstep; vshE p 16 SV ESV; shz_rdE SZ 2; zstep; zstep; if_false) | idtac "EMPTY_SH16b"; ppc; fail 1 ].
      zstep. zstep. zstep.
      first [ (zstep; zstep; zstep; vshE p 92 SV ESV; shz_rdE SZ 11; zstep; zstep; if_true) | idtac "EMPTY_SH92b"; ppc; fail 1 ].
      unfold id in ESV. subst SV.
      first [ eapply K; [exact MU| exact WM| exact MI| exact ST| exact FR| | exact OB] | idtac "EMPTY_END1"; ppc; phandle p; fail 1 ].
      assert (Hm' : gz_mode (gz_set_x 1 (2 * gz_size g - 1) (gz_pos g - 1) g) = GZ_READ) by exact Hmode.
      assert (Hnl : gz_next_live (gz_set_x 1 (2 * gz_size g - 1) (gz_pos g - 1) g) = true).
      { unfold gz_next_live, gz_rd. rewrite Hm'. reflexivity. }
      unfold gz_cells, c4, c8. rewrite Hnl, Hm'. unfold GZ_READ.
      change (gz_next (gz_set_x 1 (2 * gz_size g - 1) (gz_pos g - 1) g)) with (2 * gz_size g - 1).
      replace (oa + (2 * gz_size g - 1)) with bb by lia.
      first [ exact Hc | idtac "EMPTY_CELLS1"; phandle p; pgoal; fail 1 ].
  Qed.
End GzUngetcWalkEmptyA.
