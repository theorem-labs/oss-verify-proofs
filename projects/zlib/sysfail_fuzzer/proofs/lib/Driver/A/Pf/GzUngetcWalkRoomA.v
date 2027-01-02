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
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.
#[local] Abbreviation wz := (Z_to_bv 64).

Local Lemma shr3_offR : forall x k r, x mod 8 = 0 -> 0 <= x -> 0 <= k -> 0 <= r < 8 ->
  Z.shiftr (x + (8 * k + r)) 3 = Z.shiftr x 3 + k.
Proof.
  intros x k r Hm Hx Hk Hr. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Local Lemma zeros_nthR : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.

 
Local Lemma zext32R : forall x, 0 <= x < 2 ^ 32 -> Z.shiftr (Z.land (Z.shiftl x 32) (Z.ones 64)) 32 = x.
Proof.
  intros x Hx. rewrite Z.land_ones by lia. rewrite Z.shiftl_mul_pow2 by lia.
  rewrite Z.mod_small by lia. rewrite Z.shiftr_div_pow2 by lia. rewrite Z.div_mul by lia. reflexivity.
Qed.

Local Ltac vshR x c SV ESV :=
  let k := eval vm_compute in (c / 8) in
  let r := eval vm_compute in (c mod 8) in
  replace (Z.shiftr (x + c) 3) with (Z.shiftr x 3 + k) by (rewrite <- (shr3_offR x k r) by lia; reflexivity);
  replace (Z.shiftr x 3 + k + SHB) with (SV + k) by (unfold id in ESV; lia).

Local Ltac shz_rdR H k :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) H
                  (zeros_nthR n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

Local Ltac pgoal := match goal with |- ?G => idtac G end.
Local Ltac ppc :=
  match goal with |- context [MS _ _ ?PC _ _ _ _] => idtac PC | _ => idtac "no machine state" end.
Local Ltac brtac B :=
  first [ lia | (Z.div_mod_to_equations; lia) | (match type of B with ?T => idtac "BRANCH" T end; fail 1) ].
Local Ltac weq := first [ reflexivity | (f_equal; lia) | (unfold id in *; subst; f_equal; lia) ].

Section GzUngetcWalkRoomA.
  Context {rc : runConstT}.

  Lemma gzua_room : forall (Q : machine_state -> Prop) (RNG : footprint) (p : Z) (g : gzst) (m : mem)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
      (ra sp gp tp t0 t1 t2 s0 a0 a1 a3 a4 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32),
    gz_mode g = GZ_READ -> 0 < gz_have g < 2 ^ 31 -> 0 < gz_size g < 2 ^ 30 -> 0 <= gz_next g <= 2 * gz_size g ->
    0 < p -> 0 < oa -> oa + 2 * gz_size g <= 2 ^ 47 ->
    mem_inv psegsAS m ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     
    (gz_next g <> 0 -> forall (u1 u4 u7 v0 : word),
       evtF psegsAS RNG Q
         (MS (mkR ra sp gp tp v0 t1 t2 s0 (wz p) (wz (p + 8)) u1 (wz (Z.shiftr p 3 + SHB)) (wz (Z.shiftr p 3 + SHB + 1))
                  u4 (wz (2 * gz_size g)) (wz (gz_have g)) u7 (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz GZUA_INS) fc None m (seg_rom psegsAS))) ->
     
    (gz_next g = 0 -> forall (v0 v1 v2 v5 v6 : word),
       v0 = wz (oa + 2 * gz_size g) -> v1 = wz (oa + 2 * gz_size g - 1) -> v2 = wz (oa + gz_have g - 1) ->
       v5 = wz (oa + 2 * gz_size g) -> v6 = wz (oa + gz_have g) ->
       evtF psegsAS RNG Q
         (MS (mkR ra sp gp tp v0 v1 v2 s0 (wz p) (wz (p + 8)) (wz (p + 56)) (wz (Z.shiftr p 3 + SHB))
                  (wz (Z.shiftr p 3 + SHB + 1)) (wz (Z.shiftr p 3 + SHB + 7)) v5 v6 (wz 0) (wz SHB)
                  s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz GZUA_SLIDE_HEAD) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz p) a0 a1 (wz (Z.shiftr p 3 + SHB)) a3 a4 (wz (2 * gz_size g))
               (wz (gz_have g)) a7 (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz GZUA_ROOM) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q RNG p g m pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
           ra sp gp tp t0 t1 t2 s0 a0 a1 a3 a4 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
           Hmode HVR SZR NXR P0 OA0 OAR MI RIMG (AL & SZ & RV) (FPB & FPS) Hc KI KS.
    assert (NL : gz_next_live g = true).
    { unfold gz_next_live, gz_rd. rewrite Hmode, Z.eqb_refl. apply Z.ltb_lt. lia. }
    unfold gz_cells, c4, c8 in Hc. rewrite Hmode, NL in Hc. unfold GZ_READ in Hc. cbv iota in Hc.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (P24 : 0 < p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    unfold GZUA_ROOM, GZUA_INS, GZUA_SLIDE_HEAD in *.
     
    first [ (zstep; zstep; zstep; vshR p 8 SV ESV; shz_rdR SZ 1; zstep; zstep; if_false) | idtac "ROOM_SH8"; ppc; fail 1 ].
     
    first [ (zstep; zstep; zstep; vshR p 56 SV ESV; shz_rdR SZ 7; zstep; zstep; if_false) | idtac "ROOM_SH56"; ppc; fail 1 ].
     
    first [ (zstep; zstep; zstep) | idtac "ROOM_LD"; ppc; fail 1 ].
    destruct (Z.eq_dec (gz_next g) 0) as [NX0 | NXN].
    2: { brF_t_by B ltac:(brtac B). try clear B. unfold id in ESV. subst SV.
         first [ exact (KI NXN _ _ _ _) | idtac "ROOM_INS"; pgoal; fail 1 ]. }
    brF_f_by B ltac:(brtac B). try clear B.
     
    first [ (zstep; zstep; if_false) | idtac "ROOM_SH56b"; ppc; fail 1 ].
    zstep. zstep. zstep. zstep.
     
    change 4294967295 with (Z.ones 32).
    first [ (rewrite Z.land_ones by lia; rewrite (Z.mod_small (2 * gz_size g)) by lia)
          | idtac "ROOM_ZEXT"; pgoal; fail 1 ].
    zstep.
     
    zstep.
    brF_f_by B2 ltac:(brtac B2). try clear B2.
     
    zstep. zstep. zstep. zstep.
    unfold id in ESV. subst SV.
    first [ eapply (KS NX0); weq | idtac "ROOM_SLIDE"; pgoal; fail 1 ].
  Qed.
End GzUngetcWalkRoomA.
