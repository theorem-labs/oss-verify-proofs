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

Definition GZUA_SL_DST : Z := (addr! (AddrAS.f_gzungetc + 0x55c)).     
Definition GZUA_SL_STORE : Z := (addr! (AddrAS.f_gzungetc + 0x574)).   
Definition GZUA_SL_DONE : Z := (addr! (AddrAS.f_gzungetc + 0x5b8)).    

 
Local Lemma sxb_smallS : forall k, 0 <= k < 128 -> sxb (Z_to_bv 8 k) = Z_to_bv 64 k.
Proof.
  intros k R. assert (H256 : 2 ^ Z.of_N 8 = 256) by reflexivity.
  unfold sxb. f_equal. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_wrap, bv_modulus. rewrite H256. rewrite Z.mod_small by lia.
  apply bv_swrap_small. unfold bv_half_modulus, bv_modulus. rewrite H256. lia.
Qed.

Local Lemma land7_modS : forall x, 0 <= x -> Z.land x 7 = x mod 8.
Proof. intros x Hx. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.

 
Local Lemma signed_smallS : forall x, 0 <= x < 2 ^ 63 -> bv_signed (Z_to_bv 64 x) = x.
Proof.
  intros x R. assert (H64 : 2 ^ Z.of_N 64 = 18446744073709551616) by reflexivity.
  unfold bv_signed. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. rewrite H64. rewrite Z.mod_small by lia.
  apply bv_swrap_small. unfold bv_half_modulus, bv_modulus. rewrite H64. lia.
Qed.

 
Local Ltac ob_rdS H :=
  lazymatch type of H with u8ro ?segs ?m ?B [?v] =>
    let RD := fresh "RDO" in
    pose proof (u8ro_read segs m B [v] 0 v (wa (B + 0)) H eq_refl ltac:(lia) eq_refl) as RD;
    replace (B + 0) with B in RD by lia
  end.

Local Ltac pgoal := match goal with |- ?G => idtac G end.
Local Ltac ppc :=
  match goal with |- context [MS _ _ ?PC _ _ _ _] => idtac PC | _ => idtac "no machine state" end.
Local Ltac brtac B :=
  first [ lia | (Z.div_mod_to_equations; lia)
        | (rewrite !signed_smallS in B by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia)
        | (match type of B with ?T => idtac "BRANCH" T end; fail 1) ].

Section GzUngetcWalkSlideSegA.
  Context {rc : runConstT}.

  Lemma gzua_sl_src : forall (Q : machine_state -> Prop) (RNG : footprint) (S T2 A6 A7 ks : Z) (m : mem)
      (ra sp gp tp t0 t1 s0 s1 a0 a1 a2 a3 a4 a5 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32),
    S = T2 + A7 -> 0 <= S -> S + 1 <= 2 ^ 47 ->
    mem_inv psegsAS m ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    u8ro psegsAS m (shadow_of S) [Z_to_bv 8 ks] -> addr_ok S ks -> rng RNG (shadow_of S) 1 ->
    (forall u4 u5 : word,
       evtF psegsAS RNG Q
         (MS (mkR ra sp gp tp t0 t1 (wz T2) s0 s1 a0 a1 a2 a3 a4 a5 (wz A6) (wz A7) (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11
                  (wz (A6 + A7)) u4 u5 t6)
             F (wz GZUA_SL_DST) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra sp gp tp t0 t1 (wz T2) s0 s1 a0 a1 a2 a3 a4 a5 (wz A6) (wz A7) (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz GZUA_SLIDE_HEAD) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q RNG S T2 A6 A7 ks m ra sp gp tp t0 t1 s0 s1 a0 a1 a2 a3 a4 a5 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
           ES S0 S47 MI RIMG SO AOK FSO K.
    unfold shadow_of in SO, FSO.
    assert (HN1 : Z.of_nat (length [Z_to_bv 8 ks]) = 1) by reflexivity.
    assert (SOR : 0 <= Z.shiftr S 3 + SHB < 2 ^ 63).
    { unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    unfold GZUA_SLIDE_HEAD, GZUA_SL_DST in *.
     
    zstep.
    first [ replace (T2 + A7) with S by lia | idtac "SRC_ADDR"; pgoal; fail 1 ].
    zstep. zstep.
    first [ ob_rdS SO | idtac "SRC_RDO"; fail 1 ].
    destruct AOK as [K0 | (KR & KM)].
    -  
      subst ks.
      first [ (zstep; zstep; zstep; if_false) | idtac "SRC_K0"; ppc; pgoal; fail 1 ].
      first [ exact (K _ _) | idtac "SRC_END0"; pgoal; fail 1 ].
    -  
      zstep. rewrite (sxb_smallS ks) by lia. zstep. zstep.
      brF_t_by BB ltac:(brtac BB). try clear BB.
      zstep. rewrite (land7_modS S) by lia. zstep.
      brF_t_by B2 ltac:(brtac B2). try clear B2.
      first [ exact (K _ _) | idtac "SRC_END1"; pgoal; fail 1 ].
  Qed.

  Lemma gzua_sl_dst : forall (Q : machine_state -> Prop) (RNG : footprint) (S D T1 A7 kd : Z) (b : byte) (m : mem)
      (ra sp gp tp t0 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 s3 s4 s5 s6 s7 s8 s9 s10 s11 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32),
    D = T1 + A7 -> 0 <= D -> D + 1 <= 2 ^ 47 -> 0 <= S -> S + 1 <= 2 ^ 47 ->
    mem_inv psegsAS m ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    u8ro psegsAS m (shadow_of D) [Z_to_bv 8 kd] -> addr_ok D kd -> rng RNG (shadow_of D) 1 ->
    rw_cells psegsAS m S [C1 b] -> rng RNG S 1 ->
    (forall u4 u5 : word,
       evtF psegsAS RNG Q
         (MS (mkR ra sp gp tp t0 (wz T1) t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 (wz A7) (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11
                  (Z_to_bv 64 (bv_unsigned b)) u4 u5 t6)
             F (wz GZUA_SL_STORE) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra sp gp tp t0 (wz T1) t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 (wz A7) (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11
               (wz (S + 1)) t4 t5 t6)
          F (wz GZUA_SL_DST) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q RNG S D T1 A7 kd b m ra sp gp tp t0 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 s3 s4 s5 s6 s7 s8 s9 s10 s11 t4 t5 t6 F fc
           ED D0 D47 S0 S47 MI RIMG SO AOK FSO CB FSB K.
    unfold shadow_of in SO, FSO.
    assert (HN1 : Z.of_nat (length [Z_to_bv 8 kd]) = 1) by reflexivity.
    assert (SOR : 0 <= Z.shiftr D 3 + SHB < 2 ^ 63).
    { unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    unfold GZUA_SL_DST, GZUA_SL_STORE in *.
     
    zstep.
    first [ replace (T1 + A7) with D by lia | idtac "DST_ADDR"; pgoal; fail 1 ].
    zstep. zstep.
    first [ ob_rdS SO | idtac "DST_RDO"; fail 1 ].
    destruct AOK as [K0 | (KR & KM)].
    -  
      subst kd.
      first [ zstep | idtac "DST_LB0"; ppc; fail 1 ].
      first [ zstep | idtac "DST_LBU0"; ppc; pgoal; fail 1 ].
      first [ (zstep; if_false) | idtac "DST_K0"; ppc; pgoal; fail 1 ].
      first [ exact (K _ _) | idtac "DST_END0"; pgoal; fail 1 ].
    -  
      zstep. rewrite (sxb_smallS kd) by lia.
      first [ zstep | idtac "DST_LBU1"; ppc; pgoal; fail 1 ].
      zstep.
      brF_t_by BB ltac:(brtac BB). try clear BB.
      zstep. rewrite (land7_modS D) by lia. zstep.
      brF_t_by B2 ltac:(brtac B2). try clear B2.
      first [ exact (K _ _) | idtac "DST_END1"; pgoal; fail 1 ].
  Qed.
End GzUngetcWalkSlideSegA.
