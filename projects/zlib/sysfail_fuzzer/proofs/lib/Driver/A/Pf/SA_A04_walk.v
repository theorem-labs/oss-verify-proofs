(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA ASegKitA A_flag A_wdsegA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition SA4_ENTRY : Z := (addr! (AddrAS.f_dsl_step + 0xf5c)).
Definition SA4_RET_WD : Z := (addr! (AddrAS.f_dsl_step + 0xf6c)).       
Definition SA4_R2 : Z := (addr! (AddrAS.f_dsl_step + 0x3098)).          
Definition SA4_L : Z := (addr! (AddrAS.f_dsl_step + 0x3308)).           
Definition SA4_SO : Z := (addr! (AddrAS.f_dsl_step + 0x3330)).          
Definition SA4_HS : Z := (addr! (AddrAS.f_dsl_step + 0x3340)).          
Definition SA4_LOOP : Z := (addr! (AddrAS.f_dsl_step + 0x3354)).        
Definition SA4_NEXT : Z := (addr! (AddrAS.f_dsl_step + 0x3398)).        
Definition SA4_FOUND : Z := (addr! (AddrAS.f_dsl_step + 0x43b8)).       
Definition SA4_NF : Z := (addr! (AddrAS.f_dsl_step + 0x43d4)).          
Definition SA4_RET_U16 : Z := (addr! (AddrAS.f_dsl_step + 0x443c)).     
Definition SA4_RET_PAR : Z := (addr! (AddrAS.f_dsl_step + 0x44a0)).     
Definition SA4_RET_PEND : Z := (addr! (AddrAS.f_dsl_step + 0x44b4)).    
Definition SA4_RET_NOTE : Z := (addr! (AddrAS.f_dsl_step + 0x44d8)).    
Definition SA4_MSG : Z := (addr! (AddrAS.f_dsl_step + 0x4514)).         
Definition SA4_RET_MSG : Z := (addr! (AddrAS.f_dsl_step + 0x4520)).     
Definition SA4_P : Z := (addr! (AddrAS.f_dsl_step + 0x454c)).           
Definition SA4_FMT : Z := AddrAS.d___str__45.       
Definition SA4_RFMT : Z := AddrAS.d___str__40.      
Definition SA4_SCOUT : Z := AddrAS.d_sc_out.        

Lemma sa4_entry_arm : SA4_ENTRY = SA_ARM_ENTRY 4.
Proof. vm_compute. reflexivity. Qed.

Section SA4Walk.
  Context {rc : runConstT}.

   
  Lemma sa4_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 vA : Z) (w0 : word) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 224 <= 2 ^ 47 -> mem_inv psegsAS m -> rw_cells psegsAS m (S1 + 112) [C8 w0] -> rng RNG (S1 + 112) 8 ->
    (forall m', munch [(S1 + 112, S1 + 120)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (S1 + 112) [C8 (wz 0)] ->
       evtF psegsAS RNG Q (MS (mkR (wz SA4_RET_WD) x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz (S1 + 112)) x12 x13 x14 x15
                                 x16 x17 x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_want_def) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA4_ENTRY) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 S1H MI C112 R112 K. unfold SA4_ENTRY, SA4_RET_WD in *.
    pose proof (munch_refl [(S1 + 112, S1 + 120)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
     
    zstep. zstep. zstep. zstep.
    first [eapply K; eassumption | idtac "S0GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  

  Lemma sa4_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA : Z) (v : vmc) (P : list byte) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    VAT psegsAS m vA v -> u8ro psegsAS m (mv_prog v) P -> mem_inv psegsAS m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz0 psegsAS m vA VSIZE -> shz psegsAS m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y10 y14 y15 : word),
       VAT psegsAS m' vA (set_pc v (u8_pc v)) -> u8ro psegsAS m' (mv_prog v) P -> mem_inv psegsAS m' ->
       shz0 psegsAS m' vA VSIZE -> shz psegsAS m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegsAS m m' ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 (wz (vA + 16)) (wz (Z.shiftr vA 3 + SHB + 2))
                                 (wz (mv_frame_end v)) y14 y15 x16 x17
                                 x18 x19 (wz vA) x21 x10 (wz (u8_val v P mod 11 - 1)) x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                            FR (wz SA4_R2) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                         FR (wz SA4_RET_WD) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZV SZP RV RP FV FVS FP FPS K. unfold SA4_RET_WD, SA4_R2 in *.
    u8_prelude vA v PRE SZV SZP RV RP FVS FPS.
     
    zstep. zstep. zstep. vsh vA 16 SV ESV. shz_rd SZV' 2. zstep. zstep. brlit.
     
    zstep. zstep. zstep. zstep. vsh vA 32 SV ESV. shz_rd SZV' 4. zstep. zstep. brlit.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    vat_open V.
     
    zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_t K2. clear K2.
      assert (EPC1 : u8_pc v = mv_pc v + 1)
        by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
       
      zstep. zstep. replace (Z.shiftr vA 3 + SHB) with SV by (unfold id in ESV; lia).
      shz_rd SZV' 0. fix0. zstep. zstep. brlit. zstep. zstep. brlit.
       
      zstep. zstep. zstep. zstep. zstep. zstep.
      u8_opnd v r LAST EPB SZU NB NBR SPB.
       
      zstep.
      assert (EU : u8_val v P = zbyte_at P (mv_pc v))
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
      rewrite EU, EPC1 in K.
      destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB1 & ZB).
      pose proof (u8ro_read psegsAS _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RB.
      pose proof (bv_unsigned_in_range 8 b) as BR. unfold bv_modulus in BR. change (2 ^ Z.of_N 8) with 256 in BR.
      rewrite ZB in K. unfold id in ESV. subst SV.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brlit.
         
        do 8 zstep. do 7 zstep.
        first [modk_fixS b BR 11 | idtac "S1MOD"; match goal with |- ?G => idtac G end; fail 1].
        first [u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU
              | idtac "S1HIT"; match goal with |- ?G => idtac G end; fail 1].
      + assert (KR : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia).
        rewrite (sxb_small ks) by lia.
         
        zstep. brF_f K3. clear K3.
        zstep. zstep. zstep.
        rewrite (lts_land7 (mv_prog v + mv_pc v) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia).
        brlit. zstep.
        do 8 zstep. do 7 zstep.
        first [modk_fixS b BR 11 | idtac "S1MODS"; match goal with |- ?G => idtac G end; fail 1].
        first [u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU
              | idtac "S1SLOW"; match goal with |- ?G => idtac G end; fail 1].
    - brF_f K2. clear K2.
       
      zstep. zstep.
      assert (EU : u8_val v P = 0)
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
      assert (EPC : set_pc v (u8_pc v) = v).
      { unfold u8_pc. replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia).
        destruct v; reflexivity. }
      rewrite EU, EPC in K. change (0 mod 11 - 1) with (-1) in K.
      unfold id in ESV. subst SV.
      first [u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU
            | idtac "S1MISS"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  

  Lemma sa4_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA : Z) (v : vmc) (P : list byte) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    VAT psegsAS m vA v -> u8ro psegsAS m (mv_prog v) P -> mem_inv psegsAS m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz0 psegsAS m vA VSIZE -> shz psegsAS m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y10 y11 y12 y13 : word),
       VAT psegsAS m' vA (set_pc v (u8_pc v)) -> u8ro psegsAS m' (mv_prog v) P -> mem_inv psegsAS m' ->
       shz0 psegsAS m' vA VSIZE -> shz psegsAS m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegsAS m m' ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 (wz (u8_val v P mod 5)) x8 x9 y10 y11 y12 y13 x14 x15 x16 x17
                                 x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                            FR (wz SA4_L) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz (vA + 16)) (wz (Z.shiftr vA 3 + SHB + 2))
                              (wz (mv_frame_end v)) x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                         FR (wz SA4_R2) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZV SZP RV RP FV FVS FP FPS K. unfold SA4_R2, SA4_L in *.
    u8_prelude vA v PRE SZV SZP RV RP FVS FPS.
     
    shz_rd SZV' 2. zstep. zstep. brlit.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    vat_open V.
     
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
      assert (EPC1 : u8_pc v = mv_pc v + 1)
        by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
       
      zstep. zstep. replace (Z.shiftr vA 3 + SHB) with SV by (unfold id in ESV; lia).
      shz_rd SZV' 0. fix0. zstep. zstep. brlit. zstep. zstep. brlit.
       
      zstep. zstep. zstep. zstep. zstep. zstep.
      u8_opnd v r LAST EPB SZU NB NBR SPB.
       
      zstep.
      assert (EU : u8_val v P = zbyte_at P (mv_pc v))
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
      rewrite EU, EPC1 in K.
      destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB1 & ZB).
      pose proof (u8ro_read psegsAS _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RB.
      pose proof (bv_unsigned_in_range 8 b) as BR. unfold bv_modulus in BR. change (2 ^ Z.of_N 8) with 256 in BR.
      rewrite ZB in K. unfold id in ESV. subst SV.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brlit.
         
        do 9 zstep.
        first [modk_fixS b BR 5 | idtac "S2MOD"; match goal with |- ?G => idtac G end; fail 1].
        first [u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU
              | idtac "S2HIT"; match goal with |- ?G => idtac G end; fail 1].
      + assert (KR : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia).
        rewrite (sxb_small ks) by lia.
         
        zstep. brF_f K3. clear K3.
        zstep. zstep. zstep.
        rewrite (lts_land7 (mv_prog v + mv_pc v) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia).
        brlit. zstep.
        do 9 zstep.
        first [modk_fixS b BR 5 | idtac "S2MODS"; match goal with |- ?G => idtac G end; fail 1].
        first [u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU
              | idtac "S2SLOW"; match goal with |- ?G => idtac G end; fail 1].
    - brF_t K2. clear K2.
       
      zstep.
      assert (EU : u8_val v P = 0)
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
      assert (EPC : set_pc v (u8_pc v) = v).
      { unfold u8_pc. replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia).
        destruct v; reflexivity. }
      rewrite EU, EPC in K. change (0 mod 5) with 0 in K.
      unfold id in ESV. subst SV.
      first [u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU
            | idtac "S2MISS"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  

  Lemma sa4_s3 : forall (Q : machine_state -> Prop) (RNG : footprint) (FB SFB pv : Z) (b52 b54 : bv 8) (j416 j432 : word)
      (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= FB -> FB + 864 <= 2 ^ 47 -> FB mod 8 = 0 -> 0 <= SFB -> SFB + 108 <= 2 ^ 47 ->
    (SFB + 108 <= FB \/ FB + 864 <= SFB) -> 0 <= pv < 2 ^ 64 -> mem_inv psegsAS m ->
    rw_cells psegsAS m (SFB + 52) [C1 b52] -> rw_cells psegsAS m (SFB + 54) [C1 b54] ->
    rw_cells psegsAS m (FB + 416) [C4 j416] -> rw_cells psegsAS m (FB + 432) [C4 j432] ->
    rng RNG (SFB + 52) 1 -> rng RNG (SFB + 54) 1 -> rng RNG (FB + 416) 4 -> rng RNG (FB + 432) 4 ->
    (forall m', munch [(SFB + 52, SFB + 53); (FB + 416, FB + 420); (SFB + 54, SFB + 55); (FB + 432, FB + 436)] m m' ->
       wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (SFB + 52) [C1 (Z_to_bv 8 4)] -> rw_cells psegsAS m' (SFB + 54) [C1 (Z_to_bv 8 4)] ->
       rw_cells psegsAS m' (FB + 416) [C4 (wz 0)] -> rw_cells psegsAS m' (FB + 432) [C4 (wz 0)] ->
       pv = 0 ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 4) x11 x12 x13 x14 x15 x16 x17
                                 (wz FB) (wz SFB) x20 (wz 2) (wz pv) x23 (wz (FB + 432)) x25 (wz (FB + 416)) x27 x28 x29
                                 x30 x31)
                            FR (wz SA4_P) fc None m' (seg_rom psegsAS))) ->
    (forall m', munch [(SFB + 52, SFB + 53); (FB + 416, FB + 420); (SFB + 54, SFB + 55); (FB + 432, FB + 436)] m m' ->
       wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (SFB + 52) [C1 (Z_to_bv 8 4)] -> rw_cells psegsAS m' (SFB + 54) [C1 (Z_to_bv 8 4)] ->
       rw_cells psegsAS m' (FB + 416) [C4 (wz 0)] -> rw_cells psegsAS m' (FB + 432) [C4 (wz 0)] ->
       pv <> 0 ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 4) x11 x12 x13 x14 x15 x16 x17
                                 (wz FB) (wz SFB) x20 (wz 2) (wz pv) x23 (wz (FB + 432)) x25 (wz (FB + 416)) x27 x28 x29
                                 x30 x31)
                            FR (wz SA4_SO) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              (wz FB) (wz SFB) x20 x21 (wz pv) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA4_L) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros F0 F1 F8 S0 S1 SEP PVR MI C52 C54 C416 C432 R52 R54 R416 R432 KP KL.
    unfold SA4_L, SA4_P, SA4_SO in *.
    pose proof (munch_refl [(SFB + 52, SFB + 53); (FB + 416, FB + 420); (SFB + 54, SFB + 55); (FB + 432, FB + 436)] m)
      as MU.
    pose proof (wmono_refl psegsAS m) as WM.
    

    do 9 zstep.
    destruct (Z.eq_dec pv 0) as [P0|P1].
    -  
      subst pv. brF_f G0. try clear G0. zstep.
      first [eapply KP; [eassumption| eassumption| eassumption| eassumption| eassumption| eassumption| eassumption|
                         reflexivity]
            | idtac "S3NULL"; match goal with |- ?G => idtac G end; fail 1].
    - brF_t G0. try clear G0.
      first [eapply KL; [eassumption| eassumption| eassumption| eassumption| eassumption| eassumption| eassumption|
                         exact P1]
            | idtac "S3GO"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa4_s4 : forall (Q : machine_state -> Prop) (RNG : footprint) (so : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
       x31 : word),
    mem_inv psegsAS m -> 0 <= so < 2 ^ 64 -> rw_cells psegsAS m SA4_SCOUT [C8 (wz so)] -> rng RNG SA4_SCOUT 8 ->
    (so = 0 ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 (wz (SA4_SCOUT + 124)) x7 x8 x9 x10 (wz so) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA4_P) fc None m (seg_rom psegsAS))) ->
    (so <> 0 ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 (wz (SA4_SCOUT + 124)) x7 x8 x9 x10 (wz so) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA4_HS) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA4_SO) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros MI SOR SOC RSO K0 K1. unfold SA4_SO, SA4_P, SA4_HS, SA4_SCOUT in *.
     
    zstep. zstep. zstep.
    destruct (Z.eq_dec so 0) as [SZ|SNZ].
    - subst so. brF_f B0. try clear B0.   zstep.
      first [exact (K0 eq_refl) | idtac "S4NULL"; match goal with |- ?G => idtac G end; fail 1].
    - brF_t B0. try clear B0.
      first [exact (K1 SNZ) | idtac "S4GO"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa4_s8 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
       x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA4_RET_PEND) x2 x3 x4 x5 x6 x7 x8 x9 x22 x26 x24 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x10 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_deflatePending) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA4_RET_PAR) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA4_RET_PAR, SA4_RET_PEND in *.
     
    do 5 zstep.
    first [exact K | idtac "S8GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  

  Lemma sa4_s9 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA FB pend bits : Z) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    0 <= FB -> FB + 864 <= 2 ^ 47 -> FB mod 8 = 0 -> mem_inv psegsAS m -> 0 <= pend < 2 ^ 32 -> - 2 ^ 31 <= bits < 2 ^ 31 ->
    rw_cells psegsAS m (FB + 416) [C4 (wz pend)] -> rw_cells psegsAS m (FB + 432) [C4 (wz bits)] ->
    rng RNG (FB + 416) 4 -> rng RNG (FB + 432) 4 ->
    evtF psegsAS RNG Q (MS (mkR (wz SA4_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz SA4_FMT) x23 x27 x25
                              (sx32 (wz pend)) (wz bits) x17
                              x18 x19 (wz vA) x21 x22 x23 (wz (FB + 432)) x25 (wz (FB + 416)) x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 (wz (FB + 432)) x25 (wz (FB + 416)) x27 x28 x29 x30 x31)
                         FR (wz SA4_RET_PEND) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros F0 F1 F8 MI PR BR C416 C432 R416 R432 K.
    unfold SA4_RET_PEND, SA4_RET_NOTE, SA4_FMT in *.
    

    do 9 zstep.
    first [rewrite (sx32_small bits) by lia | idtac].
    first [exact K | idtac "S9GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa4_s11 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
       x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA4_RET_MSG) x2 x3 x4 x5 x6 x7 x8 x9 x20 x22 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_note_msg) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA4_MSG) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA4_MSG, SA4_RET_MSG in *.
     
    do 3 zstep.
    first [exact K | idtac "S11GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa4_p : forall (Q : machine_state -> Prop) (RNG : footprint) (SFB : Z) (b52 b54 : bv 8) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SFB -> SFB + 108 <= 2 ^ 47 -> mem_inv psegsAS m ->
    rw_cells psegsAS m (SFB + 52) [C1 b52] -> rw_cells psegsAS m (SFB + 54) [C1 b54] ->
    rng RNG (SFB + 52) 1 -> rng RNG (SFB + 54) 1 ->
    (forall (m' : mem) (y10 : word), munch [(SFB + 52, SFB + 53); (SFB + 54, SFB + 55)] m m' -> wmono psegsAS m m' ->
       mem_inv psegsAS m' ->
       rw_cells psegsAS m' (SFB + 52) [C1 (Z_to_bv 8 (-8))] -> rw_cells psegsAS m' (SFB + 54) [C1 (Z_to_bv 8 (-8))] ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 x11 x12 x13 x14 x15 x16 x17
                                 x18 (wz SFB) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA_DEPI) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz SFB) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA4_P) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 S1 MI C52 C54 R52 R54 K. unfold SA4_P, SA_DEPI in *.
    pose proof (munch_refl [(SFB + 52, SFB + 53); (SFB + 54, SFB + 55)] m) as MU.
    pose proof (wmono_refl psegsAS m) as WM.
     
    zstep.
     
    replace (wz (-8)) with (wz 18446744073709551608) by (apply bv_eq; reflexivity).
     
    do 3 zstep.
    assert (E8a : Z_to_bv 8 18446744073709551608 = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity).
    assert (E8b : Z_to_bv 8 248 = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity).
    repeat match goal with H : rw_cells psegsAS _ _ [C1 (Z_to_bv 8 18446744073709551608)] |- _ => rewrite E8a in H end.
    repeat match goal with H : rw_cells psegsAS _ _ [C1 (Z_to_bv 8 248)] |- _ => rewrite E8b in H end.
    first [eapply K; eassumption
          | idtac "PGOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.
End SA4Walk.
