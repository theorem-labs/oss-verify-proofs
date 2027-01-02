(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import H_flagP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import ShadowKitA ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import A_inlrdV.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition A2_ENTRY : Z := (addr! (AddrA.f_target_run + 0xf50)).        
Definition A2_RET_STAGE : Z := (addr! (AddrA.f_target_run + 0xf8c)).    
Definition A2_U1 : Z := (addr! (AddrA.f_target_run + 0x2cd8)).          
Definition A2_J : Z := (addr! (AddrA.f_target_run + 0x2d14)).           
Definition A2_FL : Z := (addr! (AddrA.f_target_run + 0x2d50)).          
Definition A2_D : Z := (addr! (AddrA.f_target_run + 0x3f8c)).           
Definition A2_D1 : Z := (addr! (AddrA.f_target_run + 0x3f90)).          
Definition A2_RET_U : Z := (addr! (AddrA.f_target_run + 0x3fd0)).       
Definition A2_JOIN : Z := (addr! (AddrA.f_target_run + 0x3fe4)).        
Definition A2_RET_N : Z := (addr! (AddrA.f_target_run + 0x4008)).       
Definition A2_RET_REP : Z := (addr! (AddrA.f_target_run + 0x4038)).     
Definition A2_X : Z := (addr! (AddrA.f_target_run + 0x4050)).           
Definition A2_SKIP : Z := (addr! (AddrA.f_target_run + 0x4058)).        
Definition A2_EXIT : Z := (addr! (AddrA.f_target_run + 0x5660)).        
Definition A2_P514 : Z := AddrA.p_target_run__514.                      
Definition A2_P51C : Z := AddrA.p_target_run__51c.                      
Definition A2_FMT_nA : Z := AddrA.d___str__41.                          
Definition A2_STR_oA : Z := AddrA.d___str__39.                          

Section Seg.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA FB : Z).                  
  Let SB : Z := Z.shiftr FB 3 + SHB.         

  


  

  Lemma a2A_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (sin sout : Z) (b8 b12 : byte)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 x25 x27 x28 x29 x30 x31 : word),
    amem_rng FB 512 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 -> (SB + 13 <= S1 \/ S1 + 704 <= SB + 8) ->
    mem_inv psegs m -> 0 <= sin < 2 ^ 64 -> 0 <= sout < 2 ^ 64 ->
    rw_cells psegs m (S1 + 488) [C8 (wz A2_P514)] -> rw_cells psegs m (S1 + 472) [C8 (wz A2_P51C)] ->
    rw_cells psegs m AddrA.d_sc_in [C8 (wz sin)] -> rw_cells psegs m AddrA.d_sc_out [C8 (wz sout)] ->
    rw_cells psegs m (SB + 8) [C1 b8] -> rw_cells psegs m (SB + 12) [C1 b12] ->
    rng RNG (S1 + 488) 8 -> rng RNG (S1 + 472) 8 ->
    rng RNG AddrA.d_sc_in 8 -> rng RNG AddrA.d_sc_out 8 -> rng RNG (SB + 8) 1 -> rng RNG (SB + 12) 1 ->
    (forall m', munch [(SB + 8, SB + 9); (SB + 12, SB + 13)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 8) [C1 (Z_to_bv 8 0)] -> rw_cells psegs m' (SB + 12) [C1 (Z_to_bv 8 0)] ->
       (sin <> 0 -> sout <> 0 ->
          evtF psegs RNG Q (MS (mkR (wz A2_RET_STAGE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz sin) (wz 8192)
                                    (wz 2) x14 x15 x16 x17 x18 x19 x20 x21 (wz SHB) (wz SB) (wz 2) x25 (wz vA)
                                    x27 x28 x29 x30 x31)
                               F (wz AddrA.f_stage_bytes) fc None m' (seg_rom psegs)))
       /\ ((sin = 0 \/ sout = 0) -> forall y10 y11 : word,
          evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 x12 x13 x14 x15 x16 x17
                                    x18 x19 x20 x21 (wz SHB) (wz SB) (wz 2) x25 (wz vA) x27 x28 x29 x30 x31)
                               F (wz A2_SKIP) fc None m' (seg_rom psegs)))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A2_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AMB S0 S1H SEPS MI SR OR C488 C472 CI CO C8 C12 R488 R472 RI RO R8 R12 K.
    unfold A2_ENTRY, A2_RET_STAGE, A2_SKIP, A2_P514, A2_P51C in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & SB0 & SB1 & SEP).
    pose proof (eq_refl : SHB = 2147450880) as ESHB. subst SB.
    pose proof (munch_refl [(Z.shiftr FB 3 + SHB + 8, Z.shiftr FB 3 + SHB + 9);
                            (Z.shiftr FB 3 + SHB + 12, Z.shiftr FB 3 + SHB + 13)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
     
    zstep. zstep.
     
    zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec sin 0) as [SI0|SI1].
    - subst sin. first [brF_f Br; try clear Br| if_false].
       
      zstep.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
        lazymatch goal with Hm : munch _ m mc |- _ =>
          lazymatch goal with Hw : wmono _ m mc |- _ =>
            lazymatch goal with Hi : mem_inv _ mc |- _ =>
              refine (proj2 (K mc Hm Hw Hi _ _) (or_introl eq_refl) _ _); assumption
            end end end end.
    - first [brF_t Br; try clear Br| if_true].
       
      zstep. zstep. zstep.
      destruct (Z.eq_dec sout 0) as [SO0|SO1].
      + subst sout. first [brF_f Br; try clear Br| if_false].
         
        zstep.
        lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
          lazymatch goal with Hm : munch _ m mc |- _ =>
            lazymatch goal with Hw : wmono _ m mc |- _ =>
              lazymatch goal with Hi : mem_inv _ mc |- _ =>
                refine (proj2 (K mc Hm Hw Hi _ _) (or_intror eq_refl) _ _); assumption
              end end end end.
      + first [brF_t Br; try clear Br| if_true].
         
        zstep. zstep. zstep. zstep.
        lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
          lazymatch goal with Hm : munch _ m mc |- _ =>
            lazymatch goal with Hw : wmono _ m mc |- _ =>
              lazymatch goal with Hi : mem_inv _ mc |- _ =>
                refine (proj1 (K mc Hm Hw Hi _ _) SI1 SO1); assumption
              end end end end.
  Qed.

  

  Lemma a2A_b : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte) (nw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) ->
    rw_cells psegs m (S1 + 72) [C8 (wz (FB + 96))] -> rng RNG (S1 + 72) 8 ->
    (forall (m' : mem) (y10 y13 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       rw_cells psegs m' (S1 + 72) [C8 (wz (FB + 96))] ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 (wz (mv_frame_end v)) (wz (u8_val v P)) y13
                                 x14 (wz (FB + 96)) x16 x17
                                 nw x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A2_U1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) nw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A2_RET_STAGE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS S0 S1H VFR C72 R72 K.
    unfold A2_RET_STAGE, A2_U1 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0xf8c))) by (cbn; lia).
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
     
    zstep. zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_t BB. try clear BB.
      rd_hitS v P. rd_rwS v P K.
       
      zstep.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
         
        zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| eassumption| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| eassumption| exact MU| exact WM].
    -  
      brF_f BB. try clear BB. zstep. zstep. zstep.
      rd_missS v P. rd_rwS v P K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| eassumption| exact MU| exact WM].
  Qed.

  

  Lemma a2A_c : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y13 y14 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (u8_val v P * 256)) (wz (mv_frame_end v)) x12 y13
                                 y14 x15 x16 x17
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A2_J) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz (mv_frame_end v)) x12 x13
                              x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A2_U1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A2_U1, A2_J in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
     
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f BB. try clear BB.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
         
        zstep. zstep. zstep.
        rewrite ?Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
        rewrite ?(Z.mod_small (bv_unsigned b * 256) 18446744073709551616) by lia.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep. zstep.
        rewrite ?Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
        rewrite ?(Z.mod_small (bv_unsigned b * 256) 18446744073709551616) by lia.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    -  
      brF_t BB. try clear BB. zstep.
      rd_missS v P. rd_rwS v P K. change (0 * 256) with 0 in K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  

  Lemma a2A_j : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (hi lo : Z) (nw : word)
      (j64 j96 : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x11 x13 x14 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= hi < 256 -> 0 <= lo < 256 -> mem_inv psegs m -> amem_rng FB 512 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 104) [C8 (wz (FB + 64))] ->
    rw_cells psegs m (FB + 64) [CB 8 j64] -> rw_cells psegs m (FB + 96) [CB 8 j96] ->
    rng RNG (S1 + 104) 8 -> rng RNG (FB + 64) 8 -> rng RNG (FB + 96) 8 ->
    (forall (m' : mem) (y10 y12 y13 : word),
       munch [(FB + 64, FB + 72); (FB + 96, FB + 104)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (FB + 64) [C8 (wz ((hi * 256 + lo) mod 16385))] -> rw_cells psegs m' (FB + 96) [C8 nw] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 x11 y12 y13
                                 x14 (wz (FB + 96)) x16 x17
                                 nw x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz A2_FL) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (hi * 256)) x11 (wz lo) x13
                              x14 (wz (FB + 96)) x16 x17
                              nw x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A2_J) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros HR LR MI AMB S0 S1H C104 C64 C96 R104 R64 R96 K. unfold A2_J, A2_FL in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & _).
    pose proof (munch_refl [(FB + 64, FB + 72); (FB + 96, FB + 104)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
     
    zstep. rewrite (lor_shl8S hi lo) by lia.
    remember (hi * 256 + lo) as u eqn:EU.
    assert (UR : 0 <= u < 2 ^ 16) by lia.
     
    do 11 zstep.
     
    lazymatch goal with |- context [Z_to_bv 64 (Z.land ?e 65535)] =>
      let g := eval pattern u in (Z.land e 65535) in
      lazymatch g with ?h u =>
        assert (HM : h u = u mod 16385);
        [ cbv beta; clear - UR;
          rewrite (Z.shiftl_mul_pow2 u 48) by lia;
          rewrite (Z.mod_small (u * 2 ^ 48)) by lia;
          replace (u * 2 ^ 48 * 4294770688) with (u * 65533 * 2 ^ 64) by lia;
          rewrite (Z.shiftr_div_pow2 _ 64) by lia; rewrite Z.div_mul by lia;
          rewrite (Z.mod_small (u * 65533)) by lia;
          rewrite (Z.shiftr_div_pow2 _ 30) by lia;
          replace (u * 65533 / 2 ^ 30) with (u / 16385)
            by (apply Z.div_unique with (r := u * 65533 - 2 ^ 30 * (u / 16385)); [left; Z.div_mod_to_equations; lia | lia]);
          pose proof (Z_div_mod_eq_full u 16385) as DM;
          pose proof (Z.mod_pos_bound u 16385 ltac:(lia)) as MB;
          revert DM MB; generalize (u / 16385) (u mod 16385); intros k r DM MB;
          assert (KC : k = 0 \/ k = 1 \/ k = 2 \/ k = 3) by lia;
          destruct KC as [-> | [-> | [-> | ->]]];
          [ replace (Z.lor (Z.shiftl 0 14 mod 18446744073709551616) 0) with 0 by reflexivity
          | replace (Z.lor (Z.shiftl 1 14 mod 18446744073709551616) 1) with 16385 by reflexivity
          | replace (Z.lor (Z.shiftl 2 14 mod 18446744073709551616) 2) with 32770 by reflexivity
          | replace (Z.lor (Z.shiftl 3 14 mod 18446744073709551616) 3) with 49155 by reflexivity ];
          (rewrite Z.mod_small by lia; change 65535 with (Z.ones 16); rewrite Z.land_ones by lia;
           rewrite Z.mod_small by lia; lia)
        | cbv beta in HM; rewrite HM; clear HM ]
      end
    end.
     
    zstep. zstep. zstep.
    subst u. eapply K; eassumption.
  Qed.

  

  Lemma a2A_f : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    flag_ok v ->
    (forall (m' : mem) (y10 y11 y12 : word),
       VAT psegs m' vA (flag_fill_vmc v P) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24); (vA + 576, vA + 584)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 y12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A2_D) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz (mv_frame_end v)) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A2_FL) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS FOK K. unfold A2_FL, A2_D in *.
    rd_preS vA v. destruct FOK as [Rb Rn].
    pose proof (munch_refl [(vA + 16, vA + 24); (vA + 576, vA + 584)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
     
    zstep. rewrite (sx32_small (mv_nbits v)) by lia. zstep.
    unfold flag_fill_vmc in K.
    destruct (Z.eqb_spec (mv_nbits v) 0) as [NZ0|NNZ].
    - brF_t K1. clear K1.
       
      zstep. zstep.
      destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
      + brF_t K2. clear K2.
        rd_hitS v P. rd_rwS v P K.
        destruct (Z.eqb_spec ks 0) as [K0|KN].
        * subst ks. zstep. brF_t0 G4.
           
          zstep. zstep. zstep. zstep. zstep.
          eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
        * rd_slowS v ks.
          zstep. zstep. zstep. zstep. zstep.
          eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      +  
        brF_f K2. clear K2. zstep. zstep. zstep. zstep. zstep.
        rd_missS v P. rd_rwS v P K.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    -  
      brF_f K1. clear K1. zstep.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  

  Lemma a2A_d0 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (j8 : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    mem_inv psegs m -> rw_cells psegs m (S1 + 424) [CB 8 j8] -> rng RNG (S1 + 424) 8 ->
    (forall m', munch [(S1 + 424, S1 + 432)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (S1 + 424) [C8 x20] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz A2_D1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A2_D) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 S1H MI CS RS K. unfold A2_D, A2_D1 in *.
    pose proof (munch_refl [(S1 + 424, S1 + 432)] m) as MU. pose proof (wmono_refl psegs m) as WM.
     
    zstep.
    eapply K; eassumption.
  Qed.

  

  Lemma a2A_d1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (w : vmc) (sin sout : Z) (nw : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA w -> mem_inv psegs m -> 0 <= mv_bits w < 256 -> 1 <= mv_nbits w <= 8 ->
    amem_rng vA VSIZE -> rng RNG vA VSIZE ->
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) ->
    rw_cells psegs m (S1 + 472) [C8 (wz A2_P51C)] -> rw_cells psegs m (S1 + 488) [C8 (wz A2_P514)] ->
    rw_cells psegs m AddrA.d_sc_out [C8 (wz sout)] -> rw_cells psegs m AddrA.d_sc_in [C8 (wz sin)] ->
    rw_cells psegs m (S1 + 104) [C8 (wz (FB + 64))] ->
    rng RNG (S1 + 472) 8 -> rng RNG (S1 + 488) 8 ->
    rng RNG AddrA.d_sc_out 8 -> rng RNG AddrA.d_sc_in 8 -> rng RNG (S1 + 104) 8 ->
    (Z.land (mv_bits w) 1 = 0 -> forall (m' : mem),
       VAT psegs m' vA (flag_take_vmc w) -> mem_inv psegs m' ->
       munch [(vA + 576, vA + 584)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR (wz A2_RET_U) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz sout) (wz (FB + 64)) (wz sin) nw
                                 x14 (wz (FB + 96)) x16 x17
                                 nw x19 (wz 0) (wz (FB + 96)) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_uncompress) fc None m' (seg_rom psegs))) ->
    (Z.land (mv_bits w) 1 = 1 -> forall (m' : mem),
       VAT psegs m' vA (flag_take_vmc w) -> mem_inv psegs m' ->
       munch [(vA + 576, vA + 584)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR (wz A2_JOIN) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz sout) (wz (FB + 64)) (wz sin)
                                 (wz (FB + 96))
                                 x14 (wz (FB + 96)) x16 x17
                                 nw x19 (wz 1) (wz (FB + 96)) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_uncompress2) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13
                              x14 (wz (FB + 96)) x16 x17
                              nw x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A2_D1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31.
    intros V MI BR NR RV FV S0 S1H VFR C472 C488 CO CI C104 R472 R488 RO RI R104 K0 K2.
    unfold A2_D1, A2_RET_U, A2_JOIN, A2_P514, A2_P51C, flag_take_vmc, VSIZE in *.
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (TR : 0 <= Z.land (mv_bits w) 1 < 2)
      by (pose proof (Z.land_ones (mv_bits w) 1 ltac:(lia)) as E; change (Z.ones 1) with 1 in E;
          change (2 ^ 1) with 2 in E; rewrite E; apply Z.mod_pos_bound; lia).
    pose proof (munch_refl [(vA + 576, vA + 584)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    vat_open V.
     
    zstep. rewrite (sx32_small (mv_nbits w)) by lia.
    zstep. rewrite (sx32_small (mv_bits w)) by lia.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite ?(srliw1_small (mv_bits w)) by lia.
     
    zstep. zstep. zstep.
    replace (mv_nbits w - 1) with (mv_nbits w + -1) in K0, K2 by lia.
    destruct (Z.eq_dec (Z.land (mv_bits w) 1) 0) as [T0|T1].
    - try rewrite T0 in *. first [brF_f Br; try clear Br| if_false].
       
      zstep. zstep. zstep. zstep.
      eapply K0; [reflexivity| vat_close; exact V| exact MI| exact MU| exact WM].
    - assert (T1' : Z.land (mv_bits w) 1 = 1) by lia.
      try rewrite T1' in *. first [brF_t Br; try clear Br| if_true].
       
      zstep. zstep. zstep. zstep.
      eapply K2; [reflexivity| vat_close; exact V| exact MI| exact MU| exact WM].
  Qed.

   
  Lemma a2A_r0 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A2_JOIN) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (ret_pc (wz A2_RET_U)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A2_RET_U, A2_JOIN in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x3fd0))) by (cbn; lia).
    zstep. exact K.
  Qed.

  

  Lemma a2A_join : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (rcw uw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    amem_rng FB 512 ->
    rw_cells psegs m (FB + 96) [C8 uw] -> rng RNG (FB + 96) 8 ->
    evtF psegs RNG Q (MS (mkR (wz A2_RET_N) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A2_FMT_nA) x20 x18
                              uw rcw x16 x17
                              x18 rcw x20 (wz (FB + 96)) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rcw x11 x12 x13
                              x14 x15 x16 x17
                              x18 x19 x20 (wz (FB + 96)) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A2_JOIN) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AMB C96 R96 K. unfold A2_JOIN, A2_RET_N, A2_FMT_nA in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & _).
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

  

  Lemma a2A_n : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (rcv dl sout : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    -2^31 <= rcv < 2^31 -> 0 <= dl < 2 ^ 64 -> amem_rng FB 512 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 104) [C8 (wz (FB + 64))] -> rw_cells psegs m (FB + 64) [C8 (wz dl)] ->
    rw_cells psegs m (S1 + 472) [C8 (wz A2_P51C)] -> rw_cells psegs m AddrA.d_sc_out [C8 (wz sout)] ->
    rng RNG (S1 + 104) 8 -> rng RNG (FB + 64) 8 -> rng RNG (S1 + 472) 8 -> rng RNG AddrA.d_sc_out 8 ->
    ((rcv <> 0 \/ 16384 < dl) -> forall y10 y14 : word,
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 x11 x12 x13
                                 y14 x15 x16 x17
                                 x18 (wz rcv) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A2_X) fc None m (seg_rom psegs))) ->
    (rcv = 0 -> dl <= 16384 ->
       evtF psegs RNG Q (MS (mkR (wz A2_RET_REP) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A2_STR_oA) (wz 0)
                                 (wz sout)
                                 (wz dl) x15 x16 x17
                                 (wz A2_P51C) (wz 0) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_dsl_report) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13
                              x14 x15 x16 x17
                              x18 (wz rcv) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A2_RET_N)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RR DR AMB S0 S1H C104 C64 C472 CO R104 R64 R472 RO KF KR.
    unfold A2_RET_N, A2_X, A2_RET_REP, A2_STR_oA, A2_P51C in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & _).
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x4008))) by (cbn; lia).
     
    zstep.
    destruct (Z.eq_dec rcv 0) as [R0|R1].
    - subst rcv. first [brF_f G0; try clear G0| if_false].
       
      zstep. zstep. zstep. zstep.
      destruct (Z.ltb_spec 16384 dl) as [GT|LE].
      + first [brF_t G1; try clear G1| if_true]. exact (KF (or_intror GT) _ _).
      + first [brF_f G1; try clear G1| if_false].
         
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact (KR eq_refl LE).
    - first [brF_t G0; try clear G0| if_true]. exact (KF (or_introl R1) _ _).
  Qed.

  

  Lemma a2A_r : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (dl sout : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    amem_rng FB 512 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 104) [C8 (wz (FB + 64))] -> rw_cells psegs m (FB + 64) [C8 (wz dl)] ->
    rw_cells psegs m AddrA.d_sc_out [C8 (wz sout)] ->
    rng RNG (S1 + 104) 8 -> rng RNG (FB + 64) 8 -> rng RNG AddrA.d_sc_out 8 ->
    evtF psegs RNG Q (MS (mkR (wz A2_X) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz 1) (wz sout) (wz dl)
                              x14 x15 x16 x17
                              (wz A2_P51C) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_keep) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13
                              x14 x15 x16 x17
                              (wz A2_P51C) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A2_RET_REP)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AMB S0 S1H C104 C64 CO R104 R64 RO K.
    unfold A2_RET_REP, A2_X, A2_P51C in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & _).
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x4038))) by (cbn; lia).
    zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

  

  Lemma a2A_skip : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (b8 b12 : byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    amem_rng FB 512 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 8) [C1 b8] -> rw_cells psegs m (SB + 12) [C1 b12] ->
    rng RNG (SB + 8) 1 -> rng RNG (SB + 12) 1 ->
    (forall m', munch [(SB + 8, SB + 9); (SB + 12, SB + 13)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 8) [C1 (Z_to_bv 8 (-8))] -> rw_cells psegs m' (SB + 12) [C1 (Z_to_bv 8 (-8))] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (-8)) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 (wz SB) x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz A2_EXIT) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A2_SKIP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AMB MI CS8 CS12 R8 R12 K. unfold A2_SKIP, A2_EXIT in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & SB0 & SB1 & SEP).
    pose proof (eq_refl : SHB = 2147450880) as ESHB. subst SB.
    pose proof (munch_refl [(Z.shiftr FB 3 + SHB + 8, Z.shiftr FB 3 + SHB + 9);
                            (Z.shiftr FB 3 + SHB + 12, Z.shiftr FB 3 + SHB + 13)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
     
    zstep. zstep. first [rewrite le1_Z; mem_after_store| idtac]. zstep. first [rewrite le1_Z; mem_after_store| idtac].
    zstep. eapply K; eassumption.
  Qed.

  

  Lemma a2A_x : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (r : Z) (w424 : word) (b8 b12 : byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 -> amem_rng FB 512 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 -> mem_inv psegs m ->
    rw_cells psegs m (S1 + 424) [C8 w424] -> rng RNG (S1 + 424) 8 ->
    rw_cells psegs m (SB + 8) [C1 b8] -> rw_cells psegs m (SB + 12) [C1 b12] ->
    rng RNG (SB + 8) 1 -> rng RNG (SB + 12) 1 ->
    (forall m', munch [(SB + 8, SB + 9); (SB + 12, SB + 13)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 8) [C1 (Z_to_bv 8 (-8))] -> rw_cells psegs m' (SB + 12) [C1 (Z_to_bv 8 (-8))] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (-8)) x11 x12 x13 x14 x15 x16 x17
                                 x18 (wz r) w424 x21 x22 (wz SB) (wz (if r =? 0 then 0 else 1)) x25 x26 x27
                                 x28 x29 x30 x31)
                            F (wz A2_EXIT) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz r) x20 x21 x22 (wz SB) x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A2_X) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RR AMB S0 S1H MI C424 R424 CS8 CS12 R8 R12 K. unfold A2_X in *.
     
    zstep.
    destruct (Z.eq_dec r 0) as [R0|R1].
    - subst r. cbn [Z.eqb] in K.
       
      zstep.
      eapply (a2A_skip Q RNG m b8 b12); [exact AMB| exact MI| exact CS8| exact CS12| exact R8| exact R12|].
      intros m' MU WM MI' C8' C12'. exact (K m' MU WM MI' C8' C12').
    - rewrite (snez_int_nzA r) by lia. rewrite (proj2 (Z.eqb_neq r 0) R1) in K.
      zstep.
      eapply (a2A_skip Q RNG m b8 b12); [exact AMB| exact MI| exact CS8| exact CS12| exact R8| exact R12|].
      intros m' MU WM MI' C8' C12'. exact (K m' MU WM MI' C8' C12').
  Qed.
End Seg.
