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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A09_walk.      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA ASegKitA A_flag A_wdsegA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A13_walk.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition SA9_ENTRY : Z := (addr! (AddrAS.f_dsl_step + 0x1158)).
Definition SA9_RET_WD : Z := (addr! (AddrAS.f_dsl_step + 0x1168)).       
Definition SA9_RET_U16 : Z := (addr! (AddrAS.f_dsl_step + 0x316c)).      
Definition SA9_NTEST : Z := (addr! (AddrAS.f_dsl_step + 0x3188)).        
Definition SA9_RET_PEND : Z := (addr! (AddrAS.f_dsl_step + 0x31a0)).     
Definition SA9_RET_RESET : Z := (addr! (AddrAS.f_dsl_step + 0x31c0)).    
Definition SA9_HS_LOOP : Z := (addr! (AddrAS.f_dsl_step + 0x31dc)).      
Definition SA9_HS_NEXT : Z := (addr! (AddrAS.f_dsl_step + 0x3220)).      
Definition SA9_FOUND : Z := (addr! (AddrAS.f_dsl_step + 0x4e44)).        
Definition SA9_PRIME0 : Z := (addr! (AddrAS.f_dsl_step + 0x4e60)).       
Definition SA9_RET_PRIME : Z := (addr! (AddrAS.f_dsl_step + 0x4e78)).    
Definition SA9_RET_PEND2 : Z := (addr! (AddrAS.f_dsl_step + 0x4e8c)).    
Definition SA9_RET_NOTE : Z := (addr! (AddrAS.f_dsl_step + 0x4eb0)).     
Definition SA9_BAIL : Z := (addr! (AddrAS.f_dsl_step + 0x4eb4)).         
Definition SA9_FMT : Z := AddrAS.d___str__51.       

Lemma sa9_entry_arm : SA9_ENTRY = SA_ARM_ENTRY 9.
Proof. vm_compute. reflexivity. Qed.

 
Ltac kmem9A K m :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) =>
    lazymatch goal with M : munch _ m mf |- _ =>
      lazymatch goal with W : wmono psegsAS m mf |- _ =>
        lazymatch goal with I : mem_inv psegsAS mf |- _ =>
          eapply (K mf); [exact M| exact W| exact I| idtac ..] end end end end.

Section SA9Walk.
  Context {rc : runConstT}.
  Variables (FR : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA FB SFB : Z).      

   
  Lemma sa9_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (w0 : word) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 120 <= 2^64 -> S1 mod 8 = 0 -> mem_inv psegsAS m -> rw_cells psegsAS m (S1 + 112) [C8 w0] ->
    rng RNG (S1 + 112) 8 ->
    (forall m', munch [(S1 + 112, S1 + 120)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (S1 + 112) [C8 (wz 0)] ->
       evtF psegsAS RNG Q (MS (mkR (wz SA9_RET_WD) x2 x3 x4 x5 x6 x7 x8 (wz S1) x20 (wz (S1 + 112)) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_want_def) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA9_ENTRY) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 SB S8 MI C RS K. unfold SA9_ENTRY, SA9_RET_WD in *.
    pose proof (munch_refl [(S1 + 112, S1 + 120)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    do 4 zstep.
    first [ kmem9A K m; eassumption | idtac "S0GOAL"; match goal with |- ?G => idtac G end; fail 1 ].
  Qed.

  

  Lemma sa9_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (v : vmc) (P : list byte) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    VAT psegsAS m vA v -> u8ro psegsAS m (mv_prog v) P -> mem_inv psegsAS m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz0 psegsAS m vA VSIZE -> shz psegsAS m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y11 y12 y13 : word),
       VAT psegsAS m' vA (set_pc v (u8_pc v)) -> u8ro psegsAS m' (mv_prog v) P -> mem_inv psegsAS m' ->
       shz0 psegsAS m' vA VSIZE -> shz psegsAS m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegsAS m m' ->
       evtF psegsAS RNG Q (MS (mkR (wz SA9_RET_U16) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) y11 y12 y13 x14 x15 x16 x17
                                 (wz FB) x19 (wz vA) x21 x10 (wz (u8_val v P mod 18)) x24 (wz (FB + 464)) (wz (FB + 480))
                                 (wz SHB) x28 x29 x30 x31)
                            FR (wz AddrAS.f_dsl_u16) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              (wz FB) x19 (wz vA) x21 x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                         FR (wz SA9_RET_WD) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZV SZP RV RP FV FVS FP FPS K. unfold SA9_RET_WD, SA9_RET_U16 in *.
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
        

        do 13 zstep.
        modk_any b BR 18.
        u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
      + assert (KR : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia).
        rewrite (sxb_small ks) by lia.
         
        zstep. brF_f K3. clear K3.
        zstep. zstep. zstep.
        rewrite (lts_land7 (mv_prog v + mv_pc v) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia).
        brlit. zstep.
        do 13 zstep.
        modk_any b BR 18.
        u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
    - brF_f K2. clear K2.
       
      do 6 zstep.
      assert (EU : u8_val v P = 0)
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
      assert (EPC : set_pc v (u8_pc v) = v).
      { unfold u8_pc. replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia).
        destruct v; reflexivity. }
      rewrite EU, EPC in K. change (0 mod 18) with 0 in K.
      unfold id in ESV. subst SV.
      u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
  Qed.

  

  Lemma sa9_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (b58 b60 : bv 8) (w1 w2 : word) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x27 x28 x29 x30 x31 : word),
    0 <= FB -> FB + 512 <= 2^64 -> 0 <= SFB -> SFB + 64 <= 2^64 -> (SFB + 64 <= FB \/ FB + 512 <= SFB) ->
    mem_inv psegsAS m ->
    rw_cells psegsAS m (SFB + 58) [C1 b58] -> rw_cells psegsAS m (FB + 464) [C4 w1] ->
    rw_cells psegsAS m (SFB + 60) [C1 b60] -> rw_cells psegsAS m (FB + 480) [C4 w2] ->
    rng RNG (SFB + 58) 1 -> rng RNG (FB + 464) 4 -> rng RNG (SFB + 60) 1 -> rng RNG (FB + 480) 4 ->
    (forall m', munch [(SFB + 58, SFB + 59); (FB + 464, FB + 468); (SFB + 60, SFB + 61); (FB + 480, FB + 484)] m m' ->
       wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (SFB + 58) [C1 (Z_to_bv 8 4)] -> rw_cells psegsAS m' (FB + 464) [C4 (wz 0)] ->
       rw_cells psegsAS m' (SFB + 60) [C1 (Z_to_bv 8 4)] -> rw_cells psegsAS m' (FB + 480) [C4 (wz 0)] ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 4) x11 x12 x13 x14 x15 x16 x17
                                 x18 (wz SFB) x20 (wz 2) x22 x23 x10 (wz (FB + 464)) (wz (FB + 480)) x27 x28 x29 x30 x31)
                            FR (wz SA9_NTEST) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz SFB) x20 x21 x22 x23 x24 (wz (FB + 464)) (wz (FB + 480)) x27 x28 x29 x30 x31)
                         FR (wz SA9_RET_U16) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros F0 F1 S0 S1' AP MI C58 L1 C60 L2 R58 RL1 R60 RL2 K. unfold SA9_RET_U16, SA9_NTEST in *.
    pose proof (munch_refl [(SFB + 58, SFB + 59); (FB + 464, FB + 468); (SFB + 60, SFB + 61); (FB + 480, FB + 484)] m) as MU.
    pose proof (wmono_refl psegsAS m) as WM.
    do 7 zstep.
    repeat rewrite Z.add_0_r.
    first [ kmem9A K m; eassumption
          | idtac "S2GOAL"; repeat match goal with H : rw_cells _ _ _ _ |- _ => match type of H with ?T => idtac T end; clear H end;
            fail 1 ].
  Qed.

  

  Lemma sa9_n : forall (Q : machine_state -> Prop) (RNG : footprint) (pv : Z) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2^64 ->
    (pv = 0 ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz pv) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA9_BAIL) fc None m (seg_rom psegsAS))) ->
    (pv <> 0 ->
       evtF psegsAS RNG Q (MS (mkR (wz SA9_RET_PEND) x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) x25 x26 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz pv) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_deflatePending) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz pv) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA9_NTEST) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros PVR K0 KC. unfold SA9_NTEST, SA9_BAIL, SA9_RET_PEND in *.
    zstep.
    destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    - subst pv. brF_f B0. try clear B0. zstep. exact (K0 eq_refl).
    - brF_t B0. try clear B0. zstep. zstep. zstep. zstep. exact (KC PNZ).
  Qed.

   
  Lemma sa9_bail : forall (Q : machine_state -> Prop) (RNG : footprint) (b58 b60 : bv 8) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SFB -> SFB + 64 <= 2^64 -> mem_inv psegsAS m ->
    rw_cells psegsAS m (SFB + 58) [C1 b58] -> rw_cells psegsAS m (SFB + 60) [C1 b60] ->
    rng RNG (SFB + 58) 1 -> rng RNG (SFB + 60) 1 ->
    (forall m', munch [(SFB + 58, SFB + 59); (SFB + 60, SFB + 61)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (SFB + 58) [C1 (Z_to_bv 8 (-8))] -> rw_cells psegsAS m' (SFB + 60) [C1 (Z_to_bv 8 (-8))] ->
       forall y10 : word,
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 x11 x12 x13 x14 x15 x16 x17
                                 x18 (wz SFB) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA_DEPI) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz SFB) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA9_BAIL) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 S1' MI C58 C60 R58 R60 K. unfold SA9_BAIL, SA_DEPI in *.
    pose proof (munch_refl [(SFB + 58, SFB + 59); (SFB + 60, SFB + 61)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
     
    zstep.
     
    first [ replace (wz (-8)) with (wz 18446744073709551608) by (apply bv_eq; reflexivity) | idtac ].
     
    do 3 zstep.
    assert (E8a : Z_to_bv 8 18446744073709551608 = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity).
    assert (E8b : Z_to_bv 8 248 = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity).
    repeat match goal with H : rw_cells psegsAS _ _ [C1 _] |- _ => first [rewrite E8a in H | rewrite E8b in H] end.
    first [ kmem9A K m; eassumption
          | idtac "BAILGOAL"; repeat match goal with H : rw_cells _ _ _ _ |- _ => match type of H with ?T => idtac T end; clear H end;
            fail 1 ].
  Qed.

  

  Lemma sa9_s3 : forall (Q : machine_state -> Prop) (RNG : footprint) (pv hnv pend : Z) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 120 <= 2^64 -> 0 <= FB -> FB + 512 <= 2^64 -> 0 <= hnv < 2^64 -> 0 <= pend < 2^32 ->
    rw_cells psegsAS m (S1 + 112) [CB 8 (le8 (wz hnv))] -> rw_cells psegsAS m (FB + 464) [C4 (wz pend)] ->
    rng RNG (S1 + 112) 8 -> rng RNG (FB + 464) 4 ->
    let need := (negb (Z.land hnv 256 =? 0) || negb (pend =? 0))%bool in
    (need = true ->
       evtF psegsAS RNG Q (MS (mkR (wz SA9_RET_RESET) x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz pv) x23 x24 (wz (FB + 464)) x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_deflateReset) fc None m (seg_rom psegsAS))) ->
    (need = false -> forall y10 : word,
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) y10 x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz pv) x23 x24 (wz (FB + 464)) x26 x27 x28 x29 x30 x31)
                            FR (wz SA9_PRIME0) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz pv) x23 x24 (wz (FB + 464)) x26 x27 x28 x29 x30 x31)
                         FR (wz SA9_RET_PEND) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 SB F0 F1 HNR PDR C112 CP RH RP need KR KJ.
    unfold SA9_RET_PEND, SA9_RET_RESET, SA9_PRIME0 in *.
     
    zstep. zstep. zstep.
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.SU_A09_walk.bit8_byte1U9 hnv) by lia.
    destruct (Z.eqb_spec (Z.land hnv 256) 0) as [U0|U1].
    - brF_f B0. try clear B0.
       
      zstep. zstep. repeat rewrite Z.add_0_r.
      rewrite ?(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.SU_A09_walk.sx32_eqb0P9 pend) by lia.
      destruct (Z.eq_dec pend 0) as [P0|P1].
      + subst pend. brF_f B1. try clear B1.
         
        zstep. eapply KJ. unfold need. rewrite ?U0. reflexivity.
      + brF_t B1. try clear B1.
         
        zstep. zstep.
        eapply KR. unfold need. rewrite (proj2 (Z.eqb_neq _ _) P1). rewrite orb_true_r. reflexivity.
    - brF_t B0. try clear B0.
      zstep. zstep.
      eapply KR. unfold need. rewrite ?(proj2 (Z.eqb_neq _ _) U1). reflexivity.
  Qed.

  

  Lemma sa9_s4 : forall (Q : machine_state -> Prop) (RNG : footprint) (rcz hnv : Z) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 120 <= 2^64 -> S1 mod 8 = 0 -> -2^31 <= rcz < 2^31 -> 0 <= hnv < 2^64 -> mem_inv psegsAS m ->
    rw_cells psegsAS m (S1 + 112) [C8 (wz hnv)] -> rng RNG (S1 + 112) 8 ->
    (rcz <> 0 ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz rcz) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA9_BAIL) fc None m (seg_rom psegsAS))) ->
    (rcz = 0 -> forall y10 : word,
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) y10 (wz (Z.land hnv (-257))) (wz 0) (wz 3) (wz 384)
                                 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA9_HS_LOOP) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz rcz) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA9_RET_RESET) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 SB S8 RC HR MI HN RS K1 K0.
    unfold SA9_RET_RESET, SA9_BAIL, SA9_HS_LOOP in *.
     
    zstep.
    destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
    - subst rcz. brF_t B0. try clear B0.
       
      zstep. zstep. zstep. zstep. zstep.
      rewrite ?(land_m257A hnv HR).
      first [ apply K0; reflexivity | idtac "S4GOAL"; match goal with |- ?G => idtac G end; fail 1 ].
    - brF_f_by B0 ltac:(first [ lia
                              | apply (land64_nz13 rcz);
                                [ lia | exact RNZ
                                | first [ exact B0
                                        | change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia;
                                          exact B0 ] ] ]).
      all: try clear B0.
       
      zstep. exact (K1 RNZ).
  Qed.

  

  Lemma sa9_loop : forall (c : nat) (Q : machine_state -> Prop) (RNG : footprint) (t pv nv : Z) (v : vmc) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x15 x16 x17 x18 x19 x21 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    VAT psegsAS m vA v -> vmc_wf v -> 0 <= vA -> vA + 648 <= 2 ^ 47 ->
    shz0 psegsAS m vA VSIZE -> rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    0 <= t -> t + Z.of_nat c = 16 -> (1 <= c)%nat -> 0 <= pv < 2 ^ 64 ->
    (hset_findA (mv_h v) t c pv = None -> forall (y10 y12 y15 y16 : word),
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 (wz nv) y12 (wz 3) (wz 384) y15 y16 x17
                                 x18 x19 (wz vA) x21 (wz pv) x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                            FR (wz SA9_PRIME0) fc None m (seg_rom psegsAS))) ->
    (forall (slot : Z) (y10 y12 y16 : word), hset_findA (mv_h v) t c pv = Some slot ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 (wz nv) y12 (wz 3) (wz 384) (wz (vA + 24 * slot)) y16 x17
                                 x18 x19 (wz vA) x21 (wz pv) x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                            FR (wz SA9_FOUND) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz nv) (wz (24 * t)) (wz 3) (wz 384) x15 x16 x17
                              x18 x19 (wz vA) x21 (wz pv) x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                         FR (wz SA9_HS_LOOP) fc None m (seg_rom psegsAS)).
  Proof.
    induction c as [|c IH]; intros until x31; intros V WF V0 VH SHZ FV FS T0 TC C1 PVR KN KH; [lia|].
    unfold SA9_HS_LOOP, SA9_PRIME0, SA9_FOUND in *.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    destruct (nth_error (mv_h v) (Z.to_nat t)) as [[[k p] n]|] eqn:NTH.
    2:{ exfalso. apply nth_error_None in NTH. unfold NHANDLES in HL. lia. }
    pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
    unfold VSIZE in *.
    pose proof V as V1.
    apply (proj1 (VAT_hsplit psegsAS m vA v HL)) in V1. destruct V1 as (_ & VHS & _).
    destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VHS.
    apply (proj1 (hcells_split3 psegsAS m (vA + 192) pre (k, p, n) post)) in VHS. destruct VHS as (_ & VE & _).
    rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE.
    replace (vA + 192 + 24 * t) with (vA + 24 * t + 192) in VE by lia.
    assert (SHK : u8ro psegsAS m (Z.shiftr (vA + 24 * t + 192) 3 + SHB) [Z_to_bv 8 0])
      by (apply (sa13_shb m vA 648 (vA + 24 * t + 192)); [lia| lia| lia| lia| exact SHZ]).
    assert (SHP : u8ro psegsAS m (Z.shiftr (vA + 24 * t + 200) 3 + SHB) [Z_to_bv 8 0])
      by (apply (sa13_shb m vA 648 (vA + 24 * t + 200)); [lia| lia| lia| lia| exact SHZ]).
    assert (RK : rng RNG (Z.shiftr (vA + 24 * t + 192) 3 + SHB) 1)
      by (apply (sa13_shrng RNG vA 648 (vA + 24 * t + 192)); [lia| lia| lia| exact FS]).
    assert (RP : rng RNG (Z.shiftr (vA + 24 * t + 200) 3 + SHB) 1)
      by (apply (sa13_shrng RNG vA 648 (vA + 24 * t + 200)); [lia| lia| lia| exact FS]).
    pose proof (shr3_leA (vA + 24 * t + 192) ltac:(lia)) as Q1.
    pose proof (shr3_leA (vA + 24 * t + 200) ltac:(lia)) as Q2.
    sh1 SHK. sh1 SHP.
     
    zstep. zstep. zstep. zstep. zstep.
    rewrite ?(sxb_small 0) by lia.
     
    zstep. nt13A.
     
    zstep. rewrite ?(sx32_small k) by lia. zstep.
    cbn [hset_findA] in KN, KH. rewrite NTH in KN, KH.
    assert (NEXT : forall z10 z15 z16 : word, (k =? 3) && (p =? pv) = false ->
      evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 z10 (wz nv) (wz (24 * t)) (wz 3) (wz 384) z15 z16 x17
                                x18 x19 (wz vA) x21 (wz pv) x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                           FR (wz SA9_HS_NEXT) fc None m (seg_rom psegsAS))).
    { intros z10 z15 z16 HF. rewrite HF in KN, KH. unfold SA9_HS_NEXT.
       
      zstep. zstep.
      destruct c as [|c'].
      -  
        replace (24 * t + 24) with 384 by lia. shk. zstep.
        first [ apply KN; reflexivity | idtac "LOOPENDGOAL"; match goal with |- ?G => idtac G end; fail 1 ].
      - brF_t G2. try clear G2.
        replace (24 * t + 24) with (24 * (t + 1)) by lia.
        eapply (IH Q RNG (t + 1) pv nv v m); [exact V| exact WF| exact V0| exact VH| exact SHZ| exact FV| exact FS
                                              | lia| lia| lia| lia| |].
        + intros HN y10 y12 y15 y16. apply KN. exact HN.
        + intros slot' y10 y12 y16 HS. apply KH. exact HS. }
    destruct (Z.eqb_spec k 3) as [EK|NK].
    - subst k. brF_f G0. try clear G0.
       
      zstep. zstep. zstep. zstep. zstep. brF_t0 G3.
       
      zstep. zstep.
      destruct (Z.eqb_spec p pv) as [EP|NP].
      + subst p. brF_f G1. try clear G1.
         
        zstep.
        first [ apply (KH t); rewrite ?Z.eqb_refl; reflexivity
              | idtac "LOOPHITGOAL"; match goal with |- ?G => idtac G end; fail 1 ].
      + brF_t G1. try clear G1. apply NEXT. rewrite ?(proj2 (Z.eqb_neq p pv) NP). first [reflexivity | apply andb_false_r].
    - brF_t G0. try clear G0. apply NEXT. rewrite ?(proj2 (Z.eqb_neq k 3) NK). reflexivity.
  Qed.

  

  Lemma sa9_found : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (slot pv n0 nv : Z) (v : vmc)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x13 x14 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    VAT psegsAS m vA v -> vmc_wf v -> 0 <= vA -> vA + 648 <= 2 ^ 47 -> mem_inv psegsAS m ->
    shz0 psegsAS m vA VSIZE -> rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    0 <= slot < 16 -> nth_error (mv_h v) (Z.to_nat slot) = Some (3, pv, n0) -> 0 <= nv < 2 ^ 64 ->
    (forall m', munch [(vA + 24 * slot + 208, vA + 24 * slot + 216)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       VAT psegsAS m' vA (set_h v (set_nth (Z.to_nat slot) (mv_h v) (3, pv, nv))) ->
       forall y10 y12 : word,
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 (wz nv) y12 x13 x14 (wz (vA + 24 * slot)) x16 x17
                                 x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                            FR (wz SA9_PRIME0) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz nv) x12 x13 x14 (wz (vA + 24 * slot)) x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                         FR (wz SA9_FOUND) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros V WF V0 VH MI SHZ FV FS SR NTH NVR K. unfold SA9_FOUND, SA9_PRIME0 in *.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
    unfold VSIZE in *.
    assert (SHN : u8ro psegsAS m (Z.shiftr (vA + 24 * slot + 208) 3 + SHB) [Z_to_bv 8 0])
      by (apply (sa13_shb m vA 648 (vA + 24 * slot + 208)); [lia| lia| lia| lia| exact SHZ]).
    assert (RN : rng RNG (Z.shiftr (vA + 24 * slot + 208) 3 + SHB) 1)
      by (apply (sa13_shrng RNG vA 648 (vA + 24 * slot + 208)); [lia| lia| lia| exact FS]).
    pose proof (shr3_leA (vA + 24 * slot + 208) ltac:(lia)) as Q1.
    apply (proj1 (VAT_hsplit psegsAS m vA v HL)) in V. destruct V as (VLO' & VHS & VHI).
    destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VHS.
    apply (proj1 (hcells_split3 psegsAS m (vA + 192) pre (3, pv, n0) post)) in VHS. destruct VHS as (VH1 & VE & VH2).
    rewrite LPRE, Z2Nat.id in VE, VH2 by lia. unfold hcell in VE.
    replace (vA + 192 + 24 * slot) with (vA + 24 * slot + 192) in VE by lia.
    assert (HL1 : Z.of_nat (cells_size (hcells pre)) = 24 * slot)
      by (rewrite hcells_size, Nat2Z.inj_mul, LPRE, Z2Nat.id by lia; reflexivity).
    assert (HL2 : Z.of_nat (cells_size (hcells post)) = 24 * (15 - slot)).
    { rewrite hcells_size, Nat2Z.inj_mul. change (Z.of_nat 24) with 24. f_equal.
      rewrite EHS, length_app in HL. cbn [length] in HL. unfold NHANDLES in HL. rewrite LPRE in HL. lia. }
    pose proof (conj VLO' (conj VH1 (conj VH2 VHI))) as KEEP. clear VLO' VH1 VH2 VHI.
    pose proof (munch_refl [(vA + 24 * slot + 208, vA + 24 * slot + 216)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    sh1 SHN.
     
    zstep. zstep. zstep. zstep. zstep. brF_t0 G0.
     
    zstep.
    first [ kmem13A K m | idtac "FOUNDGOAL"; match goal with |- ?G => idtac G end; fail 1 ].
    destruct KEEP as (VLO' & VH1 & VH2 & VHI).
    assert (HL' : length (mv_h (set_h v (set_nth (Z.to_nat slot) (mv_h v) (3, pv, nv)))) = NHANDLES)
      by (cbn [mv_h set_h]; rewrite length_set_nth; exact HL).
    apply (proj2 (VAT_hsplit psegsAS _ vA _ HL')). cbn [mv_h set_h]. rewrite EHS, <- LPRE, set_nth_mid.
    split; [| split].
    - change (vcells_lo (set_h v (set_nth (length pre) (pre ++ (3, pv, n0) :: post) (3, pv, nv)))) with (vcells_lo v).
      eapply rw_cells_munch; [exact VLO'| eassumption|]. intros x Hx. rewrite vcells_lo_size in Hx. cbn [outside]. lia.
    - apply (proj2 (hcells_split3 psegsAS _ (vA + 192) pre (3, pv, nv) post)). rewrite LPRE, Z2Nat.id by lia.
      split; [| split].
      + eapply rw_cells_munch; [exact VH1| eassumption|]. intros x Hx. rewrite HL1 in Hx. cbn [outside]. lia.
      + unfold hcell. replace (vA + 192 + 24 * slot) with (vA + 24 * slot + 192) by lia. eassumption.
      + eapply rw_cells_munch; [exact VH2| eassumption|]. intros x Hx. rewrite HL2 in Hx. cbn [outside]. lia.
    - change (vcells_hi (set_h v (set_nth (length pre) (pre ++ (3, pv, n0) :: post) (3, pv, nv)))) with (vcells_hi v).
      eapply rw_cells_munch; [exact VHI| eassumption|]. intros x Hx. cbn in Hx. cbn [outside]. lia.
  Qed.

   
  Lemma sa9_s6 : forall (Q : machine_state -> Prop) (RNG : footprint) (w1 w2 : word) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x27 x28 x29 x30 x31 : word),
    0 <= FB -> FB + 512 <= 2^64 -> mem_inv psegsAS m ->
    rw_cells psegsAS m (FB + 464) [C4 w1] -> rw_cells psegsAS m (FB + 480) [C4 w2] ->
    rng RNG (FB + 464) 4 -> rng RNG (FB + 480) 4 ->
    (forall m', munch [(FB + 464, FB + 468); (FB + 480, FB + 484)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (FB + 464) [C4 (wz 0)] -> rw_cells psegsAS m' (FB + 480) [C4 (wz 0)] ->
       evtF psegsAS RNG Q (MS (mkR (wz SA9_RET_PRIME) x2 x3 x4 x5 x6 x7 x8 x9 x22 x23 x24 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 (wz (FB + 464)) (wz (FB + 480)) x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_deflatePrime) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 (wz (FB + 464)) (wz (FB + 480)) x27 x28 x29 x30 x31)
                         FR (wz SA9_PRIME0) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros F0 F1 MI L1 L2 RL1 RL2 K. unfold SA9_PRIME0, SA9_RET_PRIME in *.
    pose proof (munch_refl [(FB + 464, FB + 468); (FB + 480, FB + 484)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    do 6 zstep.
    repeat rewrite Z.add_0_r.
    first [ kmem9A K m; eassumption
          | idtac "S6GOAL"; repeat match goal with H : rw_cells _ _ _ _ |- _ => match type of H with ?T => idtac T end; clear H end;
            fail 1 ].
  Qed.

   
  Lemma sa9_s7 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA9_RET_PEND2) x2 x3 x4 x5 x6 x7 x8 x9 x22 x25 x26 x13 x14 x15 x16 x17
                              x18 x19 x20 x10 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_deflatePending) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA9_RET_PRIME) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA9_RET_PRIME, SA9_RET_PEND2 in *.
    do 5 zstep.
    first [ exact K | idtac "S7GOAL"; match goal with |- ?G => idtac G end; fail 1 ].
  Qed.

  

  Lemma sa9_s8 : forall (Q : machine_state -> Prop) (RNG : footprint) (pd pb : Z) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x27 x28 x29 x30 x31 : word),
    0 <= FB -> FB + 512 <= 2^64 -> 0 <= pd < 2^31 -> 0 <= pb < 2^31 ->
    rw_cells psegsAS m (FB + 464) [C4 (wz pd)] -> rw_cells psegsAS m (FB + 480) [C4 (wz pb)] ->
    rng RNG (FB + 464) 4 -> rng RNG (FB + 480) 4 ->
    evtF psegsAS RNG Q (MS (mkR (wz SA9_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz SA9_FMT) x23 x24 x21 (wz pd) (wz pb) x17
                              x18 x19 (wz vA) x21 x22 x23 x24 (wz (FB + 464)) (wz (FB + 480)) x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 (wz (FB + 464)) (wz (FB + 480)) x27 x28 x29 x30 x31)
                         FR (wz SA9_RET_PEND2) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros F0 F1 PDR PBR L1 L2 RL1 RL2 K. unfold SA9_RET_PEND2, SA9_RET_NOTE, SA9_FMT in *.
    do 9 zstep.
    rewrite ?(sx32_small pd) by lia. rewrite ?(sx32_small pb) by lia.
    repeat rewrite Z.add_0_r.
    first [ exact K | idtac "S8GOAL"; match goal with |- ?G => idtac G end; fail 1 ].
  Qed.

   
  Lemma sa9_s9 : forall (Q : machine_state -> Prop) (RNG : footprint) (rcz : Z) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= rcz < 2^31 ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz (if rcz =? 0 then 0 else 1)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA9_BAIL) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz rcz) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA9_RET_NOTE) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros RR K. unfold SA9_RET_NOTE, SA9_BAIL in *.
    zstep.
    rewrite ?(snez_int13 rcz) by lia.
    first [ exact K | idtac "S9GOAL"; match goal with |- ?G => idtac G end; fail 1 ].
  Qed.
End SA9Walk.
