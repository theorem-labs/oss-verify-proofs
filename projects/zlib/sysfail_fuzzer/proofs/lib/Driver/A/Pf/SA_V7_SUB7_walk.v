(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst MState Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg A_u16 ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 U_u32 H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_u16f A_vop_u64F A_vop_libA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA SASpFrame SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_Vkit SA_V3_SUB1_walk.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation wz z := (Z_to_bv 64 z).

 
Definition SA_WA_ALLOC : Z := (addr! (AddrAS.f_target_run + 0xa0c)).     
Definition SA_WA_R_CNT : Z := (addr! (AddrAS.f_target_run + 0xa10)).     
Definition SA_FMT_ALLOC_SHORT : Z := AddrAS.d___str__29.    
Definition SA_FMT_ALLOC : Z := AddrAS.d___str__30.          

 
Lemma land_ones64A7 : forall x, Z.land x 18446744073709551615 = x mod 2^64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia. Qed.
Lemma land_ones32A7 : forall x, Z.land x 4294967295 = x mod 2^32.
Proof. intros x. change 4294967295 with (Z.ones 32). apply Z.land_ones. lia. Qed.
Lemma lor_shl8A7 : forall lo hi, 0 <= lo < 256 -> 0 <= hi < 256 ->
  Z.lor (Z.land (Z.shiftl hi 8) 18446744073709551615) lo = lo + 256 * hi.
Proof.
  intros lo hi Hlo Hhi. rewrite land_ones64A7, Z.shiftl_mul_pow2 by lia. change (2^8) with 256. rewrite Z.mod_small by lia.
  replace (hi * 256) with (hi * 2^8) by reflexivity. rewrite (lor_pow2 8 lo hi) by (cbn; lia). cbn. lia.
Qed.
Lemma lor_shl16A7 : forall lo hi, 0 <= lo < 65536 -> 0 <= hi < 65536 ->
  Z.lor lo (Z.land (Z.shiftl hi 16) 18446744073709551615) = lo + 65536 * hi.
Proof.
  intros lo hi Hlo Hhi. rewrite land_ones64A7, Z.shiftl_mul_pow2 by lia. change (2^16) with 65536. rewrite Z.mod_small by lia.
  rewrite Z.lor_comm. replace (hi * 65536) with (hi * 2^16) by reflexivity. rewrite (lor_pow2 16 lo hi) by (cbn; lia). cbn. lia.
Qed.
Lemma swrap32_mod32A7 : forall z, bv_swrap 32 z mod 2^32 = z mod 2^32.
Proof.
  intros z. unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with (2^31). change (bv_modulus 32) with (2^32).
  pose proof (Z.div_mod (z + 2^31) (2^32) ltac:(lia)) as E.
  replace ((z + 2 ^ 31) mod 2 ^ 32 - 2 ^ 31) with (z + (- ((z + 2^31) / 2^32)) * 2^32) by lia.
  apply Z_mod_plus_full.
Qed.
Lemma mod64_mod32A7 : forall z, (z mod 2^64) mod 2^32 = z mod 2^32.
Proof. intros z. symmetry. apply Znumtheory.Zmod_div_mod; [lia| lia|]. exists (2^32). reflexivity. Qed.
Lemma sx32_mod32A7 : forall a, bv_unsigned (sx32 (Z_to_bv 64 a)) mod 2^32 = a mod 2^32.
Proof. intros a. unfold sx32. rewrite !unsigned_lit_wrap. rewrite mod64_mod32A7, swrap32_mod32A7, mod64_mod32A7. reflexivity. Qed.
 
Lemma subw_land32A7 : forall a b,
  Z.land (Z.land (bv_swrap 32 (bv_unsigned (sx32 (Z_to_bv 64 a)) - bv_unsigned (sx32 (Z_to_bv 64 b)))) 18446744073709551615)
         4294967295 = (a - b) mod 2^32.
Proof.
  intros a b. rewrite land_ones32A7, land_ones64A7, mod64_mod32A7, swrap32_mod32A7.
  rewrite Zminus_mod, !sx32_mod32A7, <- Zminus_mod. reflexivity.
Qed.
 
Lemma u32_funSA_bytesA7 : forall fe payload pc, pc + 4 <= fe ->
  fst (u32_funSA fe payload pc)
  = zbyte_at payload pc + 256 * zbyte_at payload (pc + 1) + 65536 * (zbyte_at payload (pc + 2) + 256 * zbyte_at payload (pc + 3)).
Proof.
  intros fe payload pc H. unfold u32_funSA, u16_fun, obyte.
  rewrite (proj2 (Z.ltb_lt pc fe)) by lia. cbv beta iota.
  rewrite (proj2 (Z.ltb_lt (pc + 1) fe)) by lia. cbv beta iota.
  rewrite (proj2 (Z.ltb_lt (pc + 1 + 1) fe)) by lia. cbv beta iota.
  rewrite (proj2 (Z.ltb_lt (pc + 1 + 1 + 1) fe)) by lia. cbv beta iota. cbn [fst].
  replace (pc + 1 + 1) with (pc + 2) by lia. replace (pc + 2 + 1) with (pc + 3) by lia. reflexivity.
Qed.

Section WalkStmtsA7.
  Context {rc : runConstT}.

  

  Definition trSA_A7_stmt : Prop :=
    forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE n : Z) (v : vmc) (payload : list byte) (bits : word)
           (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word),
      vop_ctxSA F RNG v payload m ->
      rw_cells psegsAS m (PAEF_BLOCK + 4) [C4 bits; C4 (wz n)] -> 0 <= n < 2^31 -> rng RNG (PAEF_BLOCK + 8) 4 ->
       
      (forall (y10 y12 y13 y14 : word), mv_frame_end v - mv_pc v < 4 ->
         evtF psegsAS RNG Q (MS (lregsSA F SPE (wz SA_WA_R_CNT) x5 x6 x7 y10 (wz SA_FMT_ALLOC_SHORT) y12 y13 y14 x15 x16 x17
                                   x19 x20 (wz 1) x28 x29 x30 x31)
                       FR (wz SA_K_NOTE_FAIL) fc None m (seg_rom psegsAS))) ->
      

      (forall (y10 y12 y13 y15 y16 y17 : word) (m' : word -> option byte), 4 <= mv_frame_end v - mv_pc v ->
         VAT psegsAS m' (V_A F) (set_pc v (mv_pc v + 4)) -> munch [(V_A F + 16, V_A F + 24)] m m' -> wmono psegsAS m m' ->
         mem_inv psegsAS m' ->
         evtF psegsAS RNG Q (MS (lregsSA F SPE (wz SA_WA_R_CNT) x5 x6 x7 y10 (wz SA_FMT_ALLOC) y12 y13
                                   (wz (sa_pf_str (fst (u32_funSA (mv_frame_end v) payload (mv_pc v)) =? (n - mv_alloc_base v) mod 2^32)))
                                   y15 y16 y17
                                   (wz ((n - mv_alloc_base v) mod 2^32)) (wz (fst (u32_funSA (mv_frame_end v) payload (mv_pc v))))
                                   (wz 1) x28 x29 x30 x31)
                       FR (wz SA_K_LINE) fc None m' (seg_rom psegsAS))) ->
      evtF psegsAS RNG Q (MS (lregsSA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
                    FR (wz SA_WA_ALLOC) fc None m (seg_rom psegsAS)).

  Lemma trSA_A7 : trSA_A7_stmt.
  Proof.
    unfold trSA_A7_stmt. intros until x31. intros VC CNT NB RA KS KL.
    pose proof VC as (IMG & VB & VAL & V & WF & MI & RV & PB & PLEN & PCFE & FEPL & SZP & AMP & RP & RPS & SEP & SEPS
                      & SZV & RVS & VSS & SBK & PPOS & PLO & RSTK).
    pose proof (munch_refl [(V_A F + 16, V_A F + 24)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_alloc_base v WF) as R3.
    pose proof (wf_prog v WF) as R5. pose proof (wf_prog_len v WF) as R4. unfold zu64, zu32 in R1, R2, R3, R4, R5.
    unfold lregsSA in *. unfold SA_WA_ALLOC, SA_WA_R_CNT, SA_FMT_ALLOC_SHORT, SA_FMT_ALLOC, SA_STR_PASS, SA_STR_FAIL, sa_pf_str,
      SA_K_NOTE_FAIL, SA_K_LINE in *.
    unfold VSIZE, PAEF_BLOCK in *.
    lazymatch type of CNT with rw_cells _ _ (?a + 4) _ =>
      let e := eval vm_compute in (a + 4) in change (a + 4) with e in CNT end.
    lazymatch type of RA with rng _ (?a + 8) _ =>
      let e := eval vm_compute in (a + 8) in change (a + 8) with e in RA end.
    pose proof V as V0. vat_open V0.
     
    zstep. zstep. zstep. zstep.
     
    zstep. zstep. zstep. zstep. zstep.
    destruct (Z.lt_ge_cases (mv_frame_end v - mv_pc v) 4) as [LT|GE].
    { brF_f Br. clear Br.   zstep. zstep. zstep. apply (KS _ _ _ _ LT). }
    brF_t Br. clear Br.
    assert (IH0 : 0 <= AddrAS.img_hi) by (intro HX; vm_compute in HX; discriminate HX).
    assert (PPB : mv_prog v + mv_prog_len v <= 2^47) by (unfold amem_rng, HIGHMEM_LO, SHB in AMP; lia).
    assert (DJ : forall A k, (A + k <= V_A F + 16 \/ V_A F + 24 <= A) -> disjoint_from [(V_A F + 16, V_A F + 24)] A k)
      by (intros A k H; cbn; split; [lia| exact I]).
    set (NP := nshz (mv_prog v) (mv_prog_len v)) in *.
    assert (NPB : Z.shiftr (mv_prog v + mv_prog_len v - 1) 3 - Z.shiftr (mv_prog v) 3 < Z.of_nat NP).
    { unfold NP, nshz. rewrite Z2Nat.id; [lia|].
      pose proof (shr3_mono (mv_prog v) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)). lia. }
    pose proof RPS as RPSr. unfold shadow_of, SHB in RPSr.
     
    zstep.
    

    zstep. brF_f Br. clear Br. zstep. zstep. zstep.
    lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mk _) =>
      assert (PB1 : u8ro psegsAS mk (mv_prog v) payload)
        by (first [exact PB | eapply u8ro_transport; [exact PB| exact MU| apply DJ; lia]]);
      assert (SZ1 : u8ro psegsAS mk (shadow_of (mv_prog v)) (repeat (Z_to_bv 8 0) NP))
        by (first [exact SZP | eapply u8ro_transport; [exact SZP| exact MU| apply DJ; rewrite repeat_length; lia]])
    end.
    unfold shadow_of, SHB in SZ1.
    pose proof (shr3_mono (mv_prog v) (mv_prog v + mv_pc v) ltac:(lia) ltac:(lia)) as M1a.
    pose proof (shr3_mono (mv_prog v + mv_pc v) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)) as M2a.
    zstep. zstep. zstep. unfold SHB.
    A_u16.shz_rd SZ1 (Z.shiftr (mv_prog v + mv_pc v) 3 - Z.shiftr (mv_prog v) 3).
    zstep. zstep. if_false.
    destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (b0 & NB0 & ZB0).
    pose proof (u8ro_read psegsAS _ (mv_prog v) payload (mv_pc v) b0 (wa (mv_prog v + mv_pc v)) PB1 NB0 ltac:(lia) eq_refl) as RDa.
    pose proof (zbyte_at_range payload (mv_pc v)) as BR0.
    zstep. cbn beta. rewrite <- ZB0. zstep.
     
    zstep. zstep. brF_f Br. clear Br. zstep. zstep. zstep.
    replace (mv_pc v + 1 + 1) with (mv_pc v + 2) in V0 |- * by lia.
    lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mk _) =>
      assert (PB2 : u8ro psegsAS mk (mv_prog v) payload)
        by (first [exact PB | eapply u8ro_transport; [exact PB| exact MU| apply DJ; lia]]);
      assert (SZ2 : u8ro psegsAS mk (shadow_of (mv_prog v)) (repeat (Z_to_bv 8 0) NP))
        by (first [exact SZP | eapply u8ro_transport; [exact SZP| exact MU| apply DJ; rewrite repeat_length; lia]])
    end.
    unfold shadow_of, SHB in SZ2.
    pose proof (shr3_mono (mv_prog v) (mv_prog v + (mv_pc v + 1)) ltac:(lia) ltac:(lia)) as M1b.
    pose proof (shr3_mono (mv_prog v + (mv_pc v + 1)) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)) as M2b.
    zstep. zstep. zstep. unfold SHB.
    A_u16.shz_rd SZ2 (Z.shiftr (mv_prog v + (mv_pc v + 1)) 3 - Z.shiftr (mv_prog v) 3).
    zstep. zstep. if_false.
    destruct (nth_error_in payload (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
    pose proof (u8ro_read psegsAS _ (mv_prog v) payload (mv_pc v + 1) b1 (wa (mv_prog v + (mv_pc v + 1))) PB2 NB1 ltac:(lia) eq_refl) as RDb.
    pose proof (zbyte_at_range payload (mv_pc v + 1)) as BR1.
    zstep. cbn beta. rewrite <- ZB1. zstep. zstep.
     
    zstep. zstep. brF_f Br. clear Br. zstep. zstep. zstep.
    replace (mv_pc v + 2 + 1) with (mv_pc v + 3) in V0 |- * by lia.
    lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mk _) =>
      assert (PB3 : u8ro psegsAS mk (mv_prog v) payload)
        by (first [exact PB | eapply u8ro_transport; [exact PB| exact MU| apply DJ; lia]]);
      assert (SZ3 : u8ro psegsAS mk (shadow_of (mv_prog v)) (repeat (Z_to_bv 8 0) NP))
        by (first [exact SZP | eapply u8ro_transport; [exact SZP| exact MU| apply DJ; rewrite repeat_length; lia]])
    end.
    unfold shadow_of, SHB in SZ3.
    pose proof (shr3_mono (mv_prog v) (mv_prog v + (mv_pc v + 2)) ltac:(lia) ltac:(lia)) as M1c.
    pose proof (shr3_mono (mv_prog v + (mv_pc v + 2)) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)) as M2c.
    zstep. zstep. zstep. unfold SHB.
    A_u16.shz_rd SZ3 (Z.shiftr (mv_prog v + (mv_pc v + 2)) 3 - Z.shiftr (mv_prog v) 3).
    zstep. zstep. if_false.
    destruct (nth_error_in payload (mv_pc v + 2) ltac:(lia) ltac:(lia)) as (b2 & NB2 & ZB2).
    pose proof (u8ro_read psegsAS _ (mv_prog v) payload (mv_pc v + 2) b2 (wa (mv_prog v + (mv_pc v + 2))) PB3 NB2 ltac:(lia) eq_refl) as RDc.
    pose proof (zbyte_at_range payload (mv_pc v + 2)) as BR2.
    zstep. cbn beta. rewrite <- ZB2. zstep.
     
    zstep. zstep. brF_f Br. clear Br. zstep. zstep. zstep.
    replace (mv_pc v + 3 + 1) with (mv_pc v + 4) in V0 |- * by lia.
    lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mk _) =>
      assert (PB4 : u8ro psegsAS mk (mv_prog v) payload)
        by (first [exact PB | eapply u8ro_transport; [exact PB| exact MU| apply DJ; lia]]);
      assert (SZ4 : u8ro psegsAS mk (shadow_of (mv_prog v)) (repeat (Z_to_bv 8 0) NP))
        by (first [exact SZP | eapply u8ro_transport; [exact SZP| exact MU| apply DJ; rewrite repeat_length; lia]]);
      assert (V2 : VAT psegsAS mk (V_A F) (set_pc v (mv_pc v + 4))) by (unfold set_pc; vat_close; exact V0)
    end.
    unfold shadow_of, SHB in SZ4.
    pose proof (shr3_mono (mv_prog v) (mv_prog v + (mv_pc v + 3)) ltac:(lia) ltac:(lia)) as M1d.
    pose proof (shr3_mono (mv_prog v + (mv_pc v + 3)) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)) as M2d.
    zstep. zstep. zstep. unfold SHB.
    A_u16.shz_rd SZ4 (Z.shiftr (mv_prog v + (mv_pc v + 3)) 3 - Z.shiftr (mv_prog v) 3).
    zstep. zstep. if_false.
    destruct (nth_error_in payload (mv_pc v + 3) ltac:(lia) ltac:(lia)) as (b3 & NB3 & ZB3).
    pose proof (u8ro_read psegsAS _ (mv_prog v) payload (mv_pc v + 3) b3 (wa (mv_prog v + (mv_pc v + 3))) PB4 NB3 ltac:(lia) eq_refl) as RDd.
    pose proof (zbyte_at_range payload (mv_pc v + 3)) as BR3.
    zstep. cbn beta. rewrite <- ZB3. zstep. zstep.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite !lor_shl8A7 by lia. rewrite lor_shl16A7 by lia. rewrite subw_land32A7.
    rewrite (u32_funSA_bytesA7 (mv_frame_end v) payload (mv_pc v) ltac:(lia)) in KL.
    pose proof (Z.mod_pos_bound (n - mv_alloc_base v) (2^32) ltac:(lia)) as GR.
     
    zstep.
    replace ((n - mv_alloc_base v) mod 2^32) with ((n - mv_alloc_base v) mod 4294967296) in KL by reflexivity.
    destruct (Z.eqb_spec (zbyte_at payload (mv_pc v) + 256 * zbyte_at payload (mv_pc v + 1)
                            + 65536 * (zbyte_at payload (mv_pc v + 2) + 256 * zbyte_at payload (mv_pc v + 3)))
                         ((n - mv_alloc_base v) mod 4294967296)) as [EQ|NE].
    -  
      brF_t Br. clear Br. zstep. zstep. zstep. zstep. zstep.
      eapply KL; [lia| exact V2| exact MU| exact WM| eassumption].
    -  
      brF_f Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep.
      eapply KL; [lia| exact V2| exact MU| exact WM| eassumption].
  Qed.
End WalkStmtsA7.
