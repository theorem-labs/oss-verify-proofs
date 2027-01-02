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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A04_walk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

 
Lemma vsh_off4 : forall vA c k, vA mod 8 = 0 -> 0 <= vA -> 0 <= k -> c = 8 * k ->
  Z.shiftr (vA + c) 3 + SHB = Z.shiftr vA 3 + SHB + k.
Proof.
  intros vA c k AL V0 K0 ->. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

 
Ltac v_shz4 vA SZV FVS RV AL :=
  unfold VSIZE in *;
  assert (VB47 : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in RV; lia);
  assert (N81 : nshz vA 648 = 81%nat)
    by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        replace ((vA + 648 - 1) / 8 - vA / 8 + 1) with 81 by (Z.div_mod_to_equations; lia); reflexivity);
  pose proof SZV as SZV'; unfold shz0 in SZV'; rewrite N81 in SZV'; unfold shadow_of in SZV';
  rewrite N81 in FVS; unfold shadow_of in FVS; change (Z.of_nat 81) with 81 in FVS;
  assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity);
  assert (SV0 : 0 <= Z.shiftr vA 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia);
  set (SV := Z.shiftr vA 3 + SHB) in *; assert (ESV : id (SV = Z.shiftr vA 3 + SHB)) by reflexivity; clearbody SV.

Section SA4Walk2.
  Context {rc : runConstT}.

   
  Lemma sa4_s5 : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 hn : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
       x31 : word),
    0 <= S1 -> S1 + 224 <= 2 ^ 47 -> mem_inv psegsAS m -> 0 <= hn < 2 ^ 64 ->
    rw_cells psegsAS m (S1 + 112) [C8 (wz hn)] -> rng RNG (S1 + 112) 8 ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz hn) x11 (wz (Z.lor hn 256)) (wz 0) (wz 3) (wz 384)
                              x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA4_LOOP) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA4_HS) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 S1H MI HR C112 R112 K. unfold SA4_HS, SA4_LOOP in *.
     
    do 5 zstep.
    first [exact K | idtac "S5GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  

  Lemma sa4_loop : forall (c : nat) (Q : machine_state -> Prop) (RNG : footprint) (vA t pv nv : Z) (v : vmc) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x16 x17 x18 x19 x21 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    VAT psegsAS m vA v -> vmc_wf v -> vA mod 8 = 0 -> amem_rng vA VSIZE -> shz0 psegsAS m vA VSIZE ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    0 <= t -> t + Z.of_nat c = 16 -> (1 <= c)%nat -> 0 <= pv < 2 ^ 64 ->
    (hset_findA (mv_h v) t c pv = None -> forall (y10 y13 y16 y17 : word),
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 x11 (wz nv) y13 (wz 3) (wz 384) y16 y17
                                 x18 x19 (wz vA) x21 (wz pv) x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                            FR (wz SA4_NF) fc None m (seg_rom psegsAS))) ->
    (forall (slot : Z) (y10 y17 : word), hset_findA (mv_h v) t c pv = Some slot ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 x11 (wz nv) (wz (24 * slot)) (wz 3) (wz 384)
                                 (wz (vA + 24 * slot)) y17
                                 x18 x19 (wz vA) x21 (wz pv) x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                            FR (wz SA4_FOUND) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 (wz nv) (wz (24 * t)) (wz 3) (wz 384) x16 x17
                              x18 x19 (wz vA) x21 (wz pv) x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                         FR (wz SA4_LOOP) fc None m (seg_rom psegsAS)).
  Proof.
    induction c as [|c IH]; intros until x31; intros V WF AL RV SZV FV FVS T0 TC C1 PVR KN KH; [lia|].
    unfold SA4_LOOP, SA4_NF, SA4_FOUND in *.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    destruct (nth_error (mv_h v) (Z.to_nat t)) as [[[k p] n]|] eqn:NTH.
    2:{ exfalso. apply nth_error_None in NTH. unfold NHANDLES in HL. lia. }
    pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
    pose proof SZV as SZV0. pose proof FVS as FVS0. pose proof FV as FV0. pose proof RV as RV0.
    v_shz4 vA SZV FVS RV AL.
    pose proof V as V0.
    apply (proj1 (VAT_hsplit psegsAS m vA v HL)) in V0. destruct V0 as (_ & VH & _).
    destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
    apply (proj1 (hcells_split3 psegsAS m (vA + 192) pre (k, p, n) post)) in VH. destruct VH as (_ & VE & _).
    rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE.
     
    replace (vA + 192 + 24 * t) with (vA + 24 * t + 192) in VE by lia.
    assert (E1 : Z.shiftr (vA + 24 * t + 192) 3 + SHB = SV + (24 + 3 * t))
      by (unfold id in ESV; rewrite ESV; replace (vA + 24 * t + 192) with (vA + (24 * t + 192)) by lia;
          apply vsh_off4; lia).
    assert (E2 : Z.shiftr (vA + 24 * t + 200) 3 + SHB = SV + (25 + 3 * t))
      by (unfold id in ESV; rewrite ESV; replace (vA + 24 * t + 200) with (vA + (24 * t + 200)) by lia;
          apply vsh_off4; lia).
     
    zstep. zstep. zstep. zstep.
    first [rewrite E1 | idtac "LOOPE1"; match goal with |- ?G => idtac G end; fail 1].
    shz_rd SZV' (24 + 3 * t).
     
    zstep. zstep.
    first [brlit | idtac "LOOPBR1"; match goal with |- ?G => idtac G end; fail 1].
     
    zstep. rewrite (sx32_small k) by lia. zstep.
    cbn [hset_findA] in KN, KH. rewrite NTH in KN, KH.
    assert (NEXT : forall z10 z17 : word, (k =? 3) && (p =? pv) = false ->
      evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 z10 x11 (wz nv) (wz (24 * t)) (wz 3) (wz 384)
                                (wz (vA + 24 * t)) z17
                                x18 x19 (wz vA) x21 (wz pv) x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                           FR (wz SA4_NEXT) fc None m (seg_rom psegsAS))).
    { intros z10 z17 HF. rewrite HF in KN, KH. unfold SA4_NEXT.
       
      zstep. zstep.
      destruct c as [|c'].
      -  
        assert (T15 : t = 15) by lia. subst t.
        first [brF_f G2; try clear G2 | brlit | idtac "LOOPLAST"; match goal with |- ?G => idtac G end; fail 1].
        zstep.
        first [apply KN; reflexivity | idtac "LOOPKN"; match goal with |- ?G => idtac G end; fail 1].
      - first [brF_t G2; try clear G2 | idtac "LOOPNEXT"; match goal with |- ?G => idtac G end; fail 1].
        replace (24 * t + 24) with (24 * (t + 1)) by lia.
        eapply (IH Q RNG vA (t + 1) pv nv v m);
          [exact V| exact WF| exact AL| exact RV0| exact SZV0| exact FV0| exact FVS0| lia| lia| lia| lia| |].
        + intros HN y10 y13 y16 y17. apply KN. exact HN.
        + intros slot' y10 y17 HS. apply KH. exact HS. }
    destruct (Z.eqb_spec k 3) as [EK|NK].
    - subst k.
      first [brF_f G0; try clear G0 | brlit | idtac "LOOPK3"; match goal with |- ?G => idtac G end; fail 1].
       
      zstep. zstep. zstep.
      first [rewrite E2 | idtac "LOOPE2"; match goal with |- ?G => idtac G end; fail 1].
      shz_rd SZV' (25 + 3 * t).
       
      zstep. zstep.
      first [brlit | idtac "LOOPBR2"; match goal with |- ?G => idtac G end; fail 1].
       
      zstep. zstep.
      destruct (Z.eqb_spec p pv) as [EP|NP].
      +  
        subst p. first [brF_f G1; try clear G1 | idtac "LOOPPEQ"; match goal with |- ?G => idtac G end; fail 1].
        zstep.
        first [apply (KH t); rewrite ?Z.eqb_refl; reflexivity
              | idtac "LOOPKH"; match goal with |- ?G => idtac G end; fail 1].
      + first [brF_t G1; try clear G1 | idtac "LOOPPNE"; match goal with |- ?G => idtac G end; fail 1].
        first [apply NEXT; rewrite ?(proj2 (Z.eqb_neq p pv) NP); first [reflexivity | apply andb_false_r]
              | idtac "LOOPNX1"; match goal with |- ?G => idtac G end; fail 1].
    - first [brF_t G0; try clear G0 | idtac "LOOPKNE"; match goal with |- ?G => idtac G end; fail 1].
      first [apply NEXT; rewrite ?(proj2 (Z.eqb_neq k 3) NK); reflexivity
            | idtac "LOOPNX2"; match goal with |- ?G => idtac G end; fail 1].
    Unshelve. all: exact (wz 0).
  Qed.

  

  Lemma sa4_found : forall (Q : machine_state -> Prop) (RNG : footprint) (vA slot pv n0 nv : Z) (v : vmc) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x13 x14 x15 x17 x18 x19 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    VAT psegsAS m vA v -> vmc_wf v -> vA mod 8 = 0 -> amem_rng vA VSIZE -> shz0 psegsAS m vA VSIZE -> mem_inv psegsAS m ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    0 <= slot < 16 -> nth_error (mv_h v) (Z.to_nat slot) = Some (3, pv, n0) -> 0 <= nv < 2 ^ 64 ->
    (forall (m' : mem) (y10 y13 : word),
       munch [(vA + 24 * slot + 208, vA + 24 * slot + 216)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       VAT psegsAS m' vA (set_h v (set_nth (Z.to_nat slot) (mv_h v) (3, pv, nv))) ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 x11 (wz nv) y13 x14 x15 (wz (vA + 24 * slot)) x17
                                 x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                            FR (wz SA4_NF) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 (wz nv) x13 x14 x15 (wz (vA + 24 * slot)) x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                         FR (wz SA4_FOUND) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros V WF AL RV SZV MI FV FVS SR NTH NVR K. unfold SA4_FOUND, SA4_NF in *.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
    v_shz4 vA SZV FVS RV AL.
    apply (proj1 (VAT_hsplit psegsAS m vA v HL)) in V. destruct V as (VLO' & VH & VHI).
    destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
    apply (proj1 (hcells_split3 psegsAS m (vA + 192) pre (3, pv, n0) post)) in VH. destruct VH as (VH1 & VE & VH2).
    rewrite LPRE, Z2Nat.id in VE, VH2 by lia. unfold hcell in VE.
    replace (vA + 192 + 24 * slot) with (vA + 24 * slot + 192) in VE by lia.
    assert (HL1 : Z.of_nat (cells_size (hcells pre)) = 24 * slot)
      by (rewrite hcells_size, Nat2Z.inj_mul, LPRE, Z2Nat.id by lia; reflexivity).
    assert (HL2 : Z.of_nat (cells_size (hcells post)) = 24 * (15 - slot)).
    { rewrite hcells_size, Nat2Z.inj_mul. change (Z.of_nat 24) with 24. f_equal.
      rewrite EHS, length_app in HL. cbn [length] in HL. unfold NHANDLES in HL. rewrite LPRE in HL. lia. }
    pose proof (conj VLO' (conj VH1 (conj VH2 VHI))) as KEEP. clear VLO' VH1 VH2 VHI.
    pose proof (munch_refl [(vA + 24 * slot + 208, vA + 24 * slot + 216)] m) as MU.
    pose proof (wmono_refl psegsAS m) as WM.
    assert (E3 : Z.shiftr (vA + 24 * slot + 208) 3 + SHB = SV + (26 + 3 * slot))
      by (unfold id in ESV; rewrite ESV; replace (vA + 24 * slot + 208) with (vA + (24 * slot + 208)) by lia;
          apply vsh_off4; lia).
     
    zstep. zstep. zstep.
    first [rewrite E3 | idtac "FOUNDE3"; match goal with |- ?G => idtac G end; fail 1].
    shz_rd SZV' (26 + 3 * slot).
     
    zstep. zstep.
    first [brlit | idtac "FOUNDBR"; match goal with |- ?G => idtac G end; fail 1].
    zstep.
    lazymatch goal with M : munch _ m ?mf |- _ =>
      first [eapply (K mf); [exact M| eassumption| eassumption| ]
            | idtac "FOUNDK"; match goal with |- ?G => idtac G end; fail 1] end.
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
End SA4Walk2.
