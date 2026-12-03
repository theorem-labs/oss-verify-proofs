(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import H_flagP ShadowKitA ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A13_walk.
Definition scan_pc : Z := addr! (AddrAS.f_dsl_step+0x1d6c).
Definition next_pc : Z := addr! (AddrAS.f_dsl_step+0x1db0).
Definition found_pc : Z := addr! (AddrAS.f_dsl_step+0x5380).
Definition join_pc : Z := addr! (AddrAS.f_dsl_step+0x539c).
Section Search.
Context {rc : runConstT}.
Variables (FR : bvmap 5 word) (fc : bv 32) (vA : Z).
  Lemma scan : forall (c : nat) (Q : machine_state -> Prop) (RNG : footprint) (t pv nv : Z) (v : vmc) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x16 x17 x18 x19 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    VAT psegsAS m vA v -> vmc_wf v -> 0 <= vA -> vA + 648 <= 2 ^ 47 ->
    shz0 psegsAS m vA VSIZE -> rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    0 <= t -> t + Z.of_nat c = 16 -> (1 <= c)%nat -> 0 <= pv < 2 ^ 64 ->
    (hset_findA (mv_h v) t c pv = None -> forall (y10 y13 y16 y17 : word),
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 (wz nv) y13 (wz 3) y16 (wz 384) y17 x12 x18 x19 (wz vA) x22 (wz pv) x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                            FR (wz join_pc) fc None m (seg_rom psegsAS))) ->
    (forall (slot : Z) (y10 y13 y17 : word), hset_findA (mv_h v) t c pv = Some slot ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 (wz nv) y13 (wz 3) (wz (vA + 24 * slot)) (wz 384) y17 x12 x18 x19 (wz vA) x22 (wz pv) x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                            FR (wz found_pc) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz nv) (wz (24 * t)) (wz 3) x16 (wz 384) x17 x12 x18 x19 (wz vA) x22 (wz pv) x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                         FR (wz scan_pc) fc None m (seg_rom psegsAS)).
  Proof.
    induction c as [|c IH]; intros until x31; intros V WF V0 VH SHZ FV FS T0 TC C1 PVR KN KH; [lia|].
    unfold scan_pc, join_pc, found_pc in *.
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
    assert (NEXT : forall z10 z16 z17 : word, (k =? 3) && (p =? pv) = false ->
      evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 z10 (wz nv) (wz (24 * t)) (wz 3) z16 (wz 384) z17 x12 x18 x19 (wz vA) x22 (wz pv) x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                           FR (wz next_pc) fc None m (seg_rom psegsAS))).
    { intros z10 z16 z17 HF. rewrite HF in KN, KH. unfold next_pc.
      zstep. zstep.
      destruct c as [|c'].
      - 
        replace (24 * t + 24) with 384 by lia. shk. zstep.
        apply KN; reflexivity.
      - brF_t G2. try clear G2.
        replace (24 * t + 24) with (24 * (t + 1)) by lia.
        eapply (IH Q RNG (t + 1) pv nv v m); [exact V| exact WF| exact V0| exact VH| exact SHZ| exact FV| exact FS
                                              | lia| lia| lia| lia| |].
        + intros HN y10 y13 y16 y17. apply KN. exact HN.
        + intros slot' y10 y13 y17 HS. apply KH. exact HS. }
    destruct (Z.eqb_spec k 3) as [EK|NK].
    - subst k. brF_f G0. try clear G0.
      zstep. zstep. zstep. zstep. zstep. brF_t0 G3.
      zstep. zstep.
      destruct (Z.eqb_spec p pv) as [EP|NP].
      + subst p. brF_f G1. try clear G1.
        zstep.
        apply (KH t); rewrite ?Z.eqb_refl; reflexivity.
      + brF_t G1. try clear G1. apply NEXT. rewrite ?(proj2 (Z.eqb_neq p pv) NP). first [reflexivity | apply andb_false_r].
    - brF_t G0. try clear G0. apply NEXT. rewrite ?(proj2 (Z.eqb_neq k 3) NK). reflexivity.
  Qed.
  Lemma store : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (slot pv n0 nv : Z) (v : vmc)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x13 x14 x15 x17 x18 x19 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    VAT psegsAS m vA v -> vmc_wf v -> 0 <= vA -> vA + 648 <= 2 ^ 47 -> mem_inv psegsAS m ->
    shz0 psegsAS m vA VSIZE -> rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    0 <= slot < 16 -> nth_error (mv_h v) (Z.to_nat slot) = Some (3, pv, n0) -> 0 <= nv < 2 ^ 64 ->
    (forall m', munch [(vA + 24 * slot + 208, vA + 24 * slot + 216)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       VAT psegsAS m' vA (set_h v (set_nth (Z.to_nat slot) (mv_h v) (3, pv, nv))) ->
       forall y10 y13 : word,
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 (wz nv) y13 x14 (wz (vA + 24 * slot)) x15 x17 x12 x18 x19 (wz vA) x22 x21 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                            FR (wz join_pc) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz nv) x13 x14 (wz (vA + 24 * slot)) x15 x17 x12 x18 x19 (wz vA) x22 x21 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                         FR (wz found_pc) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros V WF V0 VH MI SHZ FV FS SR NTH NVR K. unfold found_pc, join_pc in *.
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
    zstep. kmem13A K m.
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
End Search.
