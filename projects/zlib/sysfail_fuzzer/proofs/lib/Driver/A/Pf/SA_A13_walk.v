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

Definition SA13_ENTRY : Z := (addr! (AddrAS.f_dsl_step + 0x1a4c)).
Definition SA13_RET_WD : Z := (addr! (AddrAS.f_dsl_step + 0x1a5c)).      
Definition SA13_RET_RESET : Z := (addr! (AddrAS.f_dsl_step + 0x1a6c)).   
Definition SA13_JOIN : Z := (addr! (AddrAS.f_dsl_step + 0x1a78)).        
Definition SA13_RET_NOTE : Z := (addr! (AddrAS.f_dsl_step + 0x1aa8)).    
Definition SA13_HS_LOOP : Z := (addr! (AddrAS.f_dsl_step + 0x3bb0)).     
Definition SA13_HS_NEXT : Z := (addr! (AddrAS.f_dsl_step + 0x3bf4)).     
Definition SA13_FOUND : Z := (addr! (AddrAS.f_dsl_step + 0x4d6c)).       
Definition SA13_FMT : Z := AddrAS.d___str__55.       

Lemma sa13_entry_arm : SA13_ENTRY = SA_ARM_ENTRY 13.
Proof. vm_compute. reflexivity. Qed.

Lemma land64_nz13 : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r R NZ E. change 18446744073709551615 with (Z.ones 64) in E. rewrite Z.land_ones in E by lia.
  apply NZ. apply Z.mod_divide in E; [| lia]. destruct E as [k Hk]. nia.
Qed.

 
Lemma snez_int13 : forall r, -2^63 <= r < 2^63 -> Z.b2z (0 <? r mod 18446744073709551616) = if r =? 0 then 0 else 1.
Proof.
  intros r R. change 18446744073709551616 with (2^64). destruct (Z.eqb_spec r 0) as [->|NZ]; [reflexivity|].
  assert (P : 0 < r mod 2^64).
  { pose proof (Z.mod_pos_bound r (2^64) ltac:(lia)) as B. destruct (Z.eq_dec (r mod 2^64) 0) as [E|E]; [| lia].
    exfalso. apply NZ. apply Z.mod_divide in E; [| lia]. destruct E as [k Hk]. nia. }
  rewrite (proj2 (Z.ltb_lt 0 (r mod 2^64)) P). reflexivity.
Qed.

 
Lemma sa13_shb : forall (m : mem) (P len x : Z),
  0 <= P -> P <= x -> x < P + len -> P + len <= 2 ^ 60 -> shz0 psegsAS m P len ->
  u8ro psegsAS m (Z.shiftr x 3 + SHB) [Z_to_bv 8 0].
Proof.
  intros m P len x HP HX HL HT H.
  pose proof (shz0_sub psegsAS m P len x 1 HP HX ltac:(lia) ltac:(lia) HT H) as H1.
  unfold shz0, shadow_of, nshz in H1.
  replace (x + 1 - 1) with x in H1 by lia.
  replace (Z.shiftr x 3 - Z.shiftr x 3 + 1) with 1 in H1 by lia.
  exact H1.
Qed.

Lemma sa13_shrng : forall (RNG : footprint) (P len x : Z),
  0 <= P -> 0 < len -> P <= x < P + len -> rng RNG (shadow_of P) (Z.of_nat (nshz P len)) ->
  rng RNG (Z.shiftr x 3 + SHB) 1.
Proof.
  intros RNG P len x HP HL HX H. eapply rng_sub; [exact H| |]; unfold shadow_of, nshz;
    rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8.
  - Z.div_mod_to_equations; lia.
  - rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations; lia.
Qed.

 
Ltac nt13A := first [ let B := fresh "B" in (brF_f B; try clear B) | shk ].

 
Ltac kmem13A K m :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) =>
    lazymatch goal with M : munch _ m mf |- _ =>
      lazymatch goal with W : wmono psegsAS m mf |- _ =>
        lazymatch goal with I : mem_inv psegsAS mf |- _ =>
          eapply (K mf); [exact M| exact W| exact I| ] end end end end.

Section SA13Walk.
  Context {rc : runConstT}.
  Variables (FR : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA : Z).                     

   
  Lemma sa13_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (w0 : word) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 120 <= 2^64 -> S1 mod 8 = 0 -> mem_inv psegsAS m -> rw_cells psegsAS m (S1 + 112) [C8 w0] ->
    rng RNG (S1 + 112) 8 ->
    (forall m', munch [(S1 + 112, S1 + 120)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (S1 + 112) [C8 (wz 0)] ->
       evtF psegsAS RNG Q (MS (mkR (wz SA13_RET_WD) x2 x3 x4 x5 x6 x7 x8 (wz S1) x20 (wz (S1 + 112)) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_want_def) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA13_ENTRY) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 SB S8 MI C RS K. unfold SA13_ENTRY, SA13_RET_WD in *.
    pose proof (munch_refl [(S1 + 112, S1 + 120)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
     
    do 4 zstep.
    first [ kmem13A K m;
            lazymatch goal with |- rw_cells psegsAS ?mx (S1 + 112) _ =>
              lazymatch goal with H : rw_cells psegsAS mx (S1 + 112) _ |- _ => exact H end end
          | idtac "S0GOAL"; match goal with |- ?G => idtac G end; fail 1 ].
  Qed.

  

  Lemma sa13_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (pv : Z) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2^64 ->
     
    (pv = 0 ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz 2) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA_DEPI) fc None m (seg_rom psegsAS))) ->
     
    (pv <> 0 ->
       evtF psegsAS RNG Q (MS (mkR (wz SA13_RET_RESET) x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz pv) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_deflateReset) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA13_RET_WD) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros PVR KS0 KC.
    unfold SA13_RET_WD, SA13_RET_RESET, SA_DEPI in *.
     
    zstep.
    destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    - subst pv. brF_f B0. try clear B0.
       
      zstep. zstep. zstep. exact (KS0 eq_refl).
    - brF_t B0. try clear B0.
       
      zstep. zstep. exact (KC PNZ).
  Qed.

  

  Lemma sa13_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (rcz hnv : Z) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 120 <= 2^64 -> S1 mod 8 = 0 -> -2^31 <= rcz < 2^31 -> 0 <= hnv < 2^64 -> mem_inv psegsAS m ->
    rw_cells psegsAS m (S1 + 112) [C8 (wz hnv)] -> rng RNG (S1 + 112) 8 ->
    (rcz <> 0 ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz rcz) x11 (wz rcz) x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA13_JOIN) fc None m (seg_rom psegsAS))) ->
    (rcz = 0 -> forall y10 : word,
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) y10 (wz (Z.land hnv (-257))) (wz rcz) (wz 0) (wz 3)
                                 (wz 384) x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA13_HS_LOOP) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz rcz) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA13_RET_RESET) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 SB S8 RC HR MI HN RS K1 K0.
    unfold SA13_RET_RESET, SA13_JOIN, SA13_HS_LOOP in *.
     
    zstep. zstep.
    destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
    - subst rcz. brF_f B0. try clear B0.
       
      zstep. zstep. zstep. zstep. zstep. zstep.
      rewrite ?(land_m257A hnv HR).
      first [ apply K0; reflexivity | idtac "S2GOAL"; match goal with |- ?G => idtac G end; fail 1 ].
    - brF_t_by B0 ltac:(first [ lia
                              | apply (land64_nz13 rcz);
                                [ lia | exact RNZ
                                | first [ exact B0
                                        | change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia;
                                          exact B0 ] ] ]).
      all: try clear B0.
      exact (K1 RNZ).
  Qed.

  

  Lemma sa13_loop : forall (c : nat) (Q : machine_state -> Prop) (RNG : footprint) (t pv nv : Z) (v : vmc) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x16 x17 x18 x19 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    VAT psegsAS m vA v -> vmc_wf v -> 0 <= vA -> vA + 648 <= 2 ^ 47 ->
    shz0 psegsAS m vA VSIZE -> rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    0 <= t -> t + Z.of_nat c = 16 -> (1 <= c)%nat -> 0 <= pv < 2 ^ 64 ->
    (hset_findA (mv_h v) t c pv = None -> forall (y10 y13 y16 y17 : word),
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 (wz nv) x12 y13 (wz 3) (wz 384) y16 y17
                                 x18 x19 (wz vA) (wz pv) x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                            FR (wz SA13_JOIN) fc None m (seg_rom psegsAS))) ->
    (forall (slot : Z) (y10 y13 y17 : word), hset_findA (mv_h v) t c pv = Some slot ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 (wz nv) x12 y13 (wz 3) (wz 384) (wz (vA + 24 * slot)) y17
                                 x18 x19 (wz vA) (wz pv) x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                            FR (wz SA13_FOUND) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz nv) x12 (wz (24 * t)) (wz 3) (wz 384) x16 x17
                              x18 x19 (wz vA) (wz pv) x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                         FR (wz SA13_HS_LOOP) fc None m (seg_rom psegsAS)).
  Proof.
    induction c as [|c IH]; intros until x31; intros V WF V0 VH SHZ FV FS T0 TC C1 PVR KN KH; [lia|].
    unfold SA13_HS_LOOP, SA13_JOIN, SA13_FOUND in *.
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
      evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 z10 (wz nv) x12 (wz (24 * t)) (wz 3) (wz 384) z16 z17
                                x18 x19 (wz vA) (wz pv) x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                           FR (wz SA13_HS_NEXT) fc None m (seg_rom psegsAS))).
    { intros z10 z16 z17 HF. rewrite HF in KN, KH. unfold SA13_HS_NEXT.
       
      zstep. zstep.
      destruct c as [|c'].
      -  
        replace (24 * t + 24) with 384 by lia. shk. zstep.
        first [ apply KN; reflexivity | idtac "LOOPENDGOAL"; match goal with |- ?G => idtac G end; fail 1 ].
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
        first [ apply (KH t); rewrite ?Z.eqb_refl; reflexivity
              | idtac "LOOPHITGOAL"; match goal with |- ?G => idtac G end; fail 1 ].
      + brF_t G1. try clear G1. apply NEXT. rewrite ?(proj2 (Z.eqb_neq p pv) NP). first [reflexivity | apply andb_false_r].
    - brF_t G0. try clear G0. apply NEXT. rewrite ?(proj2 (Z.eqb_neq k 3) NK). reflexivity.
  Qed.

  

  Lemma sa13_found : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (slot pv n0 nv : Z) (v : vmc)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x13 x14 x15 x17 x18 x19 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    VAT psegsAS m vA v -> vmc_wf v -> 0 <= vA -> vA + 648 <= 2 ^ 47 -> mem_inv psegsAS m ->
    shz0 psegsAS m vA VSIZE -> rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    0 <= slot < 16 -> nth_error (mv_h v) (Z.to_nat slot) = Some (3, pv, n0) -> 0 <= nv < 2 ^ 64 ->
    (forall m', munch [(vA + 24 * slot + 208, vA + 24 * slot + 216)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       VAT psegsAS m' vA (set_h v (set_nth (Z.to_nat slot) (mv_h v) (3, pv, nv))) ->
       forall y10 y13 : word,
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 (wz nv) x12 y13 x14 x15 (wz (vA + 24 * slot)) x17
                                 x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                            FR (wz SA13_JOIN) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz nv) x12 x13 x14 x15 (wz (vA + 24 * slot)) x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                         FR (wz SA13_FOUND) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros V WF V0 VH MI SHZ FV FS SR NTH NVR K. unfold SA13_FOUND, SA13_JOIN in *.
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
     
    zstep. zstep.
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

  

  Lemma sa13_note : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv rcz ad : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x13 x14 x15 x16 x17 x18 x19 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    0 < pv -> pv + 112 <= 2 ^ 47 -> -2^31 <= rcz < 2^31 ->
    rw_cells psegsAS m (pv + 96) [C8 (wz ad)] ->
    u8ro psegsAS m (Z.shiftr (pv + 96) 3 + SHB) [Z_to_bv 8 0] ->
    rng RNG (pv + 96) 8 -> rng RNG (Z.shiftr (pv + 96) 3 + SHB) 1 ->
    evtF psegsAS RNG Q (MS (mkR (wz SA13_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz SA13_FMT) (wz rcz) (wz ad)
                              x14 x15 x16 x17 x18 x19 (wz vA) (wz (if rcz =? 0 then 0 else 1))
                              x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                         FR (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 (wz rcz) x13 x14 x15 x16 x17
                              x18 x19 (wz vA) (wz pv) x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                         FR (wz SA13_JOIN) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros PV0 PVH RR CAD SH1 R1 RS1 K. unfold SA13_JOIN, SA13_RET_NOTE, SA13_FMT in *.
    pose proof (shr3_leA (pv + 96) ltac:(lia)) as Q1.
    sh1 SH1.
     
    zstep. zstep. zstep. zstep. zstep. brF_t0 B1.
     
    zstep. zstep.
     
    zstep. zstep. zstep. zstep.
     
    rewrite ?(snez_int13 rcz) by lia.
    first [ exact K | idtac "NOTEGOAL"; match goal with |- ?G => idtac G end; fail 1 ].
  Qed.

   
  Lemma sa13_s5 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA_DEPI) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA13_RET_NOTE) fc None m (seg_rom psegsAS)) .
  Proof.
    intros until x31. intros K. unfold SA13_RET_NOTE, SA_DEPI in *.
    zstep. exact K.
  Qed.
End SA13Walk.
