(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_u16_u64 P_mut_lib P_tr_M P_aflag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import HgetModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import flag_siteS tr_hget_S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A27_W1.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Lemma S27_RA_FLAG_ret : ret_pc (Z_to_bv 64 S27_RA_FLAG) = Z_to_bv 64 S27_RA_FLAG.
Proof. apply ret_pc_even; unfold S27_RA_FLAG; cbn; lia. Qed.
Lemma S27_RA_HGET_ret : ret_pc (Z_to_bv 64 S27_RA_HGET) = Z_to_bv 64 S27_RA_HGET.
Proof. apply ret_pc_even; unfold S27_RA_HGET; cbn; lia. Qed.

 
Lemma vmc_h_ranges : forall v i, vmc_wf v -> 0 <= hpp (nth i (mv_h v) hzero) < 2^64 /\ 0 <= hnn (nth i (mv_h v) hzero) < 2^64.
Proof.
  intros v i WF. pose proof (wf_h v WF) as HF. rewrite Forall_forall in HF.
  destruct (nth_in_or_default i (mv_h v) hzero) as [IN|EQ].
  - pose proof (HF _ IN) as HW. destruct (nth i (mv_h v) hzero) as [[k p] n]. unfold h_wf in HW. unfold hpp, hnn. cbn.
    destruct HW as (_ & HP & HN). unfold zu64 in HP, HN. lia.
  - rewrite EQ. unfold hpp, hnn, hzero. cbn. lia.
Qed.

Section S27C1.
  Hypothesis FLAG : P_dsl_flag_S_stmt.
  Hypothesis HGET : tr_hget_S_stmt.

  Lemma s27_m1 : forall (Q : machine_state -> Prop) (sp vA : Z) (v : vmc) (payload : list byte) (sw : word)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    AddrPS.img_hi <= sp -> sp + 120 <= vA -> vA + 648 <= 2^64 ->
    VAT psegsS m vA v -> mem_inv psegsS m -> u8ro psegsS m (mv_prog v) payload -> mv_prog v + mv_prog_len v <= sp ->
    u8_pre vA v payload -> flag_ok v ->
    rw_cells psegsS m (sp + 112) [C8 sw] ->
    let fv := flag_val v payload in
    let v1 := flag_vmc v payload in
    let b1 := fst (obyte (mv_frame_end v1) payload (mv_pc v1)) in
    let v2 := set_pc v1 (snd (obyte (mv_frame_end v1) payload (mv_pc v1))) in
    let kind := fv + 1 in
    let b2 := chb v2 payload in
    let v3 := set_pc v2 (chpc v2) in
    let W := [(vA + 16, vA + 24); (vA + 576, vA + 584); (sp + 112, sp + 120)] in
     
    (forall (m' : word -> option byte) (y1 y10 y11 y12 y13 y14 y15 y16 y27 : word),
       (mscan 16 0 b2 kind (mv_h v) = None
        \/ exists slot, mscan 16 0 b2 kind (mv_h v) = Some slot
                        /\ (hpp (nth (Z.to_nat slot) (mv_h v) hzero) = 0 \/ hnn (nth (Z.to_nat slot) (mv_h v) hzero) = 0)) ->
       VAT psegsS m' vA v3 -> (exists sv : word, rw_cells psegsS m' (sp + 112) [C8 sv]) -> u8ro psegsS m' (mv_prog v) payload ->
       munch W m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       evt psegsS Q (MS (mkR y1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 2) y10 y11 y12 y13 y14 y15 y16 x17
                            (Z_to_bv 64 kind) (Z_to_bv 64 (b1 mod 3)) (Z_to_bv 64 fv) x21 x22 x23 x24 x25 x26 y27 x28 x29 x30 x31)
                        F (Z_to_bv 64 S_DEPI) fc None m' (seg_rom psegsS))) ->
     
    (forall (m' : word -> option byte) (slot : Z) (y11 y12 y13 y14 y15 y16 : word),
       mscan 16 0 b2 kind (mv_h v) = Some slot ->
       let e := nth (Z.to_nat slot) (mv_h v) hzero in
       hpp e <> 0 -> hnn e <> 0 ->
       VAT psegsS m' vA v3 -> rw_cells psegsS m' (sp + 112) [C8 (Z_to_bv 64 (hnn e))] -> u8ro psegsS m' (mv_prog v) payload ->
       munch W m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       evt psegsS Q (MS (mkR (Z_to_bv 64 S27_RA_U16A) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 2) (Z_to_bv 64 vA)
                            y11 y12 y13 y14 y15 y16 x17 (Z_to_bv 64 kind) (Z_to_bv 64 (b1 mod 3)) (Z_to_bv 64 fv) x21 x22 x23 x24
                            (Z_to_bv 64 (hpp e)) x26 (Z_to_bv 64 (hnn e)) x28 x29 x30 x31)
                        F (Z_to_bv 64 S_DSL_U16) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                          x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 S27_ENTRY) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros SP0 SVA VB V MI PB PLO PRE FOK SS. cbv zeta. intros KS KU.
    pose proof PRE as (WF & VAL & VPOS & VSZ & PL & PCFE & FEPL & PPOS & SEP).
    pose proof (flag_ranges v payload WF PCFE) as (FBR & FNR & FPR).
    pose proof (flag_wf v payload WF PCFE) as WF1.
    assert (FVR : 0 <= flag_val v payload < 2).
    { unfold flag_val. change 1 with (Z.ones 1). rewrite Z.land_ones by lia.
      pose proof (Z.mod_pos_bound (flag_bits v payload) (2 ^ 1) ltac:(lia)). lia. }
    assert (E1 : mv_prog (flag_vmc v payload) = mv_prog v /\ mv_prog_len (flag_vmc v payload) = mv_prog_len v
                 /\ mv_frame_end (flag_vmc v payload) = mv_frame_end v /\ mv_pc (flag_vmc v payload) = flag_pc v payload
                 /\ mv_h (flag_vmc v payload) = mv_h v) by (repeat split; reflexivity).
    destruct E1 as (E1P & E1L & E1F & E1C & E1H).
     
    apply s27_w0.
    pose proof (FLAG sp vA v payload m F fc (Z_to_bv 64 S27_RA_FLAG) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 x11 x12 x13 x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 V PB MI PRE FOK) as FL.
    unfold S_DSL_FLAG in FL.
    eapply evt_cut; [exact FL|].
    intros ms1 (y1 & y11 & y12 & y13 & y14 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1).
    rewrite S27_RA_FLAG_ret.
     
    assert (SS1 : rw_cells psegsS m1 (sp + 112) [C8 sw]) by (eapply rw_cells_transport; [exact SS| exact MU1| exact WM1| cbn; lia]).
    eapply (s27_w1 Q sp vA (flag_val v payload) (flag_vmc v payload) payload sw m1 F fc y1 x3 x4 x5 x6 x7 x9 y11 y12 y13 y14
              x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31);
      [exact SP0| exact SVA| exact VB| exact V1| exact WF1| exact MI1| rewrite E1P; exact PB1| rewrite E1L; exact PL
      | rewrite E1P, E1L; exact PLO| rewrite E1C, E1F; lia| rewrite E1F, E1L; exact FEPL| exact SS1| exact FVR|].
    cbv zeta.
    set (v1 := flag_vmc v payload) in *.
    set (pc2 := snd (obyte (mv_frame_end v1) payload (mv_pc v1))) in *.
    set (b1 := fst (obyte (mv_frame_end v1) payload (mv_pc v1))) in *.
    intros m2 V2 SS2 PB2 MU2 WM2 MI2.
     
    assert (P1FE : mv_pc v1 <= mv_frame_end v1) by (rewrite E1C, E1F; lia).
    assert (EPC2 : u8_pc v1 = pc2) by (unfold pc2; apply u8_pc_obyte).
    pose proof (u8_pc_mono v1 P1FE) as P2R. rewrite EPC2 in P2R.
    assert (WF2 : vmc_wf (set_pc v1 pc2)) by (rewrite <- EPC2; apply u8_wf; [exact WF1| exact P1FE]).
    set (v2 := set_pc v1 pc2) in *.
    assert (E2 : mv_prog v2 = mv_prog v /\ mv_prog_len v2 = mv_prog_len v /\ mv_frame_end v2 = mv_frame_end v /\ mv_pc v2 = pc2
                 /\ mv_h v2 = mv_h v) by (repeat split; reflexivity).
    destruct E2 as (E2P & E2L & E2F & E2C & E2H).
    pose proof (HGET Q vA (sp + 112) (flag_val v payload + 1) v2 payload (Z_to_bv 64 0) m2 F fc (Z_to_bv 64 S27_RA_HGET)
                  (Z_to_bv 64 sp) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 y13 y14 x15 x16 x17 (Z_to_bv 64 (flag_val v payload + 1))
                  (Z_to_bv 64 (b1 mod 3)) (Z_to_bv 64 (flag_val v payload)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) as HG.
    unfold S_DSL_HGET in HG. cbv zeta in HG.
    assert (MUa : munch [(vA + 16, vA + 24); (vA + 576, vA + 584); (sp + 112, sp + 120)] m m2).
    { eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]];
        unfold sub_fp; cbn; intros x Hx; clear - Hx; tauto. }
    assert (WMa : wmono psegsS m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
    apply HG; clear HG;
      [exact V2| exact WF2| exact MI2| lia| exact VB| rewrite E2P; exact PB2| rewrite E2L; exact PL| rewrite E2P, E2L; lia
      | rewrite E2C, E2F; lia| rewrite E2F, E2L; exact FEPL| exact SS2| lia| lia| lia| |].
    -  
      cbv zeta. intros m3 z13 z14 z15 z16 NF V3 SS3 MU3 WM3 MI3.
      rewrite S27_RA_HGET_ret.
      assert (MUb : munch [(vA + 16, vA + 24); (vA + 576, vA + 584); (sp + 112, sp + 120)] m m3).
      { eapply munch_trans; [exact MUa| eapply munch_weaken; [| exact MU3]].
        unfold sub_fp; cbn; intros x (H1 & H2 & H3 & _); repeat split; lia. }
      assert (WMb : wmono psegsS m m3) by (eapply wmono_trans; [exact WMa| exact WM3]).
      assert (PB3 : u8ro psegsS m3 (mv_prog v) payload)
        by (unfold u8ro in PB |- *; eapply bytes_at_transport; [exact PB| exact MUb| cbn; lia]).
      eapply (s27_w2 Q sp vA 0 0 m3 F fc (Z_to_bv 64 S27_RA_HGET) x3 x4 x5 x6 x7 x9 (Z_to_bv 64 (flag_val v payload + 1))
                (Z_to_bv 64 (sp + 112)) z13 z14 z15 z16 x17 (Z_to_bv 64 (flag_val v payload + 1)) (Z_to_bv 64 (b1 mod 3))
                (Z_to_bv 64 (flag_val v payload)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31);
        [exact SS3| lia| lia| |].
      + intros y27 _. apply KS; [left; rewrite <- E2H; exact NF| exact V3| exists (Z_to_bv 64 0); exact SS3| exact PB3| exact MUb
                               | exact WMb| exact MI3].
      + intros P0. exfalso. apply P0. reflexivity.
    -  
      cbv zeta. intros slot m3 z13 z14 z15 z16 FD V3 SS3 MU3 WM3 MI3.
      rewrite S27_RA_HGET_ret.
      rewrite E2H in FD, SS3 |- *.
      pose proof (vmc_h_ranges v (Z.to_nat slot) WF) as (HPR & HNR).
      assert (MUb : munch [(vA + 16, vA + 24); (vA + 576, vA + 584); (sp + 112, sp + 120)] m m3).
      { eapply munch_trans; [exact MUa| eapply munch_weaken; [| exact MU3]].
        unfold sub_fp; cbn; intros x (H1 & H2 & H3 & _); repeat split; lia. }
      assert (WMb : wmono psegsS m m3) by (eapply wmono_trans; [exact WMa| exact WM3]).
      assert (PB3 : u8ro psegsS m3 (mv_prog v) payload)
        by (unfold u8ro in PB |- *; eapply bytes_at_transport; [exact PB| exact MUb| cbn; lia]).
      set (e := nth (Z.to_nat slot) (mv_h v) hzero) in *.
      eapply (s27_w2 Q sp vA (hpp e) (hnn e) m3 F fc (Z_to_bv 64 S27_RA_HGET) x3 x4 x5 x6 x7 x9 (Z_to_bv 64 (flag_val v payload + 1))
                (Z_to_bv 64 (sp + 112)) z13 z14 z15 z16 x17 (Z_to_bv 64 (flag_val v payload + 1)) (Z_to_bv 64 (b1 mod 3))
                (Z_to_bv 64 (flag_val v payload)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31);
        [exact SS3| exact HPR| exact HNR| |].
      + intros y27 Z0. apply KS; [right; exists slot; split; [exact FD| exact Z0]| exact V3| eexists; exact SS3| exact PB3| exact MUb
                                | exact WMb| exact MI3].
      + intros PNZ NNZ. apply (KU m3 slot); [exact FD| exact PNZ| exact NNZ| exact V3| exact SS3| exact PB3| exact MUb| exact WMb| exact MI3].
  Qed.
End S27C1.
