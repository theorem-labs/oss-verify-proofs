(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_hget.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import tr_hget_SU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.




Section ProofOA.
  Variables (x1 x3 x4 x5 x6 x7 x8 x9 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
            (F : bvmap 5 word) (fc : bv 32) (sp vA OA : Z) (old : word) (v : vmc) (payload : list byte) (kind lo : Z) (m : word -> option byte).
  Hypothesis PRE : u8_pre vA v payload.
  Hypothesis HK : 0 <= kind < 2^31.
  Hypothesis OANZ : 0 < OA.
  Hypothesis OAL : OA mod 8 = 0.
  Hypothesis OSV : OA + 8 <= vA \/ vA + VSIZE <= OA.
  Hypothesis OSS : OA + 8 <= sp - 32 \/ sp <= OA.
  Hypothesis OSP : OA + 8 <= mv_prog v \/ mv_prog v + mv_prog_len v <= OA.
  Hypothesis LO : lo + 32 <= sp.
  Hypothesis SEPV : sp <= vA.
  Hypothesis SEPP : mv_prog v + mv_prog_len v <= lo.

  Let POST := dsl_hget_post_SU x3 x4 x5 x6 x7 x8 x9 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA OA old v payload kind lo m.

   
  Lemma hget_loopSU : forall (c : nat) (t : Z) (x14 x15 : word) (m1 : word -> option byte) (fr : list byte),
    (0 < c <= 16)%nat -> (0 <= t /\ t + Z.of_nat c <= 300) ->
    let v1 := set_pc v (u8_pc v) in
    rw_cells psegsUS m1 vA (vcells_lo v1) -> rw_cells psegsUS m1 (vA + 192) (hcells (mv_h v)) -> rw_cells psegsUS m1 (vA + 576) (vcells_hi v1) ->
    u8ro psegsUS m1 (mv_prog v) payload -> mem_inv psegsUS m1 -> stk psegsUS m1 lo (sp + -32) ->
    rw_cells psegsUS m1 (sp + -32) [C8 x18; C8 x9; C8 x8; C8 x1] -> rw_cells psegsUS m1 OA [C8 old] ->
    munch [(vA + 16, vA + 24); (OA, OA + 8); (sp - 32, sp)] m m1 -> wmono psegsUS m m1 ->
    (forall r, H_hget.hget_scan (mv_h v) t c kind = r ->
      evt psegsUS (fun ms' => exists (x1' x11 x12 x13 x14' x15' : word) (m' : word -> option byte),
        ms' = MS (mkR x1' (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (H_hget.hget_p r)) x11 x12 x13 x14' x15' x16 x17 x18 x19 x20
                     x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegsUS)
        /\ munch [(vA + 16, vA + 24); (OA, OA + 8); (sp - 32, sp)] m m' /\ wmono psegsUS m m' /\ mem_inv psegsUS m'
        /\ VAT psegsUS m' vA v1 /\ u8ro psegsUS m' (mv_prog v) payload /\ stk psegsUS m' lo sp
        /\ rw_cells psegsUS m' OA [C8 (H_hget.hget_n r old)])
      (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_dsl_hget + 0x24))) (Z_to_bv 64 (sp + -32)) x3 x4 x5 x6 x7 (Z_to_bv 64 OA) (Z_to_bv 64 kind) (Z_to_bv 64 t)
               (Z_to_bv 64 (vA + 192)) (Z_to_bv 64 (18446744073709551615 - (vA + 192))) (Z_to_bv 64 (Z.of_nat c)) x14 x15 x16 x17 (Z_to_bv 64 vA) x19 x20
               x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrUS.f_dsl_hget + 0x38))) fc None m1 (seg_rom psegsUS))).
  Proof.
    induction c as [|c IH]; intros t x14 x15 m1 fr Hc Ht v1 VLO VH VHI PB MI ST FR OC MU WM r Hr; [lia|].
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_h_len v WF) as HL. unfold NHANDLES in HL.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    pose proof (Z.mod_pos_bound t 16 ltac:(lia)) as TM.
    pose proof (rw_cells_bound _ _ _ _ OC) as OB. cbn [cells_size csize Nat.add] in OB.
     
    destruct (nth_error (mv_h v) (Z.to_nat (t mod 16))) as [e|] eqn:NE; [| apply nth_error_None in NE; lia].
    destruct (nth_error_split (mv_h v) (Z.to_nat (t mod 16)) _ NE) as (pre & post & SPLIT & LPRE).
    pose proof (wf_h v WF) as WH. rewrite SPLIT in WH. apply Forall_app in WH. destruct WH as [_ WH]. inversion WH as [|e' l We Wpost]; subst e' l.
    destruct e as [[kj pj] nj]. cbn in We. destruct We as (Wk & Wp & Wn). unfold zi31, zu64 in Wk, Wp, Wn.
    pose proof VH as VH0. rewrite SPLIT in VH0. apply (hcells_split3 psegsUS) in VH0. destruct VH0 as (VPRE & VE & VPOST). rewrite LPRE, Z2Nat.id in VE by lia.
    unfold hcell in VE. remember (vA + 192 + 24 * (t mod 16)) as hA eqn:EhA. clear VPRE VPOST.
    cbn [H_hget.hget_scan] in Hr. rewrite NE in Hr.
     
    zstep. change 15 with (Z.ones 4). rewrite Z.land_ones by lia. change (2 ^ 4) with 16.
    zstep. zstep. zstep. rewrite (shl_mod64_small (t mod 16) 5), (shl_mod64_small (t mod 16) 3) by lia.
    replace (t mod 16 * 2^5 - t mod 16 * 2^3) with (24 * (t mod 16)) by lia.
    zstep. br_f K0. clear K0.
    zstep. replace (vA + 192 + 24 * (t mod 16)) with hA by exact EhA.
    zstep. rewrite (sx32_small kj) by lia.
     
    zstep.
    destruct (Z.eq_dec kj kind) as [EK|NK].
    -  
      br_t K1. clear K1. replace (kj =? kind) with true in Hr by (symmetry; apply Z.eqb_eq; exact EK). subst r.
       
      zstep. br_f K2a. clear K2a.
       
      zstep. rewrite (land7_mod8 OA) by lia. zstep. br_f K2. clear K2.
       
      zstep.
      lazymatch type of VLO with rw_cells _ ?mx _ _ =>
        assert (V1 : VAT psegsUS mx vA v1) by (apply (proj2 (VAT_hsplit psegsUS mx vA v1 HL)); split; [exact VLO | split; [exact VH | exact VHI]]) end.
      clear VLO VH VHI. vat_open V1.
       
      zstep. zstep.
       
      zstep. zstep. zstep. zstep. zstep.
      lazymatch goal with ST' : stk _ _ lo (sp + -32), FR' : rw_cells _ _ (sp + -32) _ |- _ => release_frame FR' ST' sp end.
      zstep.
      apply evt_done. cbn [H_hget.hget_p H_hget.hget_n]. do 7 eexists.
      split; [reflexivity|].
      split; [match goal with H : munch _ m _ |- _ => exact H end|].
      split; [match goal with H : wmono _ m _ |- _ => exact H end|].
      split; [assumption|].
      split; [vat_close; exact V1|].
      split; [assumption|]. split; [assumption|]. assumption.
    -  
      br_f K1. clear K1. replace (kj =? kind) with false in Hr by (symmetry; apply Z.eqb_neq; exact NK).
      zstep. zstep. replace (Z.of_nat (S c) + -1) with (Z.of_nat c) by lia. rewrite swrap32_id by lia.
      zstep.
      destruct (Nat.eq_dec c 0) as [C0|CP].
      +  
        br_f K3. clear K3. subst c. cbn [H_hget.hget_scan] in Hr. subst r.
        zstep. zstep.
         
        zstep. zstep. zstep. zstep. zstep.
        lazymatch goal with ST' : stk _ _ lo (sp + -32), FR' : rw_cells _ _ (sp + -32) _ |- _ => release_frame FR' ST' sp end.
        zstep.
        apply evt_done. cbn [H_hget.hget_p H_hget.hget_n]. do 7 eexists.
        split; [reflexivity|].
        split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
        split. { lazymatch goal with |- VAT _ ?mx _ _ => apply (proj2 (VAT_hsplit psegsUS mx vA v1 HL)) end.
                 split; [exact VLO|]. split; [exact VH | exact VHI]. }
        split; [exact PB|]. split; [assumption|]. exact OC.
      + br_t K3. clear K3.
        eapply (IH (t + 1)); try eassumption; try lia.
  Qed.

  Lemma dsl_hget_spec_SU_ : forall (x13 x14 x15 : word),
    VAT psegsUS m vA v -> u8ro psegsUS m (mv_prog v) payload -> mem_inv psegsUS m -> stk psegsUS m lo sp -> rw_cells psegsUS m OA [C8 old] ->
    evt psegsUS POST
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 OA) x13 x14 x15 x16 x17 x18 x19 x20
               x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 SU_DSL_HGET) fc None m (seg_rom psegsUS)).
  Proof.
    intros x13 x14 x15 V PB MI ST OC.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl. pose proof (wf_prog v WF) as Rpg.
    pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB. pose proof (rw_cells_bound _ _ _ _ OC) as OB. cbn [cells_size csize Nat.add] in OB.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    pose proof (munch_refl [(vA + 16, vA + 24); (OA, OA + 8); (sp - 32, sp)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    vat_open V.
    unfold SU_DSL_HGET.
     
    zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegsUS mx vA v) by (vat_close; exact V) end. clear V.
    call (dsl_u8_spec vA v payload); [exact V1| exact PB| exact MI| exact PRE|].
    clear V1. rename PC into V. clear POST0. rename MI0 into MI.
    pose proof (u8_val_range v payload) as BR.
     
    zstep. zstep. rewrite (land7_mod8 vA) by lia. br_f K0. clear K0.
    zstep. zstep. rewrite (lxor_ones64 (vA + 192)) by lia. zstep.
    pose proof (proj1 (VAT_hsplit psegsUS _ vA (set_pc v (u8_pc v)) HL) V) as (VLO & VH & VHI). cbn [mv_h set_pc] in VH.
    change (Z_to_bv 64 16) with (Z_to_bv 64 (Z.of_nat 16)).
    eapply (hget_loopSU 16 (u8_val v payload)); try eassumption; try lia; try reflexivity.
  Qed.
End ProofOA.

Section Proof0.
  Variables (x1 x3 x4 x5 x6 x7 x8 x9 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
            (F : bvmap 5 word) (fc : bv 32) (sp vA : Z) (v : vmc) (payload : list byte) (kind lo : Z) (m : word -> option byte).
  Hypothesis PRE : u8_pre vA v payload.
  Hypothesis HK : 0 <= kind < 2^31.
  Hypothesis LO : lo + 32 <= sp.
  Hypothesis SEPV : sp <= vA.
  Hypothesis SEPP : mv_prog v + mv_prog_len v <= lo.

  Let POST := dsl_hget0_post_SU x3 x4 x5 x6 x7 x8 x9 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA v payload kind lo m.

   
  Lemma hget_loop0SU : forall (c : nat) (t : Z) (x14 x15 : word) (m1 : word -> option byte) (fr : list byte),
    (0 < c <= 16)%nat -> (0 <= t /\ t + Z.of_nat c <= 300) ->
    let v1 := set_pc v (u8_pc v) in
    rw_cells psegsUS m1 vA (vcells_lo v1) -> rw_cells psegsUS m1 (vA + 192) (hcells (mv_h v)) -> rw_cells psegsUS m1 (vA + 576) (vcells_hi v1) ->
    u8ro psegsUS m1 (mv_prog v) payload -> mem_inv psegsUS m1 -> stk psegsUS m1 lo (sp + -32) ->
    rw_cells psegsUS m1 (sp + -32) [C8 x18; C8 x9; C8 x8; C8 x1] ->
    munch [(vA + 16, vA + 24); (sp - 32, sp)] m m1 -> wmono psegsUS m m1 ->
    (forall r, H_hget.hget_scan (mv_h v) t c kind = r ->
      evt psegsUS (fun ms' => exists (x1' x11 x12 x13 x14' x15' : word) (m' : word -> option byte),
        ms' = MS (mkR x1' (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (H_hget.hget_p r)) x11 x12 x13 x14' x15' x16 x17 x18 x19 x20
                     x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegsUS)
        /\ munch [(vA + 16, vA + 24); (sp - 32, sp)] m m' /\ wmono psegsUS m m' /\ mem_inv psegsUS m'
        /\ VAT psegsUS m' vA v1 /\ u8ro psegsUS m' (mv_prog v) payload /\ stk psegsUS m' lo sp)
      (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_dsl_hget + 0x24))) (Z_to_bv 64 (sp + -32)) x3 x4 x5 x6 x7 (Z_to_bv 64 0) (Z_to_bv 64 kind) (Z_to_bv 64 t)
               (Z_to_bv 64 (vA + 192)) (Z_to_bv 64 (18446744073709551615 - (vA + 192))) (Z_to_bv 64 (Z.of_nat c)) x14 x15 x16 x17 (Z_to_bv 64 vA) x19 x20
               x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrUS.f_dsl_hget + 0x38))) fc None m1 (seg_rom psegsUS))).
  Proof.
    induction c as [|c IH]; intros t x14 x15 m1 fr Hc Ht v1 VLO VH VHI PB MI ST FR MU WM r Hr; [lia|].
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_h_len v WF) as HL. unfold NHANDLES in HL.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    pose proof (Z.mod_pos_bound t 16 ltac:(lia)) as TM.
    destruct (nth_error (mv_h v) (Z.to_nat (t mod 16))) as [e|] eqn:NE; [| apply nth_error_None in NE; lia].
    destruct (nth_error_split (mv_h v) (Z.to_nat (t mod 16)) _ NE) as (pre & post & SPLIT & LPRE).
    pose proof (wf_h v WF) as WH. rewrite SPLIT in WH. apply Forall_app in WH. destruct WH as [_ WH]. inversion WH as [|e' l We Wpost]; subst e' l.
    destruct e as [[kj pj] nj]. cbn in We. destruct We as (Wk & Wp & Wn). unfold zi31, zu64 in Wk, Wp, Wn.
    pose proof VH as VH0. rewrite SPLIT in VH0. apply (hcells_split3 psegsUS) in VH0. destruct VH0 as (VPRE & VE & VPOST). rewrite LPRE, Z2Nat.id in VE by lia.
    unfold hcell in VE. remember (vA + 192 + 24 * (t mod 16)) as hA eqn:EhA. clear VPRE VPOST.
    cbn [H_hget.hget_scan] in Hr. rewrite NE in Hr.
    zstep. change 15 with (Z.ones 4). rewrite Z.land_ones by lia. change (2 ^ 4) with 16.
    zstep. zstep. zstep. rewrite (shl_mod64_small (t mod 16) 5), (shl_mod64_small (t mod 16) 3) by lia.
    replace (t mod 16 * 2^5 - t mod 16 * 2^3) with (24 * (t mod 16)) by lia.
    zstep. br_f K0. clear K0.
    zstep. replace (vA + 192 + 24 * (t mod 16)) with hA by exact EhA.
    zstep. rewrite (sx32_small kj) by lia.
    zstep.
    destruct (Z.eq_dec kj kind) as [EK|NK].
    -  
      br_t K1. clear K1. replace (kj =? kind) with true in Hr by (symmetry; apply Z.eqb_eq; exact EK). subst r.
      zstep. br_t K2a. clear K2a.
      zstep.
      lazymatch type of VLO with rw_cells _ ?mx _ _ =>
        assert (V1 : VAT psegsUS mx vA v1) by (apply (proj2 (VAT_hsplit psegsUS mx vA v1 HL)); split; [exact VLO | split; [exact VH | exact VHI]]) end.
      clear VLO VH VHI VE. vat_open V1.
      zstep. zstep. zstep. zstep. zstep.
      lazymatch goal with ST' : stk _ _ lo (sp + -32), FR' : rw_cells _ _ (sp + -32) _ |- _ => release_frame FR' ST' sp end.
      zstep.
      apply evt_done. cbn [H_hget.hget_p]. do 7 eexists.
      split; [reflexivity|].
      split; [match goal with H : munch _ m _ |- _ => exact H end|].
      split; [match goal with H : wmono _ m _ |- _ => exact H end|].
      split; [assumption|].
      split; [vat_close; exact V1|].
      split; [assumption|]. assumption.
    - br_f K1. clear K1. replace (kj =? kind) with false in Hr by (symmetry; apply Z.eqb_neq; exact NK).
      zstep. zstep. replace (Z.of_nat (S c) + -1) with (Z.of_nat c) by lia. rewrite swrap32_id by lia.
      zstep.
      destruct (Nat.eq_dec c 0) as [C0|CP].
      + br_f K3. clear K3. subst c. cbn [H_hget.hget_scan] in Hr. subst r.
        zstep. zstep.
        zstep. zstep. zstep. zstep. zstep.
        lazymatch goal with ST' : stk _ _ lo (sp + -32), FR' : rw_cells _ _ (sp + -32) _ |- _ => release_frame FR' ST' sp end.
        zstep.
        apply evt_done. cbn [H_hget.hget_p]. do 7 eexists.
        split; [reflexivity|].
        split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
        split. { lazymatch goal with |- VAT _ ?mx _ _ => apply (proj2 (VAT_hsplit psegsUS mx vA v1 HL)) end.
                 split; [exact VLO|]. split; [exact VH | exact VHI]. }
        split; [exact PB|]. assumption.
      + br_t K3. clear K3.
        eapply (IH (t + 1)); try eassumption; try lia.
  Qed.

  Lemma dsl_hget0_spec_SU_ : forall (x13 x14 x15 : word),
    VAT psegsUS m vA v -> u8ro psegsUS m (mv_prog v) payload -> mem_inv psegsUS m -> stk psegsUS m lo sp ->
    evt psegsUS POST
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 0) x13 x14 x15 x16 x17 x18 x19 x20
               x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 SU_DSL_HGET) fc None m (seg_rom psegsUS)).
  Proof.
    intros x13 x14 x15 V PB MI ST.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl. pose proof (wf_prog v WF) as Rpg.
    pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    pose proof (munch_refl [(vA + 16, vA + 24); (sp - 32, sp)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    vat_open V.
    unfold SU_DSL_HGET.
    zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegsUS mx vA v) by (vat_close; exact V) end. clear V.
    call (dsl_u8_spec vA v payload); [exact V1| exact PB| exact MI| exact PRE|].
    clear V1. rename PC into V. clear POST0. rename MI0 into MI.
    pose proof (u8_val_range v payload) as BR.
    zstep. zstep. rewrite (land7_mod8 vA) by lia. br_f K0. clear K0.
    zstep. zstep. rewrite (lxor_ones64 (vA + 192)) by lia. zstep.
    pose proof (proj1 (VAT_hsplit psegsUS _ vA (set_pc v (u8_pc v)) HL) V) as (VLO & VH & VHI). cbn [mv_h set_pc] in VH.
    change (Z_to_bv 64 16) with (Z_to_bv 64 (Z.of_nat 16)).
    eapply (hget_loop0SU 16 (u8_val v payload)); try eassumption; try lia; try reflexivity.
  Qed.
End Proof0.

Lemma tr_hget_SU_proof : tr_hget_SU_stmt.
Proof. unfold tr_hget_SU_stmt. intros. eapply dsl_hget_spec_SU_; eassumption. Qed.

Lemma tr_hget0_SU_proof : tr_hget0_SU_stmt.
Proof. unfold tr_hget0_SU_stmt. intros. eapply dsl_hget0_spec_SU_; eassumption. Qed.
