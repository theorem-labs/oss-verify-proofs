(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMallocRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import HclearListS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
 
 
Definition S_C_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0x53c)).         
Definition S_C_RET_HGET : Z := (addr! (AddrPS.f_dsl_step + 0x550)).      
Definition S_C_RET_CLOSE : Z := (addr! (AddrPS.f_dsl_step + 0x56c)).     
Definition S_C_SCAN : Z := (addr! (AddrPS.f_dsl_step + 0x28ac)).         
Definition S_C_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x2a04)).         
Definition S_C_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x2a1c)).     
Definition S_FMT_CLOSE : Z := AddrPS.a_dsl_step_66.    
#[local] Abbreviation RERRNO := RMallocRep.RERRNO (only parsing).
#[local] Abbreviation RATP := RMallocRep.RATP (only parsing).

Lemma S_C_ENTRY_arm : S_C_ENTRY = S_ARM_ENTRY 34.
Proof. vm_compute. reflexivity. Qed.

 
Definition slot_isP (hs : list (Z * Z * Z)) (i kind p : Z) : Prop :=
  exists n, nth_error hs (Z.to_nat i) = Some (kind, p, n).

 
 
 
Lemma s34_s0 : forall (Q : machine_state -> Prop) (sp : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (u : word)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= sp -> sp + 336 < 2^64 ->
  rw_cells psegsS m (sp + 112) [C8 u] -> mem_inv psegsS m ->
  (forall m' : word -> option byte,
     rw_cells psegsS m' (sp + 112) [C8 (Z_to_bv 64 0)] -> munch [(sp + 112, sp + 120)] m m' -> wmono psegsS m m' ->
     mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_C_RET_HGET) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 6)
                      (Z_to_bv 64 (sp + 112)) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrPS.f_dsl_hget) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_C_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SPL SPH C0 MI K. unfold S_C_ENTRY, S_C_RET_HGET in *.
  pose proof (munch_refl [(sp + 112, sp + 120)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  zstep. zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

 
 
 
Lemma s34_skip : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_C_RET_HGET) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_DEPI, S_C_RET_HGET in *.
  zstep. br_t G0. clear G0. zstep. zstep. exact K.
Qed.

 
 
 
Lemma s34_s1 : forall (Q : machine_state -> Prop) (sp p fd : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (e0 hi : word)
    (x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= sp -> sp + 336 < 2^64 -> 0 < p < 2^64 -> -2^31 <= fd < 2^31 ->
  rw_cells psegsS m RERRNO [C4 e0] -> rw_cells psegsS m (sp + 112) [C4 (Z_to_bv 64 fd); C4 hi] -> mem_inv psegsS m ->
  (forall m' : word -> option byte,
     rw_cells psegsS m' RERRNO [C4 (Z_to_bv 64 0)] -> munch [(RERRNO, RERRNO + 4)] m m' -> wmono psegsS m m' ->
     mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_C_RET_CLOSE) (Z_to_bv 64 sp) x3 (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 (Z_to_bv 64 fd)
                      x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 p) (Z_to_bv 64 RERRNO)
                      x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrPS.f_tramp_sysm_close) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 (Z_to_bv 64 p) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_C_RET_HGET) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SPL SPH PR FR CE CO MI K. unfold S_C_RET_HGET, S_C_RET_CLOSE in *.
  pose proof (munch_refl [(RERRNO, RERRNO + 4)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold RERRNO, RATP in *.
  zstep. br_f G0. clear G0.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (sx32_small fd) by lia.
  zstep.
  eapply K; eassumption.
Qed.

 


 
Lemma s34_s2 : forall (Q : machine_state -> Prop) (vA r e : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  r = 0 \/ r = -1 -> 0 <= e < 2^31 -> 0 <= vA -> vA + 648 < 2^64 ->
  rw_cells psegsS m RERRNO [C4 (Z_to_bv 64 e)] ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 r) (Z_to_bv 64 (vA + 24 * 0 + 200))
                   (Z_to_bv 64 (16 - 0)) (Z_to_bv 64 6) x13 (Z_to_bv 64 (if r =? 0 then 0 else e)) x15 x16 x17
                   x18 (Z_to_bv 64 RERRNO) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_C_SCAN) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 RERRNO) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_C_RET_CLOSE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros R ER VL VH CE K. unfold S_C_RET_CLOSE, S_C_SCAN in *.
  replace (vA + 24 * 0 + 200) with (vA + 200) in K by lia. replace (16 - 0) with 16 in K by lia.
  unfold RERRNO in *.
  destruct R as [-> | ->]; cbn [Z.eqb] in K.
  - zstep. zstep. br_f G0. clear G0. zstep. zstep. zstep. zstep. zstep. exact K.
  - zstep. zstep. br_t G0. clear G0. zstep. rewrite (sx32_small e) by lia. zstep. zstep. zstep. zstep. exact K.
Qed.

 
 
 
Section Scan34.
  Variables (Q : machine_state -> Prop) (vA p : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word).
  Hypothesis V : VAT psegsS m vA v.
  Hypothesis WF : vmc_wf v.
  Hypothesis VP : 0 <= vA.
  Hypothesis VB : vA + VSIZE < 2^64.
  Hypothesis MI : mem_inv psegsS m.
  Hypothesis HP : 0 <= p < 2^64.
  Hypothesis KN : (forall i, 0 <= i < 16 -> ~ slot_isP (mv_h v) i 6 p) ->
    forall (y13 : word),
      evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 (vA + 24 * 16 + 200)) (Z_to_bv 64 0)
                       (Z_to_bv 64 6) y13 x14 x15 x16 x17 (Z_to_bv 64 p) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 S_C_NOTE) fc None m (seg_rom psegsS)).
  Hypothesis KF : forall i, 0 <= i < 16 -> slot_isP (mv_h v) i 6 p -> (forall j, 0 <= j < i -> ~ slot_isP (mv_h v) j 6 p) ->
    forall (m' : word -> option byte) (y13 : word),
      VAT psegsS m' vA (set_h v (hclear_list (mv_h v) (Z.to_nat i))) ->
      munch [(vA + 192 + 24 * i, vA + 192 + 24 * i + 24)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
      evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 (vA + 24 * i + 200)) (Z_to_bv 64 (16 - i))
                       (Z_to_bv 64 6) y13 x14 x15 x16 x17 (Z_to_bv 64 p) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 S_C_NOTE) fc None m' (seg_rom psegsS)).

   
  Lemma sfp_loop : forall (c : nat) (i : Z) (y13 : word),
    (c + Z.to_nat i = 16)%nat -> (0 < c)%nat -> 0 <= i ->
    (forall j, 0 <= j < i -> ~ slot_isP (mv_h v) j 6 p) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 (vA + 24 * i + 200)) (Z_to_bv 64 (16 - i))
                     (Z_to_bv 64 6) y13 x14 x15 x16 x17 (Z_to_bv 64 p) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S_C_SCAN) fc None m (seg_rom psegsS)).
  Proof.
    induction c as [|c IH]; intros i y13 Hc Hc0 Hi NO; [lia|].
    unfold VSIZE, VH_OFF, S_C_SCAN, S_C_NOTE in *.
    pose proof (wf_h_len v WF) as HL. unfold NHANDLES in HL.
    assert (Hi16 : i < 16) by lia.
    destruct (nth_error (mv_h v) (Z.to_nat i)) as [e|] eqn:NE; [| apply nth_error_None in NE; lia].
    destruct (nth_error_split (mv_h v) (Z.to_nat i) _ NE) as (pre & post & SPLIT & LPRE).
    pose proof (wf_h v WF) as WH. rewrite SPLIT in WH. apply Forall_app in WH. destruct WH as [_ WH].
    inversion WH as [|e' l We Wpost]; subst e' l.
    destruct e as [[kj pj] nj]. cbn in We. destruct We as (Wk & Wp & Wn). unfold zi31, zu64 in Wk, Wp, Wn.
    pose proof (proj1 (VAT_hsplit psegsS m vA v ltac:(unfold NHANDLES; exact HL)) V) as (VLO & VH & VHI).
    rewrite SPLIT in VH. apply (proj1 (hcells_split3 psegsS m (vA + 192) pre (kj, pj, nj) post)) in VH.
    destruct VH as (VH1 & VE & VH2).
    rewrite LPRE, Z2Nat.id in VE, VH2 by lia. unfold hcell in VE.
    replace (vA + 192 + 24 * i) with (vA + 24 * i + 192) in VE by lia.
     
    assert (STEP : forall (z13 : word), ~ slot_isP (mv_h v) i 6 p ->
      evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 (vA + 24 * i + 200)) (Z_to_bv 64 (16 - i))
                       (Z_to_bv 64 6) z13 x14 x15 x16 x17 (Z_to_bv 64 p) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x28bc))) fc None m (seg_rom psegsS))).
    { intros z13 NI. zstep. try replace (16 - i + -1) with (16 - (i + 1)) by lia. try replace (15 - i) with (16 - (i + 1)) by lia.
      zstep. try replace (vA + 24 * i + 200 + 24) with (vA + 24 * (i + 1) + 200) by lia.
      try replace (vA + 24 * i + 224) with (vA + 24 * (i + 1) + 200) by lia. zstep.
      destruct (Z.eq_dec (i + 1) 16) as [LAST|MORE].
      - br_f G4. clear G4. zstep.
        replace (vA + 24 * (i + 1) + 200) with (vA + 24 * 16 + 200) by lia. replace (16 - (i + 1)) with 0 by lia.
        apply KN. intros j Hj. destruct (Z.eq_dec j i) as [->|NJ]; [exact NI|]. apply NO. lia.
      - br_t G4. clear G4.
        apply (IH (i + 1)); try lia.
        intros j Hj. destruct (Z.eq_dec j i) as [->|NJ]; [exact NI|]. apply NO. lia. }
     
    zstep. rewrite (sx32_small kj) by lia.
    zstep.
    destruct (Z.eq_dec kj 6) as [EK|NK].
    2: { br_t G1. clear G1. apply STEP. intros (nn & Hn). rewrite NE in Hn. inversion Hn. lia. }
    br_f G1. clear G1. subst kj.
     
    zstep. zstep.
    destruct (Z.eq_dec pj p) as [EP|NP].
    2: { br_f G2. clear G2. apply STEP. intros (nn & Hn). rewrite NE in Hn. inversion Hn. lia. }
    br_t G2. clear G2. subst pj.
     
    pose proof (munch_refl [(vA + 192 + 24 * i, vA + 192 + 24 * i + 24)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    pose proof (conj VLO (conj VH1 (conj VH2 VHI))) as KEEP. clear VLO VH1 VH2 VHI.
    zstep. zstep. zstep.
    destruct KEEP as (VLO & VH1 & VH2 & VHI).
    replace (vA + 24 * i + 192) with (vA + 192 + 24 * i) in VE by lia.
    assert (HC : hclear_list (mv_h v) (Z.to_nat i) = pre ++ hzero :: post).
    { unfold hclear_list. rewrite SPLIT. rewrite firstn_app, LPRE, firstn_all2, Nat.sub_diag by lia. cbn [firstn].
      rewrite app_nil_r.
      rewrite skipn_app, LPRE. replace (S (Z.to_nat i) - Z.to_nat i)%nat with 1%nat by lia.
      rewrite (skipn_all2 pre) by lia. reflexivity. }
    assert (HCL : length (hclear_list (mv_h v) (Z.to_nat i)) = NHANDLES).
    { rewrite hclear_list_length; [unfold NHANDLES; exact HL|]. rewrite HL. lia. }
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (V' : VAT psegsS mx vA (set_h v (hclear_list (mv_h v) (Z.to_nat i)))) end.
    { apply (proj2 (VAT_hsplit psegsS _ vA (set_h v (hclear_list (mv_h v) (Z.to_nat i))) HCL)).
      cbn [mv_h set_h]. rewrite HC.
      split; [| split].
      - eapply rw_cells_transport; [exact VLO| exact MU| exact WM| cbn; lia].
      - apply (proj2 (hcells_split3 psegsS _ (vA + 192) pre hzero post)). rewrite LPRE, Z2Nat.id by lia.
        split; [| split].
        + eapply rw_cells_transport; [exact VH1| exact MU| exact WM| cbn; rewrite hcells_size, LPRE, Nat2Z.inj_mul, Z2Nat.id by lia; cbn; lia].
        + unfold hcell, hzero. exact VE.
        + eapply rw_cells_transport; [exact VH2| exact MU| exact WM| cbn; lia].
      - eapply rw_cells_transport; [exact VHI| exact MU| exact WM| cbn; lia]. }
    clear VLO VH1 VE VH2 VHI.
    eapply (KF i); [lia | exists nj; exact NE | exact NO | exact V' | exact MU | exact WM | assumption].
  Qed.
End Scan34.

 
Lemma s34_scan : forall (Q : machine_state -> Prop) (vA p : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsS m vA v -> vmc_wf v -> 0 <= vA -> vA + VSIZE < 2^64 -> mem_inv psegsS m -> 0 <= p < 2^64 ->
  ((forall i, 0 <= i < 16 -> ~ slot_isP (mv_h v) i 6 p) ->
    forall (y13 : word),
      evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 (vA + 24 * 16 + 200)) (Z_to_bv 64 0)
                       (Z_to_bv 64 6) y13 x14 x15 x16 x17 (Z_to_bv 64 p) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 S_C_NOTE) fc None m (seg_rom psegsS))) ->
  (forall i, 0 <= i < 16 -> slot_isP (mv_h v) i 6 p -> (forall j, 0 <= j < i -> ~ slot_isP (mv_h v) j 6 p) ->
    forall (m' : word -> option byte) (y13 : word),
      VAT psegsS m' vA (set_h v (hclear_list (mv_h v) (Z.to_nat i))) ->
      munch [(vA + 192 + 24 * i, vA + 192 + 24 * i + 24)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
      evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 (vA + 24 * i + 200)) (Z_to_bv 64 (16 - i))
                       (Z_to_bv 64 6) y13 x14 x15 x16 x17 (Z_to_bv 64 p) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 S_C_NOTE) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 (vA + 24 * 0 + 200)) (Z_to_bv 64 (16 - 0))
                   (Z_to_bv 64 6) x13 x14 x15 x16 x17 (Z_to_bv 64 p) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_C_SCAN) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros V WF VP VB MI HP KN KF.
  eapply sfp_loop with (c := 16%nat) (i := 0); try eassumption; try lia.
  all: try (intros j Hj; lia).
Qed.

 
 
 
Lemma s34_s4 : forall (Q : machine_state -> Prop) (sp fd : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (hi : word)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= sp -> sp + 336 < 2^64 -> -2^31 <= fd < 2^31 ->
  rw_cells psegsS m (sp + 112) [C4 (Z_to_bv 64 fd); C4 hi] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_C_RET_NOTE) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S_FMT_CLOSE)
                   (Z_to_bv 64 fd) x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_dsl_note) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_C_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SPL SPH FR CO K. unfold S_C_NOTE, S_C_RET_NOTE, S_FMT_CLOSE in *.
  zstep. rewrite (sx32_small fd) by lia.
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
 
 
Lemma s34_s5 : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  r = 0 \/ r = -1 ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if r =? 0 then 0 else 1)) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 r) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_C_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros R K. unfold S_DEPI, S_C_RET_NOTE in *.
  destruct R as [-> | ->]; cbn [Z.eqb] in K; zstep; zstep; exact K.
Qed.
