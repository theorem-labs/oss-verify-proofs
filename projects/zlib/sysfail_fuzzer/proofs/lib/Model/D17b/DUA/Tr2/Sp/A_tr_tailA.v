(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StepF.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
Local Ltac brF_t K :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K; [ zify_cond K | exfalso; zify_cond K; lia ]
  end.
Local Ltac brF_f K :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K; [ exfalso; zify_cond K; lia | zify_cond K ]
  end.

Definition A_T_CLAMP : Z := (addr! (AddrA.f_target_run + 0x5660)).
Definition A_T_TAIL  : Z := (addr! (AddrA.f_target_run + 0x566c)).
Definition A_T_JOIN  : Z := (addr! (AddrA.f_target_run + 0x56cc)).    



Definition tregs (S1 V : Z)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word)
    : bvmap 5 word :=
  mkR x1 (Z_to_bv 64 S1) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
      (Z_to_bv 64 V) x27 x28 x29 x30 x31.

 
Definition acct_digestA (d op rc : Z) : Z :=
  (Z.lxor ((Z.lxor d op * A_FNV_PRIME) mod 18446744073709551616) rc * A_FNV_PRIME) mod 18446744073709551616.

Definition acct_vmcA (v : vmc) (op rc : Z) : vmc :=
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v)
      (if rc =? 0 then mv_n_ok v + 1 else mv_n_ok v)
      (if rc =? 1 then mv_n_liberr v + 1 else mv_n_liberr v)
      (if (rc =? 0) || (rc =? 1) then mv_n_skip v else mv_n_skip v + 1)%bool
      (if rc =? 1 then 1 else mv_saw_liberr v)
      rc (mv_n_chk v) (mv_n_fail v)
      (mv_failed v) (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (acct_digestA (mv_digest v) op rc) (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).

 
Definition norm_rcA (r : Z) : Z := if r <? 2 then r else 2.
Lemma norm_rcA_range : forall r, 0 <= r -> 0 <= norm_rcA r <= 2.
Proof. intros r H. unfold norm_rcA. destruct (Z.ltb_spec r 2); lia. Qed.

 
Lemma A_tr_tail : forall (RNG : footprint) (Q : machine_state -> Prop) (S1 V op rc B160 : Z) (v : vmc)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x25 x27 x28 x29 x30 x31 : word),
  AddrA.img_hi <= V -> V + VSIZE <= 2^64 -> VAT psegs m V v -> vmc_wf v -> rng RNG V VSIZE -> mem_inv psegs m ->
  0 <= S1 -> (V + VSIZE <= S1 \/ S1 + 704 <= V) -> S1 + 704 <= 2^64 -> rng RNG S1 672 ->
  rw_cells psegs m (S1 + 384) [C8 (Z_to_bv 64 (V + 88))] ->
  rw_cells psegs m (S1 + 416) [C8 (Z_to_bv 64 (V + 104))] ->
  rw_cells psegs m (S1 + 520) [C8 (Z_to_bv 64 B160)] ->
  rw_cells psegs m (S1 + 528) [C8 (Z_to_bv 64 A_FNV_PRIME)] ->
  0 <= op < 256 -> 0 <= rc <= 2 ->
  mv_n_ok v + 1 < 2^64 -> mv_n_liberr v + 1 < 2^64 -> mv_n_skip v + 1 < 2^64 ->
  (forall (m' : word -> option byte) (y10 y11 y12 : word),
     VAT psegs m' V (acct_vmcA v op rc) -> munch [(V + 88, V + 120); (V + 160, V + 168)] m m' -> wmono psegs m m' ->
     mem_inv psegs m' ->
     evtF psegs RNG Q
       (MS (tregs S1 V x1 x3 x4 x5 x6 x7 x8 y10 y11 y12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 op) x21 x22 x23
                  (Z_to_bv 64 B160) x25 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 A_T_JOIN) fc None m' (seg_rom psegs))) ->
  evtF psegs RNG Q (MS (tregs S1 V x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 op) x21 x22 x23
                              (Z_to_bv 64 rc) x25 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 A_T_TAIL) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros VI VB V0 WF RV MI S10 VS1 S1B RS SL384 SL416 SL520 SL528 OB RB B1 B2 B3 K.
  unfold tregs in *. unfold VSIZE in *.
  pose proof (munch_refl [(V + 88, V + 120); (V + 160, V + 168)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_digest v WF) as R1. pose proof (wf_n_ok v WF) as R2. pose proof (wf_n_liberr v WF) as R3.
  pose proof (wf_n_skip v WF) as R4. unfold zu64 in R1, R2, R3, R4.
  unfold A_T_TAIL. vat_open V0. unfold A_FNV_PRIME in *.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
   
  zstep. destruct (Z.eq_dec rc 1) as [E1|N1].
  { brF_t Br1. clear Br1. subst rc.
     
    zstep. zstep. zstep. zstep. zstep. zstep.
    eapply K; [| | exact WM| exact MI].
    - unfold acct_vmcA, acct_digestA, A_FNV_PRIME. cbn [Z.eqb orb]. vat_close.
      rewrite Z_to_bv_mod64'. exact V0.
    - eapply munch_weaken; [| exact MU]. unfold sub_fp; cbn [outside]; intros; lia. }
  brF_f Br1. clear Br1.
   
  zstep. destruct (Z.eq_dec rc 0) as [E0|N0].
  { brF_f Br0. clear Br0. subst rc.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply K; [| | exact WM| exact MI].
    - unfold acct_vmcA, acct_digestA, A_FNV_PRIME. cbn [Z.eqb orb]. vat_close.
      rewrite Z_to_bv_mod64'. exact V0.
    - eapply munch_weaken; [| exact MU]. unfold sub_fp; cbn [outside]; intros; lia. }
  brF_t Br0. clear Br0. assert (E2 : rc = 2) by lia. subst rc.
   
  zstep. zstep. zstep. zstep. zstep. zstep.
  eapply K; [| | exact WM| exact MI].
  - unfold acct_vmcA, acct_digestA, A_FNV_PRIME. cbn [Z.eqb orb]. vat_close.
    rewrite Z_to_bv_mod64'. exact V0.
  - eapply munch_weaken; [| exact MU]. unfold sub_fp; cbn [outside]; intros; lia.
Qed.

 
Lemma A_tr_clamp : forall (RNG : footprint) (Q : machine_state -> Prop) (S1 V r : Z)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x27 x28 x29 x30 x31 : word),
  0 <= r < 2^64 ->
  (forall (y10 : word),
     evtF psegs RNG Q
       (MS (tregs S1 V x1 x3 x4 x5 x6 x7 x8 y10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                  (Z_to_bv 64 (norm_rcA r)) x25 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 A_T_TAIL) fc None m (seg_rom psegs))) ->
  evtF psegs RNG Q (MS (tregs S1 V x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                              (Z_to_bv 64 r) x25 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 A_T_CLAMP) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RB K. unfold tregs in *. unfold A_T_CLAMP, norm_rcA in *.
   
  zstep. zstep.
  destruct (Z.ltb_spec r 2) as [LT|GE].
  - brF_t Br. clear Br. eapply K.
  - brF_f Br. clear Br.
     
    zstep. eapply K.
Qed.



Definition set_drcA (v : vmc) (dg rc : Z) : vmc :=
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v) (mv_saw_liberr v) rc (mv_n_chk v) (mv_n_fail v)
      (mv_failed v) (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) dg (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).

 
Lemma set_drcA_wf : forall v dg rc, vmc_wf v -> 0 <= dg < 2^64 -> 0 <= rc <= 2 -> vmc_wf (set_drcA v dg rc).
Proof.
  intros v dg rc W D R. destruct W. unfold set_drcA.
  constructor; cbn [mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max
                     mv_budget mv_steps mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed
                     mv_alloc_base mv_out_bytes mv_out_written mv_digest mv_rng mv_arena mv_live mv_h mv_bits mv_nbits
                     mv_scratch]; try assumption; unfold zu64, zi31; lia.
Qed.



Definition A_T_CNT0 : Z := (addr! (AddrA.f_target_run + 0x5698)).    
Definition A_T_CNT2 : Z := (addr! (AddrA.f_target_run + 0x56a0)).    
Definition A_T_CNT1 : Z := (addr! (AddrA.f_target_run + 0x56b4)).    

 
Definition inc_okA (v : vmc) : vmc :=
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v) (mv_n_ok v + 1) (mv_n_liberr v) (mv_n_skip v) (mv_saw_liberr v) (mv_last_rc v) (mv_n_chk v) (mv_n_fail v)
      (mv_failed v) (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (mv_digest v) (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).
Definition inc_skipA (v : vmc) : vmc :=
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v + 1) (mv_saw_liberr v) (mv_last_rc v) (mv_n_chk v) (mv_n_fail v)
      (mv_failed v) (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (mv_digest v) (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).
Definition inc_liberrA (v : vmc) : vmc :=
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v) (mv_n_ok v) (mv_n_liberr v + 1) (mv_n_skip v) 1 (mv_last_rc v) (mv_n_chk v) (mv_n_fail v)
      (mv_failed v) (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (mv_digest v) (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).

 
Lemma A_tr_cnt0 : forall (RNG : footprint) (Q : machine_state -> Prop) (S1 V B160 : Z) (v : vmc)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
  AddrA.img_hi <= V -> V + VSIZE <= 2^64 -> VAT psegs m V v -> vmc_wf v -> rng RNG V VSIZE -> mem_inv psegs m ->
  0 <= S1 -> (V + VSIZE <= S1 \/ S1 + 704 <= V) -> S1 + 704 <= 2^64 -> rng RNG S1 672 ->
  rw_cells psegs m (S1 + 384) [C8 (Z_to_bv 64 (V + 88))] ->
  rw_cells psegs m (S1 + 520) [C8 (Z_to_bv 64 B160)] ->
  mv_n_ok v + 1 < 2^64 ->
  (forall (m' : word -> option byte) (y10 y11 : word),
     VAT psegs m' V (inc_okA v) -> munch [(V + 88, V + 120)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evtF psegs RNG Q
       (MS (tregs S1 V x1 x3 x4 x5 x6 x7 x8 y10 y11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                  (Z_to_bv 64 B160) x25 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 A_T_JOIN) fc None m' (seg_rom psegs))) ->
  evtF psegs RNG Q (MS (tregs S1 V x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                              x25 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 A_T_CNT0) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros VI VB V0 WF RV MI S10 VS1 S1B RS SL384 SL520 B1 K.
  unfold tregs in *. unfold VSIZE in *.
  pose proof (munch_refl [(V + 88, V + 120)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_n_ok v WF) as R2. unfold zu64 in R2.
  unfold A_T_CNT0. vat_open V0.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  eapply K; [| | exact WM| exact MI].
  - unfold inc_okA. vat_close. exact V0.
  - eapply munch_weaken; [| exact MU]. unfold sub_fp; cbn [outside]; intros; lia.
Qed.

 
Lemma A_tr_cnt2 : forall (RNG : footprint) (Q : machine_state -> Prop) (S1 V B160 : Z) (v : vmc)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
  AddrA.img_hi <= V -> V + VSIZE <= 2^64 -> VAT psegs m V v -> vmc_wf v -> rng RNG V VSIZE -> mem_inv psegs m ->
  0 <= S1 -> (V + VSIZE <= S1 \/ S1 + 704 <= V) -> S1 + 704 <= 2^64 -> rng RNG S1 672 ->
  rw_cells psegs m (S1 + 416) [C8 (Z_to_bv 64 (V + 104))] ->
  rw_cells psegs m (S1 + 520) [C8 (Z_to_bv 64 B160)] ->
  mv_n_skip v + 1 < 2^64 ->
  (forall (m' : word -> option byte) (y10 y11 : word),
     VAT psegs m' V (inc_skipA v) -> munch [(V + 88, V + 120)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evtF psegs RNG Q
       (MS (tregs S1 V x1 x3 x4 x5 x6 x7 x8 y10 y11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                  (Z_to_bv 64 B160) x25 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 A_T_JOIN) fc None m' (seg_rom psegs))) ->
  evtF psegs RNG Q (MS (tregs S1 V x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                              x25 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 A_T_CNT2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros VI VB V0 WF RV MI S10 VS1 S1B RS SL416 SL520 B3 K.
  unfold tregs in *. unfold VSIZE in *.
  pose proof (munch_refl [(V + 88, V + 120)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_n_skip v WF) as R4. unfold zu64 in R4.
  unfold A_T_CNT2. vat_open V0.
   
  zstep. zstep. zstep. zstep. zstep. zstep.
  eapply K; [| | exact WM| exact MI].
  - unfold inc_skipA. vat_close. exact V0.
  - eapply munch_weaken; [| exact MU]. unfold sub_fp; cbn [outside]; intros; lia.
Qed.

 
Lemma A_tr_cnt1 : forall (RNG : footprint) (Q : machine_state -> Prop) (S1 V B160 : Z) (v : vmc)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
  AddrA.img_hi <= V -> V + VSIZE <= 2^64 -> VAT psegs m V v -> vmc_wf v -> rng RNG V VSIZE -> mem_inv psegs m ->
  0 <= S1 -> (V + VSIZE <= S1 \/ S1 + 704 <= V) -> S1 + 704 <= 2^64 -> rng RNG S1 672 ->
  rw_cells psegs m (S1 + 520) [C8 (Z_to_bv 64 B160)] ->
  mv_n_liberr v + 1 < 2^64 ->
  (forall (m' : word -> option byte) (y10 y11 : word),
     VAT psegs m' V (inc_liberrA v) -> munch [(V + 88, V + 120)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evtF psegs RNG Q
       (MS (tregs S1 V x1 x3 x4 x5 x6 x7 x8 y10 y11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                  (Z_to_bv 64 B160) x25 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 A_T_JOIN) fc None m' (seg_rom psegs))) ->
  evtF psegs RNG Q (MS (tregs S1 V x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                              x25 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 A_T_CNT1) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros VI VB V0 WF RV MI S10 VS1 S1B RS SL520 B2 K.
  unfold tregs in *. unfold VSIZE in *.
  pose proof (munch_refl [(V + 88, V + 120)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_n_liberr v WF) as R3. unfold zu64 in R3.
  unfold A_T_CNT1. vat_open V0.
   
  zstep. zstep. zstep. zstep. zstep. zstep.
  eapply K; [| | exact WM| exact MI].
  - unfold inc_liberrA. vat_close. exact V0.
  - eapply munch_weaken; [| exact MU]. unfold sub_fp; cbn [outside]; intros; lia.
Qed.

 
Lemma acct_cnt0 : forall v op, inc_okA (set_drcA v (acct_digestA (mv_digest v) op 0) 0) = acct_vmcA v op 0.
Proof. reflexivity. Qed.
Lemma acct_cnt1 : forall v op, inc_liberrA (set_drcA v (acct_digestA (mv_digest v) op 1) 1) = acct_vmcA v op 1.
Proof. reflexivity. Qed.
Lemma acct_cnt2 : forall v op, inc_skipA (set_drcA v (acct_digestA (mv_digest v) op 2) 2) = acct_vmcA v op 2.
Proof. reflexivity. Qed.
