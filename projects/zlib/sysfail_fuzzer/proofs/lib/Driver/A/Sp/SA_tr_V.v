(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import SA_tr_J.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require Import SA_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
Definition chk_vmcSA (v : vmc) : vmc :=           
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v) (mv_saw_liberr v) (mv_last_rc v) (mv_n_chk v + 1) (mv_n_fail v)
      (mv_failed v) (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (mv_digest v) (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).
Definition fail_vmcSA (v : vmc) : vmc :=          
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v) (mv_saw_liberr v) (mv_last_rc v) (mv_n_chk v) (mv_n_fail v + 1)
      1 (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (mv_digest v) (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).

Section TrV.
Context {rc : runConstT}.

 
Lemma SA_tr_J_stub : forall (RNG : footprint) (Q : machine_state -> Prop) (a : Z) (R F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  In a [(addr! (AddrAS.f_target_run + 0x73c)); (addr! (AddrAS.f_target_run + 0x930))] ->
  ExecF.evtF psegsAS RNG Q (MS R F (Z_to_bv 64 SA_JOIN) fc None m (seg_rom psegsAS)) ->
  ExecF.evtF psegsAS RNG Q (MS R F (Z_to_bv 64 a) fc None m (seg_rom psegsAS)).
Proof.
  intros RNG Q a R F fc m HIN K. unfold SA_JOIN in *.
  destruct HIN as [<-|[<-|[]]]; (zstep; exact K).
Qed.



Lemma SA_tr_VU : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB : Z)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word),
  mem_inv psegsAS m ->
  rw_cells psegsAS m (S1 + 88) [C8 (Z_to_bv 64 SA_FMT_UNKNOWN)] -> rng RNG (S1 + 88) 8 ->
  ExecF.evtF psegsAS RNG Q (MS (lregs0S GP SPE S1 V FB (Z_to_bv 64 SA_FAIL_TAIL) x5 x6 x7
                                  (Z_to_bv 64 V) (Z_to_bv 64 SA_FMT_UNKNOWN) x12 x13 x14 x15 x16 x17 x19 x20 (Z_to_bv 64 1)
                                  x28 x29 x30 x31)
                            F (Z_to_bv 64 SA_DSL_VNOTE) fc None m (seg_rom psegsAS)) ->
  ExecF.evtF psegsAS RNG Q (MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
                            F (Z_to_bv 64 SA_V_UNKNOWN) fc None m (seg_rom psegsAS)).
Proof.
  intros until x31. intros MI FU RU K. unfold lregs0S in *. unfold SA_V_UNKNOWN, SA_FAIL_TAIL, SA_DSL_VNOTE in *.
   
  zstep. zstep. zstep. zstep. zstep.
  exact K.
Qed.

 
Lemma SA_tr_TF : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB : Z) (v : vmc)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x27 x28 x29 x30 x31 : word),
  AddrAS.img_hi <= V -> V + VSIZE <= 2^64 ->
  VAT psegsAS m V v -> vmc_wf v -> mem_inv psegsAS m -> rng RNG V VSIZE -> mv_n_fail v + 1 < 2^64 ->
  (forall (m' : word -> option byte),
     VAT psegsAS m' V (fail_vmcSA v) -> munch [(V + 128, V + 140)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
     ExecF.evtF psegsAS RNG Q (MS (lregs0Sj GP SPE S1 V FB x1 x5 x6 x7 (Z_to_bv 64 (mv_n_fail v + 1)) x11 x12 x13 x14 x15 x16 x17
                                      x19 x20 (Z_to_bv 64 1) x27 x28 x29 x30 x31)
                               F (Z_to_bv 64 SA_JOIN) fc None m' (seg_rom psegsAS))) ->
  ExecF.evtF psegsAS RNG Q (MS (lregs0Sj GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
                                   x19 x20 (Z_to_bv 64 1) x27 x28 x29 x30 x31)
                            F (Z_to_bv 64 SA_FAIL_TAIL) fc None m (seg_rom psegsAS)).
Proof.
  intros until x31. intros VI VB V0 WF MI RV NB K. unfold lregs0Sj in *. unfold VSIZE in *.
  assert (IH0 : 0 <= AddrAS.img_hi) by (intro HX; vm_compute in HX; discriminate HX).
  pose proof (munch_refl [(V + 128, V + 140)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  pose proof (wf_n_fail v WF) as R4. unfold zu64 in R4.
  unfold SA_FAIL_TAIL, SA_JOIN in *. vat_open V0.
   
  zstep. zstep. zstep. zstep. zstep.
  eapply K; [unfold fail_vmcSA; vat_close; eassumption| eassumption| eassumption| eassumption].
Qed.



Lemma SA_tr_VH : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB : Z) (v : vmc)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word),
  AddrAS.img_hi <= V -> V + VSIZE <= 2^64 ->
  VAT psegsAS m V v -> vmc_wf v -> mem_inv psegsAS m -> rng RNG V VSIZE ->
  rw_cells psegsAS m (S1 + 264) [C8 (Z_to_bv 64 SA_FMT_SHORT)] -> rng RNG (S1 + 264) 8 ->
  (S1 + 264 + 8 <= V \/ V + VSIZE <= S1 + 264) ->
  mv_frame_end v = mv_pc v -> mv_n_chk v + 1 < 2^64 -> mv_n_fail v + 1 < 2^64 ->
  (forall (m' : word -> option byte),
     VAT psegsAS m' V (fail_vmcSA (chk_vmcSA v)) -> munch [(V + 120, V + 140)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
     ExecF.evtF psegsAS RNG Q (MS (lregs0S GP SPE S1 V FB (Z_to_bv 64 (addr! (AddrAS.f_target_run + 0x73c))) x5 x6 x7
                                     (Z_to_bv 64 V) (Z_to_bv 64 SA_FMT_SHORT) x12 (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_pc v))
                                     x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
                               F (Z_to_bv 64 SA_DSL_VNOTE) fc None m' (seg_rom psegsAS))) ->
  ExecF.evtF psegsAS RNG Q (MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
                            F (Z_to_bv 64 SA_VOP_HEAD) fc None m (seg_rom psegsAS)).
Proof.
  intros until x31. intros VI VB V0 WF MI RV FS RS SEP EQ B1 B2 K. unfold lregs0S in *. unfold VSIZE in *.
  assert (IH0 : 0 <= AddrAS.img_hi) by (intro HX; vm_compute in HX; discriminate HX).
  pose proof (munch_refl [(V + 120, V + 140)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_n_chk v WF) as R3. pose proof (wf_n_fail v WF) as R4.
  unfold zu64 in R1, R2, R3, R4.
  unfold SA_VOP_HEAD, SA_DSL_VNOTE in *. vat_open V0.
   
  zstep. zstep. zstep.
  brF_f KB. clear KB.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
   
   
  zstep. zstep. zstep.
  eapply K; [unfold fail_vmcSA, chk_vmcSA; vat_close; eassumption| eassumption| eassumption| eassumption].
Qed.



Lemma SA_tr_V8 : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB n : Z) (v : vmc) (bits : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word),
  AddrAS.img_hi <= V -> V + VSIZE <= 2^64 ->
  VAT psegsAS m V v -> vmc_wf v -> mem_inv psegsAS m -> rng RNG V VSIZE ->
  rw_cells psegsAS m (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 n)] -> 0 <= n < 2^31 -> rng RNG (PAEF_BLOCK + 8) 4 ->
  rw_cells psegsAS m (S1 + 104) [C8 (Z_to_bv 64 SA_FMT_ALLOCS)] -> rng RNG (S1 + 104) 8 ->
  (forall (y12 : word), bv_unsigned y12 mod 2^32 = (n - mv_alloc_base v) mod 2^32 ->
     ExecF.evtF psegsAS RNG Q (MS (lregs0S GP SPE S1 V FB (Z_to_bv 64 (addr! (AddrAS.f_target_run + 0x930))) x5 x6 x7
                                     (Z_to_bv 64 V) (Z_to_bv 64 SA_FMT_ALLOCS) y12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
                               F (Z_to_bv 64 SA_DSL_VNOTE) fc None m (seg_rom psegsAS))) ->
  ExecF.evtF psegsAS RNG Q (MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
                            F (Z_to_bv 64 SA_V_ALLOCS) fc None m (seg_rom psegsAS)).
Proof.
  intros until x31. intros VI VB V0 WF MI RV CNT NB RA FA RFA K. unfold lregs0S in *. unfold VSIZE, PAEF_BLOCK in *.
  pose proof (wf_alloc_base v WF) as R1. unfold zu32 in R1.
   
  lazymatch type of CNT with rw_cells _ _ (?a + 4) _ =>
    let e := eval vm_compute in (a + 4) in change (a + 4) with e in CNT end.
  lazymatch type of RA with rng _ (?a + 8) _ =>
    let e := eval vm_compute in (a + 8) in change (a + 8) with e in RA end.
  unfold SA_V_ALLOCS, SA_DSL_VNOTE in *. vat_open V0.
   
  zstep. zstep. zstep. zstep.
   
  zstep. zstep. zstep. zstep. zstep.
  eapply K.
   
  assert (SW : forall z, bv_swrap 32 z mod 2^32 = z mod 2^32).
  { intros z. unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with (2^31). change (bv_modulus 32) with (2^32).
    pose proof (Z.div_mod (z + 2^31) (2^32) ltac:(lia)) as E.
    replace ((z + 2 ^ 31) mod 2 ^ 32 - 2 ^ 31) with (z + (- ((z + 2^31) / 2^32)) * 2^32) by lia.
    apply Z_mod_plus_full. }
  assert (M64 : forall z, (z mod 2^64) mod 2^32 = z mod 2^32).
  { intros z. apply Z.mod_mod_divide. exists (2^32). reflexivity. }
  assert (D : forall a b, (a mod 2^64 - b mod 2^64) mod 2^32 = (a - b) mod 2^32).
  { intros a b. rewrite (Zminus_mod (a mod 2^64)). rewrite !M64. rewrite <- Zminus_mod. reflexivity. }
  try unfold sx32. rewrite ?unsigned_lit_wrap. rewrite ?M64, ?SW.
  rewrite Zminus_mod. rewrite ?M64, ?SW. rewrite <- Zminus_mod.
  first [reflexivity | apply D | symmetry; apply D].
Qed.



Lemma SA_tr_VC : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB sub : Z) (v : vmc)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word),
  AddrAS.img_hi <= V -> V + VSIZE <= 2^64 ->
  VAT psegsAS m V v -> vmc_wf v -> mem_inv psegsAS m -> rng RNG V VSIZE ->
  rw_cells psegsAS m (S1 + 96) [C8 (Z_to_bv 64 SA_VOP_TABLE)] -> rng RNG (S1 + 96) 8 ->
  (S1 + 96 + 8 <= V \/ V + VSIZE <= S1 + 96) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
  mv_n_chk v + 1 < 2^64 -> 0 <= sub < 256 -> sub <> 0 -> sub <> 8 ->
  (forall (m' : word -> option byte) (y10 y16 : word), 9 <= sub ->
     VAT psegsAS m' V (chk_vmcSA v) -> munch [(V + 120, V + 128)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
     ExecF.evtF psegsAS RNG Q (MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 y10 x11 (Z_to_bv 64 sub) x13 x14 x15 y16 x17
                                     x19 x20 x21 x28 x29 x30 x31)
                               F (Z_to_bv 64 SA_V_UNKNOWN) fc None m' (seg_rom psegsAS))) ->
  (forall (m' : word -> option byte) (y10 y12 y16 : word), 1 <= sub <= 7 ->
     VAT psegsAS m' V (chk_vmcSA v) -> munch [(V + 120, V + 128)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
     ExecF.evtF psegsAS RNG Q (MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 y10 x11 y12 x13 x14 x15 y16 x17
                                     x19 x20 x21 x28 x29 x30 x31)
                               F (Z_to_bv 64 (SA_V_ENTRY sub)) fc None m' (seg_rom psegsAS))) ->
  ExecF.evtF psegsAS RNG Q (MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 x10 x11 (Z_to_bv 64 sub) x13 x14 x15 x16 x17
                                  x19 x20 x21 x28 x29 x30 x31)
                            F (Z_to_bv 64 SA_V_CHK) fc None m (seg_rom psegsAS)).
Proof.
  intros until x31. intros VI VB V0 WF MI RV TB RT SEP RI NC SR S0 S8 KU KT. unfold lregs0S in *. unfold VSIZE in *.
  unfold SA_VOP_TABLE in TB.
  assert (IH0 : 0 <= AddrAS.img_hi) by (intro HX; vm_compute in HX; discriminate HX).
  pose proof (munch_refl [(V + 120, V + 128)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  pose proof (wf_n_chk v WF) as R3. unfold zu64 in R3.
  unfold SA_V_CHK, SA_V_UNKNOWN in *. vat_open V0.
   
  zstep. zstep. zstep. zstep. zstep. zstep.
  destruct (Z.le_gt_cases sub 7) as [LE7|GT7].
  2:{ brF_t KB. clear KB.
      eapply KU; [lia| unfold chk_vmcSA; vat_close; eassumption| eassumption| eassumption| eassumption]. }
  brF_f KB. clear KB.
   
  assert (C7 : sub = 1 \/ sub = 2 \/ sub = 3 \/ sub = 4 \/ sub = 5 \/ sub = 6 \/ sub = 7) by lia.
  destruct C7 as [E|[E|[E|[E|[E|[E|E]]]]]]; subst sub.
  all: zstep; zstep; zstep; zstep; zstep; zstep.
  all: lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ (Z_to_bv 64 ?t) _ _ _ _) =>
         lazymatch goal with KT : context [SA_V_ENTRY ?k] |- _ =>
           let e := eval vm_compute in (SA_V_ENTRY k) in change (Z_to_bv 64 t) with (Z_to_bv 64 e) end end.
  all: eapply KT; [lia| unfold chk_vmcSA; vat_close; eassumption| eassumption| eassumption| eassumption].
Qed.
End TrV.
