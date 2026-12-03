(*                        (               ,            ):                            = the r2 ASan+UBSan twin of the 11-15 both
   text D17b/Both/DUA/Sp/A_tr_JW.v (                     , replay 0): the WALK part of A_tr_J (the 11-15 split by name), same
   lemma names A_tr_J and A_tr_L0x, over the r2 ASan+UBSan pin 82286177 (code read by symbol + offset).
   r2 changes, forced by the r2 code:
   - the join (target_run+0x3648, 5 instructions): ld a0,8(s10) ; ld a1,32(s10) ; sd a1,16(s10) ; bgeu a1,a0 -> the teardown
     target_run+0x3ae0 ; j the loop head target_run+0x610. The 11-15 both join branched the other way (bltu to the loop
     head, else j the teardown), so the branch steps are swapped: another frame = branch not taken then the jump; done =
     branch taken. Like 11-15 both, no `li` at the join (ASan r2 has `li s5,1`).
   - the loop head's spent-budget test (target_run+0x610): ld a0,64(s10) ; ld a1,72(s10) ; bltu a1,a0 (not taken when the
     budget is spent) ; j target_run+0x3a20 (11-15 both: bgeu taken).
   - the register file is r2's (A_tr_J.lregs0 over SP GP SPE S1 V FB); premises as 11-15 (V placement, VAT, wf, mem_inv,
     V inside the footprint). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_tr_J.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section TrJ.
Context {rc : runConstT}.

Lemma A_tr_J : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SP GP SPE S1 V FB : Z) (v : vmc)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
  AddrAU.img_hi <= V -> V + VSIZE <= 2^64 ->
  VAT psegs m V v -> vmc_wf v -> mem_inv psegs m -> ExecF.rng RNG V VSIZE ->
  (* exit 1: another frame: back to the loop head *)
  (forall (m' : word -> option byte), mv_frame_end v < mv_prog_len v ->
     VAT psegs m' V (set_pc v (mv_frame_end v)) -> munch [(V + 16, V + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     ExecF.evtF psegs RNG Q (MS (lregs0 SP GP SPE S1 V FB x1 x5 x6 x7 (Z_to_bv 64 (mv_prog_len v)) (Z_to_bv 64 (mv_frame_end v))
                                   x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
                            F (Z_to_bv 64 A_TR_LOOP0) fc None m' (seg_rom psegs))) ->
  (* exit 2: the program is consumed: to the teardown *)
  (forall (m' : word -> option byte), mv_prog_len v <= mv_frame_end v ->
     VAT psegs m' V (set_pc v (mv_frame_end v)) -> munch [(V + 16, V + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     ExecF.evtF psegs RNG Q (MS (lregs0 SP GP SPE S1 V FB x1 x5 x6 x7 (Z_to_bv 64 (mv_prog_len v)) (Z_to_bv 64 (mv_frame_end v))
                                   x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
                            F (Z_to_bv 64 A_TR_TD0) fc None m' (seg_rom psegs))) ->
  ExecF.evtF psegs RNG Q (MS (lregs0 SP GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
                            F (Z_to_bv 64 A_TR_JOIN0) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros VI VB V0 WF MI RV K1 K2. unfold lregs0 in *. unfold VSIZE in *.
  pose proof (munch_refl [(V + 16, V + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_prog_len v WF) as R1. pose proof (wf_frame_end v WF) as R2. unfold zu64 in R1, R2.
  unfold A_TR_JOIN0. vat_open V0.
  (* ld a0,8(s10) ; ld a1,32(s10) ; sd a1,16(s10) ; bgeu a1,a0 *)
  zstep. zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_frame_end v) (mv_prog_len v)) as [LT|GE].
  - brF_f K. clear K. zstep.
    eapply K1; [exact LT| vat_close; eassumption| eassumption| eassumption| eassumption].
  - brF_t K. clear K.
    eapply K2; [exact GE| vat_close; eassumption| eassumption| eassumption| eassumption].
Qed.

(** the loop head's budget test when the budget is spent: straight to the unreached count, memory untouched *)
Lemma A_tr_L0x : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SP GP SPE S1 V FB : Z) (v : vmc)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
  AddrAU.img_hi <= V -> V + VSIZE <= 2^64 -> VAT psegs m V v -> vmc_wf v -> ExecF.rng RNG V VSIZE ->
  mv_step_max v <= mv_budget v ->
  Q (MS (lregs0 SP GP SPE S1 V FB x1 x5 x6 x7 (Z_to_bv 64 (mv_step_max v)) (Z_to_bv 64 (mv_budget v))
                x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
        F (Z_to_bv 64 A_TR_UNR0) fc None m (seg_rom psegs)) ->
  ExecF.evtF psegs RNG Q (MS (lregs0 SP GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
                            F (Z_to_bv 64 A_TR_LOOP0) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros VI VB V0 WF RV LE KQ. unfold lregs0 in *. unfold VSIZE in *.
  pose proof (wf_step_max v WF) as R1. pose proof (wf_budget v WF) as R2. unfold zu64 in R1, R2.
  unfold A_TR_LOOP0, A_TR_UNR0 in *. vat_open V0.
  (* ld a0,64(s10) ; ld a1,72(s10) ; bltu a1,a0 (not taken) ; j *)
  zstep. zstep. zstep.
  brF_f K. clear K. zstep. apply ExecF.evtF_done. exact KQ.
Qed.
End TrJ.
