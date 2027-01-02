(*                          (                 ,           's assignment       ;            ,    ,    ): D17b/DUA/Tr2/Sp/A_tr_J.v =
   the r2 twin of the 11-15 ASan                      (       , replay-free; base text relabelled by           's               
   the cut points JOIN target_run+0x56cc, LOOP target_run+0x830, TD target_run+0x6094, UNR target_run+0x5ff0), same names
   (A_TR_JOIN0, A_TR_LOOP0, A_TR_TD0, A_TR_UNR0, lregs0, lregs0j, A_tr_J, A_tr_L0x), over the r2 ASan pin          (code read
   by symbol + offset).
   r2 changes, FORCED by the r2 code and the r2 register roles (ASpInv.lregsA, A_SegBase.jregsA):
   - the join (target_run+0x56cc, 6 instructions): ld a0,8(s10) ; ld a1,32(s10) ; sd a1,16(s10) ; li s5,1 ;
     bgeu a1,a0 -> target_run+0x6094 ; j target_run+0x830. V is in s10 (11-15: s11) and s5 := 1 by li (11-15: ld s5,520(s1),
     the frame word 0x4010). So A_tr_J no longer takes the frame word at S1+520, the frame footprint (rng RNG S1 672) or
     the 11-15 placement premises V + VSIZE <= S1 / S1 + 704 <= 2^47: the walk touches only V. Premises are only dropped.
   - the register files are r2's: lregs0 = s5 1, s6 SHB, s7 shadow_of FB, s8 FB + 160, s9 V + 576, s10 V, s11 V + 192
     (s2 s3 s4 free), lregs0j the same with s5 free, over the fake frame base FB (the 11-15 files took the raw shadow value
     SHF and had s5 0x4010, s6 the FNV basis, s7 SHF, s8 SHB, s9 1, s10 V + 576, s11 V). So ASpInv.lregsA F SPE .. and
     A_SegBase.jregsA F SPE .. are lregs0 / lregs0j (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) .. by unfolding.
   - the loop head's spent-budget test (target_run+0x830): ld a0,64(s10) ; ld a1,72(s10) ; bltu a1,a0 (not taken) ;
     j target_run+0x5ff0: the 11-15 shape, V in s10. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition A_TR_JOIN0 : Z := AddrA.f_target_run + 0x56cc.
Definition A_TR_LOOP0 : Z := AddrA.f_target_run + 0x830.
Definition A_TR_TD0 : Z := AddrA.f_target_run + 0x6094.
Definition A_TR_UNR0 : Z := AddrA.f_target_run + 0x5ff0.

(** the loop's register file over raw values (ASpInv.lregsA unfolds to it): sp = s1 = S1, s0 = SPE, s5 = 1, s6 = SHB,
    s7 = shadow_of FB, s8 = FB + 160, s9 = V + 576, s10 = V, s11 = V + 192; s2, s3, s4 free *)
Definition lregs0 (GP SPE S1 V FB : Z)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (Z_to_bv 64 S1) (Z_to_bv 64 GP) (Z_to_bv 64 RATP_A) x5 x6 x7 (Z_to_bv 64 SPE) (Z_to_bv 64 S1) x10 x11 x12 x13 x14 x15 x16 x17
      x18 x19 x20 (Z_to_bv 64 1) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of FB)) (Z_to_bv 64 (FB + 160)) (Z_to_bv 64 (V + 576))
      (Z_to_bv 64 V) (Z_to_bv 64 (V + 192)) x28 x29 x30 x31.
(** the join's file: s5 free (A_SegBase.jregsA unfolds to it) *)
Definition lregs0j (GP SPE S1 V FB : Z)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (Z_to_bv 64 S1) (Z_to_bv 64 GP) (Z_to_bv 64 RATP_A) x5 x6 x7 (Z_to_bv 64 SPE) (Z_to_bv 64 S1) x10 x11 x12 x13 x14 x15 x16 x17
      x18 x19 x20 x21 (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of FB)) (Z_to_bv 64 (FB + 160)) (Z_to_bv 64 (V + 576))
      (Z_to_bv 64 V) (Z_to_bv 64 (V + 192)) x28 x29 x30 x31.

Section TrJ.
Context {rc : runConstT}.

Lemma A_tr_J : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB : Z) (v : vmc)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31 : word),
  AddrA.img_hi <= V -> V + VSIZE <= 2^64 ->
  VAT psegs m V v -> vmc_wf v -> mem_inv psegs m -> rng RNG V VSIZE ->
  (* exit 1: another frame: back to the loop head *)
  (forall (m' : word -> option byte), mv_frame_end v < mv_prog_len v ->
     VAT psegs m' V (set_pc v (mv_frame_end v)) -> munch [(V + 16, V + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 (Z_to_bv 64 (mv_prog_len v)) (Z_to_bv 64 (mv_frame_end v))
                                   x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31)
                            F (Z_to_bv 64 A_TR_LOOP0) fc None m' (seg_rom psegs))) ->
  (* exit 2: the program is consumed: to the teardown *)
  (forall (m' : word -> option byte), mv_prog_len v <= mv_frame_end v ->
     VAT psegs m' V (set_pc v (mv_frame_end v)) -> munch [(V + 16, V + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 (Z_to_bv 64 (mv_prog_len v)) (Z_to_bv 64 (mv_frame_end v))
                                   x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31)
                            F (Z_to_bv 64 A_TR_TD0) fc None m' (seg_rom psegs))) ->
  ExecF.evtF psegs RNG Q (MS (lregs0j GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31)
                            F (Z_to_bv 64 A_TR_JOIN0) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros VI VB V0 WF MI RV K1 K2. unfold lregs0, lregs0j in *. unfold VSIZE in *.
  assert (IH0 : 0 <= AddrA.img_hi) by (intro HX; vm_compute in HX; discriminate HX).
  pose proof (munch_refl [(V + 16, V + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_prog_len v WF) as R1. pose proof (wf_frame_end v WF) as R2. unfold zu64 in R1, R2.
  unfold A_TR_JOIN0. vat_open V0.
  (* ld a0,8(s10) ; ld a1,32(s10) ; sd a1,16(s10) ; li s5,1 ; bgeu a1,a0 *)
  zstep. zstep. zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_frame_end v) (mv_prog_len v)) as [LT|GE].
  - brF_f K. clear K. zstep.
    eapply K1; [exact LT| vat_close; eassumption| eassumption| eassumption| eassumption].
  - brF_t K. clear K.
    eapply K2; [exact GE| vat_close; eassumption| eassumption| eassumption| eassumption].
Qed.

(** the loop head's budget test when the budget is spent: straight to the unreached count, memory untouched *)
Lemma A_tr_L0x : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB : Z) (v : vmc)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word),
  AddrA.img_hi <= V -> V + VSIZE <= 2^64 -> VAT psegs m V v -> vmc_wf v -> rng RNG V VSIZE ->
  mv_step_max v <= mv_budget v ->
  Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 (Z_to_bv 64 (mv_step_max v)) (Z_to_bv 64 (mv_budget v))
                x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31)
        F (Z_to_bv 64 A_TR_UNR0) fc None m (seg_rom psegs)) ->
  ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31)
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
