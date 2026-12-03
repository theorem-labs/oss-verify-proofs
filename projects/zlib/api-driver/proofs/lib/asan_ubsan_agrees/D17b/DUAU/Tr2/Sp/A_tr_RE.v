(*                           (                 ): D17b/DUAU/Tr2/Sp/A_tr_RE.v = the r2 ASan+UBSan walk of RE, the end of a
   repeat, after the 11-15 both text D17b/Both/DUA/Sp/A_tr_RE.v (                     , md5         , replay 0), same lemma
   name A_tr_RE. Over the r2 ASan+UBSan pin 82286177, code read by symbol + offset (           's dis/target_run.rel.dis):
   THE AU CODE (target_run+0x3d40, 9 insns): lw a0,136(s10) (V.failed) ; beqz a0 -> +0x3d50 ; (li a0,1 ; sd a0,240(s1))
   ; ld a2,432(s1) (rep) ; addw a0,a2,1 ; ld a1,320(s1) (rep_last) ; beq a2,a1 -> X (target_run+0x3d64) ; j the repeat
   head (target_run+0x534).
   r2 changes against the 11-15 both walk, forced by the r2 code (           's ASpFrags frag_RE_stmtA note):
   - no status word (r2 returns any_failed ? 3 : 0): the saw_liberr test and its store are gone; one flag slot, any_failed,
     at s1 + 240 (11-15: s1 + 104 / + 112);
   - rep at s1 + 432, rep_last at s1 + 320 (11-15: 296 / 216);
   - the last branch is `beq .. X` then `j REP` (one step more on the repeat path; 11-15 both: `bne .. REP`, fall into X);
   - the register file is r2's (A_tr_J.lregs0 over SP GP SPE S1 V FB; free words x18 x19 x20 x22 x25), as the AU A_tr_JW. *)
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

Definition A_TR_RE0 : Z := AddrAU.f_target_run + 0x3d40.
Definition A_TR_X0 : Z := AddrAU.f_target_run + 0x3d64.
Definition A_TR_REP0 : Z := AddrAU.f_target_run + 0x534.

Ltac kfix_t K E := replace (if _ =? _ then A_TR_X0 else A_TR_REP0) with A_TR_X0 in K by (rewrite (proj2 (Z.eqb_eq _ _) E); reflexivity).
Ltac kfix_f K N := replace (if _ =? _ then A_TR_X0 else A_TR_REP0) with A_TR_REP0 in K by (rewrite (proj2 (Z.eqb_neq _ _) N); reflexivity).
Ltac swrap_fix := try (match goal with |- context [Z_to_bv 64 (bv_swrap 32 ?e)] => rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.USpTac.swrap32_id e) by lia end).

Section TrRE.
Context {rc : runConstT}.

Lemma A_tr_RE : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SP GP SPE S1 V FB af rl rep : Z) (v : vmc)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
  AddrAU.img_hi <= V -> V + VSIZE <= S1 -> VAT psegs m V v -> vmc_wf v -> ExecF.rng RNG V VSIZE -> mem_inv psegs m ->
  0 <= S1 -> S1 + 440 <= 2^64 -> ExecF.rng RNG S1 440 ->
  rw_cells psegs m (S1 + 240) [C8 (Z_to_bv 64 af)] ->
  rw_cells psegs m (S1 + 320) [C8 (Z_to_bv 64 rl)] -> rw_cells psegs m (S1 + 432) [C8 (Z_to_bv 64 rep)] ->
  0 <= af < 2^64 -> 0 <= rl < 2^64 -> 0 <= rep < 2^30 ->
  (forall (m' : word -> option byte) (y11 y12 : word),
     VAT psegs m' V v ->
     rw_cells psegs m' (S1 + 240) [C8 (Z_to_bv 64 (if mv_failed v =? 0 then af else 1))] ->
     munch [(S1 + 240, S1 + 248)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     ExecF.evtF psegs RNG Q
       (MS (lregs0 SP GP SPE S1 V FB x1 x5 x6 x7 (Z_to_bv 64 (rep + 1)) y11 y12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25
                   x28 x29 x30 x31)
           F (Z_to_bv 64 (if rep =? rl then A_TR_X0 else A_TR_REP0)) fc None m' (seg_rom psegs))) ->
  ExecF.evtF psegs RNG Q (MS (lregs0 SP GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
                            F (Z_to_bv 64 A_TR_RE0) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros VI VB V0 WF RV MI S10 S1B RS SLF SLL SLR AFB RLB RPB K. unfold lregs0 in *. unfold VSIZE in *.
  pose proof (munch_refl [(S1 + 240, S1 + 248)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_failed v WF) as R1. unfold zi31 in R1.
  unfold A_TR_RE0. vat_open V0.
  (* lw a0,136(s10) ; beqz a0 *)
  zstep. rewrite (sx32_small (mv_failed v)) by lia. zstep.
  destruct (Z.eq_dec (mv_failed v) 0) as [F0|F1].
  - brF_t Br. clear Br.
    (* ld a2,432(s1) ; addw a0,a2,1 ; ld a1,320(s1) ; beq a2,a1 *)
    zstep. zstep. zstep. zstep. swrap_fix.
    destruct (Z.eq_dec rep rl) as [E|N].
    + brF_t Br. clear Br. kfix_t K E. eapply K; [vat_close; exact V0| | exact MU| exact WM| exact MI].
      rewrite F0. cbn [Z.eqb]. exact SLF.
    + brF_f Br. clear Br. zstep. kfix_f K N. eapply K; [vat_close; exact V0| | exact MU| exact WM| exact MI].
      rewrite F0. cbn [Z.eqb]. exact SLF.
  - brF_f Br. clear Br.
    (* li a0,1 ; sd a0,240(s1) *)
    zstep. zstep.
    zstep. zstep. zstep. zstep. swrap_fix.
    destruct (Z.eq_dec rep rl) as [E|N].
    + brF_t Br. clear Br. kfix_t K E. eapply K; [vat_close; exact V0| | exact MU| exact WM| exact MI].
      rewrite (proj2 (Z.eqb_neq _ _) F1). eassumption.
    + brF_f Br. clear Br. zstep. kfix_f K N. eapply K; [vat_close; exact V0| | exact MU| exact WM| exact MI].
      rewrite (proj2 (Z.eqb_neq _ _) F1). eassumption.
Qed.
End TrRE.
