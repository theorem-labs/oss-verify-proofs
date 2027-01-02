(*                          (                ,           ; walk first):                           = the r2 twin of the 11-15 ASan
   D17b/DUA/Sp/A_tr_RE.v (       , replay-free;           's relabelled base relabel/e5         ), over the r2 ASan pin         
   (code read by symbol + offset;              asan target_run 0x6150 0x6310 ->              ).
   r2 code (target_run+0x62ec .. +0x630c): lw a0,136(s10) [V.failed] ; beqz ; li a0,1 ; sd a0,256(s1) [any_failed] ;
     ld a2,480(s1) [rep] ; addw a0,a2,1 ; ld a1,368(s1) [config[0] & 3 = the last repeat's number] ;
     beq a2,a1 -> target_run+0x6310 (the epilogue) ; j target_run+0x544 (the repeat head, a0 = rep + 1).
   WHAT DIFFERS FROM THE 11-15 WALK (r2 has NO status word,       ): no V.saw_liberr load and no status store, so ONE flag
   cell (any_failed at S1 + 256; 11-15: any_failed @248 and status @256), rep at S1 + 480 (11-15: 456); V in s10 (r2
   lregs0 of A_tr_J,              's r2 port). The lemma keeps the 11-15 name and shape with those cells. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_J.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition A_TR_RE0 : Z := AddrA.f_target_run + 0x62ec.
Definition A_TR_X0 : Z := AddrA.f_target_run + 0x6310.
Definition A_TR_REP0 : Z := AddrA.f_target_run + 0x544.

Ltac kfix_t K E := replace (if _ =? _ then A_TR_X0 else A_TR_REP0) with A_TR_X0 in K by (rewrite (proj2 (Z.eqb_eq _ _) E); reflexivity).
Ltac kfix_f K N := replace (if _ =? _ then A_TR_X0 else A_TR_REP0) with A_TR_REP0 in K by (rewrite (proj2 (Z.eqb_neq _ _) N); reflexivity).
Ltac swrap_fix := try (match goal with |- context [Z_to_bv 64 (bv_swrap 32 ?e)] => rewrite (swrap32_id e) by lia end).

Section TrRE.
Context {rc : runConstT}.

Lemma A_tr_RE : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V SHF af rl rep : Z) (v : vmc)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word),
  AddrA.img_hi <= V -> V + VSIZE <= S1 -> VAT psegs m V v -> vmc_wf v -> rng RNG V VSIZE -> mem_inv psegs m ->
  0 <= S1 -> S1 + 704 <= 2^64 -> rng RNG S1 672 ->
  rw_cells psegs m (S1 + 256) [C8 (Z_to_bv 64 af)] ->
  rw_cells psegs m (S1 + 368) [C8 (Z_to_bv 64 rl)] -> rw_cells psegs m (S1 + 480) [C8 (Z_to_bv 64 rep)] ->
  0 <= af < 2^64 -> 0 <= rl < 2^64 -> 0 <= rep < 2^30 ->
  (forall (m' : word -> option byte) (y11 y12 : word),
     VAT psegs m' V v ->
     rw_cells psegs m' (S1 + 256) [C8 (Z_to_bv 64 (if mv_failed v =? 0 then af else 1))] ->
     munch [(S1 + 256, S1 + 264)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     ExecF.evtF psegs RNG Q
       (MS (lregs0 GP SPE S1 V SHF x1 x5 x6 x7 (Z_to_bv 64 (rep + 1)) y11 y12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31)
           F (Z_to_bv 64 (if rep =? rl then A_TR_X0 else A_TR_REP0)) fc None m' (seg_rom psegs))) ->
  ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V SHF x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31)
                            F (Z_to_bv 64 A_TR_RE0) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros VI VS1 V0 WF RV MI S10 S1B RS SLF SLL SLR AFB RLB RPB K. unfold lregs0 in *. unfold VSIZE in *.
  pose proof (munch_refl [(S1 + 256, S1 + 264)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_failed v WF) as R1. unfold zi31 in R1.
  unfold A_TR_RE0. vat_open V0.
  (* lw failed ; beqz *)
  zstep. rewrite (sx32_small (mv_failed v)) by lia. zstep.
  destruct (Z.eq_dec (mv_failed v) 0) as [F0|F1].
  - brF_t Br. clear Br.
    (* ld rep ; addw ; ld rl ; beq *)
    zstep. zstep. zstep. zstep. swrap_fix.
    destruct (Z.eq_dec rep rl) as [E|N].
    + brF_t Br. clear Br. kfix_t K E. eapply K; [vat_close; exact V0| | exact MU| exact WM| exact MI].
      rewrite F0. cbn [Z.eqb]. exact SLF.
    + brF_f Br. clear Br. zstep. kfix_f K N. eapply K; [vat_close; exact V0| | exact MU| exact WM| exact MI].
      rewrite F0. cbn [Z.eqb]. exact SLF.
  - brF_f Br. clear Br.
    (* li a0,1 ; sd a0,256(s1) *)
    zstep. zstep.
    zstep. zstep. zstep. zstep. swrap_fix.
    destruct (Z.eq_dec rep rl) as [E|N].
    + brF_t Br. clear Br. kfix_t K E. eapply K; [vat_close; exact V0| | exact MU| exact WM| exact MI].
      rewrite (proj2 (Z.eqb_neq _ _) F1). eassumption.
    + brF_f Br. clear Br. zstep. kfix_f K N. eapply K; [vat_close; exact V0| | exact MU| exact WM| exact MI].
      rewrite (proj2 (Z.eqb_neq _ _) F1). eassumption.
Qed.
End TrRE.
