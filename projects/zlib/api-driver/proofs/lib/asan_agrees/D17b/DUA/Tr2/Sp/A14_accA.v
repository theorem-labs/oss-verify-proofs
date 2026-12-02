(*                     (claim               , with the owning row's seat's word:                 ;               cross-row route
   files): THE r2 PORT of the 11-15 D17b/DUA/Sp/A14_accA.v (       , replay-free;           's relabel/e12 base), module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A14_accA, under the 11-15 names. Symbol plus offset only.
   THE r2 PIECES (pin         , function-relative listing of target_run):
     accA_rc0  +0x2adc .. +0x2b04 (arms 0 and 14 end here, rc 0; also +0x2a00): ld a0,160(s10) ; xor a0,a0,s4 ; li a1,435 ;
               sll a1,a1,0x1c ; add a1,a1,23 ; sll a1,a1,0xd ; add a1,a1,809 (a1 = the FNV prime squared mod 2^64) ;
               mul a0,a0,a1 ; sw zero,116(s10) ; sd a0,160(s10) ; j +0x5698 (the rc 0 counter: n_ok, inside the r2
               A_tr_tailA block +0x566c .. +0x56c8)
     accA_rc1  +0x38cc .. +0x38f0 (arm 14 after note_msg, rc 1; arm 3 shares this return): ld a0,160(s10) ; xor a0,a0,s3 ;
               li a1,1 ; ld a2,528(s1) ; mul a0,a0,a2 ; xor a0,a0,1 ; mul a0,a0,a2 ; sw a1,116(s10) ; sd a0,160(s10) ;
               j +0x56b4 (the rc 1 counter)
   The counters (+0x5698 / +0x56b4) to the join: A_tr_tailA edition 3's A_tr_cnt0 / A_tr_cnt1 (        ,         ); the
   closes: A_tr_closeA edition 3's arm_cnt0_evtA / arm_cnt1_evtA. The r2 rc 2 piece (+0x2ba0 .. j +0x56a0) is NOT here:
   it has one route, Pf/A_A16_walk.sdA_skip + A_tr_skipA (          's              ).
   WHAT DIFFERS FROM 11-15: the op index in s4 (11-15: s5) -- in accA_rc1 the value xored is s3 (arm 14 copies it there
   before note_msg) --, V in s10 (11-15: s11); the counters are entries INSIDE the shared tail (+0x5698 / +0x56b4;
   11-15: separate entries +0x5920 / +0x593c); accA_rc1 reloads no register (11-15: s8 := [S1 + 512]), so its premises on
   the slot 512 and the post's s8 := SHB are dropped. The digest's arithmetic is not stated here (as 11-15): each lemma
   takes the digest dg the top wants and ONE equation between the word the machine leaves and `wz dg`.
   CONTRACT-FREE (as 11-15): no Require of ArmStmtA or of the tails; the record after the two stores is the VMC term drcN
   below = A_tr_tailA.set_drcA v dg rc unfolded (a top that Requires A_tr_tailA reads it as that by conversion). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA ASegKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit (a shared text) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition A_ACC0     : Z := (addr! (AddrA.f_target_run + 0x2adc)).   (** the rc 0 accounting piece (arms 0, 14) *)
Definition A_ACC1_14  : Z := (addr! (AddrA.f_target_run + 0x38cc)).   (** arm 14's rc 1 accounting piece = ra of its note_msg *)
Definition A_ACC_CNT0 : Z := (addr! (AddrA.f_target_run + 0x5698)).   (** the rc 0 counter entry (n_ok) = A_tr_tailA.A_T_CNT0 *)
Definition A_ACC_CNT1 : Z := (addr! (AddrA.f_target_run + 0x56b4)).   (** the rc 1 counter entry (n_liberr) = A_tr_tailA.A_T_CNT1 *)
Definition A_ACC_P    : Z := 1099511628211.                           (** the FNV prime: the frame's slot 528 *)
Definition A_ACC_PP   : Z := 956575116354345.                         (** the prime squared mod 2^64 *)

(* V's record with last_rc := rc and the digest := dg: A_tr_tailA.set_drcA v dg rc, written out *)
Local Notation drcN v dg rc :=
  (VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v)
       (mv_terse v) (mv_step_max v) (mv_budget v) (mv_steps v) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v)
       (mv_saw_liberr v) rc (mv_n_chk v) (mv_n_fail v) (mv_failed v) (mv_alloc_base v) (mv_out_bytes v)
       (mv_out_written v) dg (mv_rng v) (mv_arena v) (mv_live v) (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v))
  (only parsing).

Section Acc.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA : Z).                    (* target_run's frame base (sp = s1) and V (s10) *)

  (* mkR's order: ra sp gp tp t0 t1 t2 s0 s1 a0 .. a7 s2 .. s11 t3 .. t6 *)

  (** [accA_rc0]: + 0x2adc (s4 = the op index k): the digest and last_rc = 0 stored by the arm ; j + 0x5698 *)
  Lemma accA_rc0 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (k dg : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= k < 2 ^ 64 ->
    wz (Z.lxor (mv_digest v) k * A_ACC_PP) = wz dg ->
    vmc_wf v -> VAT psegs m vA v -> mem_inv psegs m -> amem_rng vA VSIZE -> rng RNG vA VSIZE ->
    (forall (m' : mem) (y10 y11 : word),
       VAT psegs m' vA (drcN v dg 0) -> mem_inv psegs m' ->
       munch [(vA + 88, vA + 120); (vA + 160, vA + 168)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 x12 x13 x14 x15 x16 x17
                                 x18 x19 (wz k) x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_ACC_CNT0) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz k) x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_ACC0) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros KR E WF V MI RV FV K. unfold A_ACC0, A_ACC_CNT0, A_ACC_PP, VSIZE in *.
    pose proof (wf_digest v WF) as Rdg. unfold zu64 in Rdg.
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (VB0 : 0 <= vA) by (unfold amem_rng, HIGHMEM_LO in RV; lia).
    pose proof (munch_refl [(vA + 88, vA + 120); (vA + 160, vA + 168)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a0,160(s10) ; xor a0,a0,s4 ; li a1,435 ; sll a1,a1,28 ; add a1,a1,23 ; sll a1,a1,13 ; add a1,a1,809 ;
       mul a0,a0,a1 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* sw zero,116(s10) ; sd a0,160(s10) ; j + 0x5698 *)
    zstep. zstep. zstep.
    rewrite E in V.
    eapply K; [vat_close; exact V| exact MI| exact MU| exact WM].
  Qed.

  (** [accA_rc1]: + 0x38cc, back from arm 14's note_msg (s3 = the op index k): the digest and last_rc = 1 stored by
      the arm (the prime from the frame word 528) ; j + 0x56b4 *)
  Lemma accA_rc1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (k dg : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= k < 2 ^ 64 ->
    wz (Z.lxor ((Z.lxor (mv_digest v) k * A_ACC_P) mod 18446744073709551616) 1 * A_ACC_P) = wz dg ->
    vmc_wf v -> VAT psegs m vA v -> mem_inv psegs m -> amem_rng vA VSIZE -> rng RNG vA VSIZE ->
    2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) ->
    rw_cells psegs m (S1 + 528) [C8 (wz A_ACC_P)] ->
    rng RNG (S1 + 528) 8 ->
    (forall (m' : mem) (y10 : word),
       VAT psegs m' vA (drcN v dg 1) -> mem_inv psegs m' ->
       munch [(vA + 88, vA + 120); (vA + 160, vA + 168)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 (wz 1) (wz A_ACC_P) x13 x14 x15 x16 x17
                                 x18 (wz k) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_ACC_CNT1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz k) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_ACC1_14)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros KR E WF V MI RV FV S0 SH VFR C528 R528 K.
    unfold A_ACC1_14, A_ACC_CNT1, A_ACC_P, VSIZE in *.
    pose proof (wf_digest v WF) as Rdg. unfold zu64 in Rdg.
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (VB0 : 0 <= vA) by (unfold amem_rng, HIGHMEM_LO in RV; lia).
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x38cc))) by (cbn; lia).
    pose proof (munch_refl [(vA + 88, vA + 120); (vA + 160, vA + 168)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a0,160(s10) ; xor a0,a0,s3 ; li a1,1 ; ld a2,528(s1) ; mul a0,a0,a2 ; xor a0,a0,1 ; mul a0,a0,a2 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* sw a1,116(s10) ; sd a0,160(s10) ; j + 0x56b4 *)
    zstep. zstep. zstep.
    rewrite E in V.
    eapply K; [vat_close; exact V| exact MI| exact MU| exact WM].
  Qed.
End Acc.
