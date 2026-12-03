(*                      (api r2          UBSAN, pin                     , lps         ): the r2 UBSan ACCOUNTING TAIL as
   arm 8 runs through it: [target_run+0x256c: li s7,255; li s4,8; j target_run+0x2944] then the shared accounting tail
   target_run+0x2944 .. target_run+0x299c (digest fold with s5 = op and s10 = rc, last_rc, the 3-way counter branch), to
   the arm exit P_ARM_EXIT = target_run+0x29a0.                 11-15 plain                      (tailK, cnt_ok /
   cnt_liberr / cnt_skip, tail_generic; same steps) with the r2 UBSan frame (V = SPF + 504, band B FNV prime at SPF + 256).
   Pure machine walk over V's cells (VAT): no library, no model. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** arm 8's jump target into the tail block (also arms 2x's: [li s7,255; li s4,8; j P_ACCT]) *)
Definition U_TAILJ : Z := (addr! (AddrU.f_target_run + 0x256c)).
Definition U_CNT_LIBERR : Z := (addr! (AddrU.f_target_run + 0x2980)).
Definition U_CNT_SKIP : Z := (addr! (AddrU.f_target_run + 0x2994)).

(** the V bytes the tail may write: n_ok .. last_rc ([SPF+592, SPF+624)) and digest ([SPF+664, SPF+672)) *)
Definition tail_fpU (SPF : Z) : list (Z * Z) := [(SPF + 592, SPF + 624); (SPF + 664, SPF + 672)].

Section TailsU.
  Variables (Q : machine_state -> Prop) (SPF : Z) (v : vmc) (F : bvmap 5 word) (fc : bv 32).
  Hypothesis SP0 : AddrU.img_hi <= SPF.
  Hypothesis SPB : SPF + 1312 <= 2^64.
  Hypothesis WF : vmc_wf v.
  Hypothesis B1 : mv_n_ok v + 1 < 2^64.
  Hypothesis B2 : mv_n_liberr v + 1 < 2^64.
  Hypothesis B3 : mv_n_skip v + 1 < 2^64.

  (** the continuation at P_ARM_EXIT: V accounted, s4 = 8, s7 = 255, a0 a1 a2 clobbered, s5 = op and s10 = rc kept *)
  Definition tailKU (m : word -> option byte) (op rc : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x22 x24 x25 x27 x28 x29 x30 x31 : word) : Prop :=
    forall (m' : word -> option byte) (y10 y11 y12 : word),
      VAT psegs m' (SPF + 504) (acct_vmc v op rc) -> munch (tail_fpU SPF) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
      evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 x13 x14 x15 x16 x17 x18 x19
                           (Z_to_bv 64 8) (Z_to_bv 64 op) x22 (Z_to_bv 64 255) x24 x25 (Z_to_bv 64 rc) x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 P_ARM_EXIT) fc None m' (seg_rom psegs)).

  (** the whole tail from arm 8's jump target, rc in s10 (0 ok, 1 liberr, 2 skip), op in s5 *)
  Lemma tail_fromJ : forall (m : word -> option byte) (op rc : Z) (k : pconst) (af rep : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= op < 2^64 -> 0 <= rc <= 2 -> VAT psegs m (SPF + 504) v -> PCONSTS m SPF k af rep -> mem_inv psegs m ->
    tailKU m op rc x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x22 x24 x25 x27 x28 x29 x30 x31 ->
    evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
                         x20 (Z_to_bv 64 op) x22 x23 x24 x25 (Z_to_bv 64 rc) x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 U_TAILJ) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros OB RB V PC MI K. unfold U_TAILJ.
    pose proof (munch_refl (tail_fpU SPF) m) as MU. pose proof (wmono_refl psegs m) as WM. unfold tail_fpU in MU.
    pose proof (wf_digest v WF) as R0. unfold zu64 in R0.
    pose proof (wf_n_ok v WF) as R1. pose proof (wf_n_liberr v WF) as R2. pose proof (wf_n_skip v WF) as R3.
    unfold zu64 in R1, R2, R3.
    unfold PCONSTS, const_cellsB, P_FNV_PRIME in PC. destruct PC as (_ & _ & PCB). unfold P_BANDB_OFF in PCB.
    unfold tailKU, P_ARM_EXIT in K. unfold tail_fpU in K.
    vat_open V.
    (* 0x256c li s7,255 ; li s4,8 ; j 0x2944 *)
    zstep. zstep. zstep.
    (* ld digest ; xor op ; li 1 ; ld prime ; mul ; xor rc ; mul ; sw last_rc ; sd digest *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* beq rc,1 -> liberr ; bnez rc -> skip ; else ok *)
    zstep. destruct (Z.eq_dec rc 1) as [E1|N1].
    { br_t Br1. clear Br1. subst rc.
      zstep. zstep. zstep. zstep. zstep.
      eapply K; [| exact MU| exact WM| exact MI].
      unfold acct_vmc, acct_digest, P_FNV_PRIME. cbn [Z.eqb orb]. vat_close. rewrite ?Z_to_bv_mod64'. exact V. }
    br_f Br1. clear Br1.
    zstep. destruct (Z.eq_dec rc 0) as [E0|N0].
    { br_f Br0. clear Br0. subst rc.
      zstep. zstep. zstep. zstep.
      eapply K; [| exact MU| exact WM| exact MI].
      unfold acct_vmc, acct_digest, P_FNV_PRIME. cbn [Z.eqb orb]. vat_close. rewrite ?Z_to_bv_mod64'. exact V. }
    br_t Br0. clear Br0. assert (E2 : rc = 2) by lia. subst rc.
    zstep. zstep. zstep.
    eapply K; [| exact MU| exact WM| exact MI].
    unfold acct_vmc, acct_digest, P_FNV_PRIME. cbn [Z.eqb orb]. vat_close. rewrite ?Z_to_bv_mod64'. exact V.
  Qed.
End TailsU.
