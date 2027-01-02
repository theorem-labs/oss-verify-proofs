(*                          (api r2          ASAN, pin             api-driver.asan, lps         ): the VM frame's control walks
   on the r2 ASan pin (row A_S06_VOP), footprint form (LibA/ExecF.evtF). Port of the 11-15 ASan D17b/DUA/Sp/A_tr_V0A.v
   (replay-free) to the r2 code (label map:                                        ), over the r2 register files
   D17b/DUA/Tr2/Sp/A_tr_J.lregs0 / lregs0j (V in s10, s9 = V + 576, s11 = V + 192, the shadow base SHB in s6, s5 = 1).
   r2 differences from the 11-15 walk: the offsets; the short format word at s1 + 432 (11-15: 416); the shared fail tail
   target_run+0x4d40 stores failed := s4 (the arms and the unknown sub set s4 := 1; 11-15: s9); the allocs / unknown formats
   are AddrA.d_dsl____str__4 / AddrA.d___str__31 (by name, not by address). The V updates are the UBSan walk's chk_vmc /
   fail_vmc (D17b/DU/Tr2/Pf/U_S06_VOP_wH, image-free VMC updates) under the 11-15 names vfail_vmc / vchkfail_vmc.
   Symbol plus offset only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Pf Require U_S06_VOP_wH.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_V_stmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import A_u16.   (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA A_tr_J.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition A_TR_V0 : Z := AddrA.f_target_run + 0x860.      (** the VM frame: ld pc ; ld fe ; bne *)
Definition A_TR_VEJ : Z := AddrA.f_target_run + 0x894.     (** after the empty frame's note: j the join *)
Definition A_TR_VF : Z := AddrA.f_target_run + 0x4d40.     (** the fail tail *)
Definition A_TR_VSNAP : Z := AddrA.f_target_run + 0x970.   (** sub = 0 (= A_V_stmts.A_V_SNAP) *)
Definition A_TR_VALLOC : Z := AddrA.f_target_run + 0xa74.  (** sub = 8 (= A_V_stmts.A_V_ALLOCS) *)
Definition A_TR_VCHK : Z := AddrA.f_target_run + 0xa94.    (** a check: n_chk++ and the table (= A_V_stmts.A_V_CHK) *)
Definition A_TR_VUNK : Z := AddrA.f_target_run + 0x2a48.   (** an unknown sub (= A_V_stmts.A_V_UNKNOWN) *)
Definition A_TR_VUJ : Z := AddrA.f_target_run + 0x4be0.    (** after the unknown sub's note: j the fail tail *)
Definition A_TR_VAJ : Z := AddrA.f_target_run + 0xa90.     (** after the allocs note: j the join *)
Definition A_TR_VS0 : Z := AddrA.f_target_run + 0x2ab4.    (** the short lines' tail: a0 = V ; jal dsl_vnote *)
Definition A_TR_VSJ : Z := AddrA.f_target_run + 0x2abc.    (** after a short line: j the fail tail *)
(** the check arms by sub, through the VM sub-op table (AddrA.a_target_run_7): the fixed labels of A_V_stmts *)
Definition vop_targetA (sub : Z) : Z := A_V_stmts.A_V_ENTRY sub.
Definition vchk_vmc (v : vmc) : vmc := U_S06_VOP_wH.chk_vmc v.

(** the V updates (11-15 U_tr_V0 names) *)
Definition vfail_vmc (v : vmc) : vmc := U_S06_VOP_wH.fail_vmc v.
Definition vchkfail_vmc (v : vmc) : vmc := U_S06_VOP_wH.fail_vmc (U_S06_VOP_wH.chk_vmc v).

Section TrV0.
  Context {rc : runConstT}.

  (** the fail tail + 0x4d40: ld n_fail ; +1 ; sd ; sw s4 (= 1) failed ; j the join *)
  Lemma A_tr_VF : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V SHF : Z) (v : vmc)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x28 x29 x30 x31 : word),
    AddrA.img_hi <= V -> V + VSIZE <= 2^64 -> mv_n_fail v + 1 < 2^64 -> VAT psegs m V v -> vmc_wf v -> mem_inv psegs m ->
    rng RNG V VSIZE ->
    (forall (m' : word -> option byte) (y10 : word),
       VAT psegs m' V (vfail_vmc v) -> munch [(V + 128, V + 140)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       ExecF.evtF psegs RNG Q (MS (lregs0j GP SPE S1 V SHF x1 x5 x6 x7 y10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 1) x21
                                     x28 x29 x30 x31) F (Z_to_bv 64 A_TR_JOIN0) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (lregs0j GP SPE S1 V SHF x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 1) x21
                                  x28 x29 x30 x31) F (Z_to_bv 64 A_TR_VF) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros VI VB B2 V0 WF MI RV K. unfold lregs0j in *. unfold VSIZE in *.
    pose proof (munch_refl [(V + 128, V + 140)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof (wf_n_fail v WF) as R. unfold zu64 in R.
    unfold A_TR_VF. vat_open V0.
    zstep. zstep. zstep. zstep. zstep.
    unfold A_TR_JOIN0 in K. eapply K; [unfold vfail_vmc, U_S06_VOP_wH.fail_vmc; vat_close; eassumption| eassumption| eassumption| eassumption].
  Qed.

  (** the empty frame + 0x860: ld pc ; ld fe ; bne (not taken) ; n_chk++ ; n_fail++ ; failed := s5 (1) ; a0 = V ;
      a1 = the frame word 432 ; jal dsl_vnote *)
  Lemma A_tr_VE : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V SHF fmt : Z) (v : vmc)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word),
    AddrA.img_hi <= V -> V + VSIZE <= S1 -> S1 + 440 <= 2^64 -> mv_frame_end v = mv_pc v ->
    mv_n_chk v + 1 < 2^64 -> mv_n_fail v + 1 < 2^64 ->
    VAT psegs m V v -> vmc_wf v -> mem_inv psegs m -> rw_cells psegs m (S1 + 432) [C8 (Z_to_bv 64 fmt)] ->
    rng RNG V VSIZE -> rng RNG (S1 + 432) 8 ->
    (forall (m' : word -> option byte) (y13 y14 : word),
       VAT psegs m' V (vchkfail_vmc v) -> munch [(V + 120, V + 140)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (S1 + 432) [C8 (Z_to_bv 64 fmt)] ->
       ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V SHF (Z_to_bv 64 A_TR_VEJ) x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 fmt)
                                     x12 y13 y14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31)
                              F (Z_to_bv 64 AddrA.f_dsl_vnote) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V SHF x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                                  x28 x29 x30 x31) F (Z_to_bv 64 A_TR_V0) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros VI VS SB EQ B1 B2 V0 WF MI SLF RV RS K. unfold lregs0 in *. unfold VSIZE in *.
    pose proof (munch_refl [(V + 120, V + 140)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_n_chk v WF) as R3.
    pose proof (wf_n_fail v WF) as R4. unfold zu64 in R1, R2, R3, R4.
    unfold A_TR_V0. vat_open V0.
    zstep. zstep. zstep. rewrite EQ. brF_f Br. clear Br.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    unfold A_TR_VEJ in K.
    eapply K; [unfold vchkfail_vmc, U_S06_VOP_wH.fail_vmc, U_S06_VOP_wH.chk_vmc; vat_close; eassumption| eassumption| eassumption| eassumption| eassumption].
  Qed.

  (** after the empty frame's note, + 0x894: j the join *)
  Lemma A_tr_VEj : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V SHF : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31 : word),
    Q (MS (lregs0j GP SPE S1 V SHF x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31)
          F (Z_to_bv 64 A_TR_JOIN0) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (lregs0j GP SPE S1 V SHF x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                                  x28 x29 x30 x31) F (Z_to_bv 64 A_TR_VEJ) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold lregs0j in *. unfold A_TR_VEJ. zstep. apply ExecF.evtF_done.
    unfold A_TR_JOIN0 in K. exact K.
  Qed.

  (** the head of a non-empty frame, + 0x860: ld pc ; ld fe ; bne (taken, to + 0x938) ; bgeu pc, fe (not taken) ;
      ld prog ; a5 = pc + 1 ; sd pc := pc + 1 ; a0 = prog + pc ; the shadow byte (zero: beqz to + 0x960) ; lbu sub ;
      li a0,8 ; beq sub,8 ; bnez sub *)
  Lemma A_tr_VH : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V SHF : Z) (v : vmc)
      (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word),
    AddrA.img_hi <= V -> V + VSIZE <= 2^64 -> mv_pc v < mv_frame_end v ->
    VAT psegs m V v -> vmc_wf v -> mem_inv psegs m -> u8ro psegs m (mv_prog v) payload ->
    Z.of_nat (length payload) = mv_prog_len v -> mv_frame_end v <= mv_prog_len v -> 0 <= mv_prog v ->
    mv_prog v + mv_prog_len v <= 2^47 -> (mv_prog v + mv_prog_len v <= V \/ V + VSIZE <= mv_prog v) ->
    shz0 psegs m (mv_prog v) (mv_prog_len v) -> amem_rng V VSIZE ->
    rng RNG V VSIZE -> rng RNG (mv_prog v) (mv_prog_len v) ->
    rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    let sub := zbyte_at payload (mv_pc v) in
    (forall (m' : word -> option byte),
       VAT psegs m' V (set_pc v (mv_pc v + 1)) -> munch [(V + 16, V + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V SHF x1 x5 x6 x7 (Z_to_bv 64 8) (Z_to_bv 64 (mv_prog v))
                                     (Z_to_bv 64 sub) (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_pc v))
                                     (Z_to_bv 64 (mv_pc v + 1)) x16 x17 x18 x19 x20 x28 x29 x30 x31)
                              F (Z_to_bv 64 (if sub =? 8 then A_TR_VALLOC else if sub =? 0 then A_TR_VSNAP else A_TR_VCHK))
                              fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V SHF x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                                  x28 x29 x30 x31) F (Z_to_bv 64 A_TR_V0) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros VI VB LT V0 WF MI PB PL FEL P0 PPB SEP SZP VAM RV RP FPS sub K. unfold lregs0 in *. unfold VSIZE in *.
    pose proof (munch_refl [(V + 16, V + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3.
    pose proof (wf_prog_len v WF) as R4. unfold zu64 in R1, R2, R3, R4.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    pose proof SZP as SZPr. unfold shz0, shadow_of, SHB in SZPr.
    pose proof FPS as FPSr. unfold shadow_of, SHB in FPSr.
    set (NP := nshz (mv_prog v) (mv_prog_len v)) in *.
    assert (NPB : Z.shiftr (mv_prog v + mv_prog_len v - 1) 3 - Z.shiftr (mv_prog v) 3 < Z.of_nat NP).
    { unfold NP, nshz. rewrite Z2Nat.id; [lia|]. pose proof (shr3_mono (mv_prog v) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)). lia. }
    pose proof (shr3_mono (mv_prog v) (mv_prog v + mv_pc v) ltac:(lia) ltac:(lia)) as M1.
    pose proof (shr3_mono (mv_prog v + mv_pc v) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)) as M2.
    (* the program's shadow lies apart from V (V is ASan memory, the shadow is in the band), so the store to V.pc keeps it *)
    assert (HNP : Z.of_nat (length (repeat (Z_to_bv 8 0) NP)) = Z.of_nat NP) by (rewrite repeat_length; reflexivity).
    assert (NPv : Z.of_nat NP = Z.shiftr (mv_prog v + mv_prog_len v - 1) 3 - Z.shiftr (mv_prog v) 3 + 1).
    { unfold NP, nshz. rewrite Z2Nat.id; [reflexivity|].
      pose proof (shr3_mono (mv_prog v) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)). lia. }
    assert (SDJ : Z.shiftr (mv_prog v) 3 + SHB + Z.of_nat NP <= V \/ V + 648 <= Z.shiftr (mv_prog v) 3 + SHB).
    { rewrite NPv. clear - VAM P0 PPB PL FEL LT R1 R4. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      unfold amem_rng, HIGHMEM_LO, SHB, VSIZE in *. Z.div_mod_to_equations. lia. }
    unfold SHB in SDJ.
    unfold A_TR_V0. vat_open V0.
    (* ld pc ; ld fe ; bne fe,pc (taken) *)
    zstep. zstep. zstep. brF_t Br. clear Br.
    (* bgeu pc,fe (not taken) ; ld prog ; a5 = pc + 1 ; sd pc ; a0 = prog + pc ; srl ; add s6 *)
    zstep. brF_f Br. clear Br.
    zstep. zstep. zstep. zstep. zstep. zstep.
    unfold SHB.
    shz_rd SZPr (Z.shiftr (mv_prog v + mv_pc v) 3 - Z.shiftr (mv_prog v) 3).
    (* lb the shadow byte ; beqz (taken, to + 0x960) *)
    zstep. zstep. first [if_true| if_false].
    (* lbu sub ; li a0,8 ; beq sub,8 ; bnez sub *)
    destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB & ZB).
    pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB ltac:(lia) eq_refl) as RB.
    pose proof (zbyte_at_range payload (mv_pc v)) as BR.
    zstep. zstep. zstep. rewrite <- ZB. fold sub. fold sub in BR.
    lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (V1 : VAT psegs mx V (set_pc v (mv_pc v + 1))) by (vat_close; eassumption) end.
    destruct (Z.eqb_spec sub 8) as [E8|N8].
    - brF_t Br. clear Br. replace (sub =? 8) with true in K by (symmetry; apply Z.eqb_eq; exact E8).
      unfold A_TR_VALLOC in K. eapply K; [exact V1| eassumption| eassumption| eassumption].
    - brF_f Br. clear Br. replace (sub =? 8) with false in K by (symmetry; apply Z.eqb_neq; exact N8).
      zstep.
      destruct (Z.eqb_spec sub 0) as [E0|N0].
      + brF_f Br. clear Br. replace (sub =? 0) with true in K by (symmetry; apply Z.eqb_eq; exact E0).
        unfold A_TR_VSNAP in K. eapply K; [exact V1| eassumption| eassumption| eassumption].
      + brF_t Br. clear Br. replace (sub =? 0) with false in K by (symmetry; apply Z.eqb_neq; exact N0).
        unfold A_TR_VCHK in K. eapply K; [exact V1| eassumption| eassumption| eassumption].
  Qed.

  (** the checks' entry + 0xa94 (a2 = sub): ld n_chk ; a6 = +1 ; a0 = sub - 1 ; sd n_chk ; li a6,6 ;
      bgeu 6,sub-1 -> + 0xab0 (sll ; auipc ; addi (the table) ; add ; lw ; add ; jr); else j the unknown sub *)
  Lemma A_tr_VC : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V SHF sub : Z) (v : vmc)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word),
    AddrA.img_hi <= V -> V + VSIZE <= 2^64 -> 0 < sub < 256 -> mv_n_chk v + 1 < 2^64 ->
    VAT psegs m V v -> vmc_wf v -> mem_inv psegs m -> rng RNG V VSIZE ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (* an unknown sub *)
    (forall (m' : word -> option byte), 8 <= sub ->
       VAT psegs m' V (vchk_vmc v) -> munch [(V + 120, V + 128)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V SHF x1 x5 x6 x7 (Z_to_bv 64 (sub - 1)) x11 (Z_to_bv 64 sub)
                                     x13 x14 x15 (Z_to_bv 64 6) x17 x18 x19 x20 x28 x29 x30 x31)
                              F (Z_to_bv 64 A_TR_VUNK) fc None m' (seg_rom psegs))) ->
    (* a check arm *)
    (forall (m' : word -> option byte) (y10 y12 y16 : word), 1 <= sub <= 7 ->
       VAT psegs m' V (vchk_vmc v) -> munch [(V + 120, V + 128)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V SHF x1 x5 x6 x7 y10 x11 y12 x13 x14 x15 y16 x17 x18 x19 x20
                                     x28 x29 x30 x31)
                              F (Z_to_bv 64 (vop_targetA sub)) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V SHF x1 x5 x6 x7 x10 x11 (Z_to_bv 64 sub) x13 x14 x15 x16 x17
                                  x18 x19 x20 x28 x29 x30 x31) F (Z_to_bv 64 A_TR_VCHK) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros VI VB SB B1 V0 WF MI RV RI KU KA. unfold lregs0 in *. unfold VSIZE in *.
    pose proof (wf_n_chk v WF) as R3. unfold zu64 in R3.
    pose proof (munch_refl [(V + 120, V + 128)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    unfold A_TR_VCHK. vat_open V0.
    zstep. zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (V1 : VAT psegs mx V (vchk_vmc v)) by (unfold vchk_vmc, U_S06_VOP_wH.chk_vmc; vat_close; eassumption) end.
    destruct (Z.le_gt_cases sub 7) as [LE7|GT7].
    - brF_t Br. clear Br.
      assert (CASES : sub = 1 \/ sub = 2 \/ sub = 3 \/ sub = 4 \/ sub = 5 \/ sub = 6 \/ sub = 7) by lia.
      destruct CASES as [-> |[-> |[-> |[-> |[-> |[-> | ->]]]]]].
      all: zstep. all: zstep. all: zstep.
      + zstep. zstep. zstep. zstep. eapply KA; [lia| exact V1| eassumption| eassumption| eassumption].
      + zstep. zstep. zstep. zstep. eapply KA; [lia| exact V1| eassumption| eassumption| eassumption].
      + zstep. zstep. zstep. zstep. eapply KA; [lia| exact V1| eassumption| eassumption| eassumption].
      + zstep. zstep. zstep. zstep. eapply KA; [lia| exact V1| eassumption| eassumption| eassumption].
      + zstep. zstep. zstep. zstep. eapply KA; [lia| exact V1| eassumption| eassumption| eassumption].
      + zstep. zstep. zstep. zstep. eapply KA; [lia| exact V1| eassumption| eassumption| eassumption].
      + zstep. zstep. zstep. zstep. eapply KA; [lia| exact V1| eassumption| eassumption| eassumption].
    - brF_f Br. clear Br. zstep. unfold A_TR_VUNK in KU. eapply KU; [lia| exact V1| eassumption| eassumption| eassumption].
  Qed.

  (** after the allocs note, + 0xa90: j the join *)
  Lemma A_tr_VAj : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V SHF : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31 : word),
    Q (MS (lregs0j GP SPE S1 V SHF x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31)
          F (Z_to_bv 64 A_TR_JOIN0) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (lregs0j GP SPE S1 V SHF x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                                  x28 x29 x30 x31) F (Z_to_bv 64 A_TR_VAJ) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold lregs0j in *. unfold A_TR_VAJ. zstep. apply ExecF.evtF_done.
    unfold A_TR_JOIN0 in K. exact K.
  Qed.

  (** the short lines' tail + 0x2ab4 (a1 = the format): mv a0,s10 ; jal dsl_vnote (ra + 0x2abc) *)
  Lemma A_tr_VS0 : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V SHF : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31 : word),
    ExecF.evtF psegs RNG Q (MS (lregs0j GP SPE S1 V SHF (Z_to_bv 64 A_TR_VSJ) x5 x6 x7 (Z_to_bv 64 V) x11
                                  x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31)
                              F (Z_to_bv 64 AddrA.f_dsl_vnote) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (lregs0j GP SPE S1 V SHF x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                                  x28 x29 x30 x31) F (Z_to_bv 64 A_TR_VS0) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold lregs0j in *. unfold A_TR_VS0. zstep. zstep. unfold A_TR_VSJ in K. exact K.
  Qed.

  (** after a short line, + 0x2abc: j the fail tail *)
  Lemma A_tr_VSJ : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V SHF : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31 : word),
    ExecF.evtF psegs RNG Q (MS (lregs0j GP SPE S1 V SHF x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                                  x28 x29 x30 x31) F (Z_to_bv 64 A_TR_VF) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (lregs0j GP SPE S1 V SHF x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                                  x28 x29 x30 x31) F (Z_to_bv 64 A_TR_VSJ) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold lregs0j in *. unfold A_TR_VSJ. zstep. unfold A_TR_VF in K. exact K.
  Qed.

  (** an unknown sub, + 0x2a48: li s4,1 ; auipc ; add a1 = .str.31 ; j + 0x4bd8 ; mv a0,s10 ; jal dsl_vnote (ra + 0x4be0) *)
  Lemma A_tr_VU : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V SHF : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31 : word),
    ExecF.evtF psegs RNG Q (MS (lregs0j GP SPE S1 V SHF (Z_to_bv 64 A_TR_VUJ) x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 AddrA.d___str__31)
                                  x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 1) x21 x28 x29 x30 x31)
                              F (Z_to_bv 64 AddrA.f_dsl_vnote) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (lregs0j GP SPE S1 V SHF x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                                  x28 x29 x30 x31) F (Z_to_bv 64 A_TR_VUNK) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold lregs0j in *. unfold A_TR_VUNK.
    zstep. zstep. zstep. zstep. zstep. zstep. unfold A_TR_VUJ in K. exact K.
  Qed.

  (** after the unknown sub's note, + 0x4be0: j the fail tail *)
  Lemma A_tr_VUj : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V SHF : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31 : word),
    ExecF.evtF psegs RNG Q (MS (lregs0j GP SPE S1 V SHF x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                                  x28 x29 x30 x31) F (Z_to_bv 64 A_TR_VF) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (lregs0j GP SPE S1 V SHF x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                                  x28 x29 x30 x31) F (Z_to_bv 64 A_TR_VUJ) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold lregs0j in *. unfold A_TR_VUJ. zstep. unfold A_TR_VF in K. exact K.
  Qed.
End TrV0.
