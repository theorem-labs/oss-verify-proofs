(*                          (api r2          ASAN+UBSAN, pin                     , lps         ): the VM frame's control walks
   on the r2 ASan+UBSan pin (row AU_S06_VOP), footprint form (LibA/ExecF.evtF). Same shape as my ASan walks
   (D17b/DUA/Tr2/Pf/A_S06_VOP_wH.v) with the AU code (label map:                                         ): the payload
   byte comes from a CALL to dsl_u8 (its shadow check is inside sites/au/dsl_u8_specA_r2); the empty-frame and allocs
   formats are frame words (s1 + 384, s1 + 248); failed := s8 (= 1 in ASpInv.lregsA); the shared fail tail is
   target_run+0x2784 (jal dsl_vnote) / +0x2788 (n_fail++ ; failed := s8 ; j the join).
   Register file: [aur] is ASpInv.lregsA with its F-dependent words as plain Z arguments ([lregsA_aur], by reflexivity),
   so the walks need no knowledge of actxA. Every out-of-line call ends a lemma at the callee, ra fixed.
   V updates: the UBSan walk's chk_vmc / fail_vmc (D17b/DU/Tr2/Pf/U_S06_VOP_wH). Symbol plus offset only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA ASpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf Require U_S06_VOP_wH.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition AU_TR_V0 : Z := AddrAU.f_target_run + 0x640.     (** the VM frame (= ASpFrags.A_TR_VOP): li s4,16 ; ld pc ; ld fe ; bne *)
Definition AU_TR_VEJ : Z := AddrAU.f_target_run + 0x678.    (** after the empty frame's note: j the join *)
Definition AU_TR_VFN : Z := AddrAU.f_target_run + 0x2784.   (** the shared FAIL note: jal dsl_vnote (a0 = V, a1 / a2 set) *)
Definition AU_TR_VF : Z := AddrAU.f_target_run + 0x2788.    (** the fail tail: n_fail++ ; failed := s8 ; j the join *)
Definition AU_TR_VDR : Z := AddrAU.f_target_run + 0x748.    (** the fetch's return from dsl_u8: the dispatch on sub *)
Definition AU_TR_VSNAP : Z := AddrAU.f_target_run + 0x75c.  (** sub = 0: the      *)
Definition AU_TR_VALLOC : Z := AddrAU.f_target_run + 0x858. (** sub = 8: jal tramp_alloc_count *)
Definition AU_TR_VA1 : Z := AddrAU.f_target_run + 0x85c.    (** its return: lw alloc_base ; subw ; the note *)
Definition AU_TR_VAJ : Z := AddrAU.f_target_run + 0x870.    (** after the allocs note: j the join *)
Definition AU_TR_VCHK : Z := AddrAU.f_target_run + 0x874.   (** a check: n_chk++ and the table *)
Definition AU_TR_VUNK : Z := AddrAU.f_target_run + 0x24dc.  (** an unknown sub *)
Definition AU_TR_JOIN : Z := AddrAU.f_target_run + 0x3648.  (** the join (= ASpFrags.A_TR_JOIN) *)
(** the check arms by sub, through the VM sub-op table (AddrAU.a_target_run_7, 7 relative words) *)
Definition AU_V_DIGEST : Z := AddrAU.f_target_run + 0x8ac.  (** sub 1 *)
Definition AU_V_COUNT : Z := AddrAU.f_target_run + 0x24ec.  (** sub 2 *)
Definition AU_V_LAST : Z := AddrAU.f_target_run + 0x24a8.   (** sub 3 *)
Definition AU_V_LIVE : Z := AddrAU.f_target_run + 0x24c0.   (** sub 4 *)
Definition AU_V_SLOT : Z := AddrAU.f_target_run + 0x248c.   (** sub 5 *)
Definition AU_V_OBJ : Z := AddrAU.f_target_run + 0x250c.    (** sub 6 *)
Definition AU_V_ALLOC : Z := AddrAU.f_target_run + 0x252c.  (** sub 7 *)
Definition vop_targetAU (sub : Z) : Z :=
  if sub =? 1 then AU_V_DIGEST else if sub =? 2 then AU_V_COUNT else if sub =? 3 then AU_V_LAST else if sub =? 4 then AU_V_LIVE
  else if sub =? 5 then AU_V_SLOT else if sub =? 6 then AU_V_OBJ else AU_V_ALLOC.

(** the V updates (11-15 U_tr_V0 names, as my ASan walks) *)
Definition vchk_vmc (v : vmc) : vmc := U_S06_VOP_wH.chk_vmc v.
Definition vfail_vmc (v : vmc) : vmc := U_S06_VOP_wH.fail_vmc v.
Definition vchkfail_vmc (v : vmc) : vmc := U_S06_VOP_wH.fail_vmc (U_S06_VOP_wH.chk_vmc v).

(** ASpInv.lregsA with sp, gp, s1, s5 (= ac_fr + 160), s7 (= shadow_of ac_fr) and V as plain arguments *)
Definition aur (SP GP SPE S1 S5 S7 V : Z) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word)
    : bvmap 5 word :=
  mkR x1 (Z_to_bv 64 SP) (Z_to_bv 64 GP) (Z_to_bv 64 RATP_A) x5 x6 x7 (Z_to_bv 64 SPE) (Z_to_bv 64 S1) x10 x11 x12 x13 x14 x15 x16 x17
      x18 x19 x20 (Z_to_bv 64 S5) x22 (Z_to_bv 64 S7) (Z_to_bv 64 1) x25 (Z_to_bv 64 V) (Z_to_bv 64 (V + 576)) x28 x29 x30 x31.

Lemma lregsA_aur : forall F SPE (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
  ASpInv.lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31
  = aur (ArmStmtA.ac_sp F) (ArmStmtA.ac_gp F) SPE (ArmStmtA.ac_s1 F) (ArmStmtA.ac_fr F + 160) (shadow_of (ArmStmtA.ac_fr F))
        (ArmStmtA.V_A F) x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31.
Proof. reflexivity. Qed.

Section TrVAU.
  Context {rc : runConstT}.

  (** the fail tail + 0x2788: ld n_fail ; +1 ; sd ; sw s8 (= 1) failed ; j the join *)
  Lemma AU_tr_VF : forall (RNG : footprint) (Q : machine_state -> Prop) (SP GP SPE S1 S5 S7 V : Z) (v : vmc)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
    AddrAU.img_hi <= V -> V + VSIZE <= 2^64 -> mv_n_fail v + 1 < 2^64 -> VAT psegs m V v -> vmc_wf v -> mem_inv psegs m ->
    rng RNG V VSIZE ->
    (forall (m' : word -> option byte) (y10 : word),
       VAT psegs m' V (vfail_vmc v) -> munch [(V + 128, V + 140)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       ExecF.evtF psegs RNG Q (MS (aur SP GP SPE S1 S5 S7 V x1 x5 x6 x7 y10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25
                                     x28 x29 x30 x31) F (Z_to_bv 64 AU_TR_JOIN) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (aur SP GP SPE S1 S5 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25
                                  x28 x29 x30 x31) F (Z_to_bv 64 AU_TR_VF) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros VI VB B2 V0 WF MI RV K. unfold aur in *. unfold VSIZE in *.
    pose proof (munch_refl [(V + 128, V + 140)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof (wf_n_fail v WF) as R. unfold zu64 in R.
    unfold AU_TR_VF. vat_open V0.
    zstep. zstep. zstep. zstep. zstep.
    unfold AU_TR_JOIN in K. eapply K; [unfold vfail_vmc, U_S06_VOP_wH.fail_vmc; vat_close; eassumption| eassumption| eassumption| eassumption].
  Qed.

  (** the shared FAIL note + 0x2784: jal dsl_vnote (ra + 0x2788, the fail tail) *)
  Lemma AU_tr_VFN : forall (RNG : footprint) (Q : machine_state -> Prop) (SP GP SPE S1 S5 S7 V : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
    ExecF.evtF psegs RNG Q (MS (aur SP GP SPE S1 S5 S7 V (Z_to_bv 64 AU_TR_VF) x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
                                  x20 x22 x25 x28 x29 x30 x31) F (Z_to_bv 64 AddrAU.f_dsl_vnote) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (aur SP GP SPE S1 S5 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25
                                  x28 x29 x30 x31) F (Z_to_bv 64 AU_TR_VFN) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold aur in *. unfold AU_TR_VFN. zstep. unfold AU_TR_VF in K. exact K.
  Qed.

  (** the empty frame + 0x640: li s4,16 ; ld pc ; ld fe ; bne (not taken) ; n_chk++ ; n_fail++ ; failed := s8 (1) ;
      a0 = V ; a1 = the frame word s1 + 384 ; jal dsl_vnote (ra + 0x678) *)
  Lemma AU_tr_VE : forall (RNG : footprint) (Q : machine_state -> Prop) (SP GP SPE S1 S5 S7 V fmt : Z) (v : vmc)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
    AddrAU.img_hi <= V -> V + VSIZE <= 2^64 -> 0 <= S1 -> S1 + 392 <= 2^64 ->
    (V + VSIZE <= S1 + 384 \/ S1 + 392 <= V) -> mv_frame_end v = mv_pc v ->
    mv_n_chk v + 1 < 2^64 -> mv_n_fail v + 1 < 2^64 ->
    VAT psegs m V v -> vmc_wf v -> mem_inv psegs m -> rw_cells psegs m (S1 + 384) [C8 (Z_to_bv 64 fmt)] ->
    rng RNG V VSIZE -> rng RNG (S1 + 384) 8 ->
    (forall (m' : word -> option byte),
       VAT psegs m' V (vchkfail_vmc v) -> munch [(V + 120, V + 140)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (S1 + 384) [C8 (Z_to_bv 64 fmt)] ->
       ExecF.evtF psegs RNG Q (MS (aur SP GP SPE S1 S5 S7 V (Z_to_bv 64 AU_TR_VEJ) x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 fmt)
                                     x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 16) x22 x25 x28 x29 x30 x31)
                              F (Z_to_bv 64 AddrAU.f_dsl_vnote) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (aur SP GP SPE S1 S5 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25
                                  x28 x29 x30 x31) F (Z_to_bv 64 AU_TR_V0) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros VI VB S0 SB SEP EQ B1 B2 V0 WF MI SLF RV RS K. unfold aur in *. unfold VSIZE in *.
    pose proof (munch_refl [(V + 120, V + 140)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_n_chk v WF) as R3.
    pose proof (wf_n_fail v WF) as R4. unfold zu64 in R1, R2, R3, R4.
    unfold AU_TR_V0. vat_open V0.
    zstep. zstep. zstep. zstep. rewrite EQ. brF_f Br. clear Br.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    unfold AU_TR_VEJ in K.
    eapply K; [unfold vchkfail_vmc, U_S06_VOP_wH.fail_vmc, U_S06_VOP_wH.chk_vmc; vat_close; eassumption| eassumption| eassumption| eassumption| eassumption].
  Qed.

  (** after the empty frame's note, + 0x678: j the join *)
  Lemma AU_tr_VEj : forall (RNG : footprint) (Q : machine_state -> Prop) (SP GP SPE S1 S5 S7 V : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
    Q (MS (aur SP GP SPE S1 S5 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
          F (Z_to_bv 64 AU_TR_JOIN) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (aur SP GP SPE S1 S5 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25
                                  x28 x29 x30 x31) F (Z_to_bv 64 AU_TR_VEJ) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold aur in *. unfold AU_TR_VEJ. zstep. apply ExecF.evtF_done.
    unfold AU_TR_JOIN in K. exact K.
  Qed.

  (** the head of a non-empty frame, + 0x640: li s4,16 ; ld pc ; ld fe ; bne (taken, to + 0x740) ; a0 = V ;
      jal dsl_u8 (ra + 0x748; the payload byte and its shadow check: sites/au/dsl_u8_specA_r2) *)
  Lemma AU_tr_VH : forall (RNG : footprint) (Q : machine_state -> Prop) (SP GP SPE S1 S5 S7 V : Z) (v : vmc)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
    AddrAU.img_hi <= V -> V + VSIZE <= 2^64 -> mv_frame_end v <> mv_pc v ->
    VAT psegs m V v -> vmc_wf v -> rng RNG V VSIZE ->
    ExecF.evtF psegs RNG Q (MS (aur SP GP SPE S1 S5 S7 V (Z_to_bv 64 AU_TR_VDR) x5 x6 x7 (Z_to_bv 64 V)
                                  (Z_to_bv 64 (mv_frame_end v)) x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 16) x22 x25
                                  x28 x29 x30 x31) F (Z_to_bv 64 AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (aur SP GP SPE S1 S5 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25
                                  x28 x29 x30 x31) F (Z_to_bv 64 AU_TR_V0) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros VI VB NE V0 WF RV K. unfold aur in *. unfold VSIZE in *.
    pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. unfold zu64 in R1, R2.
    unfold AU_TR_V0. vat_open V0.
    zstep. zstep. zstep. zstep. brF_t Br. clear Br.
    zstep. zstep. unfold AU_TR_VDR in K. exact K.
  Qed.

  (** the fetch's return, + 0x748 (a0 = the byte b): mv a2,a0 ; zext.b a0 ; li a1,8 ; beq a0,a1 (to the allocs) ;
      bnez a0 (to the checks) ; else the      *)
  Lemma AU_tr_VD : forall (RNG : footprint) (Q : machine_state -> Prop) (SP GP SPE S1 S5 S7 V b : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
    0 <= b < 256 ->
    ExecF.evtF psegs RNG Q (MS (aur SP GP SPE S1 S5 S7 V x1 x5 x6 x7 (Z_to_bv 64 b) (Z_to_bv 64 8) (Z_to_bv 64 b)
                                  x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
                           F (Z_to_bv 64 (if b =? 8 then AU_TR_VALLOC else if b =? 0 then AU_TR_VSNAP else AU_TR_VCHK))
                           fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (aur SP GP SPE S1 S5 S7 V x1 x5 x6 x7 (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                                  x22 x25 x28 x29 x30 x31) F (Z_to_bv 64 AU_TR_VDR) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros BR K. unfold aur in *.
    unfold AU_TR_VDR. zstep. zstep. zstep. zstep.
    try rewrite (U_S06_VOP_wH.land255 b) by lia.
    destruct (Z.eqb_spec b 8) as [E8|N8].
    - brF_t Br. clear Br. unfold AU_TR_VALLOC in K. exact K.
    - brF_f Br. clear Br. zstep.
      destruct (Z.eqb_spec b 0) as [E0|N0].
      + brF_f Br. clear Br. unfold AU_TR_VSNAP in K. exact K.
      + brF_t Br. clear Br. unfold AU_TR_VCHK in K. exact K.
  Qed.

  (** the allocs line, + 0x858: jal tramp_alloc_count (ra + 0x85c) *)
  Lemma AU_tr_VA0 : forall (RNG : footprint) (Q : machine_state -> Prop) (SP GP SPE S1 S5 S7 V : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
    ExecF.evtF psegs RNG Q (MS (aur SP GP SPE S1 S5 S7 V (Z_to_bv 64 AU_TR_VA1) x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18
                                  x19 x20 x22 x25 x28 x29 x30 x31) F (Z_to_bv 64 AddrAU.f_tramp_alloc_count) fc None m
                           (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (aur SP GP SPE S1 S5 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25
                                  x28 x29 x30 x31) F (Z_to_bv 64 AU_TR_VALLOC) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold aur in *. unfold AU_TR_VALLOC. zstep. unfold AU_TR_VA1 in K. exact K.
  Qed.

  (** its return, + 0x85c (a0 = the count an): lw alloc_base ; subw a2 = an - base (32-bit) ; a0 = V ;
      a1 = the frame word s1 + 248 ; jal dsl_vnote (ra + 0x870) *)
  Lemma AU_tr_VA1 : forall (RNG : footprint) (Q : machine_state -> Prop) (SP GP SPE S1 S5 S7 V fmt an : Z) (v : vmc)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
    AddrAU.img_hi <= V -> V + VSIZE <= 2^64 -> 0 <= S1 -> S1 + 256 <= 2^64 -> 0 <= an < 2^31 ->
    VAT psegs m V v -> vmc_wf v -> mem_inv psegs m -> rw_cells psegs m (S1 + 248) [C8 (Z_to_bv 64 fmt)] ->
    rng RNG V VSIZE -> rng RNG (S1 + 248) 8 ->
    (forall (y12 : word), bv_unsigned y12 mod 2^32 = (an - mv_alloc_base v) mod 2^32 ->
       ExecF.evtF psegs RNG Q (MS (aur SP GP SPE S1 S5 S7 V (Z_to_bv 64 AU_TR_VAJ) x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 fmt)
                                     y12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
                              F (Z_to_bv 64 AddrAU.f_dsl_vnote) fc None m (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (aur SP GP SPE S1 S5 S7 V x1 x5 x6 x7 (Z_to_bv 64 an) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                                  x22 x25 x28 x29 x30 x31) F (Z_to_bv 64 AU_TR_VA1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros VI VB S0 SB AN V0 WF MI SLF RV RS K. unfold aur in *. unfold VSIZE in *.
    pose proof (wf_alloc_base v WF) as R1. unfold zu32 in R1.
    unfold AU_TR_VA1. vat_open V0.
    zstep. zstep. zstep. zstep. zstep.
    unfold AU_TR_VAJ in K. eapply K. apply U_S06_VOP_wH.subw_mod32.
  Qed.

  (** after the allocs note, + 0x870: j the join *)
  Lemma AU_tr_VAj : forall (RNG : footprint) (Q : machine_state -> Prop) (SP GP SPE S1 S5 S7 V : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
    Q (MS (aur SP GP SPE S1 S5 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
          F (Z_to_bv 64 AU_TR_JOIN) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (aur SP GP SPE S1 S5 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25
                                  x28 x29 x30 x31) F (Z_to_bv 64 AU_TR_VAJ) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold aur in *. unfold AU_TR_VAJ. zstep. apply ExecF.evtF_done.
    unfold AU_TR_JOIN in K. exact K.
  Qed.

  (** the checks' entry + 0x874 (a0 = sub): ld n_chk ; +1 ; a0 = sub - 1 ; sd n_chk ; li a1,6 ;
      bgeu 6,sub-1 -> + 0x890 (sll ; auipc ; add (the table) ; add ; lw ; add ; jr); else j the unknown sub *)
  Lemma AU_tr_VC : forall (RNG : footprint) (Q : machine_state -> Prop) (SP GP SPE S1 S5 S7 V sub : Z) (v : vmc)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
    AddrAU.img_hi <= V -> V + VSIZE <= 2^64 -> 0 < sub < 256 -> mv_n_chk v + 1 < 2^64 ->
    VAT psegs m V v -> vmc_wf v -> mem_inv psegs m -> rng RNG V VSIZE ->
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    (* an unknown sub *)
    (forall (m' : word -> option byte), 8 <= sub ->
       VAT psegs m' V (vchk_vmc v) -> munch [(V + 120, V + 128)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       ExecF.evtF psegs RNG Q (MS (aur SP GP SPE S1 S5 S7 V x1 x5 x6 x7 (Z_to_bv 64 (sub - 1)) (Z_to_bv 64 6) x12
                                     x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
                              F (Z_to_bv 64 AU_TR_VUNK) fc None m' (seg_rom psegs))) ->
    (* a check arm *)
    (forall (m' : word -> option byte) (y10 y11 : word), 1 <= sub <= 7 ->
       VAT psegs m' V (vchk_vmc v) -> munch [(V + 120, V + 128)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       ExecF.evtF psegs RNG Q (MS (aur SP GP SPE S1 S5 S7 V x1 x5 x6 x7 y10 y11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25
                                     x28 x29 x30 x31)
                              F (Z_to_bv 64 (vop_targetAU sub)) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (aur SP GP SPE S1 S5 S7 V x1 x5 x6 x7 (Z_to_bv 64 sub) x11 x12 x13 x14 x15 x16 x17
                                  x18 x19 x20 x22 x25 x28 x29 x30 x31) F (Z_to_bv 64 AU_TR_VCHK) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros VI VB SB B1 V0 WF MI RV RI KU KA. unfold aur in *. unfold VSIZE in *.
    pose proof (wf_n_chk v WF) as R3. unfold zu64 in R3.
    pose proof (munch_refl [(V + 120, V + 128)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    unfold AU_TR_VCHK. vat_open V0.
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
    - brF_f Br. clear Br. zstep. unfold AU_TR_VUNK in KU. eapply KU; [lia| exact V1| eassumption| eassumption| eassumption].
  Qed.

  (** an unknown sub, + 0x24dc: auipc ; add a1 = .str.31 ; a0 = V ; j + 0x2784 ; jal dsl_vnote (ra + 0x2788, the fail
      tail; a2 = the raw byte from the fetch) *)
  Lemma AU_tr_VU : forall (RNG : footprint) (Q : machine_state -> Prop) (SP GP SPE S1 S5 S7 V : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
    ExecF.evtF psegs RNG Q (MS (aur SP GP SPE S1 S5 S7 V (Z_to_bv 64 AU_TR_VF) x5 x6 x7 (Z_to_bv 64 V)
                                  (Z_to_bv 64 AddrAU.d___str__31) x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
                           F (Z_to_bv 64 AddrAU.f_dsl_vnote) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (aur SP GP SPE S1 S5 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25
                                  x28 x29 x30 x31) F (Z_to_bv 64 AU_TR_VUNK) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold aur in *. unfold AU_TR_VUNK.
    zstep. zstep. zstep. zstep. zstep. unfold AU_TR_VF in K. exact K.
  Qed.
End TrVAU.
