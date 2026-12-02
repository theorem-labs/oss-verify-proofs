(*                     (            /     ; claim                     ): the MACHINE WALK of the ASan arm 13 (def_reset) on the
   r2 ASan pin (         =                            ), in the 11-15 ASan footprint form (evtF over a footprint RNG; 11-15
           D17b/DUA/Sp/A13_segA.v, replay-free). Symbol plus offset only. The r2 arm is the plain r2 arm's shape (no flag
   byte, no keep branch, no refusal; my plain D17b/DP/Tr2/Pf/P_A13_walk.v) with the sanitizer's one shadow check:
     a13A_s0      target_run+0x1404: sd zero,568(s1) ; a1 = s1+568 ; a0 = V (s10) ; jal want_def          (ra +0x1414)
     a13A_s1      target_run+0x1414: beqz a0 -> +0x20ac (li s8,2 ; j the tail +0x5660) ;
                                     s2 = a0 ; jal deflateReset                                           (ra +0x1420)
     a13A_join    target_run+0x1420: a2 = rc ; rc != 0 -> the note +0x3dc8 |
                                     a0 = hn & ~DEF_USED ; a3 = 16 ; a1 = [s1+192] = V+208 ; the scan +0x143c
     a13A_loop    target_run+0x143c .. +0x1460: the inlined dsl_hset scan over ASegKitA.hset_findA (no shadow checks)
     a13A_found   target_run+0x3dc4: sd a0,0(a1) (the slot's n), falls into the note
     a13A_note    target_run+0x3dc8: strm->adler behind its shadow check (the ONE report site, stub +0x64c0
                  __asan_report_load8, shown not taken from the shadow byte 0) ; s8 = (rc != 0) ; jal dsl_note (ra +0x3df8)
     a13A_noted   target_run+0x3df8: j the tail +0x5660
     the accounting tail +0x5660 .. +0x56c8 to the join +0x56cc: A_tr_tailA.A_tr_clamp / A_tr_tail (my published kit         ).
   STATUS         complete, rc 0 over       ALONE (ASegKitA, H_flagP, ShadowKitA and FpKitA all placed); its user is my
   row proof D17b/DUA/Tr2/Pf/A_A13_proof (the same publish).
   Registers (ASpInv.lregsA, ArmStmtA.arm_regsA; mkR order ra sp gp tp t0 t1 t2 s0 s1 a0 .. a7 s2 .. s11 t3 .. t6):
   sp = s1 = S1 (target_run's frame base), s6 = SHB (the shadow base), s10 = V; the arm's result in s8, the stream in s2.
   Kits (all in      ): FpKitA, ShadowKitA (         ), ASegKitA (         ), H_flagP. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import H_flagP ShadowKitA ASegKitA.   (* hset_findA, set_nth_mid, land_m257A, shr3_leA, sh1, brF_t0, shk *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: brF_t / brF_f over LibA StepF's footprint zstep *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition A13A_ENTRY : Z := (addr! (AddrA.f_target_run + 0x1404)).      (** op-table word 13 *)
Definition A13A_RET_WD : Z := (addr! (AddrA.f_target_run + 0x1414)).     (** ra of [jal want_def] *)
Definition A13A_RET_RESET : Z := (addr! (AddrA.f_target_run + 0x1420)).  (** ra of [jal deflateReset] *)
Definition A13A_SKIP : Z := (addr! (AddrA.f_target_run + 0x20ac)).       (** li s8,2 ; j the tail *)
Definition A13A_HS_LOOP : Z := (addr! (AddrA.f_target_run + 0x143c)).    (** the inlined dsl_hset's scan *)
Definition A13A_HS_NEXT : Z := (addr! (AddrA.f_target_run + 0x1454)).    (** the scan's miss: next slot *)
Definition A13A_FOUND : Z := (addr! (AddrA.f_target_run + 0x3dc4)).      (** the slot found: store its n *)
Definition A13A_NOTE : Z := (addr! (AddrA.f_target_run + 0x3dc8)).       (** the note's piece = the scan's join *)
Definition A13A_RET_NOTE : Z := (addr! (AddrA.f_target_run + 0x3df8)).   (** ra of [jal dsl_note] *)
Definition A13A_ACCT : Z := (addr! (AddrA.f_target_run + 0x5660)).       (** the shared accounting tail *)
Definition A13A_JOIN : Z := (addr! (AddrA.f_target_run + 0x56cc)).       (** the join (the arm exit) *)
Definition A13A_FMT : Z := AddrA.d___str__54.                            (** "def_reset rc=%d adler=%08lx\n" *)

(** (my plain P_A13_walk.v l.53, restated) *)
Lemma land64_nz13A : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r R NZ E. change 18446744073709551615 with (Z.ones 64) in E. rewrite Z.land_ones in E by lia.
  apply NZ. apply Z.mod_divide in E; [| lia]. destruct E as [k Hk]. nia.
Qed.
(** the note's snez of the int rc, sign-extended into a2 *)
Lemma snez_int13A : forall r, -2^63 <= r < 2^63 -> Z.b2z (0 <? r mod 18446744073709551616) = if r =? 0 then 0 else 1.
Proof.
  intros r R. change 18446744073709551616 with (2^64). destruct (Z.eqb_spec r 0) as [->|NZ]; [reflexivity|].
  assert (P : 0 < r mod 2^64).
  { pose proof (Z.mod_pos_bound r (2^64) ltac:(lia)) as B. destruct (Z.eq_dec (r mod 2^64) 0) as [E|E]; [| lia].
    exfalso. apply NZ. apply Z.mod_divide in E; [| lia]. destruct E as [k Hk]. nia. }
  rewrite (proj2 (Z.ltb_lt 0 (r mod 2^64)) P). reflexivity.
Qed.

Section Seg.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA : Z).                    (* target_run's frame base (sp = s1), V (s10) *)

  (** [a13A_s0] target_run+0x1404: sd zero,568(s1) ; add a1,s1,568 ; mv a0,s10 ; jal want_def *)
  Lemma a13A_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (hv : word)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    rw_cells psegs m (S1 + 568) [C8 hv] -> mem_inv psegs m -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rng RNG (S1 + 568) 8 ->
    (forall m' : mem,
       rw_cells psegs m' (S1 + 568) [C8 (wz 0)] -> mem_inv psegs m' -> munch [(S1 + 568, S1 + 576)] m m' ->
       wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR (wz A13A_RET_WD) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz (S1 + 568)) x12 x13
                                 x14 x15 x16 x17 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_want_def) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A13A_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RC MI S0 S1H RS K. unfold A13A_ENTRY, A13A_RET_WD in *.
    pose proof (munch_refl [(S1 + 568, S1 + 576)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* sd zero,568(s1) ; add a1,s1,568 ; mv a0,s10 ; jal want_def *)
    zstep. zstep. zstep. zstep.
    eapply K; try eassumption.
  Qed.

  (** [a13A_s1] target_run+0x1414, back from want_def (a0 = the stream word pv): beqz a0 -> +0x20ac: li s8,2 ; j the tail |
      mv s2,a0 ; jal deflateReset *)
  Lemma a13A_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2 ^ 64 ->
    (pv = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz SHB) x23 (wz 2) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A13A_ACCT) fc None m (seg_rom psegs))) ->
    (pv <> 0 ->
       evtF psegs RNG Q (MS (mkR (wz A13A_RET_RESET) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                                 (wz pv) x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_deflateReset) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A13A_RET_WD)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PVR KS KR. unfold A13A_RET_WD, A13A_RET_RESET, A13A_ACCT in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x1414))) by (cbn; lia).
    (* beqz a0 *)
    zstep.
    destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    - subst pv. brF_t B0. try clear B0.
      (* target_run+0x20ac: li s8,2 ; j the tail *)
      zstep. zstep. apply KS. reflexivity.
    - brF_f B0. try clear B0.
      (* mv s2,a0 ; jal deflateReset *)
      zstep. zstep. apply KR. exact PNZ.
  Qed.

  (** [a13A_join] target_run+0x1420, the return of deflateReset (a0 = rc): mv a2,a0 ; beqz a0 -> +0x142c: ld a0,568(s1) ;
      and a0,a0,-257 ; li a3,16 ; ld a1,192(s1) (= V+208, the first slot's n cell) ; the scan | j the note *)
  Lemma a13A_join : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (rcz hnv : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> -2^31 <= rcz < 2^31 -> 0 <= hnv < 2 ^ 64 ->
    rw_cells psegs m (S1 + 568) [C8 (wz hnv)] -> rw_cells psegs m (S1 + 192) [C8 (wz (vA + 208))] ->
    rng RNG (S1 + 568) 8 -> rng RNG (S1 + 192) 8 ->
    (rcz <> 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz rcz) x11 (wz rcz) x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A13A_NOTE) fc None m (seg_rom psegs))) ->
    (rcz = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (Z.land hnv (-257))) (wz (vA + 208)) (wz 0)
                                 (wz 16) x14 x15 x16 x17 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A13A_HS_LOOP) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz rcz) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A13A_RET_RESET)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 SH RC HR HN H192 RH R192 K1 K0. unfold A13A_RET_RESET, A13A_NOTE, A13A_HS_LOOP in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x1420))) by (cbn; lia).
    (* mv a2,a0 ; beqz a0 *)
    zstep. zstep.
    destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
    - subst rcz. brF_t B0. try clear B0.
      (* target_run+0x142c: ld a0,568(s1) ; and a0,a0,-257 ; li a3,16 ; ld a1,192(s1) *)
      zstep. zstep. zstep. zstep.
      rewrite ?(land_m257A hnv HR). apply K0. reflexivity.
    - brF_f_by B0 ltac:(first [lia | apply (land64_nz13A rcz); [lia| exact RNZ| exact B0]]). all: try clear B0.
      (* j the note *)
      zstep. apply K1. exact RNZ.
  Qed.

  (** [a13A_noted] target_run+0x3df8, back from dsl_note: j the tail *)
  Lemma a13A_noted : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A13A_ACCT) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A13A_RET_NOTE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A13A_RET_NOTE, A13A_ACCT in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x3df8))) by (cbn; lia).
    (* j the tail *)
    zstep. exact K.
  Qed.

  (** [a13A_loop] target_run+0x143c (11-15 A13_segA.v:296 hset_loop13o over ASegKitA.hset_findA): lw a4,-16(a1) (kind) ; li a5,3 ;
      bne a4,a5 (next) ; ld a4,-8(a1) (p) ; bne a4,s2 (next) ; j the found store. next (+0x1454): add a3,a3,-1 ; add a1,a1,24 ;
      bnez a3 (again) ; j the note. a1 = &h[t].n = V + 24 t + 208, a3 = 16 - t, a0 = the new n, s2 = pv; a2 (rc) rides along *)
  Lemma a13A_loop : forall (c : nat) (Q : machine_state -> Prop) (RNG : footprint) (t pv nv : Z) (v : vmc) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x12 x14 x15 x16 x17 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> vmc_wf v -> 0 <= vA -> vA + 648 <= 2 ^ 47 -> rng RNG vA VSIZE ->
    0 <= t -> t + Z.of_nat c = 16 -> (1 <= c)%nat -> 0 <= pv < 2 ^ 64 ->
    (hset_findA (mv_h v) t c pv = None -> forall (y11 y13 y14 y15 : word),
       evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz nv) y11 x12 y13 y14 y15 x16 x17
                                 (wz pv) x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A13A_NOTE) fc None m (seg_rom psegs))) ->
    (forall (slot : Z) (y14 y15 : word), hset_findA (mv_h v) t c pv = Some slot ->
       evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz nv) (wz (vA + 24 * slot + 208)) x12
                                 (wz (16 - slot)) y14 y15 x16 x17
                                 (wz pv) x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A13A_FOUND) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz nv) (wz (vA + 24 * t + 208)) x12 (wz (16 - t))
                              x14 x15 x16 x17
                              (wz pv) x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A13A_HS_LOOP) fc None m (seg_rom psegs)).
  Proof.
    induction c as [|c IH]; intros until x31; intros V WF V0 VH FV T0 TC C1 PVR KN KH; [lia|].
    unfold A13A_HS_LOOP, A13A_NOTE, A13A_FOUND in *.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    destruct (nth_error (mv_h v) (Z.to_nat t)) as [[[k p] n]|] eqn:NTH.
    2:{ exfalso. apply nth_error_None in NTH. unfold NHANDLES in HL. lia. }
    pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
    unfold VSIZE in *.
    pose proof V as V1.
    apply (proj1 (VAT_hsplit psegs m vA v HL)) in V1. destruct V1 as (_ & VHS & _).
    destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VHS.
    apply (proj1 (hcells_split3 psegs m (vA + 192) pre (k, p, n) post)) in VHS. destruct VHS as (_ & VE & _).
    rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE.
    replace (vA + 192 + 24 * t) with (vA + 24 * t + 192) in VE by lia.
    (* lw a4,-16(a1) ; li a5,3 ; bne a4,a5 *)
    zstep. rewrite ?(sx32_small k) by lia. zstep. zstep.
    cbn [hset_findA] in KN, KH. rewrite NTH in KN, KH.
    assert (NEXT : forall z14 z15 : word, (k =? 3) && (p =? pv) = false ->
      evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz nv) (wz (vA + 24 * t + 208)) x12 (wz (16 - t))
                                z14 z15 x16 x17
                                (wz pv) x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                           F (wz A13A_HS_NEXT) fc None m (seg_rom psegs))).
    { intros z14 z15 HF. rewrite HF in KN, KH. unfold A13A_HS_NEXT.
      (* add a3,a3,-1 ; add a1,a1,24 ; bnez a3 *)
      zstep. zstep. zstep.
      destruct c as [|c'].
      - (* exhausted: j the note *)
        replace (16 - t + -1) with 0 by lia. shk. zstep. apply KN. reflexivity.
      - brF_t G2. try clear G2.
        replace (vA + 24 * t + 232) with (vA + 24 * (t + 1) + 208) by lia.
        replace (16 - t + -1) with (16 - (t + 1)) by lia.
        eapply (IH Q RNG (t + 1) pv nv v m); [exact V| exact WF| exact V0| exact VH| exact FV| lia| lia| lia| lia| |].
        + intros HN y11 y13 y14 y15. apply KN. exact HN.
        + intros slot' y14 y15 HS. apply KH. exact HS. }
    destruct (Z.eqb_spec k 3) as [EK|NK].
    - subst k. brF_f G0. try clear G0.
      (* ld a4,-8(a1) ; bne a4,s2 *)
      zstep. zstep.
      destruct (Z.eqb_spec p pv) as [EP|NP].
      + subst p. brF_f G1. try clear G1.
        (* j the found store *)
        zstep. apply (KH t). rewrite ?Z.eqb_refl. reflexivity.
      + brF_t G1. try clear G1. apply NEXT. rewrite ?(proj2 (Z.eqb_neq p pv) NP). first [reflexivity | apply andb_false_r].
    - brF_t G0. try clear G0. apply NEXT. rewrite ?(proj2 (Z.eqb_neq k 3) NK). reflexivity.
  Qed.

  (** [a13A_found] target_run+0x3dc4 (11-15 A13_segA.v:362 a13o_found): sd a0,0(a1) (the slot's n := nv ; no shadow check) ;
      falls into the note *)
  Lemma a13A_found : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (slot pv n0 nv : Z) (v : vmc)
      (x1 x3 x4 x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> vmc_wf v -> 0 <= vA -> vA + 648 <= 2 ^ 47 -> mem_inv psegs m -> rng RNG vA VSIZE ->
    0 <= slot < 16 -> nth_error (mv_h v) (Z.to_nat slot) = Some (3, pv, n0) -> 0 <= nv < 2 ^ 64 ->
    (forall m', munch [(vA + 24 * slot + 208, vA + 24 * slot + 216)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       VAT psegs m' vA (set_h v (set_nth (Z.to_nat slot) (mv_h v) (3, pv, nv))) ->
       evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz nv) (wz (vA + 24 * slot + 208)) x12 x13 x14
                                 x15 x16 x17 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A13A_NOTE) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz nv) (wz (vA + 24 * slot + 208)) x12 x13 x14
                              x15 x16 x17 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A13A_FOUND) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V WF V0 VH MI FV SR NTH NVR K. unfold A13A_FOUND, A13A_NOTE in *.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
    unfold VSIZE in *.
    apply (proj1 (VAT_hsplit psegs m vA v HL)) in V. destruct V as (VLO' & VHS & VHI).
    destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VHS.
    apply (proj1 (hcells_split3 psegs m (vA + 192) pre (3, pv, n0) post)) in VHS. destruct VHS as (VH1 & VE & VH2).
    rewrite LPRE, Z2Nat.id in VE, VH2 by lia. unfold hcell in VE.
    replace (vA + 192 + 24 * slot) with (vA + 24 * slot + 192) in VE by lia.
    assert (HL1 : Z.of_nat (cells_size (hcells pre)) = 24 * slot)
      by (rewrite hcells_size, Nat2Z.inj_mul, LPRE, Z2Nat.id by lia; reflexivity).
    assert (HL2 : Z.of_nat (cells_size (hcells post)) = 24 * (15 - slot)).
    { rewrite hcells_size, Nat2Z.inj_mul. change (Z.of_nat 24) with 24. f_equal.
      rewrite EHS, length_app in HL. cbn [length] in HL. unfold NHANDLES in HL. rewrite LPRE in HL. lia. }
    pose proof (conj VLO' (conj VH1 (conj VH2 VHI))) as KEEP. clear VLO' VH1 VH2 VHI.
    pose proof (munch_refl [(vA + 24 * slot + 208, vA + 24 * slot + 216)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* sd a0,0(a1) *)
    zstep.
    lazymatch goal with M : munch _ m ?mf |- _ =>
      eapply (K mf); [exact M| exact WM| exact MI|] end.
    destruct KEEP as (VLO' & VH1 & VH2 & VHI).
    assert (HL' : length (mv_h (set_h v (set_nth (Z.to_nat slot) (mv_h v) (3, pv, nv)))) = NHANDLES)
      by (cbn [mv_h set_h]; rewrite length_set_nth; exact HL).
    apply (proj2 (VAT_hsplit psegs _ vA _ HL')). cbn [mv_h set_h]. rewrite EHS, <- LPRE, set_nth_mid.
    split; [| split].
    - change (vcells_lo (set_h v (set_nth (length pre) (pre ++ (3, pv, n0) :: post) (3, pv, nv)))) with (vcells_lo v).
      eapply rw_cells_munch; [exact VLO'| eassumption|]. intros x Hx. rewrite vcells_lo_size in Hx. cbn [outside]. lia.
    - apply (proj2 (hcells_split3 psegs _ (vA + 192) pre (3, pv, nv) post)). rewrite LPRE, Z2Nat.id by lia.
      split; [| split].
      + eapply rw_cells_munch; [exact VH1| eassumption|]. intros x Hx. rewrite HL1 in Hx. cbn [outside]. lia.
      + unfold hcell. replace (vA + 192 + 24 * slot) with (vA + 24 * slot + 192) by lia. eassumption.
      + eapply rw_cells_munch; [exact VH2| eassumption|]. intros x Hx. rewrite HL2 in Hx. cbn [outside]. lia.
    - change (vcells_hi (set_h v (set_nth (length pre) (pre ++ (3, pv, n0) :: post) (3, pv, nv)))) with (vcells_hi v).
      eapply rw_cells_munch; [exact VHI| eassumption|]. intros x Hx. cbn in Hx. cbn [outside]. lia.
  Qed.

  (** [a13A_note] target_run+0x3dc8 (11-15 A13_segA.v:414 a13o_n; a2 = rc, s2 = pv): add a0,s2,96 ; srl a1,a0,0x3 ; add a1,a1,s6 ;
      lbu a1,0(a1) ; beqz a1 (else the report stub +0x64c0, __asan_report_load8: shown not taken) ; ld a3,0(a0) (adler) ;
      snez s8,a2 ; auipc / add a1 (the format) ; mv a0,s10 ; jal dsl_note *)
  Lemma a13A_note : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv rcz ad : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x13 x14 x15 x16 x17 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 < pv -> pv + 112 <= 2 ^ 47 -> -2^31 <= rcz < 2^31 ->
    rw_cells psegs m (pv + AddrA.o_z_stream__adler) [C8 (wz ad)] ->
    u8ro psegs m (Z.shiftr (pv + 96) 3 + SHB) [Z_to_bv 8 0] ->
    rng RNG (pv + 96) 8 -> rng RNG (Z.shiftr (pv + 96) 3 + SHB) 1 ->
    evtF psegs RNG Q (MS (mkR (wz A13A_RET_NOTE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A13A_FMT) (wz rcz)
                              (wz ad) x14 x15 x16 x17 (wz pv) x19 x20 x21 (wz SHB) x23 (wz (if rcz =? 0 then 0 else 1))
                              x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 (wz rcz) x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A13A_NOTE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PV0 PVH RR CAD SH1 R1 RS1 K. unfold A13A_NOTE, A13A_RET_NOTE, A13A_FMT in *.
    pose proof (shr3_leA (pv + 96) ltac:(lia)) as Q1.
    sh1 SH1.
    (* add a0,s2,96 ; srl a1,a0,0x3 ; add a1,a1,s6 ; lbu a1,0(a1) ; beqz a1 *)
    zstep. zstep. zstep. zstep. zstep. brF_t0 B1.
    (* ld a3,0(a0) ; snez s8,a2 *)
    zstep. zstep.
    (* auipc ; add a1 ; mv a0,s10 ; jal dsl_note *)
    zstep. zstep. zstep. zstep.
    (* the snez of the sign-extended int rc, as the stepper wrote it *)
    rewrite (snez_int13A rcz) by lia. exact K.
  Qed.
End Seg.
