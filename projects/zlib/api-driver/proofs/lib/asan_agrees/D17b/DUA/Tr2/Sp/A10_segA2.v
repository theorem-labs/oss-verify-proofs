(*                      D17b/DUA/Tr2/Sp/A10_segA2 = PART W2 (the back walk) of the A_A10 walk Sp/A10_segA (= Require Export
   A10_segA1 A10_segA2; W1 =               's A10_segA1), helper under               's A_A10 claim (                  /       ,
   the     's        /        orders). From the deflate return ra target_run + 0x3848 (A10_segA1.A10_RET_DEFL) to the clamp
   entry + 0x5660 (A10_segA1.A10_EXIT = A_tr_tailA.A_T_CLAMP: the shared tail to the join + 0x56cc is A_tr_tailA's, as the
   other rows use it).
   A RE-WALK of         D17b/DUA/Sp/A10_segA's back pieces (base            relabel/e12; e12's lemma NAMES kept: a10o_s6,
   hset_loop10o, a10o_found, a10o_s7 .. a10o_s12) over the r2 ASan pin's code (           's                       ): the r2
   register roles are V in s10, the stream in s3, the flush word in s2, the op index in s4 (parked in the frame slot 424 while
   s4 holds `produced`), the cap in s8, a shadow address in s5; the shadow base is read from the frame slot 456; the frame's
   parked cursor addresses sit in the slots 136 .. 176 / 248 (W1 writes them). Statements over symbol + offset only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA ASegKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A10_segA1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit (a shared text) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte). Local Notation wz z := (Z_to_bv 64 z).

Section Seg10.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA : Z).                    (* target_run's frame base, V *)

  (* mkR's order: ra sp gp tp t0 t1 t2 s0 s1 a0 .. a7 s2 .. s11 t3 .. t6 *)

  Definition A10_LOOP : Z := (addr! (AddrA.f_target_run + 0x385c)).    (** the inlined dsl_hset's scan *)
  Definition A10_FOUND : Z := (addr! (AddrA.f_target_run + 0x3bf4)).   (** the slot found: store its n *)
  Definition A10_T : Z := (addr! (AddrA.f_target_run + 0x3bf8)).       (** the tail (not found, or after the store) *)

  (** [a10o_s6]: back from deflate (a0 = rc): s6 = rc ; a6 = the out slot's word hn ; a1 = hn | DEF_USED ; a3 = 16 ;
      a2 = [S1 + 192] = V + 208 (&h[0].n) ; the scan *)
  Lemma a10o_s6 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (hn : Z) (rcw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> 0 <= hn < 2 ^ 64 ->
    rw_cells psegs m (S1 + 568) [C8 (wz hn)] -> rw_cells psegs m (S1 + 192) [C8 (wz (vA + 208))] ->
    rng RNG (S1 + 568) 8 -> rng RNG (S1 + 192) 8 ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rcw (wz (Z.lor hn 256)) (wz (vA + 24 * 0 + 208))
                              (wz (16 - 0)) x14 x15 (wz hn) x17 x18 x19 x20 x21 rcw x23 x24 x25 (wz vA) x27
                              x28 x29 x30 x31)
                         F (wz A10_LOOP) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rcw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A10_RET_DEFL)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 SH HR CH C192 RH R192 K. unfold A10_RET_DEFL, A10_LOOP in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x3848))) by (cbn; lia).
    replace (vA + 24 * 0 + 208) with (vA + 208) in K by lia. replace (16 - 0) with 16 in K by lia.
    (* mv s6,a0 ; ld a6,568(s1) ; or a1,a6,256 ; li a3,16 ; ld a2,192(s1) *)
    zstep. zstep. zstep. zstep. zstep.
    exact K.
  Qed.

  (** [hset_loop10o] + 0x385c: lw a4,-16(a2) (kind) ; li a5,3 ; bne a4,a5 (next) ; ld a4,-8(a2) (p) ;
      beq a4,s3 (the found store). next (+ 0x3870): add a3,a3,-1 ; add a2,a2,24 ; bnez a3 (again) ; j the tail.
      a2 = &h[t].n = V + 24 t + 208, a3 = 16 - t, a1 = the new n, s3 = s. The scan function is ASegKitA.hset_findA *)
  Lemma hset_loop10o : forall (c : nat) (Q : machine_state -> Prop) (RNG : footprint) (t pv nv : Z) (v : vmc) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x10 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> vmc_wf v -> 0 <= vA -> vA + 648 <= 2 ^ 47 -> rng RNG vA VSIZE ->
    0 <= t -> t + Z.of_nat c = 16 -> (1 <= c)%nat -> 0 <= pv < 2 ^ 64 ->
    (hset_findA (mv_h v) t c pv = None -> forall (y12 y14 y15 : word),
       evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz nv) y12 (wz 0) y14 y15 x16 x17
                                 x18 (wz pv) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A10_T) fc None m (seg_rom psegs))) ->
    (forall (slot : Z) (y14 y15 : word), hset_findA (mv_h v) t c pv = Some slot ->
       evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz nv) (wz (vA + 24 * slot + 208))
                                 (wz (16 - slot)) y14 y15 x16 x17
                                 x18 (wz pv) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A10_FOUND) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz nv) (wz (vA + 24 * t + 208)) (wz (16 - t))
                              x14 x15 x16 x17
                              x18 (wz pv) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A10_LOOP) fc None m (seg_rom psegs)).
  Proof.
    induction c as [|c IH]; intros until x31; intros V WF V0 VH FV T0 TC C1 PVR KN KH; [lia|].
    unfold A10_LOOP, A10_T, A10_FOUND in *.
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
    (* lw a4,-16(a2) ; li a5,3 ; bne a4,a5 *)
    zstep. rewrite ?(sx32_small k) by lia. zstep. zstep.
    cbn [hset_findA] in KN, KH. rewrite NTH in KN, KH.
    assert (NEXT : forall z14 z15 : word, (k =? 3) && (p =? pv) = false ->
      evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz nv) (wz (vA + 24 * t + 208)) (wz (16 - t))
                                z14 z15 x16 x17
                                x18 (wz pv) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                           F (wz (addr! (AddrA.f_target_run + 0x3870))) fc None m (seg_rom psegs))).
    { intros z14 z15 HF. rewrite HF in KN, KH.
      (* add a3,a3,-1 ; add a2,a2,24 ; bnez a3 *)
      zstep. zstep. zstep.
      destruct c as [|c'].
      - (* exhausted: j the tail *)
        replace (16 - t + -1) with 0 by lia. shk. zstep. apply KN. reflexivity.
      - brF_t G2. try clear G2.
        replace (vA + 24 * t + 232) with (vA + 24 * (t + 1) + 208) by lia.
        replace (16 - t + -1) with (16 - (t + 1)) by lia.
        eapply (IH Q RNG (t + 1) pv nv v m); [exact V| exact WF| exact V0| exact VH| exact FV| lia| lia| lia| lia| |].
        + intros HN y12 y14 y15. apply KN. exact HN.
        + intros slot' y14 y15 HS. apply KH. exact HS. }
    destruct (Z.eqb_spec k 3) as [EK|NK].
    - subst k. brF_f G0. try clear G0.
      (* ld a4,-8(a2) ; beq a4,s3 *)
      zstep. zstep.
      destruct (Z.eqb_spec p pv) as [EP|NP].
      + subst p. brF_t G1. try clear G1.
        apply (KH t). rewrite ?Z.eqb_refl. reflexivity.
      + brF_f G1. try clear G1. apply NEXT. rewrite ?(proj2 (Z.eqb_neq p pv) NP). first [reflexivity | apply andb_false_r].
    - brF_t G0. try clear G0. apply NEXT. rewrite ?(proj2 (Z.eqb_neq k 3) NK). reflexivity.
  Qed.

  (** [a10o_found] + 0x3bf4: sd a1,0(a2) (the slot's n := nv ; no shadow check) ; falls into the tail *)
  Lemma a10o_found : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (slot pv n0 nv : Z) (v : vmc)
      (x1 x3 x4 x5 x6 x7 x8 x10 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> vmc_wf v -> 0 <= vA -> vA + 648 <= 2 ^ 47 -> mem_inv psegs m -> rng RNG vA VSIZE ->
    0 <= slot < 16 -> nth_error (mv_h v) (Z.to_nat slot) = Some (3, pv, n0) -> 0 <= nv < 2 ^ 64 ->
    (forall m', munch [(vA + 24 * slot + 208, vA + 24 * slot + 216)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       VAT psegs m' vA (set_h v (set_nth (Z.to_nat slot) (mv_h v) (3, pv, nv))) ->
       evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz nv) (wz (vA + 24 * slot + 208)) x13 x14
                                 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A10_T) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz nv) (wz (vA + 24 * slot + 208)) x13 x14
                              x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A10_FOUND) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V WF V0 VH MI FV SR NTH NVR K. unfold A10_FOUND, A10_T in *.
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
    (* sd a1,0(a2) *)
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

  Definition A10_RET_NOTE1 : Z := (addr! (AddrA.f_target_run + 0x3c5c)).   (** ra of the first [jal dsl_note] *)
  Definition A10_RET_REPORT : Z := (addr! (AddrA.f_target_run + 0x3c7c)).  (** ra of [jal dsl_report] *)
  Definition A10_RET_NOTE2 : Z := (addr! (AddrA.f_target_run + 0x3d00)).   (** ra of the counters' [jal dsl_note] *)
  Definition A10_RET_MSG : Z := (addr! (AddrA.f_target_run + 0x3d0c)).     (** ra of [jal note_msg] *)
  Definition A10_RET_KEEP : Z := (addr! (AddrA.f_target_run + 0x3d24)).    (** ra of [jal keep] *)
  Definition A_FMT_def_push10 : Z := AddrA.d___str__51.                   (** "def_push wb=%d flush=%d in=%u cap=%u rc=%d left=%u\n" *)
  Definition A_W_def_push10 : Z := AddrA.d___str__93.                     (** "def_push" *)
  Definition A_FMT_counters10 : Z := AddrA.d___str__112.                  (** "  tin=%lu tout=%lu adler=%08lx dtype=%d\n" *)

  (* THE TAIL, s7 .. s12. [sh x] = the shadow address of x. s8 holds the cap until a10o_s12; the shadow base is read
     from the frame's slot 456 (a2 in a10o_s9, s6 at the end); s4 = op is parked in the slot 424 while s4 = produced *)
  Let sh (x : Z) : Z := Z.shiftr x 3 + SHB.

  (* W1's six parked slot words come as ONE fact, exactly as A10_segA1's a10o_s5 hands them over (                       the
     top passes that fact unchanged): rw_cells (S1 + 136) [sh pv; pv + 24; ni; pv + 8; sh (pv + 32); sh (pv + 8)] = the slots
     136 / 144 / 152 / 160 / 168 / 176. a10o_s7 / a10o_s12 read the slots out of it directly (the stepper reads a cell at its
     offset in a multi-cell fact, as e12's a10o_s12 did with its 4-cell fact); no split lemma, no extra import. *)

  (** [a10o_s7]: + 0x3bf8 (the scan's end): avail_out through the slots 168 / 248, the shadow of s + 8 through the slot
      176 ; the op index is PARKED in the frame's slot 424 ; s4 := produced = (cap - avail_out) as a u32 ; a7 = avail_in ;
      a4 = n_in from the slot 152 ; dsl_note(V, .str.52, (hn & 255) - 64, flush, n_in, cap, rc, avail_in) *)
  Lemma a10o_s7 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (pv ni cap ao ai hn : Z) (rcw fw opw w424 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x17 x21 x23 x25 x27 x28 x29 x30 x31 : word),
    zsblkS S1 pv -> 2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> 0 <= ni < 2 ^ 32 ->
    0 <= ao <= cap -> cap <= 16384 -> 0 <= ai < 2 ^ 32 -> 0 <= hn < 2 ^ 64 ->
    mem_inv psegs m ->
    rw_cells psegs m (S1 + 136) [C8 (wz (sh pv)); C8 (wz (pv + 24)); C8 (wz ni); C8 (wz (pv + 8));
                                 C8 (wz (sh (pv + 32))); C8 (wz (sh (pv + 8)))] ->
    rw_cells psegs m (S1 + 248) [C8 (wz (pv + 32))] ->
    rw_cells psegs m (S1 + 424) [C8 w424] ->
    rw_cells psegs m (pv + 8) [C4 (wz ai)] -> rw_cells psegs m (pv + 32) [C4 (wz ao)] ->
    u8ro psegs m (sh (pv + 8)) [Z_to_bv 8 0] -> u8ro psegs m (sh (pv + 32)) [Z_to_bv 8 0] ->
    rng RNG pv 40 -> rng RNG (sh pv) 14 -> rng RNG (S1 + 152) 32 -> rng RNG (S1 + 248) 8 -> rng RNG (S1 + 424) 8 ->
    (forall m', munch [(S1 + 424, S1 + 432)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (S1 + 424) [C8 opw] ->
       evtF psegs RNG Q (MS (mkR (wz A10_RET_NOTE1) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT_def_push10)
                                 (wz (DslZlib.WB_OF hn)) fw (wz ni) (wz cap) rcw (wz ai)
                                 fw (wz pv) (wz (cap - ao)) x21 rcw x23 (wz cap) x25 (wz vA) x27
                                 x28 x29 x30 x31)
                            F (wz AddrA.f_dsl_note) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 (wz hn) x17
                              fw (wz pv) opw x21 rcw x23 (wz cap) x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A10_T) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros ZB S0 SH NIR AOR CAPR AIR HR MI C136 C248 C424 C8' C32 SH8 SH32
      R0 RS0 R152 R248 R424 K.
    unfold A10_T, A10_RET_NOTE1, A_FMT_def_push10, sh in *.
    destruct ZB as (PR & PS & PF & PFS).
    assert (P0 : 0 <= pv) by lia. assert (PH : pv + 112 <= 2 ^ 47) by lia.
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    pose proof (shr3_leA pv ltac:(lia)) as Q0. pose proof (shr3_rngA pv 8 ltac:(lia) ltac:(lia)) as G8.
    pose proof (shr3_rngA pv 32 ltac:(lia) ltac:(lia)) as G32.
    pose proof (munch_refl [(S1 + 424, S1 + 432)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* ld a0,168(s1) ; lb a1 shadow(s + 32) ; ld a0,248(s1) ; beqz *)
    zstep. sh1 SH32. zstep. zstep. zstep. brF_t0 G0.
    (* sd s4,424(s1) ; ld a1,176(s1) ; lb a2 shadow(s + 8) ; lw a1,0(a0) avail_out ; beqz *)
    zstep. zstep. sh1 SH8. zstep. zstep. rewrite (sx32_small ao) by lia. zstep. brF_t0 G1.
    (* subw a1,s8,a1 ; lwu a7,8(s3) ; sll a1,a1,32 ; srl s4,a1,32 ; zext.b a0,a6 ; add a2,a0,-64 ; auipc ;
       add a1 (.str.52) ; mv a0,s10 ; mv a3,s2 ; ld a4,152(s1) ; mv a5,s8 ; mv a6,s6 ; jal dsl_note *)
    do 14 zstep.
    rewrite (bv_swrap_small 32 (cap - ao)) by (change (bv_half_modulus 32) with (2^31)%Z; lia).
    rewrite ?(Z.mod_small (cap - ao) 18446744073709551616) by lia. rewrite ?(Z.mod_small (cap - ao) 4294967296) by lia.
    replace (zx32 (wz ai)) with (wz ai) by (unfold zx32; rewrite unsigned_lit by lia; rewrite Z.mod_small by lia; reflexivity).
    eapply K; eassumption.
  Qed.

  (** [a10o_s8]: back from the note: a3 = sc_out = [[S1 + 472] + 28] ;
      dsl_report(V, .str.94, rc (s6), sc_out, produced (s4)) *)
  Lemma a10o_s8 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (B472 DO : Z)
      (rcw pw : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 < DO < 2^64 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 -> 0 <= B472 -> B472 + 36 <= 2 ^ 64 ->
    rw_cells psegs m (S1 + 472) [C8 (wz B472)] -> ro_cells psegs m (B472 + 28) [C8 (wz DO)] ->
    rng RNG (S1 + 472) 8 -> rng RNG (B472 + 28) 8 ->
    evtF psegs RNG Q (MS (mkR (wz A10_RET_REPORT) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_W_def_push10) rcw
                              (wz DO) pw x15 x16 x17 x18 x19 pw x21 rcw x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_report) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 pw x21 rcw x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A10_RET_NOTE1)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros DOR S0 SH B0 BH C472 CO R472 RO K.
    unfold A10_RET_NOTE1, A10_RET_REPORT, A_W_def_push10 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x3c5c))) by (cbn; lia).
    (* ld a0,472(s1) ; ld a3,28(a0) sc_out ; auipc ; add a1 (.str.94) ; mv a0,s10 ; mv a2,s6 ; mv a4,s4 ;
       jal dsl_report *)
    do 8 zstep. exact K.
  Qed.

  (** [a10o_s9]: back from the report: a2 = [S1 + 456] = SHB ; the shadow checks of s + 16, s + 40, s + 96
      (8 bytes each, a report path) and s + 88 (4 bytes, a slow path) ;
      dsl_note(V, .str.113, [s + 16], [s + 40], [s + 96], (int) [s + 88]) *)
  Lemma a10o_s9 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv n88 : Z)
      (w16 w40 w96 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    zsblkS S1 pv -> 2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> -2^31 <= n88 < 2^31 ->
    rw_cells psegs m (S1 + 456) [C8 (wz SHB)] ->
    ro_cells psegs m (pv + 16) [C8 w16] -> ro_cells psegs m (pv + 40) [C8 w40] ->
    ro_cells psegs m (pv + 88) [C4 (wz n88)] -> ro_cells psegs m (pv + 96) [C8 w96] ->
    u8ro psegs m (sh (pv + 16)) [Z_to_bv 8 0] -> u8ro psegs m (sh (pv + 40)) [Z_to_bv 8 0] ->
    u8ro psegs m (sh (pv + 96)) [Z_to_bv 8 0] -> u8ro psegs m (sh (pv + 88)) [Z_to_bv 8 0] ->
    rng RNG pv 112 -> rng RNG (sh pv) 14 -> rng RNG (S1 + 456) 8 ->
    evtF psegs RNG Q (MS (mkR (wz A10_RET_NOTE2) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT_counters10)
                              w16 w40 w96 (wz n88) x16 x17 x18 (wz pv) x20 x21 x22 x23 x24 x25 (wz vA)
                              x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz pv) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A10_RET_REPORT)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros ZB S0 SH DTR C456 C16 C40 C88 C96 SH16 SH40 SH96 SH88 R0 RS0 R456 K.
    unfold A10_RET_REPORT, A10_RET_NOTE2, A_FMT_counters10, sh in *.
    destruct ZB as (PR & PS & PF & PFS).
    assert (P0 : 0 <= pv) by lia. assert (PH : pv + 112 <= 2 ^ 47) by lia.
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    pose proof (shr3_leA pv ltac:(lia)) as Q0.
    pose proof (shr3_rng14_20 pv 16 ltac:(lia) ltac:(lia)) as G16. pose proof (shr3_rng14_20 pv 40 ltac:(lia) ltac:(lia)) as G40.
    pose proof (shr3_rng14_20 pv 88 ltac:(lia) ltac:(lia)) as G88. pose proof (shr3_rng14_20 pv 96 ltac:(lia) ltac:(lia)) as G96.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x3c7c))) by (cbn; lia).
    sh1 SH16. sh1 SH40. sh1 SH88. sh1 SH96.
    (* add a0,s3,16 ; srl a1,a0,3 ; ld a2,456(s1) the shadow base ; add a1,a1,a2 ; lbu ; beqz *)
    zstep. zstep. zstep. zstep. zstep. zstep. brF_t0 G0.
    (* add a0,s3,40 ; srl ; add ; lbu ; beqz *)
    zstep. zstep. zstep. zstep. zstep. brF_t0 G1.
    (* add a0,s3,96 ; srl ; add ; lbu ; beqz *)
    zstep. zstep. zstep. zstep. zstep. brF_t0 G2.
    (* add a0,s3,88 ; srl ; add ; lb ; ld a2,16(s3) ; ld a3,40(s3) ; ld a4,96(s3) ; beqz *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. brF_t0 G3.
    (* lw a5,88(s3) ; auipc ; add a1 (.str.113) ; mv a0,s10 ; jal dsl_note *)
    zstep. rewrite (sx32_small n88) by lia. zstep. zstep. zstep. zstep.
    exact K.
  Qed.

  (** [a10o_s10]: back from the note: note_msg(V, s) *)
  Lemma a10o_s10 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A10_RET_MSG) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz pv) x12 x13 x14 x15 x16 x17
                              x18 (wz pv) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_note_msg) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz pv) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A10_RET_NOTE2)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A10_RET_NOTE2, A10_RET_MSG in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x3d00))) by (cbn; lia).
    (* mv a0,s10 ; mv a1,s3 ; jal note_msg *)
    zstep. zstep. zstep. exact K.
  Qed.

  (** [a10o_s11]: back from note_msg: keep(V, 2, sc_out, produced (s4)) *)
  Lemma a10o_s11 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (B472 DO : Z) (pw : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 < DO < 2^64 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 -> 0 <= B472 -> B472 + 36 <= 2 ^ 64 ->
    rw_cells psegs m (S1 + 472) [C8 (wz B472)] -> ro_cells psegs m (B472 + 28) [C8 (wz DO)] ->
    rng RNG (S1 + 472) 8 -> rng RNG (B472 + 28) 8 ->
    evtF psegs RNG Q (MS (mkR (wz A10_RET_KEEP) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz 2) (wz DO) pw x14
                              x15 x16 x17 x18 x19 pw x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_keep) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 pw x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A10_RET_MSG)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros DOR S0 SH B0 BH C472 CO R472 RO K.
    unfold A10_RET_MSG, A10_RET_KEEP in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x3d0c))) by (cbn; lia).
    (* ld a0,472(s1) ; ld a2,28(a0) sc_out ; li a1,2 ; mv a0,s10 ; mv a3,s4 ; jal keep *)
    do 6 zstep. exact K.
  Qed.

  Definition A10_SWTAB : Z := AddrA.d_switch__table__target_run.   (** rc + 5 -> the result, int32[7] *)
  (** the result the table and the bltu compute: 0 for Z_OK and Z_STREAM_END, else 1 (the patched push_resA) *)
  Definition push_res10 (rcv : Z) : Z := if (rcv =? 0) || (rcv =? 1) then 0 else 1.

  (* the read fact for byte k of the switch table's shadow (H: its 4 bytes at Z.shiftr A10_SWTAB 3 + SHB), at the
     address the stepper computes: the table's shadow index computed from AddrA, never written as a literal *)
  Ltac tab_rd10 k :=
    let L := eval vm_compute in (Z.shiftr AddrA.d_switch__table__target_run 3 + k) in
    let RDT := fresh "RDT" in
    (* the table's shadow fact, found by its form (the cursor stores before it re-state the memory facts) *)
    match goal with H : u8ro _ _ (Z.shiftr AddrA.d_switch__table__target_run 3 + SHB) _ |- _ =>
      pose proof (u8ro_read _ _ _ _ k _ (wa (L + SHB)) H eq_refl ltac:(lia) ltac:(f_equal; vm_compute; reflexivity)) as RDT
    end.

  (** [a10o_s12]: back from keep: THE END. The four cursors are cleared, each behind its shadow check, through the
      parked addresses (the slots 136, 160, 144, 168, 176, 248 and s5) ; s4 := [S1 + 424] (the op index BACK) ;
      s6 = rc + 5 ; rc + 5 <= 6 (unsigned) -> s8 = table[rc + 5] (its shadow check: the table's last granule is
      partial) | s8 = 1 ; s6 := [S1 + 456] = SHB on both paths ; the arm exit A10_EXIT = the clamp entry + 0x5660 *)
  Lemma a10o_s12 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv ni rcv kr : Z) (opw : word)
      (w0 w8 w24 w32 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    zsblkS S1 pv -> 2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> -2^31 <= rcv < 2^31 ->
    mem_inv psegs m ->
    rw_cells psegs m (S1 + 136) [C8 (wz (sh pv)); C8 (wz (pv + 24)); C8 (wz ni); C8 (wz (pv + 8));
                                 C8 (wz (sh (pv + 32))); C8 (wz (sh (pv + 8)))] ->
    rw_cells psegs m (S1 + 248) [C8 (wz (pv + 32))] ->
    rw_cells psegs m (S1 + 424) [C8 opw] -> rw_cells psegs m (S1 + 456) [C8 (wz SHB)] ->
    rw_cells psegs m pv [C8 w0; C4 w8] -> rw_cells psegs m (pv + 24) [C8 w24; C4 w32] ->
    u8ro psegs m (sh pv) [Z_to_bv 8 0] -> u8ro psegs m (sh (pv + 8)) [Z_to_bv 8 0] ->
    u8ro psegs m (sh (pv + 24)) [Z_to_bv 8 0] -> u8ro psegs m (sh (pv + 32)) [Z_to_bv 8 0] ->
    u8ro psegs m (Z.shiftr A10_SWTAB 3 + SHB) [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 kr] -> (kr = 0 \/ (1 <= kr <= 7 /\ 3 < kr)) ->
    rng RNG pv 40 -> rng RNG (sh pv) 14 -> rng RNG (S1 + 136) 48 -> rng RNG (S1 + 248) 8 ->
    rng RNG (S1 + 424) 8 -> rng RNG (S1 + 456) 8 -> rng RNG (Z.shiftr A10_SWTAB 3 + SHB) 4 ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (forall m', munch [(pv, pv + 12); (pv + 24, pv + 36)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' pv [C8 (wz 0); C4 (wz 0)] -> rw_cells psegs m' (pv + 24) [C8 (wz 0); C4 (wz 0)] ->
       forall (y10 y11 y12 : word),
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 y12 (wz (pv + 32)) (wz (pv + 24))
                                 x15 x16 x17 x18 (wz pv) opw (wz (sh (pv + 24)))
                                 (wz SHB) x23 (wz (push_res10 rcv)) x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz A10_EXIT) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz pv) x20 (wz (sh (pv + 24))) (wz rcv) x23 x24 x25 (wz vA)
                              x27 x28 x29 x30 x31)
                         F (ret_pc (wz A10_RET_KEEP)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros ZB S0 SH RR MI C6 C248 C424 C456 C0 C24 SH0 SH8 SH24 SH32 SHT KR
      R0 RS0 R136 R248 R424 R456 RST RIMG K.
    unfold A10_RET_KEEP, A10_EXIT, A10_SWTAB, sh in *.
    destruct ZB as (PR & PS & PF & PFS).
    assert (P0 : 0 <= pv) by lia. assert (PH : pv + 112 <= 2 ^ 47) by lia.
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    pose proof (shr3_leA pv ltac:(lia)) as Q0. pose proof (shr3_rngA pv 8 ltac:(lia) ltac:(lia)) as G8.
    pose proof (shr3_rngA pv 24 ltac:(lia) ltac:(lia)) as G24. pose proof (shr3_rngA pv 32 ltac:(lia) ltac:(lia)) as G32.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x3d24))) by (cbn; lia).
    (* the switch table's shadow index as an equation in context (the 11-15 text's E17824), its value COMPUTED from AddrA,
       so that lia separates the table's shadow from the cursor stores and the stores keep the table's shadow fact *)
    let tv := eval vm_compute in (Z.shiftr AddrA.d_switch__table__target_run 3) in
    pose proof (eq_refl : Z.shiftr AddrA.d_switch__table__target_run 3 = tv) as ETAB.
    pose proof (munch_refl [(pv, pv + 12); (pv + 24, pv + 36)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    sh1 SH0.
    (* ld a0,136(s1) ; lbu shadow(s) ; beqz ; sd zero,0(s3) *)
    zstep. zstep. zstep. brF_t0 G0. zstep.
    sh1 SH8.
    (* ld a0,176(s1) ; lb a2 shadow(s + 8) ; ld s4,424(s1) ; ld a0,160(s1) ; ld a3,248(s1) ; ld a4,144(s1) ; beqz ;
       sw zero,0(a0) *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. brF_t0 G1. zstep.
    sh1 SH24.
    (* lbu a0,0(s5) shadow(s + 24) ; beqz ; sd zero,0(a4) *)
    zstep. zstep. brF_t0 G2. zstep.
    sh1 SH32.
    (* ld a0,168(s1) ; lb shadow(s + 32) ; beqz *)
    zstep. zstep. zstep. brF_t0 G3.
    (* addw s6,s6,5 ; li a0,6 ; sw zero,0(a3) ; bltu a0,s6 *)
    zstep. zstep. zstep. zstep.
    (* rc over the whole int range: from 2^31 - 5 on, rc + 5 wraps negative as a 32-bit sum, so it is huge as unsigned:
       li s8,1 ; j + 0x5730 ; ld s6,456(s1) ; j the clamp *)
    destruct (Z_le_gt_dec rcv (2 ^ 31 - 6)) as [SM|BG].
    2:{ lazymatch goal with |- context [bv_swrap 32 ?e] =>
          replace (bv_swrap 32 e) with (rcv + 5 - 4294967296)
            by (clear - BG RR; unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus;
                change (2 ^ Z.of_N 32) with 4294967296; change (4294967296 / 2) with 2147483648;
                Z.div_mod_to_equations; lia)
        end.
        brF_t_by G4 ltac:(Z.div_mod_to_equations; lia). try clear G4. zstep. zstep. zstep. zstep.
        assert (PRS : push_res10 rcv = 1)
          by (unfold push_res10; replace ((rcv =? 0) || (rcv =? 1))%bool with false; [reflexivity|];
              symmetry; apply Bool.orb_false_iff; split; apply Z.eqb_neq; lia).
        rewrite PRS in K. eapply K; eassumption. }
    replace (bv_swrap 32 (rcv mod 18446744073709551616 + 5)) with (rcv + 5)
      by (unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus; change (2 ^ Z.of_N 32) with 4294967296;
          change (4294967296 / 2) with 2147483648; Z.div_mod_to_equations; lia).
    assert (CI : rcv + 5 < 0 \/ 6 < rcv + 5 \/ rcv = -5 \/ rcv = -4 \/ rcv = -3 \/ rcv = -2 \/ rcv = -1 \/ rcv = 0 \/ rcv = 1)
      by lia.
    destruct CI as [LO|[HI|CI]].
    - (* rc + 5 < 0: huge as unsigned ; li s8,1 ; j + 0x5730 ; ld s6,456(s1) ; j the clamp *)
      brF_t_by G4 ltac:(Z.div_mod_to_equations; lia). try clear G4. zstep. zstep. zstep. zstep.
      assert (PRS : push_res10 rcv = 1)
        by (unfold push_res10; replace ((rcv =? 0) || (rcv =? 1))%bool with false; [reflexivity|];
            symmetry; apply Bool.orb_false_iff; split; apply Z.eqb_neq; lia).
      rewrite PRS in K. eapply K; eassumption.
    - brF_t_by G4 ltac:(Z.div_mod_to_equations; lia). try clear G4. zstep. zstep. zstep. zstep.
      assert (PRS : push_res10 rcv = 1)
        by (unfold push_res10; replace ((rcv =? 0) || (rcv =? 1))%bool with false; [reflexivity|];
            symmetry; apply Bool.orb_false_iff; split; apply Z.eqb_neq; lia).
      rewrite PRS in K. eapply K; eassumption.
    - (* in range: sll a0,s6,2 ; auipc ; add a1 (the table) ; add a0,a1,a0 ; srl a1,a0,3 ; ld s6,456(s1) ;
         add a1,a1,s6 ; lb shadow(table[i]) ; beqz ; lw s8 ; j the clamp *)
      destruct CI as [E|[E|[E|[E|[E|[E|E]]]]]]; subst rcv; brF_f G4; try clear G4; do 7 zstep.
      + tab_rd10 0. zstep. zstep. brF_t0 G5. zstep. zstep. eapply K; eassumption.
      + tab_rd10 0. zstep. zstep. brF_t0 G5. zstep. zstep. eapply K; eassumption.
      + tab_rd10 1. zstep. zstep. brF_t0 G5. zstep. zstep. eapply K; eassumption.
      + tab_rd10 1. zstep. zstep. brF_t0 G5. zstep. zstep. eapply K; eassumption.
      + tab_rd10 2. zstep. zstep. brF_t0 G5. zstep. zstep. eapply K; eassumption.
      + tab_rd10 2. zstep. zstep. brF_t0 G5. zstep. zstep. eapply K; eassumption.
      + (* table[6]: the last, partial granule: beqz not taken ; j ; and a2,a0,7 ; add a2,a2,3 ;
           bge a2,a1 (not taken) ; j back ; lw s8 ; j the clamp *)
        assert (CK : kr = 0 \/ kr = 4 \/ kr = 5 \/ kr = 6 \/ kr = 7) by lia.
        destruct CK as [-> | [-> | [-> | [-> | ->]]]].
        * tab_rd10 3. zstep. zstep. brF_t0 G5. zstep. zstep. eapply K; eassumption.
        * tab_rd10 3. zstep. zstep. shk. zstep. zstep. zstep. zstep. shk. zstep. zstep. zstep.
          eapply K; eassumption.
        * tab_rd10 3. zstep. zstep. shk. zstep. zstep. zstep. zstep. shk. zstep. zstep. zstep.
          eapply K; eassumption.
        * tab_rd10 3. zstep. zstep. shk. zstep. zstep. zstep. zstep. shk. zstep. zstep. zstep.
          eapply K; eassumption.
        * tab_rd10 3. zstep. zstep. shk. zstep. zstep. zstep. zstep. shk. zstep. zstep. zstep.
          eapply K; eassumption.
  Qed.
End Seg10.
