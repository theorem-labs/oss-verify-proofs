(*                           , Pf/A_A25_walk (row A_A25,              reclaim        on           's word): my dev walk
   a25/src/A25W.v (round w8       ) cut to its SEGMENTS a25_s1 .. a25_hc. The two tails it also had are not here: the
   top closes them by the placed accounting routes (rc 0 / 1:             then              ; rc 2:
   Pf/A_A16_walk.sdA_skip then Sp/A_tr_skipA). No A_tr_* import: since        Sp/A_tr_tailA Requires LibA.StepF,
   whose global step_core changes zstep under the inlined-read kit (as the placed              , which imports
   neither). *)
(*                     (api r2         , ASan pin          =                            , lps         ): the machine walk
   of target_run segment A_A25 (ARM 25, end), WALK FIRST (    ). Symbol + offset only.
   Listing:                                     (                 over the unstripped pin).
   r2 registers (ArmStmtA.arm_regsA): sp = s1 = S1 (the real frame base), s6 = SHB, s10 = V, s11 = V + 192, s4 = the op.
   The arm (111 instructions with the tails):
     + 0xe80  the flag byte (inlined read, shadow check, stub + 0x58cc) -> + 0x1ed0 with a1 = the byte (or 0)
     + 0x1ed0 bits := b >> 1 [V + 576], nbits := 7 [V + 580]; the second byte (stub + 0x595c) -> + 0x1f1c, a0 = it (or 0)
     + 0x1f1c s2 = b & 1, a2 = 4 - s2, a3 = 16; THE SCAN + 0x1f2c .. + 0x1f50 over s11 (24-byte rows, slot a0 mod 16)
     + 0x1f54 not found: dsl_note(V, .str.70, "def" .str.71 / "inf" .str.72, 0), ra + 0x2ba0; then the rc-2 tail
              + 0x2ba0 .. + 0x2bc8 (digest, last_rc, s6 := [s1 + 456]) -> + 0x56a0 (n_skip += 1) -> + 0x56c8 -> the join
     + 0x1f64 found: dsl_hclear(V, slot), ra + 0x1f6c; dsl_note(V, .str.70, kind string, 1), ra + 0x2adc; then the rc-0
              tail + 0x2adc .. + 0x2b04 (digest * p^2 by a constant, last_rc := 0) -> + 0x5698 (n_ok += 1) -> the join.
   The string names are checked by value (                  over      's DUA/AddrA): the auipc + add pairs at
   + 0x1f58, + 0x1f70 land on d___str__71, at + 0x2ac0, + 0x2b84 on d___str__72, at + 0x2ac8, + 0x2b8c on d___str__70. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame.   (* A_FNV_PRIME *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import H_flagP.   (* u8_* / obyte / flag_vmc (re-exported) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA ASegKitA.   (* the inlined read rd_*, hdrop_scanA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint step kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.

Definition A25_ENTRY  : Z := (addr! (AddrA.f_target_run + 0xe80)).    (** op-table word 25 *)
Definition A25_K1     : Z := (addr! (AddrA.f_target_run + 0x1ee8)).   (** after the flag: the second read's bounds test *)
Definition A25_SCAN0  : Z := (addr! (AddrA.f_target_run + 0x1f1c)).   (** after the second byte: a0 = it *)
Definition A25_LOOP   : Z := (addr! (AddrA.f_target_run + 0x1f2c)).   (** the scan's head *)
Definition A25_NF     : Z := (addr! (AddrA.f_target_run + 0x1f54)).   (** the scan exhausted *)
Definition A25_HIT    : Z := (addr! (AddrA.f_target_run + 0x1f64)).   (** the scan hit: a1 = the slot *)
Definition A25_RET_HC : Z := (addr! (AddrA.f_target_run + 0x1f6c)).   (** ra of [jal dsl_hclear] *)
Definition A25_RET_N1 : Z := (addr! (AddrA.f_target_run + 0x2adc)).   (** ra of the found path's [jal dsl_note] *)
Definition A25_RET_N0 : Z := (addr! (AddrA.f_target_run + 0x2ba0)).   (** ra of the not-found path's [jal dsl_note] *)
Definition A25_JOIN   : Z := (addr! (AddrA.f_target_run + 0x56cc)).   (** the join (ArmStmtA.A_ARM_EXIT) *)
Definition A25_FMT    : Z := AddrA.d___str__70.                       (** the note's format *)
Definition A25_STR_DEF : Z := AddrA.d___str__71.                      (** "def" *)
Definition A25_STR_INF : Z := AddrA.d___str__72.                      (** "inf" *)
(** the note's kind string, by the flag (flag 1: a deflate handle, flag 0: an inflate one) *)
Definition kstr25 (fl : Z) : Z := if fl =? 0 then A25_STR_INF else A25_STR_DEF.

Section W25.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA : Z).                    (* the real frame base (sp = s1) and V (s10) *)

  (* mkR's order: ra sp gp tp t0 t1 t2 s0 s1 a0 .. a7 s2 .. s11 t3 .. t6 *)

  (** [a25_s1]: + 0xe80, THE FLAG taken from an empty reservoir (the arm statement gives d_nbits d = 0 and the compiler used
      it): one inlined byte read (or 0) ; a1 = the byte ; bits := the byte >> 1 [V + 576] ; nbits := 7 [V + 580] ;
      a0 = the position after, a2 = the program's end ; + 0x1ee8. The read's shadow check: stub + 0x58cc *)
  Lemma a25_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
      VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
      shz psegs m (mv_prog v) (mv_prog_len v) ->
      amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
      rng RNG vA VSIZE ->
      rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
      (forall (m' : mem) (y14 : word),
         VAT psegs m' vA (set_bits (set_pc v (u8_pc v)) (Z.shiftr (u8_val v P) 1) 7) ->
         u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
         shz psegs m' (mv_prog v) (mv_prog_len v) ->
         munch [(vA + 16, vA + 24); (vA + 576, vA + 584)] m m' -> wmono psegs m m' ->
         evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (u8_pc v)) (wz (u8_val v P))
                                   (wz (mv_frame_end v)) (wz 7) y14 x15 x16 x17
                                   x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                              F (wz A25_K1) fc None m' (seg_rom psegs))) ->
      evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                           F (wz A25_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A25_ENTRY, A25_K1 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24); (vA + 576, vA + 584)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a0,16(s10) the position ; ld a1,32(s10) the end ; bltu a0,a1 *)
    zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_t K2. clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a1,0(a0) ; j + 0x1ed0 ; ld a0,16(s10) ; ld a2,32(s10) ; li a3,7 ; srl a4,a1,1 ; sw a4,576(s10) ;
           sw a3,580(s10) *)
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the program is exhausted: bltu not taken ; j + 0x1ecc ; li a1,0 ; then the same six *)
      brF_f K2. clear K2.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      rd_missS v P.
      assert (EP0 : u8_pc v = mv_pc v)
        by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
      rd_rwS v P K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a25_s2]: + 0x1ee8 (a0 = the position, a2 = the end): the SECOND inlined byte read: a0 = the byte, or 0 ; a1 kept ;
      + 0x1f1c. The read's shadow check: stub + 0x595c *)
  Lemma a25_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (b1w : word) (v : vmc) (P : list byte)
      (x1 x3 x4 x5 x6 x7 x8 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
      VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
      shz psegs m (mv_prog v) (mv_prog_len v) ->
      amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
      rng RNG vA VSIZE ->
      rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
      (forall (m' : mem) (y12 y13 : word),
         VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
         shz psegs m' (mv_prog v) (mv_prog_len v) ->
         munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
         evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (u8_val v P)) b1w y12 y13 x14 x15 x16 x17
                                   x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                              F (wz A25_SCAN0) fc None m' (seg_rom psegs))) ->
      evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (mv_pc v)) b1w (wz (mv_frame_end v)) x13 x14
                                x15 x16 x17 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                           F (wz A25_K1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A25_K1, A25_SCAN0 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* bgeu a0,a2 *)
    zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a0,0(a0) ; j + 0x1f1c *)
        zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the program is exhausted: bgeu taken ; + 0x1f18: li a0,0 *)
      brF_t K2. clear K2. zstep.
      rd_missS v P. rd_rwS v P K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a25_s3]: + 0x1f1c (a1 = the flag's byte b1, a0 = the second byte t): s2 = the flag ; a2 = 4 - the flag (the kind
      wanted: K_INF 4 or K_DEF 3) ; a3 = 16 ; the scan's head + 0x1f2c *)
  Lemma a25_s3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (b1 t : Z)
      (x1 x3 x4 x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
      0 <= b1 < 256 ->
      evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz t) (wz 4) (wz (4 - Z.land b1 1)) (wz 16) x14
                                x15 x16 x17 (wz (Z.land b1 1)) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                           F (wz A25_LOOP) fc None m (seg_rom psegs)) ->
      evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz t) (wz b1) x12 x13 x14
                                x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                           F (wz A25_SCAN0) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros BR K. unfold A25_SCAN0, A25_LOOP in *.
    (* and s2,a1,1 ; li a1,4 ; sub a2,a1,s2 ; li a3,16 *)
    zstep. zstep. zstep. zstep.
    exact K.
  Qed.

  (** [a25_loop]: + 0x1f2c: THE SCAN, c turns left (a3 = c, a0 = t, a2 = the kind; s11 = &V.h[0]): and a1,a0,15 ;
      the row's address = s11 + 24 * a1 ; lw its kind ; beq -> the hit (+ 0x1f64, a1 = the slot) ; else a3 -= 1 ;
      a0 += 1 ; bnez a3 -> again ; (falls through) the scan exhausted (+ 0x1f54). The model is ASegKitA's hdrop_scanA *)
  Lemma a25_loop : forall (c : nat) (Q : machine_state -> Prop) (RNG : footprint) (t kind : Z) (v : vmc) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x11 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 : word),
      VAT psegs m vA v -> vmc_wf v -> amem_rng vA VSIZE -> rng RNG vA VSIZE ->
      (1 <= c <= 16)%nat -> 0 <= t -> t + Z.of_nat c < 2^31 -> 0 <= kind < 2^31 ->
      (* exhausted *)
      (hdrop_scanA (mv_h v) t c kind = None -> forall (y10 y11 y13 y14 y15 : word),
         evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 (wz kind) y13 y14 y15 x16 x17
                                   x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) (wz (vA + 192)) x28 x29 x30 x31)
                              F (wz A25_NF) fc None m (seg_rom psegs))) ->
      (* hit *)
      (forall (slot : Z) (y10 y13 y14 y15 : word), hdrop_scanA (mv_h v) t c kind = Some slot ->
         evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 (wz slot) (wz kind) y13 y14 y15 x16 x17
                                   x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) (wz (vA + 192)) x28 x29 x30 x31)
                              F (wz A25_HIT) fc None m (seg_rom psegs))) ->
      evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz t) x11 (wz kind) (wz (Z.of_nat c)) x14 x15 x16 x17
                                x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) (wz (vA + 192)) x28 x29 x30 x31)
                           F (wz A25_LOOP) fc None m (seg_rom psegs)).
  Proof.
    induction c as [|c IH]; intros until x31; intros V WF VR FV CR T0 TB KR KN KH; [lia|].
    unfold A25_LOOP, A25_NF, A25_HIT in *.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    set (slot := t mod 16). pose proof (Z.mod_pos_bound t 16 ltac:(lia)) as SR. fold slot in SR.
    destruct (nth_error (mv_h v) (Z.to_nat slot)) as [[[k p] n]|] eqn:NTH.
    2:{ exfalso. apply nth_error_None in NTH. unfold NHANDLES in HL. lia. }
    pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
    unfold VSIZE in *.
    assert (VB47 : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in VR; lia).
    (* the slot's cells, for the lw *)
    pose proof V as V0.
    apply (proj1 (VAT_hsplit psegs m vA v HL)) in V0. destruct V0 as (_ & VH & _).
    destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
    apply (proj1 (hcells_split3 psegs m (vA + 192) pre (k, p, n) post)) in VH. destruct VH as (_ & VE & _).
    rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE.
    remember (vA + 192 + 24 * slot) as hA eqn:EhA.
    (* and a1,a0,15 *)
    zstep. rewrite (land15_mod16A t) by lia. fold slot.
    (* sll a4,a1,3 ; sll a5,a1,5 ; sub a5,a5,a4 ; add a5,s11,a5 *)
    zstep. zstep. zstep. zstep.
    rewrite ?(shl_mod64_small slot 5), ?(shl_mod64_small slot 3) by lia.
    first [ replace (vA + 192 + (slot * 2 ^ 5 - slot * 2 ^ 3)) with hA by lia
          | replace (vA + 192 + (slot * 32 + - (slot * 8))) with hA by lia
          | replace (vA + 192 + (slot * 32 - slot * 8)) with hA by lia ].
    (* lw a4,0(a5) the row's kind ; beq a4,a2 *)
    zstep. rewrite (sx32_small k) by lia.
    zstep.
    cbn [hdrop_scanA] in KN, KH. fold slot in KN, KH. rewrite NTH in KN, KH.
    destruct (Z.eqb_spec k kind) as [EK|NK].
    - (* hit *) subst k. brF_t G1. try clear G1. apply (KH slot). reflexivity.
    - brF_f G1. try clear G1.
      (* addw a3,a3,-1 ; add a0,a0,1 ; bnez a3 *)
      zstep. zstep.
      rewrite (swrap32_id (Z.of_nat (S c) + -1)) by lia || idtac.
      replace (Z.of_nat (S c) + -1) with (Z.of_nat c) by lia.
      zstep.
      destruct c as [|c'].
      + (* exhausted: bnez not taken, the next instruction is + 0x1f54 *)
        brF_f G2. try clear G2. apply KN. cbn [hdrop_scanA]. reflexivity.
      + brF_t G2. try clear G2.
        eapply (IH Q RNG (t + 1) kind v m); [exact V| exact WF| exact VR| exact FV| lia| lia| lia| lia| |].
        * intros HN y10 y11 y13 y14 y15. apply KN. exact HN.
        * intros slot' y10 y13 y14 y15 HS. apply KH. exact HS.
  Qed.

  (** [a25_nf]: + 0x1f54 (the scan exhausted ; s2 = the flag): dsl_note(V, .str.70, "def" / "inf", 0), ra + 0x2ba0 *)
  Lemma a25_nf : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (fl : Z)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
      0 <= fl <= 1 ->
      evtF psegs RNG Q (MS (mkR (wz A25_RET_N0) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A25_FMT) (wz (kstr25 fl))
                                (wz 0) x14 x15 x16 x17 (wz fl) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                           F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
      evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                                (wz fl) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                           F (wz A25_NF) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros FR K.
    unfold A25_NF, A25_RET_N0, A25_FMT, kstr25, A25_STR_INF, A25_STR_DEF in *.
    (* beqz s2 *)
    zstep.
    destruct (Z.eq_dec fl 0) as [FZ|FN].
    - subst fl. cbn [Z.eqb] in K. brF_t B0. clear B0.
      (* + 0x2b84: auipc a0 ; add a2 (.str.72) ; auipc a0 ; add a1 (.str.70) ; mv a0,s10 ; li a3,0 ; jal dsl_note *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      exact K.
    - rewrite (proj2 (Z.eqb_neq fl 0) FN) in K. brF_f B0. clear B0.
      (* auipc a0 ; add a2 (.str.71) ; j + 0x2b8c ; auipc a0 ; add a1 (.str.70) ; mv a0,s10 ; li a3,0 ; jal dsl_note *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      exact K.
  Qed.

  (** [a25_hit]: + 0x1f64 (the scan hit ; a1 = the slot): dsl_hclear(V, the slot), ra + 0x1f6c *)
  Lemma a25_hit : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (slotw : word)
      (x1 x3 x4 x5 x6 x7 x8 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
      evtF psegs RNG Q (MS (mkR (wz A25_RET_HC) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) slotw x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                           F (wz AddrA.f_dsl_hclear) fc None m (seg_rom psegs)) ->
      evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 slotw x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                           F (wz A25_HIT) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A25_HIT, A25_RET_HC in *.
    (* mv a0,s10 ; jal dsl_hclear *)
    zstep. zstep. exact K.
  Qed.

  (** [a25_hc]: back from dsl_hclear (s2 = the flag): dsl_note(V, .str.70, "def" / "inf", 1), ra + 0x2adc *)
  Lemma a25_hc : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (fl : Z)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
      0 <= fl <= 1 ->
      evtF psegs RNG Q (MS (mkR (wz A25_RET_N1) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A25_FMT) (wz (kstr25 fl))
                                (wz 1) x14 x15 x16 x17 (wz fl) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                           F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
      evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                                (wz fl) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                           F (ret_pc (wz A25_RET_HC)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros FR K.
    unfold A25_RET_HC, A25_RET_N1, A25_FMT, kstr25, A25_STR_INF, A25_STR_DEF in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x1f6c))) by (cbn; lia).
    (* beqz s2 *)
    zstep.
    destruct (Z.eq_dec fl 0) as [FZ|FN].
    - subst fl. cbn [Z.eqb] in K. brF_t B0. clear B0.
      (* + 0x2ac0: auipc a0 ; add a2 (.str.72) ; auipc a0 ; add a1 (.str.70) ; li a3,1 ; mv a0,s10 ; jal dsl_note *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      exact K.
    - rewrite (proj2 (Z.eqb_neq fl 0) FN) in K. brF_f B0. clear B0.
      (* auipc a0 ; add a2 (.str.71) ; j + 0x2ac8 ; auipc a0 ; add a1 (.str.70) ; li a3,1 ; mv a0,s10 ; jal dsl_note *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      exact K.
  Qed.
End W25.
