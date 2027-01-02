(*                       arm 27 (mutate) on r2 PLAIN, walk part 1.                                       (w2 source) tr_SKIP
   (l.38) and tr_M1 (l.93) with the r2 offsets, frame (Tr2/PSpFrame: V @520, op spill @264, line @280) and the r2 loop
   register file. Cut points (r2): arm entry target_run+0x638; flag join +0x11bc; choice join +0x120c; ra of
   [jal dsl_hget] +0x1228; found-continuation +0x1240; the SKIP/OK reload block +0x3958; the accounting tail +0x3acc. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_u16_u64 P_mut_lib P_tr_M.                                                  
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** r2 cut points of arm 27 *)
Definition P27_SKIP : Z := (addr! (AddrP.f_target_run + 0x3958)).    (** the reload block: SKIP (s11 = 2) and OK (s11 = 0) *)
Definition P27_CONT : Z := (addr! (AddrP.f_target_run + 0x1240)).    (** after hget: src in a0, sn in s4 *)
Definition P27_RA_HGET : Z := (addr! (AddrP.f_target_run + 0x1228)). (** ra of [jal dsl_hget] *)

Local Ltac unf := unfold plregs, P_FNV_PRIME, P_FNV_BASIS, P_VH_OFF, P_VH_END, P27_SKIP, P27_CONT, P27_RA_HGET, P_ACCT, P_DSL_HGET in *.

(** ** pure pieces: flag_vmc / flag_b / mode_b / mode_vmc / div3_magic / mode_magic / set_bits_wf / set_pc_wf are          's
          Tr2/Sp/P_tr_M (the 11-15 P_tr_M.v definitions, one copy,    ); obyte / obyte_range are Tr2/Sp/P_u16_u64's *)
(** the same as mode_magic, as the w2 stepper renders it on r2 (mod 2^64 instead of land 2^64-1, zext.b) *)
Lemma mode_magic2 : forall b, 0 <= b < 256 ->
  Z.land (bv_swrap 32 (bv_swrap 32 (b - Z.shiftr (b * 171) 9) mod 18446744073709551616
                       - Z.shiftl (Z.shiftr (b * 171) 9) 1 mod 18446744073709551616) mod 18446744073709551616) 255 = b mod 3.
Proof.
  intros b Hb. rewrite !Z.shiftr_div_pow2, !Z.shiftl_mul_pow2 by lia. change (2 ^ 9) with 512. change (2 ^ 1) with 2.
  rewrite (div3_magic b Hb).
  rewrite (swrap32_id (b - b / 3)) by lia.
  rewrite (Z.mod_small (b - b / 3)) by lia. rewrite (Z.mod_small (b / 3 * 2)) by lia.
  rewrite (swrap32_id (b - b / 3 - b / 3 * 2)) by lia. rewrite (Z.mod_small (b - b / 3 - b / 3 * 2)) by lia.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. rewrite (Z.mod_small _ (2 ^ 8)) by lia. lia.
Qed.

Lemma land1_mod2 : forall x, 0 <= x -> Z.land x 1 = x mod 2.
Proof. intros x Hx. change 1 with (Z.ones 1). rewrite Z.land_ones by lia. reflexivity. Qed.


(* ====================================================================== *)
(** ** the reload block target_run+0x3958: ld s10,80 ; ld s6,208 ; ld s8,256 ; li s5,1 ; addi s4,sp,712 ; ld s3,264 ; j tail *)
(* ====================================================================== *)
Lemma tr_SKIP_r2 : forall (Q : machine_state -> Prop) (SPF af rep : Z) (k : pconst) (kw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> PCONSTS m SPF k af rep -> rw_cells psegs m (SPF + 264) [C8 kw] ->
  evt psegs Q (MS (plregs SPF (pk_cfg k) (pk_cfg_len k) x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 kw x27 x28 x29 x30 x31)
                 F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (Z_to_bv 64 (SPF + 1096)) x24 (Z_to_bv 64 P_FNV_BASIS)
                       x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P27_SKIP) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB BD KW K. unf. unfold PCONSTS, const_cells, P_BAND_OFF, P_PRIME_OFF in BD. destruct BD as [BD _].
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

(* ====================================================================== *)
(** ** M1: target_run+0x638 -> dsl_hget -> the reload block | target_run+0x1240 *)
(* ====================================================================== *)
Lemma tr_M1_r2 : forall (Q : machine_state -> Prop) (SPF cfg cfg_len opk : Z) (v : vmc) (payload : list byte) (kw sw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> VAT psegs m (SPF + 520) v -> vmc_wf v -> mem_inv psegs m ->
  u8ro psegs m (mv_prog v) payload -> Z.of_nat (length payload) = mv_prog_len v -> mv_prog v + mv_prog_len v <= SPF ->
  mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v ->
  rw_cells psegs m (SPF + 264) [C8 kw] -> rw_cells psegs m (SPF + 280) [C8 sw] -> 0 <= opk < 256 ->
  let kf := flag_b v payload mod 2 in let kind := kf + 1 in let mode := mode_b v payload mod 3 in
  let v2 := mode_vmc v payload in
  let b2 := chb v2 payload in let v3 := set_pc v2 (chpc v2) in
  let W := [(SPF + 536, SPF + 544); (SPF + 1096, SPF + 1104); (SPF + 264, SPF + 272); (SPF + 280, SPF + 288)] in
  (* exit A: no live handle of the kind, or an empty / null one: the reload block with s11 = 2 *)
  (forall (m' : word -> option byte) (y10 y11 y12 y13 y14 y15 y16 y20 : word),
     (mscan 16 0 b2 kind (mv_h v) = None
      \/ exists slot, mscan 16 0 b2 kind (mv_h v) = Some slot /\ (hnn (nth (Z.to_nat slot) (mv_h v) hzero) = 0 \/ hpp (nth (Z.to_nat slot) (mv_h v) hzero) = 0)) ->
     VAT psegs m' (SPF + 520) v3 -> rw_cells psegs m' (SPF + 264) [C8 (Z_to_bv 64 opk)] -> (exists sv : word, rw_cells psegs m' (SPF + 280) [C8 sv]) ->
     munch W m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P27_RA_HGET) (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 (Z_to_bv 64 kf) x9 y10 y11 y12 y13 y14 y15 y16 x17 x18
                          (Z_to_bv 64 kind) y20 (Z_to_bv 64 1) (Z_to_bv 64 cfg) (Z_to_bv 64 (SPF + 1096)) (Z_to_bv 64 mode) (Z_to_bv 64 P_FNV_BASIS)
                          (Z_to_bv 64 cfg_len) (Z_to_bv 64 2) x28 x29 x30 x31)
                    F (Z_to_bv 64 P27_SKIP) fc None m' (seg_rom psegs))) ->
  (* exit B: a handle of the kind with n <> 0 and p <> 0: at target_run+0x1240 with a0 = p, s4 = n *)
  (forall (m' : word -> option byte) (slot : Z) (y11 y12 y13 y14 y15 y16 : word),
     mscan 16 0 b2 kind (mv_h v) = Some slot -> let e := nth (Z.to_nat slot) (mv_h v) hzero in hnn e <> 0 -> hpp e <> 0 ->
     VAT psegs m' (SPF + 520) v3 -> rw_cells psegs m' (SPF + 264) [C8 (Z_to_bv 64 opk)] -> rw_cells psegs m' (SPF + 280) [C8 (Z_to_bv 64 (hnn e))] ->
     munch W m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P27_RA_HGET) (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 (Z_to_bv 64 kf) x9 (Z_to_bv 64 (hpp e)) y11 y12 y13 y14 y15 y16 x17 x18
                          (Z_to_bv 64 kind) (Z_to_bv 64 (hnn e)) (Z_to_bv 64 1) (Z_to_bv 64 cfg) (Z_to_bv 64 (SPF + 1096)) (Z_to_bv 64 mode) (Z_to_bv 64 P_FNV_BASIS)
                          (Z_to_bv 64 cfg_len) (Z_to_bv 64 2) x28 x29 x30 x31)
                    F (Z_to_bv 64 P27_CONT) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfg_len x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 opk) x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 (P_ARM_ENTRY 27)) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI PB PL PLO PCFE FEPL KS SS OPK. cbv zeta. intros KA KB. unf.
  change (P_ARM_ENTRY 27) with (addr! (AddrP.f_target_run + 0x638)).
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R5. pose proof (wf_h_len v WF) as HL.
  unfold zu64 in R1, R2, R5. unfold NHANDLES in HL.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(SPF + 536, SPF + 544); (SPF + 1096, SPF + 1104); (SPF + 264, SPF + 272); (SPF + 280, SPF + 288)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  vat_open V.
  (* ld pc ; ld fe ; bgeu pc,fe *)
  zstep. zstep. zstep.
  (* the two flag paths meet at target_run+0x11bc with s0 = b0, a0 = pc1, a1 = fe, V.pc = pc1 *)
  assert (J1 : forall m1 (y12 : word),
    let '(b0, pc1) := obyte (mv_frame_end v) payload (mv_pc v) in
    VAT psegs m1 (SPF + 520) (set_pc v pc1) -> rw_cells psegs m1 (SPF + 264) [C8 kw] -> rw_cells psegs m1 (SPF + 280) [C8 sw] -> u8ro psegs m1 (mv_prog v) payload ->
    munch [(SPF + 536, SPF + 544); (SPF + 1096, SPF + 1104); (SPF + 264, SPF + 272); (SPF + 280, SPF + 288)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 ->
    evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 (Z_to_bv 64 b0) x9 (Z_to_bv 64 pc1) (Z_to_bv 64 (mv_frame_end v)) y12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 opk)
                          (Z_to_bv 64 (SPF + 712)) (Z_to_bv 64 1) (Z_to_bv 64 cfg) (Z_to_bv 64 (SPF + 1096)) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 P_FNV_BASIS)
                          (Z_to_bv 64 cfg_len) x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x11bc))) fc None m1 (seg_rom psegs))).
  2:{ unfold obyte in J1. destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
      - br_f Br. clear Br. (* ld prog ; add ; addi ; sd pc ; lbu ; j *)
        zstep. zstep. zstep. zstep.
        destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (bb & NB & ZB).
        pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v) bb (wa (mv_prog v + mv_pc v)) PB NB ltac:(lia) eq_refl) as RD.
        zstep. cbn beta. rewrite <- ZB. zstep.
        eapply J1; [vat_close; exact V| exact KS| exact SS| exact PB| exact MU| exact WM| exact MI].
      - br_t Br. clear Br. (* li s0,0 *) zstep.
        eapply J1; [| exact KS| exact SS| exact PB| exact MU| exact WM| exact MI].
        replace (set_pc v (mv_pc v)) with v by (destruct v; reflexivity). vat_close. exact V. }
  clear V MU WM MI PB KS SS. intros m1 y12.
  pose proof (obyte_range (mv_frame_end v) payload (mv_pc v) PCFE) as [B0R P1R].
  destruct (obyte (mv_frame_end v) payload (mv_pc v)) as [b0 pc1] eqn:OB1. cbn [fst snd] in B0R, P1R.
  intros V KS SS PB MU WM MI. unf. unfold PDSL_STATICS in *. vat_open V.
  (* li a2,7 ; srli a3 ; sw bits ; sw nbits ; sd s3 -> 264 ; bgeu pc1,fe *)
  zstep. zstep. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. zstep. zstep. zstep.
  zstep.
  (* the two choice paths meet at target_run+0x120c with s8 = mode, V.pc = pc2 *)
  assert (J2 : forall m2 (y10 y11 y12' : word),
    let '(b1, pc2) := obyte (mv_frame_end v) payload pc1 in
    VAT psegs m2 (SPF + 520) (set_pc (set_bits (set_pc v pc1) (b0 / 2) 7) pc2) -> rw_cells psegs m2 (SPF + 264) [C8 (Z_to_bv 64 opk)] ->
    rw_cells psegs m2 (SPF + 280) [C8 sw] -> u8ro psegs m2 (mv_prog v) payload ->
    munch [(SPF + 536, SPF + 544); (SPF + 1096, SPF + 1104); (SPF + 264, SPF + 272); (SPF + 280, SPF + 288)] m m2 -> wmono psegs m m2 -> mem_inv psegs m2 ->
    evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 (Z_to_bv 64 b0) x9 y10 y11 y12' (Z_to_bv 64 (b0 / 2)) x14 x15 x16 x17 x18 (Z_to_bv 64 opk)
                          (Z_to_bv 64 (SPF + 712)) (Z_to_bv 64 1) (Z_to_bv 64 cfg) (Z_to_bv 64 (SPF + 1096)) (Z_to_bv 64 (b1 mod 3)) (Z_to_bv 64 P_FNV_BASIS)
                          (Z_to_bv 64 cfg_len) x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x120c))) fc None m2 (seg_rom psegs))).
  2:{ unfold obyte in J2. destruct (Z.ltb_spec pc1 (mv_frame_end v)) as [LT|GE].
      - br_f Br. clear Br. (* ld prog ; addi ; sd pc ; add ; lbu ; li 171 ; mul ; srli 9 ; slli 1 ; subw ; subw ; zext.b ; j *)
        zstep. zstep. zstep. zstep.
        destruct (nth_error_in payload pc1 ltac:(lia) ltac:(lia)) as (bb & NB & ZB).
        pose proof (u8ro_read psegs _ (mv_prog v) payload pc1 bb (wa (mv_prog v + pc1)) PB NB ltac:(lia) eq_refl) as RD.
        pose proof (zbyte_at_range payload pc1) as BR.
        zstep. cbn beta. rewrite <- ZB. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        first [rewrite mode_magic by lia| rewrite mode_magic2 by lia]. zstep.
        eapply J2; [vat_close; exact V| exact KS| exact SS| exact PB| exact MU| exact WM| exact MI].
      - br_t Br. clear Br. (* li s8,0 *) zstep.
        change (Z_to_bv 64 0) with (Z_to_bv 64 (0 mod 3) : word).
        eapply J2; [| exact KS| exact SS| exact PB| exact MU| exact WM| exact MI].
        vat_close. exact V. }
  clear V MU WM MI PB KS SS. intros m2 y10 y11 y12'.
  pose proof (obyte_range (mv_frame_end v) payload pc1 ltac:(lia)) as [B1R P2R].
  destruct (obyte (mv_frame_end v) payload pc1) as [b1 pc2] eqn:OB2. cbn [fst snd] in B1R, P2R.
  intros V KS SS PB MU WM MI. unf. vat_open V.
  (* andi s0,1 ; addi s3 = kind ; sd zero -> 280 ; addi a0 ; addi a2 ; mv a1 ; jal hget *)
  zstep. rewrite (land1_mod2 b0) by lia.
  zstep. zstep. zstep. zstep. zstep. zstep.
  pose proof (Z.mod_pos_bound b0 2 ltac:(lia)) as KFR.
  set (v2 := set_pc (set_bits (set_pc v pc1) (b0 / 2) 7) pc2).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V2 : VAT psegs mx (SPF + 520) v2) by (subst v2; vat_close; exact V) end. clear V.
  assert (WF2 : vmc_wf v2) by (subst v2; apply set_pc_wf; [apply set_bits_wf; [apply set_pc_wf; [exact WF| lia]| lia| lia]| lia]).
  assert (EV2 : mode_vmc v payload = v2) by (unfold mode_vmc, flag_vmc; rewrite OB1; cbn [mv_pc set_bits set_pc]; vmcbn; rewrite OB2; reflexivity).
  assert (EFB : flag_b v payload = b0) by (unfold flag_b; rewrite OB1; reflexivity).
  assert (EMB : mode_b v payload = b1) by (unfold mode_b, flag_vmc; rewrite OB1; cbn [mv_pc set_bits set_pc]; vmcbn; rewrite OB2; reflexivity).
  rewrite EV2, EFB, EMB in KA, KB.
  assert (EV2P : mv_prog v2 = mv_prog v /\ mv_prog_len v2 = mv_prog_len v /\ mv_pc v2 = pc2 /\ mv_frame_end v2 = mv_frame_end v /\ mv_h v2 = mv_h v)
    by (subst v2; repeat split; reflexivity).
  destruct EV2P as (EP2 & EL2 & EC2 & EF2 & EH2).
  pose proof PB as PB2. rewrite <- EP2 in PB2.
  assert (PL2 : Z.of_nat (length payload) = mv_prog_len v2) by (rewrite EL2; exact PL).
  eapply (tr_hget _ (SPF + 520) (SPF + 280) (b0 mod 2 + 1) v2 payload (Z_to_bv 64 0) _ F fc);
    [ exact V2| exact WF2| exact MI| lia| lia| exact PB2| exact PL2| rewrite EP2, EL2; lia| rewrite EC2, EF2; lia| rewrite EF2, EL2; lia
    | exact SS| lia| lia| lia| |].
  - (* not found: li s11,2 ; bnez a0 (no) ; j SKIP *)
    intros m' y13 y14 y15 y16 NF V' SS' MU' WM' MI'. rewrite (ret_pc_even (addr! (AddrP.f_target_run + 0x1228))) by (cbn; lia).
    replace (mv_h v2) with (mv_h v) in * by reflexivity.
    zstep. zstep. br_f Br. clear Br. zstep.
    eapply KA; [left; exact NF| exact V'| | exists (Z_to_bv 64 0); exact SS'| | | exact MI'].
    + eapply rw_cells_transport; [exact KS| exact MU'| exact WM'| cbn; lia].
    + eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MU']. unfold sub_fp. cbn. intros a Ha. lia.
    + eapply wmono_trans; [exact WM| exact WM'].
  - (* found *)
    intros slot m' y13 y14 y15 y16 FD e V' SS' MU' WM' MI'. subst e. rewrite (ret_pc_even (addr! (AddrP.f_target_run + 0x1228))) by (cbn; lia).
    replace (mv_h v2) with (mv_h v) in * by reflexivity.
    pose proof (mscan_range _ _ _ _ _ _ FD) as [SR _].
    set (e := nth (Z.to_nat slot) (mv_h v) hzero) in *.
    assert (EWF : 0 <= hkd e < 2^31 /\ 0 <= hpp e < 2^64 /\ 0 <= hnn e < 2^64).
    { pose proof (proj1 (Forall_forall _ _) (wf_h v WF) e ltac:(subst e; apply nth_In; lia)) as W0. destruct e as [[kd pp] nn]. cbn in W0 |- *. unfold zi31, zu64 in W0. exact W0. }
    assert (MU2 : munch [(SPF + 536, SPF + 544); (SPF + 1096, SPF + 1104); (SPF + 264, SPF + 272); (SPF + 280, SPF + 288)] m m').
    { eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MU']. unfold sub_fp. cbn. intros a Ha. lia. }
    pose proof (wmono_trans _ _ _ _ WM WM') as WM2.
    assert (KS' : rw_cells psegs m' (SPF + 264) [C8 (Z_to_bv 64 opk)]) by (eapply rw_cells_transport; [exact KS| exact MU'| exact WM'| cbn; lia]).
    (* li s11,2 ; bnez p *)
    zstep. zstep. destruct (Z.eq_dec (hpp e) 0) as [P0|PNZ].
    + br_f Br. clear Br. (* j SKIP *) zstep.
      eapply KA; [right; exists slot; split; [exact FD| right; exact P0]| exact V'| exact KS'| exists (Z_to_bv 64 (hnn e)); exact SS'| exact MU2| exact WM2| exact MI'].
    + br_t Br. clear Br. (* ld s4,280 ; bnez sn *)
      zstep. zstep. destruct (Z.eq_dec (hnn e) 0) as [N0|NNZ].
      * br_f Br. clear Br. (* j SKIP *) zstep.
        eapply KA; [right; exists slot; split; [exact FD| left; exact N0]| exact V'| exact KS'| exists (Z_to_bv 64 (hnn e)); exact SS'| exact MU2| exact WM2| exact MI'].
      * br_t Br. clear Br.
        eapply (KB m' slot); [exact FD| exact NNZ| exact PNZ| exact V'| exact KS'| exact SS'| exact MU2| exact WM2| exact MI'].
Qed.
