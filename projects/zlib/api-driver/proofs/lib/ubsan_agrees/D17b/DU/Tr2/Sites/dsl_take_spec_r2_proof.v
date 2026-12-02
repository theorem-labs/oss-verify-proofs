(*                          PROOF of the UBSan SITE dsl_take_spec_r2 (RULING R3.4, for       ;                                          ,
   module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.dsl_take_spec_r2_proof) of                                     (         ,
   md5         ). Port of the 11-15 plain-tactic text w2 D17b/DU/Sp/H_take.v (md5         ): its helper lemmas take_w_range,
   take_wf, take_pre_next, take_rem (same names) and the proof script of dsl_take_spec (H_take.v:87), verbatim, over the SITE's
   definitions U_DSL_TAKE, U_EMPTY_STR, take_w, take_ptr, take_vmc, dsl_take_post (imported, never copied:    ). The r2 UBSan
   dsl_take+0x0 .. dsl_take+0xd8 has the 11-15 shape (         's check in the site header). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import U_u8 U_u32 H_u16 H_bounded.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_take_spec_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma take_w_range : forall v payload cap, 0 <= cap -> mv_pc v <= mv_frame_end v ->
  0 <= take_w v payload cap /\ u16_pc v payload + take_w v payload cap <= mv_frame_end v /\ take_w v payload cap <= cap.
Proof.
  intros v payload cap Hc LE. pose proof (u16_bounds (mv_frame_end v) payload (mv_pc v) LE) as [R B].
  unfold take_w, u16_val, u16_pc in *. pose proof (Z.mod_pos_bound (fst (u16_fun (mv_frame_end v) payload (mv_pc v))) (cap + 1) ltac:(lia)).
  destruct (Z.ltb_spec (snd (u16_fun (mv_frame_end v) payload (mv_pc v))) (mv_frame_end v)); lia.
Qed.

Lemma take_wf : forall v payload cap, vmc_wf v -> 0 <= cap -> mv_pc v <= mv_frame_end v -> vmc_wf (take_vmc v payload cap).
Proof.
  intros v payload cap WF Hc LE. pose proof (take_w_range v payload cap Hc LE) as (A & B & C).
  pose proof (u16_bounds (mv_frame_end v) payload (mv_pc v) LE) as [_ P]. pose proof (wf_frame_end v WF) as R. unfold zu64 in R.
  unfold take_vmc. unfold u16_pc in *. set (q := snd (u16_fun (mv_frame_end v) payload (mv_pc v))) in *. set (w := take_w v payload cap) in *.
  destruct WF; split; vmcbn; try assumption; unfold zu64 in *; lia.
Qed.

Lemma take_pre_next : forall vA v payload cap, 0 <= cap -> u8_pre vA v payload -> u8_pre vA (take_vmc v payload cap) payload.
Proof.
  intros vA v payload cap Hc PRE. pose proof PRE as (WF & AL & VP & VB & PL & LE & FE & PP & SEP).
  pose proof (take_w_range v payload cap Hc LE) as (A & B & C). pose proof (u16_bounds (mv_frame_end v) payload (mv_pc v) LE) as [_ P].
  split; [apply take_wf; assumption|]. unfold take_vmc. cbn. unfold u16_pc in *. repeat split; try assumption; lia.
Qed.

(** the specialised 16-bit remainder = v mod (cap + 1) for cap <= 65535 (cap + 1 = 65536: remuw by 0 = the dividend) *)
Lemma take_rem : forall u c, 0 <= u < 65536 -> 0 <= c <= 65535 ->
  v_remuw (Z_to_bv 64 (Z.land u 65535)) (Z_to_bv 64 (Z.land (c + 1) 65535)) = Z_to_bv 64 (u mod (c + 1)).
Proof.
  intros u c Hu Hc. change 65535 with (Z.ones 16). rewrite !Z.land_ones by lia. change (2 ^ 16) with 65536.
  rewrite (Z.mod_small u) by lia.
  destruct (Z.eq_dec c 65535) as [->|NE].
  - change ((65535 + 1) mod 65536) with 0. rewrite (Z.mod_small u) by lia.
    unfold v_remuw. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 32) with (2^32). change (2 ^ Z.of_N 64) with (2^64).
    cbn [Z.modulo Z.eqb]. rewrite (Z.mod_small u) by lia. rewrite swrap32_id by lia. reflexivity.
  - rewrite (Z.mod_small (c + 1)) by lia. apply v_remuw_small; lia.
Qed.


(** the 11-15 lemma [dsl_take_spec] (H_take.v:87), its proof script verbatim, over the site's definitions *)
Theorem dsl_take_spec_r2 : dsl_take_spec_stmt_r2.
Proof.
  unfold dsl_take_spec_stmt_r2.
  intros until x31. intros V PB MI PRE CAP OC OAL OSV OSS OSP ST LO SEPV SEPP.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_h_len v WF) as HL. pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl. pose proof (wf_prog v WF) as Rpg.
  pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB. pose proof (rw_cells_bound _ _ _ _ OC) as OB. cbn [cells_size csize Nat.add] in OB.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
  pose proof (munch_refl [(vA + 16, vA + 24); (OA, OA + 8); (sp - 48, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  vat_open V.
  unfold U_DSL_TAKE.
  (* prologue *)
  zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep.
  (* s0 = out_n ; s2 = cap ; s1 = V ; jal u8 #1 *)
  zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegs mx vA v) by (vat_close; exact V) end. clear V.
  call (dsl_u8_spec vA v payload); [exact V1| exact PB| exact MI| exact PRE|].
  clear V1. rewrite u8_val_obyte, u8_pc_obyte with (payload := payload) in *. vmcbn_in PC.
  destruct (obyte (mv_frame_end v) payload (mv_pc v)) as [a pc1] eqn:H1. cbn [fst snd] in PC |- *.
  pose proof (obyte_range (mv_frame_end v) payload (mv_pc v) ltac:(lia)) as [R1 P1]. rewrite H1 in R1, P1. cbn [fst snd] in R1, P1.
  rename PC into V. clear POST. rename MI0 into MI.
  (* s3 = a0 ; a0 = s1 ; jal u8 #2 *)
  zstep. zstep. zstep.
  match type of V with VAT psegs _ _ ?vv => set (v1 := vv) in V end.
  call (dsl_u8_spec vA v1 payload); [exact V| exact PB| exact MI| |].
  { subst v1. destruct PRE as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9). split; [destruct A1; split; cbn; try assumption; unfold zu64; lia|]. cbn. unfold VSIZE. repeat split; try assumption; lia. }
  clear V. subst v1. rewrite u8_val_obyte, u8_pc_obyte with (payload := payload) in *. vmcbn. vmcbn_in PC.
  destruct (obyte (mv_frame_end v) payload pc1) as [b pc2] eqn:H2. cbn [fst snd] in PC |- *.
  pose proof (obyte_range (mv_frame_end v) payload pc1 ltac:(lia)) as [R2 P2]. rewrite H2 in R2, P2. cbn [fst snd] in R2, P2.
  rename PC into V. clear POST. rename MI0 into MI.
  vat_open V.
  (* V alignment guard ; ld pc ; ld fe ; bgeu pc,fe *)
  zstep. zstep. rewrite (land7_mod8 vA) by lia. br_f K0. clear K0.
  zstep. zstep. zstep.
  destruct (Z.ltb_spec pc2 (mv_frame_end v)) as [LT|GE].
  - (* bytes left in the frame *)
    br_f K1. clear K1.
    (* a1 = b ; ld prog ; a0 = pc + prog ; overflow guard ; null/zero guards *)
    zstep. zstep. zstep. zstep. br_f K2. clear K2.
    zstep. zstep. zstep. rewrite (ptr_guard_xor (mv_prog v) (pc2 + mv_prog v)) by lia.
    zstep. br_f K3. clear K3.
    (* u16 ; cap+1 ; masks ; remuw ; avail ; min *)
    zstep. zstep. zstep. rewrite (shl_mod64_small b 8) by lia. rewrite (lor_pow2 8 a b) by lia.
    zstep. zstep. zstep. zstep. zstep. zstep. rewrite take_rem by lia.
    pose proof (Z.mod_pos_bound (a + b * 256) (cap + 1) ltac:(lia)) as WB.
    (* bltu avail, want : a1 := w = min want avail *)
    zstep.
    remember (Z.min ((a + b * 256) mod (cap + 1)) (mv_frame_end v - pc2)) as w eqn:Ew.
    assert (Hw : 0 <= w /\ pc2 + w <= mv_frame_end v /\ w <= cap) by (subst w; lia).
    assert (TW : take_w v payload cap = w).
    { unfold take_w, u16_pc, u16_val, u16_fun. rewrite H1, H2. cbn [fst snd].
      replace (pc2 <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact LT).
      replace (a + 256 * b) with (a + b * 256) by lia. exact (eq_sym Ew). }
    assert (TP : take_ptr v payload = mv_prog v + pc2).
    { unfold take_ptr, u16_pc, u16_fun. rewrite H1, H2. cbn [fst snd].
      replace (pc2 <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact LT). reflexivity. }
    assert (TV : take_vmc v payload cap = set_pc v (pc2 + w)).
    { unfold take_vmc. rewrite TW. unfold u16_pc, u16_fun. rewrite H1, H2. reflexivity. }
    destruct (Z.ltb_spec (mv_frame_end v - pc2) ((a + b * 256) mod (cap + 1))) as [AW|WA].
    + br_t K4. clear K4.
      replace (Z_to_bv 64 (mv_frame_end v - pc2)) with (Z_to_bv 64 w) by (f_equal; lia).
      (* pc += w ; out_n alignment guard ; *out_n = w ; epilogue *)
      zstep. zstep. rewrite (land7_mod8 OA) by lia. zstep. zstep. br_t K5. clear K5.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
      apply evt_done. unfold dsl_take_post. do 7 eexists.
      split; [rewrite TP, (Z.add_comm (mv_prog v) pc2); reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
      split; [rewrite TV; vat_close; replace (pc2 + w) with (w + pc2) by lia; exact V|].
      split; [exact PB|]. split; [exact ST|]. rewrite TW. exact OC.
    + br_f K4. clear K4. zstep.
      replace (Z_to_bv 64 ((a + b * 256) mod (cap + 1))) with (Z_to_bv 64 w) by (f_equal; lia).
      zstep. zstep. rewrite (land7_mod8 OA) by lia. zstep. zstep. br_t K5. clear K5.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
      apply evt_done. unfold dsl_take_post. do 7 eexists.
      split; [rewrite TP, (Z.add_comm (mv_prog v) pc2); reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
      split; [rewrite TV; vat_close; replace (pc2 + w) with (w + pc2) by lia; exact V|].
      split; [exact PB|]. split; [exact ST|]. rewrite TW. exact OC.
  - (* the frame is spent after the operand: *out_n = 0 ; return "" *)
    br_t K1. clear K1.
    zstep. rewrite (land7_mod8 OA) by lia. zstep. br_f K2. clear K2.
    zstep. zstep. zstep.
    (* *out_n = 0 ; epilogue *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
    assert (TW : take_w v payload cap = 0).
    { unfold take_w, u16_pc, u16_fun. rewrite H1, H2. cbn [fst snd].
      replace (pc2 <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; exact GE). reflexivity. }
    assert (TP : take_ptr v payload = U_EMPTY_STR).
    { unfold take_ptr, u16_pc, u16_fun. rewrite H1, H2. cbn [fst snd].
      replace (pc2 <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; exact GE). reflexivity. }
    assert (TV : take_vmc v payload cap = set_pc v pc2).
    { unfold take_vmc. rewrite TW, Z.add_0_r. unfold u16_pc, u16_fun. rewrite H1, H2. reflexivity. }
    apply evt_done. unfold dsl_take_post. do 7 eexists.
    split; [rewrite TP; reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
    split; [rewrite TV; vat_close; exact V|].
    split; [exact PB|]. split; [exact ST|]. rewrite TW. exact OC.
Qed.
