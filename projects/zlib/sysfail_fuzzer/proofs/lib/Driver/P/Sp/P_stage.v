(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate P_stage to the zlib scripted driver library from projects/zlib/zlib_uncompress_fuzzer/proofs/lib/asan_halts_any_exit/AsanW/F_rsrvshadow.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg F_memcpy.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_u16_u64 P_aflag PA_mut P_mut_lib TakeModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import HgetModelS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import stage_consts_S P_take_S tr_hget_S.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require P_take_S_proof tr_hget_S_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
 
Definition P_SFILL_LOOP : Z := (addr! (AddrPS.f_stage_bytes + 0xc4)).
Definition P_SFILL_DONE : Z := (addr! (AddrPS.f_stage_bytes + 0xf8)).

 
Local Fixpoint checkNL (k : nat) (f : Z -> bool) : bool := match k with O => true | S k' => f (Z.of_nat k') && checkNL k' f end.
Local Lemma checkN_soundL : forall k f, checkNL k f = true -> forall b, 0 <= b < Z.of_nat k -> f b = true.
Proof.
  induction k as [|k IH]; intros f H b Hb; [lia|]. cbn [checkNL] in H. apply andb_prop in H. destruct H as [H1 H2].
  destruct (Z.eq_dec b (Z.of_nat k)) as [->|NE]; [exact H1|]. apply (IH f H2). lia.
Qed.

 
Definition mod3_exprP (b : Z) : Z :=
  Z.land (Z.land (bv_swrap 32 (Z.land (bv_swrap 32 (b - (b * 171) ≫ 9)) 18446744073709551615
                               - Z.land (((b * 171) ≫ 9) ≪ 1) 18446744073709551615)) 18446744073709551615) 255.
Lemma mod3_exprP_eq : forall b, 0 <= b < 256 -> mod3_exprP b = b mod 3.
Proof.
  intros b Hb. apply Z.eqb_eq. apply (checkN_soundL 256 (fun x => mod3_exprP x =? x mod 3)); [vm_compute; reflexivity| exact Hb].
Qed.

 
Lemma chb_u8 : forall v P, chb v P = u8_val v P.
Proof. intros v P. unfold chb, u8_val, obyte. destruct (mv_pc v <? mv_frame_end v); reflexivity. Qed.
Lemma chpc_u8 : forall v, chpc v = u8_pc v.
Proof. intros v. unfold chpc, u8_pc. destruct (mv_pc v <? mv_frame_end v); reflexivity. Qed.

 
Lemma mscan_hget_scan : forall (k : nat) (i start kind : Z) (hs : list (Z * Z * Z)), length hs = 16%nat ->
  match mscan k i start kind hs with
  | Some slot => hget_scan hs (start + i) k kind = Some (nth (Z.to_nat slot) hs hzero) /\ 0 <= slot < 16
                 /\ hkd (nth (Z.to_nat slot) hs hzero) = kind
  | None => hget_scan hs (start + i) k kind = None
  end.
Proof.
  induction k as [|k IH]; intros i start kind hs HL; cbn [mscan hget_scan]; [reflexivity|].
  set (slot := (start + i) mod 16).
  pose proof (Z.mod_pos_bound (start + i) 16 ltac:(lia)) as SR. fold slot in SR.
  rewrite (nth_error_nth' hs (Z.to_nat slot) hzero) by lia.
  destruct (nth (Z.to_nat slot) hs hzero) as [[k0 p0] n0] eqn:EN.
  unfold hkd at 1. cbn [fst].
  destruct (Z.eqb_spec k0 kind) as [EK|NK].
  - rewrite EN. split; [reflexivity|]. split; [exact SR|]. unfold hkd. cbn. exact EK.
  - specialize (IH (i + 1) start kind hs HL). replace (start + (i + 1)) with (start + i + 1) in IH by lia.
    destruct (mscan k (i + 1) start kind hs); exact IH.
Qed.

Lemma remu_lit' : forall x y, 0 <= x < 2^64 -> 0 < y < 2^64 -> mul_div M_REMU (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (x mod y).
Proof.
  intros x y Hx Hy. unfold mul_div. rewrite (unsigned_lit y) by lia.
  replace (y =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  pose proof (Z.mod_pos_bound x y ltac:(lia)) as B.
  apply bv_eq. rewrite bv_modu_unsigned, !unsigned_lit by lia. reflexivity.
Qed.

Definition mbyte (x' : Z) : Z := Z.shiftr (Z.land (x' * 1332534557) 18446744073709551615) 24.

Lemma xs_eq : forall x,
  Z.lxor (Z.shiftr (Z.lxor (Z.land (Z.shiftl (Z.lxor (Z.shiftr x 12) x) 25) 18446744073709551615) (Z.lxor (Z.shiftr x 12) x)) 27)
         (Z.lxor (Z.land (Z.shiftl (Z.lxor (Z.shiftr x 12) x) 25) 18446744073709551615) (Z.lxor (Z.shiftr x 12) x))
  = DslState.xorshift_next x.
Proof.
  intros x. unfold DslState.xorshift_next, DslBytes.shr64, DslBytes.shl64, DslBytes.m64. change DslBytes.ones64 with 18446744073709551615.
  rewrite (Z.lxor_comm (Z.shiftr x 12) x). set (x1 := Z.lxor x (Z.shiftr x 12)).
  rewrite (Z.lxor_comm (Z.land (Z.shiftl x1 25) _) x1). set (x2 := Z.lxor x1 _).
  rewrite (Z.lxor_comm (Z.shiftr x2 27) x2). reflexivity.
Qed.

Fixpoint fillw (k : nat) (i : Z) (x : Z) (bs : list byte) : list byte * Z :=
  match k with
  | O => (bs, x)
  | S k' => let x' := DslState.xorshift_next x in fillw k' (i + 1) x' (upd bs (Z.to_nat i) (Z_to_bv 8 (mbyte x')))
  end.

Lemma le1_lit : forall v, 0 <= v < 2^64 -> le1 (Z_to_bv 64 v) = [Z_to_bv 8 v].
Proof. intros v Hv. unfold le1. rewrite unsigned_lit by lia. reflexivity. Qed.

Lemma mbyte_fill_byte : forall x, (Z_to_bv 8 (mbyte x) : bv 8) = Z_to_bv 8 (DslState.fill_byte x).
Proof.
  intros x. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with (2 ^ 8).
  unfold mbyte, DslState.fill_byte, DslBytes.m32. change DslBytes.ones32 with (Z.ones 32). change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia.
  change DslState.rand_mult_lo with 1332534557. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
  rewrite !Z.shiftr_div_pow2 by lia.
  apply Z.bits_inj'. intros n Hn.
  destruct (Z_lt_dec n 8).
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite !Z.div_pow2_bits by lia. rewrite !Z.mod_pow2_bits_low by lia.
    rewrite <- (Z.mod_pow2_bits_low (x * 1332534557) 32 (n + 24)) by lia.
    rewrite <- (Z.mod_pow2_bits_low (x mod 2 ^ 32 * 1332534557) 32 (n + 24)) by lia.
    rewrite <- Zmult_mod_idemp_l. reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

 
Lemma fillw_fb : forall k i x (bs : list byte), 0 <= i -> (Z.to_nat i + k <= length bs)%nat ->
  fillw k i x bs = (firstn (Z.to_nat i) bs ++ map (Z_to_bv 8) (fb_list k x) ++ skipn (Z.to_nat i + k) bs, fb_last k x).
Proof.
  induction k as [|k IH]; intros i x bs I0 LEN; cbn [fillw fb_list fb_last].
  - cbn [map app]. rewrite Nat.add_0_r, firstn_skipn. reflexivity.
  - set (b' := Z_to_bv 8 (mbyte (DslState.xorshift_next x)) : byte).
    rewrite (IH (i + 1) (DslState.xorshift_next x) (upd bs (Z.to_nat i) b') ltac:(lia) ltac:(rewrite upd_length; lia)).
    f_equal.
    destruct (upd_app_split bs (Z.to_nat i) b' ltac:(lia)) as (pre & y & post & E & Hlen & Hupd).
    rewrite Hupd, E. replace (Z.to_nat (i + 1)) with (S (length pre)) by lia. rewrite <- Hlen.
    rewrite (firstn_app (S (length pre))), firstn_all2 by lia. replace (S (length pre) - length pre)%nat with 1%nat by lia. cbn [firstn].
    rewrite (firstn_app (length pre)). rewrite (firstn_all2 pre) by lia. rewrite Nat.sub_diag. cbn [firstn]. rewrite app_nil_r.
    rewrite (skipn_app (S (length pre) + k)), (skipn_all2 pre) by lia. replace (S (length pre) + k - length pre)%nat with (S k) by lia. cbn [skipn app].
    rewrite (skipn_app (length pre + S k)), (skipn_all2 pre) by lia. replace (length pre + S k - length pre)%nat with (S k) by lia. cbn [skipn app].
    rewrite <- app_assoc. cbn [app map]. subst b'. rewrite mbyte_fill_byte. reflexivity.
Qed.

 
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

Lemma opnd_of_u8_pre' : forall vA v P, u8_pre vA v P -> opnd_pre vA v P.
Proof. intros vA v P (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9). split; [exact A1|]. unfold VSIZE in *. repeat split; try assumption; lia. Qed.

 

Lemma bytes_at_firstnP :forall m A bs n, bytes_at psegsS m A bs -> bytes_at psegsS m A (firstn n bs).
Proof.
  intros m A bs n H. rewrite <- (firstn_skipn n bs) in H. apply (proj1 (bytes_at_app _ _ _ _ _)) in H. destruct H as [H _]. exact H.
Qed.
Lemma bytes_at_skipnP : forall m A bs n, bytes_at psegsS m A bs -> bytes_at psegsS m (A + Z.of_nat (Nat.min n (length bs))) (skipn n bs).
Proof.
  intros m A bs n H. rewrite <- (firstn_skipn n bs) in H. apply (proj1 (bytes_at_app _ _ _ _ _)) in H. destruct H as [_ H].
  rewrite length_firstn in H. exact H.
Qed.

Lemma set_pc_same : forall v, set_pc v (mv_pc v) = v.
Proof. intros v. destruct v; reflexivity. Qed.
Lemma set_rng_wfP : forall v x, vmc_wf v -> 0 <= x < 2^64 -> vmc_wf (set_rng v x).
Proof. intros v x WF Hx. destruct WF; split; cbn; try assumption. Qed.

 
Lemma land16_small : forall v, 0 <= v < 65536 -> Z.land v 65535 = v.
Proof. intros v Hv. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

 
Lemma Z_to_le_bytes_of_le : forall bs : list byte, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|]. cbn [length Z_to_le_bytes bytes_le_to_Z].
  pose proof (bv_unsigned_in_range 8 b) as Hb. change (bv_modulus 8) with 256 in Hb.
  pose proof (bytes_le_to_Z_nonneg bs) as N0.
  f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with (2^8).
    apply Z.bits_inj'. intros k Hk. rewrite <- Z.land_ones by lia. rewrite Z.land_spec, Z.lor_spec, Z.shiftl_spec by lia.
    destruct (Z.ltb_spec k 8).
    + rewrite Z.ones_spec_low by lia. rewrite (Z.testbit_neg_r _ (k - 8)) by lia. rewrite orb_false_r, andb_true_r. reflexivity.
    + rewrite (Z.ones_spec_high 8 k) by lia. rewrite andb_false_r.
      rewrite <- (Z.mod_small (bv_unsigned b) (2^8)) by lia. rewrite <- Z.land_ones by lia. rewrite Z.land_spec, (Z.ones_spec_high 8 k) by lia.
      rewrite andb_false_r. reflexivity.
  - replace (Z.shiftr (Z.lor (bv_unsigned b) (Z.shiftl (bytes_le_to_Z bs) 8)) 8) with (bytes_le_to_Z bs); [exact IH|].
    rewrite Z.shiftr_lor. rewrite Z.shiftr_shiftl_l by lia. rewrite Z.sub_diag, Z.shiftl_0_r.
    rewrite Z.shiftr_div_pow2 by lia. rewrite Z.div_small by lia. rewrite Z.lor_0_l. reflexivity.
Qed.

Lemma rw_cells_CB8_C8 : forall m A bs, rw_cells psegsS m A [CB 8 bs] -> rw_cells psegsS m A [C8 (le_bytes_to_word bs)].
Proof.
  intros m A bs H. pose proof H as [[Hwf _] _]. cbn in Hwf. destruct Hwf as [HL _].
  eapply rw_cells_recast; [exact H| cbn; split; exact I| | reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r. unfold le8, word_to_le_bytes, le_bytes_to_word.
  rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
  rewrite Z_to_le_bytes_mod by lia. rewrite <- HL at 1. apply Z_to_le_bytes_of_le.
Qed.

 
Definition memcpy_postZP (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (D S n : Z) (src : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : word -> option byte),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsS)
    /\ munch [(D, D + n)] m m' /\ wmono psegsS m m' /\ mem_inv psegsS m'
    /\ rw_cells psegsS m' D [CB (Z.to_nat n) src] /\ bytes_at psegsS m' S src.

Lemma memcpy_specZP : forall (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (D S n : Z) (m : word -> option byte) (src junk : list byte),
  bytes_at psegsS m S src -> Z.of_nat (length src) = n ->
  rw_cells psegsS m D [CB (Z.to_nat n) junk] -> (S + n <= D \/ D + n <= S) -> S < 2^64 -> D < 2^64 -> n < 2^64 ->
  mem_inv psegsS m ->
  evt psegsS (memcpy_postZP ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc D S n src m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 S) (Z_to_bv 64 n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrPS.f_memcpy) fc None m (seg_rom psegsS)).
Proof.
  intros until junk. intros SRC LEN DST SEP SB DB NB MI.
  pose proof (bytes_at_bound _ _ _ _ SRC) as B1. pose proof (rw_cells_bound _ _ _ _ DST) as B2. cbn [cells_size csize Nat.add] in B2.
  eapply evt_mono.
  { eapply (memcpy_spec ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 S) (Z_to_bv 64 n)) with (junk := junk);
      rewrite ?unsigned_lit by lia; [exact SRC | lia | exact DST | exact SEP | exact MI]. }
  cbv beta. intros ms' PO. destruct PO as (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m' & -> & MU & WM & MI' & DC & SC).
  assert (Hn : 0 <= n < 2^64) by lia. assert (HD : 0 <= D < 2^64) by lia. assert (HS0 : 0 <= S < 2^64) by lia.
  rewrite (unsigned_lit n Hn) in MU, DC. rewrite (unsigned_lit D HD) in MU, DC. rewrite (unsigned_lit S HS0) in SC.
  unfold memcpy_postZP. do 15 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI'|]. split; [exact DC| exact SC].
Qed.



Lemma tr_sfill_loop : forall (k : nat) (Q : machine_state -> Prop) (vA D j n : Z) (bs : list byte) (v : vmc) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < vA -> vA + VSIZE <= 2^64 -> VAT psegsS m vA v -> vmc_wf v -> mem_inv psegsS m ->
  rw_cells psegsS m D [CB (length bs) bs] -> 0 < D -> Z.of_nat (length bs) = n -> D + n < 2^64 -> (D + n <= vA \/ vA + VSIZE <= D) ->
  0 <= j < n -> Z.of_nat k = n - j ->
  (forall (m' : word -> option byte) (y12 y13 : word),
     let '(bs', x') := fillw k j (mv_rng v) bs in
     VAT psegsS m' vA (set_rng v x') -> rw_cells psegsS m' D [CB (length bs) bs'] ->
     munch [(D, D + n); (vA + 168, vA + 176)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 (D + n)) (Z_to_bv 64 vA) (Z_to_bv 64 (D + n)) (Z_to_bv 64 1332534557) y12 y13
                      x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 P_SFILL_DONE) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 (D + j)) (Z_to_bv 64 vA) (Z_to_bv 64 (D + n)) (Z_to_bv 64 1332534557) x12 x13
                   x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_SFILL_LOOP) fc None m (seg_rom psegsS)).
Proof.
  induction k as [|k IH]; intros until x31; intros VP VB V WF MI BS D0 LN DHI SEP JR KE K; [lia|].
  unfold P_SFILL_LOOP, P_SFILL_DONE in *. unfold VSIZE in *.
  pose proof (wf_rng v WF) as RR. unfold zu64 in RR.
  pose proof (munch_refl [(D, D + n); (vA + 168, vA + 176)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  destruct SEP as [SEP|SEP].
  all: vat_open V.
   
  all: zstep; zstep; zstep; zstep; zstep; zstep; zstep; rewrite xs_eq.
  all: pose proof (xorshift_next_range (mv_rng v) RR) as XR; set (x' := DslState.xorshift_next (mv_rng v)) in *.
   
  all: zstep; zstep; zstep.
  all: change (Z.shiftr (Z.land (x' * 1332534557) 18446744073709551615) 24) with (mbyte x').
  all: assert (MBR : 0 <= mbyte x' < 2^64)
         by (unfold mbyte; rewrite land_ones64'; rewrite Z.shiftr_div_pow2 by lia; pose proof (Z.mod_pos_bound (x' * 1332534557) (2^64) ltac:(lia));
             split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
   
  all: pose proof (u8arr_of_rw_cells _ _ _ _ _ BS) as DA.
  all: pose proof (u8arr_store_ok psegsS _ _ _ j (wa (D + j)) DA ltac:(lia) ltac:(f_equal; lia)) as SOK.
  all: zstep; rewrite ?le1_lit by lia.
  all: pose proof (u8arr_write psegsS _ _ _ j (Z_to_bv 8 (mbyte x')) DA ltac:(lia)) as DA2; clear DA BS; store_done.
  all: pose proof (rw_cells_of_u8arr _ _ _ _ DA2) as BS; rewrite upd_length in BS; clear DA2.
   
  all: zstep; zstep.
  all: destruct (Z.eq_dec (j + 1) n) as [EJ|NJ].
  1,3: br_f Br; clear Br; assert (k = 0%nat) by lia; subst k; cbn [fillw] in K; replace (D + j + 1) with (D + n) by lia;
       eapply K; [unfold set_rng; vat_close; exact V| exact BS| exact MU| exact WM| exact MI].
  all: br_t Br; clear Br; replace (D + j + 1) with (D + (j + 1)) by lia.
  all: eapply (IH Q vA D (j + 1) n (upd bs (Z.to_nat j) (Z_to_bv 8 (mbyte x'))) (set_rng v x')); try first [exact MI| lia].
  all: try (unfold set_rng; vat_close; exact V).
  all: try (destruct WF; split; cbn; try assumption; unfold zu64; lia).
  all: try (rewrite upd_length; first [exact BS| lia]).
  all: intros m' y12 y13; cbn [fillw] in K; fold x' in K; specialize (K m' y12 y13); cbn [mv_rng set_rng].
  all: destruct (fillw k (j + 1) x' (upd bs (Z.to_nat j) (Z_to_bv 8 (mbyte x')))) as [bs' x''] eqn:EF.
  all: rewrite upd_length; intros V' BS' MU' WM' MI'; eapply K; [| exact BS'| | | exact MI'].
  all: try (unfold set_rng in V' |- *; vmcbn_in V'; exact V').
  all: try (eapply munch_trans; [exact MU| exact MU']).
  all: try (eapply wmono_trans; [exact WM| exact WM']).
Qed.

 
 
 
Definition fill_src (vc : vmc) (payload : list byte) (cap : Z) : list byte * vmc :=
  let n := (u16_val vc payload) mod (cap + 1) in
  let vc' := set_pc vc (u16_pc vc payload) in
  if n =? 0 then ([], vc') else (map (Z_to_bv 8) (fb_list (Z.to_nat n) (mv_rng vc')), set_rng vc' (fb_last (Z.to_nat n) (mv_rng vc'))).

Definition take_src (vc : vmc) (payload : list byte) (cap : Z) : list byte * vmc :=
  (firstn (Z.to_nat (take_w vc payload cap)) (skipn (Z.to_nat (u16_pc vc payload)) payload), take_vmc vc payload cap).

Definition stage_res (v : vmc) (payload : list byte) (cap kind : Z) (hsrc : list byte) : list byte * vmc :=
  let pick := (u8_val v payload) mod 3 in
  let v1 := set_pc v (u8_pc v) in
  if pick =? 1 then take_src v1 payload cap
  else if pick =? 2 then fill_src v1 payload cap
  else
    let v2 := set_pc v1 (u8_pc v1) in
    match hget_res v1 payload kind with
    | Some (_, p, n) => if p =? 0 then fill_src v2 payload cap else (firstn (Z.to_nat (Z.min n cap)) hsrc, v2)
    | None => fill_src v2 payload cap
    end.

Section Proof.
  Variables (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
            (F : bvmap 5 word) (fc : bv 32) (sp vA D : Z) (v : vmc) (payload : list byte) (cap kind lo : Z) (junk : list byte)
            (hsrc : list byte) (m : word -> option byte).
  Hypothesis PRE : u8_pre vA v payload.
  Hypothesis HK : 0 <= kind < 2^31.
   
  Hypothesis HC : 1 <= cap <= 65535.
  Hypothesis SP8 : sp mod 8 = 0.
  Hypothesis LO : lo + STAGE_DEPTHP <= sp.
  Hypothesis LOI : AddrPS.img_hi <= lo.
  Hypothesis SEPV : sp <= vA.
  Hypothesis SEPP : mv_prog v + mv_prog_len v <= lo.
  Hypothesis D0 : 0 < D.
  Hypothesis DHI : D + cap < 2^64.
  Hypothesis DSV : D + cap <= vA \/ vA + VSIZE <= D.
  Hypothesis DSS : D + cap <= lo \/ sp <= D.
  Hypothesis DSP : D + cap <= mv_prog v \/ mv_prog v + mv_prog_len v <= D.
  Definition P_stageW : list (Z * Z) := [(vA + 16, vA + 24); (vA + 168, vA + 176); (D, D + cap); (sp - 80, sp)].

   
  Definition P_stage_post (staged : list byte) (vf : vmc) : machine_state -> Prop :=
    fun ms' => exists (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (junk' : list byte) (m' : word -> option byte),
      ms' = MS (mkR x1 (Z_to_bv 64 sp) x3 x4 y5 y6 y7 x8 x9 (Z_to_bv 64 (Z.of_nat (length staged))) y11 y12 y13 y14 y15 y16 y17 x18 x19 x20
                   x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
               F (ret_pc x1) fc None m' (seg_rom psegsS)
      /\ munch P_stageW m m' /\ wmono psegsS m m' /\ mem_inv psegsS m'
      /\ VAT psegsS m' vA vf /\ u8ro psegsS m' (mv_prog v) payload /\ stk psegsS m' lo sp
      /\ rw_cells psegsS m' D [CB (length staged) staged; CB (Z.to_nat cap - length staged) junk'].

   
  Lemma stageP_epilogue : forall (staged junk' : list byte) (vf : vmc) (mc : word -> option byte) (c0 : list byte)
      (y1 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y28 y29 y30 y31 : word),
    VAT psegsS mc vA vf -> u8ro psegsS mc (mv_prog v) payload -> mem_inv psegsS mc -> stk psegsS mc lo (sp + -48) ->
    rw_cells psegsS mc (sp + -48) [CB 8 c0; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
    rw_cells psegsS mc D [CB (length staged) staged; CB (Z.to_nat cap - length staged) junk'] ->
    munch P_stageW m mc -> wmono psegsS m mc ->
    evt psegsS (P_stage_post staged vf)
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (Z.of_nat (length staged))) y19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (Z_to_bv 64 (addr! (AddrPS.f_stage_bytes + 0x12c))) fc None mc (seg_rom psegsS)).
  Proof.
    intros until y31. intros V PB MI ST FR DCf MU WM. unfold P_stageW, STAGE_DEPTHP in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : sp + -48 <= 2^64) by (destruct ST as (? & ? & _); assumption).
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
    apply evt_done. unfold P_stage_post. do 16 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
    split; [exact V|]. split; [exact PB|]. split; [exact ST| exact DCf].
  Qed.

   
  Lemma stageP_copy : forall (src junkc : list byte) (k S : Z) (vf : vmc) (mc : word -> option byte) (c0 : list byte)
      (y1 y5 y6 y7 y9 y10 y12 y13 y14 y15 y16 y17 y19 y28 y29 y30 y31 : word),
    VAT psegsS mc vA vf -> u8ro psegsS mc (mv_prog v) payload -> mem_inv psegsS mc -> stk psegsS mc lo (sp + -48) ->
    rw_cells psegsS mc (sp + -48) [CB 8 c0; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
    rw_cells psegsS mc D [CB (Z.to_nat cap) junkc] ->
    bytes_at psegsS mc S src -> Z.of_nat (length src) = k -> 0 <= k <= cap ->
    (S + k <= D \/ D + cap <= S) -> S < 2^64 ->
    munch P_stageW m mc -> wmono psegsS m mc ->
    evt psegsS (P_stage_post src vf)
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 D) y9 y10 (Z_to_bv 64 S) y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 k) y19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (Z_to_bv 64 (addr! (AddrPS.f_stage_bytes + 0x120))) fc None mc (seg_rom psegsS)).
  Proof.
    intros until y31. intros V PB MI ST FR DC SRC LEN HKc SEPc SB MU WM. unfold P_stageW, STAGE_DEPTHP in *.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB. pose proof (rw_cells_bound _ _ _ _ DC) as DB. cbn [cells_size csize Nat.add] in DB.
     
    pose proof (rw_cells_split_CB psegsS mc D [] (Z.to_nat cap) junkc [] [Z.to_nat k; (Z.to_nat cap - Z.to_nat k)%nat] DC ltac:(cbn [sum_nat]; lia)) as DC2.
    cbn [mk_CB_cells app] in DC2. clear DC.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) DC2) as [DClo DChi]. cbn [cells_size csize Nat.add] in DChi. clear DC2.
    replace (D + Z.of_nat (Z.to_nat k + 0)) with (D + k) in DChi by lia.
    zstep. zstep. zstep. vat_open V.
    call (memcpy_specZP (Z_to_bv 64 (addr! (AddrPS.f_stage_bytes + 0x12c))) (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 D) y9
            y13 y14 y15 y16 y17 (Z_to_bv 64 k) y19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31 F fc D S k mc src).
    all: lazymatch goal with |- evt _ _ _ => idtac | _ => first [exact SRC | exact LEN | exact DClo | exact SB | exact MI | lia] end.
    rename MI0 into MI. rename PC into DCn. clear POST.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (DCf : rw_cells psegsS mx D [CB (length src) src; CB (Z.to_nat cap - length src) (firstn (Z.to_nat cap - Z.to_nat k) (skipn (Z.to_nat k) junkc))]) end.
    { apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split; [replace (length src) with (Z.to_nat k) by lia; exact DCn|].
      cbn [cells_size csize Nat.add]. replace (D + Z.of_nat (length src + 0)) with (D + k) by lia.
      replace (Z.to_nat cap - length src)%nat with (Z.to_nat cap - Z.to_nat k)%nat by lia. exact DChi. }
    replace (Z_to_bv 64 k) with (Z_to_bv 64 (Z.of_nat (length src))) by (f_equal; lia).
    eapply stageP_epilogue; eassumption.
  Qed.

  

  Lemma stageP_fill_path : forall (vc : vmc) (mc : word -> option byte) (junkc c0 : list byte)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word),
    u8_pre vA vc payload -> mv_prog vc = mv_prog v -> mv_prog_len vc = mv_prog_len v ->
    VAT psegsS mc vA vc -> u8ro psegsS mc (mv_prog v) payload -> mem_inv psegsS mc -> stk psegsS mc lo (sp + -48) ->
    rw_cells psegsS mc (sp + -48) [CB 8 c0; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
    rw_cells psegsS mc D [CB (Z.to_nat cap) junkc] ->
    munch P_stageW m mc -> wmono psegsS m mc ->
    evt psegsS (P_stage_post (fst (fill_src vc payload cap)) (snd (fill_src vc payload cap)))
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 D) (Z_to_bv 64 vA) y10 y11 y12 y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 cap) x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (Z_to_bv 64 (addr! (AddrPS.f_stage_bytes + 0x9c))) fc None mc (seg_rom psegsS)).
  Proof.
    intros until y31. intros PREc EPG EPL V PB MI ST FR DC MU WM. unfold P_stageW, STAGE_DEPTHP in *.
    pose proof PREc as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_rng vc WF) as Rr. unfold zu64 in Rr.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB. pose proof (rw_cells_bound _ _ _ _ DC) as DB. cbn [cells_size csize Nat.add] in DB.
    rewrite <- EPG in PB.
     
    zstep. zstep.
    call (P_dsl_u16_spec vA vc payload); [exact V| exact PB| exact MI| exact (opnd_of_u8_pre' _ _ _ PREc)|].
    try clear V. rename MI0 into MI. rename PC into V. try clear PB. rename POST into PB.
    change (snd (u16_fun (mv_frame_end vc) payload (mv_pc vc))) with (u16_pc vc payload) in V.
    change (fst (u16_fun (mv_frame_end vc) payload (mv_pc vc))) with (u16_val vc payload).
    pose proof (u16_bounds (mv_frame_end vc) payload (mv_pc vc) PCFE) as [U16R PC1R].
    change (fst (u16_fun (mv_frame_end vc) payload (mv_pc vc))) with (u16_val vc payload) in U16R.
    change (snd (u16_fun (mv_frame_end vc) payload (mv_pc vc))) with (u16_pc vc payload) in PC1R.
     
    zstep. zstep. zstep. rewrite (land16_small (u16_val vc payload)) by lia.
    zstep. rewrite remu_lit' by lia.
    pose proof (Z.mod_pos_bound (u16_val vc payload) (cap + 1) ltac:(lia)) as NB.
    remember (u16_val vc payload mod (cap + 1)) as n eqn:En.
     
    zstep.
    destruct (Z.eq_dec n 0) as [N0|NP].
    - br_t K0. clear K0.
      assert (FS : fill_src vc payload cap = ([], set_pc vc (u16_pc vc payload))).
      { unfold fill_src. rewrite <- En, N0. reflexivity. }
      rewrite FS. cbn [fst snd].
      pose proof (rw_cells_split_CB psegsS _ D [] (Z.to_nat cap) junkc [] [0%nat; Z.to_nat cap] DC ltac:(cbn [sum_nat]; lia)) as DC2.
      cbn [mk_CB_cells app firstn skipn] in DC2. clear DC.
      replace (Z_to_bv 64 n) with (Z_to_bv 64 (Z.of_nat (@length byte []))) by (rewrite N0; reflexivity).
      rewrite EPG in PB.
      eapply stageP_epilogue; try eassumption. cbn [length]. rewrite Nat.sub_0_r. exact DC2.
    - br_f K0. clear K0.
      set (vc' := set_pc vc (u16_pc vc payload)) in *.
      set (staged := map (Z_to_bv 8) (fb_list (Z.to_nat n) (mv_rng vc'))).
      assert (LS : length staged = Z.to_nat n) by (subst staged; rewrite length_map, fb_list_length; reflexivity).
      assert (FS : fill_src vc payload cap = (staged, set_rng vc' (fb_last (Z.to_nat n) (mv_rng vc')))).
      { unfold fill_src. fold vc'. rewrite <- En. replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; exact NP). reflexivity. }
      rewrite FS. cbn [fst snd].
      pose proof (rw_cells_split_CB psegsS _ D [] (Z.to_nat cap) junkc [] [Z.to_nat n; (Z.to_nat cap - Z.to_nat n)%nat] DC ltac:(cbn [sum_nat]; lia)) as DC2.
      cbn [mk_CB_cells app] in DC2. clear DC.
      pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) DC2) as [DClo DChi]. cbn [cells_size csize Nat.add] in DChi. clear DC2.
      replace (D + Z.of_nat (Z.to_nat n + 0)) with (D + n) in DChi by lia.
      pose proof DClo as [[DW _] _]. cbn in DW. destruct DW as [DL _].
      pose proof (rw_cells_of_u8arr _ _ _ _ (u8arr_of_rw_cells _ _ _ _ _ DClo)) as BS. clear DClo.
      set (bs := firstn (Z.to_nat n) junkc) in *.
      assert (LB : Z.of_nat (length bs) = n) by lia.
       
      zstep. zstep. zstep.
      assert (WFc : vmc_wf vc') by (subst vc'; apply u16_wf; assumption).
      replace (Z_to_bv 64 D) with (Z_to_bv 64 (D + 0)) by (f_equal; lia).
      eapply (tr_sfill_loop (Z.to_nat n) _ vA D 0 n bs vc'); try first [exact WFc| exact MI| exact BS| exact V| unfold VSIZE; lia| lia].
      intros m' y12' y13'.
      rewrite (fillw_fb (Z.to_nat n) 0 (mv_rng vc') bs ltac:(lia) ltac:(lia)). cbn [Z.to_nat firstn app].
      intros V' BS' MU' WM' MI'.
      rewrite skipn_all2 in BS' by lia.
      rewrite app_nil_r in BS'. fold staged in BS'.
       
      zstep.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
        assert (DCf : rw_cells psegsS mx D [CB (length staged) staged; CB (Z.to_nat cap - length staged) (firstn (Z.to_nat cap - Z.to_nat n) (skipn (Z.to_nat n) junkc))]) end.
      { apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split; [rewrite LS; replace (length bs) with (Z.to_nat n) in BS' by lia; exact BS'|].
        cbn [cells_size csize Nat.add]. rewrite LS. replace (D + Z.of_nat (Z.to_nat n + 0)) with (D + n) by lia.
        eapply rw_cells_transport; [exact DChi| exact MU'| exact WM'| cbn; lia]. }
      replace (Z_to_bv 64 n) with (Z_to_bv 64 (Z.of_nat (length staged))) by (rewrite LS; f_equal; lia).
      eapply stageP_epilogue.
      + exact V'.
      + unfold u8ro in *. rewrite <- EPG. eapply bytes_at_transport; [exact PB| exact MU'| cbn; lia].
      + exact MI'.
      + eapply stk_transport_disjoint; [exact ST| exact MU'| exact WM'| cbn; lia].
      + eapply rw_cells_transport; [exact FR| exact MU'| exact WM'| cbn; lia].
      + exact DCf.
      + unfold P_stageW. eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MU']. unfold sub_fp; cbn [outside]; intros; lia.
      + eapply wmono_trans; [exact WM| exact WM'].
  Qed.

  Lemma take_ptrS_pos : forall vc, 0 < take_w vc payload cap -> take_ptrS vc payload = mv_prog vc + u16_pc vc payload.
  Proof.
    intros vc H. unfold take_w, take_ptrS in *. cbv zeta in *. destruct (u16_pc vc payload <? mv_frame_end vc); [reflexivity| lia].
  Qed.

   
  Lemma frame_merge8 : forall (mx : word -> option byte) (w0 : word),
    rw_cells psegsS mx (sp + -48) [C8 w0] -> rw_cells psegsS mx (sp + -40) [C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
    rw_cells psegsS mx (sp + -48) [CB 8 (le8 w0); C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].
  Proof.
    intros mx w0 B C.
    pose proof (rw_cells_merge psegsS mx (sp + -48) [] [C8 w0] [C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]) as M.
    cbn [cells_size csize cells_bytes cbytes Nat.add app] in M. rewrite ?app_nil_r in M. apply M.
    apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split; [exact B|]. cbn [cells_size csize Nat.add]. replace (sp + -48 + Z.of_nat 8) with (sp + -40) by lia.
    exact C.
  Qed.

   
  Lemma stageP_take_path : forall (vc : vmc) (mc : word -> option byte) (junkc c0 : list byte)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word),
    u8_pre vA vc payload -> mv_prog vc = mv_prog v -> mv_prog_len vc = mv_prog_len v ->
    VAT psegsS mc vA vc -> u8ro psegsS mc (mv_prog v) payload -> mem_inv psegsS mc -> stk psegsS mc lo (sp + -48) ->
    rw_cells psegsS mc (sp + -48) [CB 8 c0; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
    rw_cells psegsS mc D [CB (Z.to_nat cap) junkc] ->
    munch P_stageW m mc -> wmono psegsS m mc ->
    evt psegsS (P_stage_post (fst (take_src vc payload cap)) (snd (take_src vc payload cap)))
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 D) (Z_to_bv 64 vA) y10 y11 y12 y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 cap) x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (Z_to_bv 64 (addr! (AddrPS.f_stage_bytes + 0x104))) fc None mc (seg_rom psegsS)).
  Proof.
    intros until y31. intros PREc EPG EPL V PB MI ST FR DC MU WM. unfold P_stageW, STAGE_DEPTHP in *.
    pose proof PREc as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_pc vc WF) as Rpc. pose proof (wf_frame_end vc WF) as Rfe. unfold zu64 in Rpc, Rfe.
    rewrite EPG, EPL in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB. pose proof (rw_cells_bound _ _ _ _ DC) as DB. cbn [cells_size csize Nat.add] in DB.
    pose proof (take_w_range vc payload cap ltac:(lia) PCFE) as WR.
    pose proof (u16_bounds (mv_frame_end vc) payload (mv_pc vc) PCFE) as [_ U16R]. fold (u16_pc vc payload) in U16R.
     
    change [CB 8 c0; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] with ([CB 8 c0] ++ [C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]) in FR.
    apply (proj1 (rw_cells_app _ _ _ _ _)) in FR. destruct FR as [FO FS]. cbn [cells_size csize Nat.add] in FS.
    replace (sp + -48 + Z.of_nat 8) with (sp + -40) in FS by lia.
    pose proof (rw_cells_CB8_C8 _ _ _ FO) as OC. clear FO.
    assert (SP8' : (sp + -48) mod 8 = 0) by (replace (sp + -48) with (sp - 48) by lia; rewrite Zminus_mod, SP8; reflexivity).
     
    zstep. zstep. zstep. zstep.
    call (P_take_S_proof.P_dsl_take_S (sp + -48) vA (sp + -48) vc payload cap lo);
      [exact V | rewrite EPG; exact PB | exact MI | exact PREc | lia | exact OC | exact SP8' | unfold VSIZE; lia | lia
      | rewrite EPG, EPL; lia | exact ST | lia | exact SP8' | lia | rewrite EPG, EPL; lia |].
    try clear V. rename MI0 into MI. rename PC into V. try clear PB. rename PC0 into PB. try clear ST. rename PC1 into ST. rename POST into OC'.
    rewrite EPG in PB.
    pose proof WR as (W0 & W1 & W2). set (w := take_w vc payload cap) in *.
     
    zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (FR' : rw_cells psegsS mx (sp + -48) [CB 8 (le8 (Z_to_bv 64 w)); C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])
        by (apply frame_merge8; assumption) end.
    destruct (Z.eq_dec w 0) as [W00|WP].
    - br_t K0. clear K0.
      assert (TS : take_src vc payload cap = ([], take_vmc vc payload cap)).
      { unfold take_src. fold w. rewrite W00. reflexivity. }
      rewrite TS. cbn [fst snd].
      pose proof (rw_cells_split_CB psegsS _ D [] (Z.to_nat cap) junkc [] [0%nat; Z.to_nat cap] DC ltac:(cbn [sum_nat]; lia)) as DC2.
      cbn [mk_CB_cells app firstn skipn] in DC2. clear DC.
      replace (Z_to_bv 64 w) with (Z_to_bv 64 (Z.of_nat (@length byte []))) by (rewrite W00; reflexivity).
      eapply stageP_epilogue; try eassumption. cbn [length]. rewrite Nat.sub_0_r. exact DC2.
    - br_f K0. clear K0. zstep.
      rewrite (take_ptrS_pos vc) by lia. rewrite EPG.
      set (src := firstn (Z.to_nat w) (skipn (Z.to_nat (u16_pc vc payload)) payload)).
      assert (TS : take_src vc payload cap = (src, take_vmc vc payload cap)) by reflexivity.
      rewrite TS. cbn [fst snd].
      pose proof (bytes_at_skipnP _ _ _ (Z.to_nat (u16_pc vc payload)) PB) as S1.
      replace (Z.of_nat (Nat.min (Z.to_nat (u16_pc vc payload)) (length payload))) with (u16_pc vc payload) in S1
        by (clear - Rpc U16R FEPL PL; lia).
      pose proof (bytes_at_firstnP _ _ _ (Z.to_nat w) S1) as SRC. fold src in SRC.
      assert (LEN : Z.of_nat (length src) = w)
        by (subst src; rewrite length_firstn, length_skipn; clear - W0 W1 Rpc U16R FEPL PL; lia).
      eapply (stageP_copy src junkc w (mv_prog v + u16_pc vc payload) (take_vmc vc payload cap)); try eassumption; try lia.
  Qed.

  

  Lemma stageP_hget_path : forall (vc : vmc) (mc : word -> option byte) (junkc c0 : list byte)
      (y1 y5 y6 y7 y10 y11 y12 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word),
    u8_pre vA vc payload -> mv_prog vc = mv_prog v -> mv_prog_len vc = mv_prog_len v ->
    (forall k p n, hget_res vc payload kind = Some (k, p, n) -> p <> 0 ->
       bytes_at psegsS m p hsrc /\ Z.of_nat (length hsrc) = n
       /\ (p + n <= D \/ D + cap <= p) /\ (p + n <= vA \/ vA + VSIZE <= p) /\ (p + n <= lo \/ sp <= p)) ->
    VAT psegsS mc vA vc -> u8ro psegsS mc (mv_prog v) payload -> mem_inv psegsS mc -> stk psegsS mc lo (sp + -48) ->
    rw_cells psegsS mc (sp + -48) [CB 8 c0; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
    rw_cells psegsS mc D [CB (Z.to_nat cap) junkc] ->
    munch P_stageW m mc -> wmono psegsS m mc ->
    let v2 := set_pc vc (u8_pc vc) in
    let res := match hget_res vc payload kind with
               | Some (_, p, n) => if p =? 0 then fill_src v2 payload cap else (firstn (Z.to_nat (Z.min n cap)) hsrc, v2)
               | None => fill_src v2 payload cap
               end in
    evt psegsS (P_stage_post (fst res) (snd res))
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 D) (Z_to_bv 64 vA) y10 y11 y12 (Z_to_bv 64 kind) y14 y15 y16 y17
               y18 (Z_to_bv 64 cap) x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (Z_to_bv 64 (addr! (AddrPS.f_stage_bytes + 0x6c))) fc None mc (seg_rom psegsS)).
  Proof.
    intros until y31. intros PREc EPG EPL HSc V PB MI ST FR DC MU WM. cbv zeta. unfold P_stageW, STAGE_DEPTHP in *.
    pose proof PREc as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_h_len vc WF) as HL. unfold NHANDLES in HL.
    rewrite EPG, EPL in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB. pose proof (rw_cells_bound _ _ _ _ DC) as DB. cbn [cells_size csize Nat.add] in DB.
    pose proof (u8_pre_next _ _ _ PREc) as PRE2.
     
    vat_open V. zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => set (m3 := mx) in * end.
    assert (V3 : VAT psegsS m3 vA vc) by (vat_close; exact V). clear V.
     
    lazymatch goal with H : rw_cells psegsS m3 (sp + -48) [?a; ?b; ?c; ?d; ?e; ?f] |- _ =>
      change [a; b; c; d; e; f] with ([a] ++ [b; c; d; e; f]) in H; apply (proj1 (rw_cells_app _ _ _ _ _)) in H; destruct H as [SN FS];
      cbn [cells_size csize Nat.add app] in SN, FS end.
    replace (sp + -48 + Z.of_nat 8) with (sp + -40) in FS by lia.
     
    assert (TR : forall (m4 : word -> option byte),
              munch [(vA + 16, vA + 24); (sp + -48, sp + -48 + 8)] m3 m4 -> wmono psegsS m3 m4 ->
              rw_cells psegsS m4 (sp + -40) [C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]
              /\ stk psegsS m4 lo (sp + -48) /\ u8ro psegsS m4 (mv_prog v) payload /\ rw_cells psegsS m4 D [CB (Z.to_nat cap) junkc]
              /\ munch [(vA + 16, vA + 24); (vA + 168, vA + 176); (D, D + cap); (sp - 80, sp)] m m4 /\ wmono psegsS m m4).
    { intros m4 MU4 WM4.
      split; [eapply rw_cells_transport; [exact FS| exact MU4| exact WM4| cbn; lia]|].
      split; [eapply stk_transport_disjoint; [exact ST| exact MU4| exact WM4| cbn; lia]|].
      split; [unfold u8ro in *; eapply bytes_at_transport; [exact PB| exact MU4| cbn; lia]|].
      split; [eapply rw_cells_transport; [exact DC| exact MU4| exact WM4| cbn; lia]|].
      split; [eapply munch_trans; [exact MU|]; eapply munch_weaken; [| exact MU4]; unfold sub_fp; cbn [outside]; intros; lia|].
      eapply wmono_trans; [exact WM| exact WM4]. }
    eapply (tr_hget_S_proof.tr_hget_S_proof _ vA (sp + -48) kind vc payload _ m3 F fc);
      [exact V3| exact WF| exact MI| lia| lia| rewrite EPG; exact PB| rewrite EPL; exact PL| rewrite EPG, EPL; lia| exact PCFE| rewrite EPL; exact FEPL
      | exact SN| lia| lia| exact HK| |].
    -  
      intros m4 y13' y14' y15' y16' NF V4 SN4 MU4 WM4 MI4.
      pose proof (mscan_hget_scan 16 0 (chb vc payload) kind (mv_h vc) HL) as BS. rewrite NF, Z.add_0_r, chb_u8 in BS.
      assert (HR : hget_res vc payload kind = None) by (unfold hget_res; exact BS).
      rewrite HR. rewrite chpc_u8 in V4.
      destruct (TR m4 MU4 WM4) as (FS4 & ST4 & PB4 & DC4 & MU' & WM').
      pose proof (frame_merge8 m4 _ SN4 FS4) as FR4.
      rewrite (ret_pc_even (addr! (AddrPS.f_stage_bytes + 0x80))) by (cbn; lia).
      zstep. br_t K0. clear K0.
      eapply (stageP_fill_path (set_pc vc (u8_pc vc))); try eassumption; cbn; assumption.
    -  
      intros slot m4 y13' y14' y15' y16' FD. cbv zeta. intros V4 SN4 MU4 WM4 MI4.
      set (e := nth (Z.to_nat slot) (mv_h vc) hzero) in *.
      pose proof (mscan_hget_scan 16 0 (chb vc payload) kind (mv_h vc) HL) as BS. rewrite FD, Z.add_0_r, chb_u8 in BS.
      destruct BS as (BS & SLR & HKe). fold e in BS, HKe.
      pose proof (hget_scan_wf _ _ _ _ _ (wf_h _ WF) BS) as EWF.
      assert (ER : hget_res vc payload kind = Some (hkd e, hpp e, hnn e)) by (unfold hget_res; rewrite BS; destruct e as [[k p] n]; reflexivity).
      destruct e as [[ek ep] en] eqn:EE. unfold hkd, hpp, hnn in *. cbn [fst snd] in *. cbn in EWF. unfold zi31, zu64 in EWF.
      rewrite ER. rewrite chpc_u8 in V4.
      destruct (TR m4 MU4 WM4) as (FS4 & ST4 & PB4 & DC4 & MU' & WM').
      rewrite (ret_pc_even (addr! (AddrPS.f_stage_bytes + 0x80))) by (cbn; lia).
       
      zstep.
      destruct (Z.eq_dec ep 0) as [P0|PNZ].
      + subst ep. br_t K0. clear K0. rewrite Z.eqb_refl.
        pose proof (frame_merge8 m4 _ SN4 FS4) as FR4.
        eapply (stageP_fill_path (set_pc vc (u8_pc vc))); try eassumption; cbn; assumption.
      + br_f K0. clear K0. replace (ep =? 0) with false by (symmetry; apply Z.eqb_neq; exact PNZ).
        destruct (HSc ek ep en ER PNZ) as (HB & HLn & HD1 & HV1 & HS1).
        assert (HB4 : bytes_at psegsS m4 ep hsrc) by (eapply bytes_at_transport; [exact HB | exact MU' | cbn [disjoint_from]; lia]).
         
        zstep. zstep. zstep.
        destruct (Z_le_gt_dec en cap) as [LE|GT].
        * br_t K1. clear K1. rewrite Z.min_l by lia.
          pose proof (frame_merge8 m4 _ SN4 FS4) as FR4.
           
          zstep.
          destruct (Z.eq_dec en 0) as [N0|NNZ].
          -- br_f K2. clear K2. rewrite N0. cbn [Z.to_nat firstn fst snd].
              
             zstep.
             pose proof (rw_cells_split_CB psegsS _ D [] (Z.to_nat cap) junkc [] [0%nat; Z.to_nat cap] DC4 ltac:(cbn [sum_nat]; lia)) as DC2.
             cbn [mk_CB_cells app firstn skipn] in DC2.
             change (Z_to_bv 64 0) with (Z_to_bv 64 (Z.of_nat (@length byte []))).
             eapply stageP_epilogue; try eassumption. cbn [length]. rewrite Nat.sub_0_r. exact DC2.
          -- br_t K2. clear K2.
             assert (Q1 : Z.of_nat (length (firstn (Z.to_nat en) hsrc)) = en) by (rewrite length_firstn; clear - HLn EWF; lia).
             assert (Q2 : 0 <= en <= cap) by (clear - LE EWF; lia).
             assert (Q4 : ep < 2^64) by (clear - EWF; lia).
             eapply (stageP_copy (firstn (Z.to_nat en) hsrc) junkc en ep); try eassumption.
             apply bytes_at_firstnP; exact HB4.
        * br_f K1. clear K1. rewrite Z.min_r by lia.
           
          vat_open V4.
          zstep. zstep. zstep.
          lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
            assert (V5 : VAT psegsS mx vA (set_pc vc (u8_pc vc))) by (vat_close; assumption);
            assert (HB5 : bytes_at psegsS mx ep hsrc) by (eapply bytes_at_transport; [exact HB | eassumption | cbn [disjoint_from]; lia]) end.
          assert (Q1 : Z.of_nat (length (firstn (Z.to_nat cap) hsrc)) = cap) by (rewrite length_firstn; clear - HLn GT HC; lia).
          assert (Q2 : 0 <= cap <= cap) by (clear - HC; lia).
          assert (Q3 : ep + cap <= D \/ D + cap <= ep) by (clear - HD1 GT HC EWF; lia).
          assert (Q4 : ep < 2^64) by (clear - EWF; lia).
          pose proof (frame_merge8 _ _ SN4 FS4) as FR5.
          eapply (stageP_copy (firstn (Z.to_nat cap) hsrc) junkc cap ep); try eassumption.
          apply bytes_at_firstnP; exact HB5.
  Qed.

   
  Lemma P_dsl_stage_spec_ : forall (x5 x6 x7 x14 x15 x16 x17 x28 x29 x30 x31 : word),
    VAT psegsS m vA v -> u8ro psegsS m (mv_prog v) payload -> mem_inv psegsS m -> stk psegsS m lo sp ->
    rw_cells psegsS m D [CB (Z.to_nat cap) junk] ->
    (forall k p n, hget_res (set_pc v (u8_pc v)) payload kind = Some (k, p, n) -> p <> 0 ->
       bytes_at psegsS m p hsrc /\ Z.of_nat (length hsrc) = n
       /\ (p + n <= D \/ D + cap <= p) /\ (p + n <= vA \/ vA + VSIZE <= p) /\ (p + n <= lo \/ sp <= p)) ->
    evt psegsS (P_stage_post (fst (stage_res v payload cap kind hsrc)) (snd (stage_res v payload cap kind hsrc)))
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 D) (Z_to_bv 64 cap) (Z_to_bv 64 kind) x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_STAGE_BYTES) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros V PB MI ST DC HS. unfold P_stageW, STAGE_DEPTHP, P_STAGE_BYTES in *.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_pc v WF) as Rpc. pose proof (wf_frame_end v WF) as Rfe. pose proof (wf_prog v WF) as Rpg.
    unfold zu64 in Rpc, Rfe, Rpg.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB. pose proof (rw_cells_bound _ _ _ _ DC) as DB. cbn [cells_size csize Nat.add] in DB.
    pose proof (munch_refl [(vA + 16, vA + 24); (vA + 168, vA + 176); (D, D + cap); (sp - 80, sp)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    vat_open V.
     
    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep.
    zstep.
    unfold stage_res.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    -  
      br_f B. clear B.
      destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB & ZB).
      pose proof (zbyte_at_range payload (mv_pc v)) as BR.
       
      zstep. zstep. zstep.
      pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB ltac:(lia) eq_refl) as RD.
       
      zstep. zstep. do 7 zstep.
      lazymatch goal with |- evt _ _ (MS ?r _ _ _ _ _ _) =>
        lazymatch r with context [Z_to_bv 64 (Z.land ?ee 255)] =>
          lazymatch ee with context [?bt * 171] => change (Z.land ee 255) with (mod3_exprP bt) end end end.
      rewrite <- ?ZB.
      set (bb := zbyte_at payload (mv_pc v)) in *.
      rewrite (mod3_exprP_eq bb) by lia.
      assert (UV : u8_val v payload = bb) by (unfold u8_val; rewrite (proj2 (Z.ltb_lt _ _) LT); reflexivity).
      assert (UP : u8_pc v = mv_pc v + 1) by (unfold u8_pc; rewrite (proj2 (Z.ltb_lt _ _) LT); reflexivity).
      rewrite UV, UP. rewrite UP in HS.
      pose proof (u8_pre_next vA v payload PRE) as PRE1. rewrite UP in PRE1.
      pose proof (Z.mod_pos_bound bb 3 ltac:(lia)) as M3.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegsS mx vA (set_pc v (mv_pc v + 1))) by (vat_close; assumption) end.
      clear V.
       
      zstep. zstep.
      destruct (Z.eq_dec (bb mod 3) 1) as [PK1|NK1].
      + br_t K0. clear K0. rewrite PK1. cbn [Z.eqb Pos.eqb].
        eapply (stageP_take_path (set_pc v (mv_pc v + 1))); try eassumption; reflexivity.
      + br_f K0. clear K0. zstep.
        destruct (Z.eq_dec (bb mod 3) 0) as [PK0|NK0].
        * br_f K1. clear K1. rewrite PK0. cbn [Z.eqb Pos.eqb].
          eapply (stageP_hget_path (set_pc v (mv_pc v + 1))); try eassumption; reflexivity.
        * br_t K1. clear K1. replace (bb mod 3) with 2 by lia. cbn [Z.eqb Pos.eqb].
          eapply (stageP_fill_path (set_pc v (mv_pc v + 1))); try eassumption; reflexivity.
    -  
      br_t B. clear B.
      assert (UV : u8_val v payload = 0) by (unfold u8_val; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity).
      assert (UP : u8_pc v = mv_pc v) by (unfold u8_pc; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity).
      rewrite UV, Zmod_0_l. cbn [Z.eqb Pos.eqb].
      rewrite UP, set_pc_same. rewrite UP, set_pc_same in HS.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegsS mx vA v) by (vat_close; assumption) end.
      clear V.
      eapply (stageP_hget_path v); try eassumption; reflexivity.
  Qed.
End Proof.

 
Lemma P_dsl_stage_spec : forall (sp vA D : Z) (v : vmc) (payload : list byte) (cap kind lo : Z) (junk hsrc : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsS m vA v -> u8ro psegsS m (mv_prog v) payload -> mem_inv psegsS m -> u8_pre vA v payload ->
  0 <= kind < 2^31 -> 1 <= cap <= 65535 ->
  rw_cells psegsS m D [CB (Z.to_nat cap) junk] -> 0 < D -> D + cap < 2^64 ->
  (D + cap <= vA \/ vA + VSIZE <= D) -> (D + cap <= lo \/ sp <= D) -> (D + cap <= mv_prog v \/ mv_prog v + mv_prog_len v <= D) ->
  (forall k p n, hget_res (set_pc v (u8_pc v)) payload kind = Some (k, p, n) -> p <> 0 ->
     bytes_at psegsS m p hsrc /\ Z.of_nat (length hsrc) = n
     /\ (p + n <= D \/ D + cap <= p) /\ (p + n <= vA \/ vA + VSIZE <= p) /\ (p + n <= lo \/ sp <= p)) ->
  stk psegsS m lo sp -> lo + STAGE_DEPTHP <= sp -> AddrPS.img_hi <= lo -> sp mod 8 = 0 ->
  sp <= vA -> mv_prog v + mv_prog_len v <= lo ->
  evt psegsS (P_stage_post x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc sp vA D v payload cap lo m
               (fst (stage_res v payload cap kind hsrc)) (snd (stage_res v payload cap kind hsrc)))
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 D) (Z_to_bv 64 cap) (Z_to_bv 64 kind) x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_STAGE_BYTES) fc None m (seg_rom psegsS)).
Proof. intros. eapply P_dsl_stage_spec_; eassumption. Qed.

 
Lemma fill_src_pre_next : forall vA vc payload cap, u8_pre vA vc payload -> u8_pre vA (snd (fill_src vc payload cap)) payload.
Proof.
  intros vA vc payload cap PRE. unfold fill_src.
  destruct (u16_val vc payload mod (cap + 1) =? 0); cbn [fst snd]; [apply u16_pre_next; exact PRE|].
  pose proof (u16_pre_next vA vc payload PRE) as (WF & AL & VP & VB & PL & LE & FE & PP & SEP).
  split; [apply set_rng_wfP; [exact WF| apply fb_last_range; exact (wf_rng _ WF)]|]. vmcbn. vmcbn_in PL. vmcbn_in LE. vmcbn_in FE. vmcbn_in PP. vmcbn_in SEP.
  repeat split; assumption.
Qed.

Lemma stage_pre_next : forall vA v payload cap kind hsrc, u8_pre vA v payload -> 0 <= cap ->
  u8_pre vA (snd (stage_res v payload cap kind hsrc)) payload.
Proof.
  intros vA v payload cap kind hsrc PRE Hc. pose proof (u8_pre_next vA v payload PRE) as PRE1. unfold stage_res.
  destruct (u8_val v payload mod 3 =? 1); [cbn [take_src fst snd]; apply take_pre_next; [exact Hc| exact PRE1]|].
  destruct (u8_val v payload mod 3 =? 2); [apply fill_src_pre_next; exact PRE1|].
  pose proof (u8_pre_next vA _ payload PRE1) as PRE2.
  destruct (hget_res (set_pc v (u8_pc v)) payload kind) as [[[k p] n]|]; [| apply fill_src_pre_next; exact PRE2].
  destruct (p =? 0); [apply fill_src_pre_next; exact PRE2| cbn [fst snd]; exact PRE2].
Qed.

Lemma stage_same_prog : forall v payload cap kind hsrc,
  mv_prog (snd (stage_res v payload cap kind hsrc)) = mv_prog v /\ mv_prog_len (snd (stage_res v payload cap kind hsrc)) = mv_prog_len v
  /\ mv_frame_end (snd (stage_res v payload cap kind hsrc)) = mv_frame_end v /\ mv_h (snd (stage_res v payload cap kind hsrc)) = mv_h v.
Proof.
  intros v payload cap kind hsrc. unfold stage_res, take_src, fill_src, take_vmc.
  destruct (u8_val v payload mod 3 =? 1); [cbn; repeat split; reflexivity|].
  destruct (u8_val v payload mod 3 =? 2). { destruct (_ =? 0); cbn; repeat split; reflexivity. }
  destruct (hget_res (set_pc v (u8_pc v)) payload kind) as [[[k p] n]|].
  - destruct (p =? 0); [destruct (_ =? 0); cbn; repeat split; reflexivity| cbn; repeat split; reflexivity].
  - destruct (_ =? 0); cbn; repeat split; reflexivity.
Qed.

Lemma stage_len : forall v payload cap kind hsrc, 0 <= cap -> mv_pc v <= mv_frame_end v ->
  Z.of_nat (length (fst (stage_res v payload cap kind hsrc))) <= cap.
Proof.
  intros v payload cap kind hsrc Hc LE. unfold stage_res, take_src, fill_src.
  assert (FL : forall vc, Z.of_nat (length (fst (let n := u16_val vc payload mod (cap + 1) in let vc' := set_pc vc (u16_pc vc payload) in
            if n =? 0 then ([], vc') else (map (Z_to_bv 8) (fb_list (Z.to_nat n) (mv_rng vc')), set_rng vc' (fb_last (Z.to_nat n) (mv_rng vc')))))) <= cap).
  { intros vc. cbv zeta. pose proof (Z.mod_pos_bound (u16_val vc payload) (cap + 1) ltac:(lia)) as B.
    destruct (u16_val vc payload mod (cap + 1) =? 0); cbn [fst snd length]; [lia|]. rewrite length_map, fb_list_length. lia. }
  destruct (u8_val v payload mod 3 =? 1).
  { cbn [fst snd]. rewrite length_firstn. pose proof (take_w_range (set_pc v (u8_pc v)) payload cap Hc ltac:(cbn; pose proof (u8_pc_mono v LE); lia)) as (A & B & C). lia. }
  destruct (u8_val v payload mod 3 =? 2); [apply FL|].
  destruct (hget_res (set_pc v (u8_pc v)) payload kind) as [[[k p] n]|]; [| apply FL].
  destruct (p =? 0); [apply FL|]. cbn [fst snd]. rewrite length_firstn. lia.
Qed.

 
Definition P_stage_postW (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (F : bvmap 5 word) (fc : bv 32)
    (sp vA D : Z) (v : vmc) (payload : list byte) (cap lo : Z) (m : word -> option byte)
    (staged : list byte) (vf : vmc) : machine_state -> Prop :=
  fun ms' => exists (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (junk' : list byte) (m' : word -> option byte),
    ms' = MS (mkR x1 (Z_to_bv 64 sp) x3 x4 y5 y6 y7 x8 x9 (Z_to_bv 64 (Z.of_nat (length staged))) y11 y12 y13 y14 y15 y16 y17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
             F (ret_pc x1) fc None m' (seg_rom psegsS)
    /\ munch [(vA + 16, vA + 24); (vA + 168, vA + 176); (D, D + cap); (sp - 80, sp)] m m' /\ wmono psegsS m m' /\ mem_inv psegsS m'
    /\ VAT psegsS m' vA vf /\ u8ro psegsS m' (mv_prog v) payload /\ stk psegsS m' lo sp
    /\ rw_cells psegsS m' D [CB (length staged) staged; CB (Z.to_nat cap - length staged) junk'].

Lemma P_dsl_stage_specW : forall (sp vA D : Z) (v : vmc) (payload : list byte) (cap kind lo : Z) (junk hsrc : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsS m vA v -> u8ro psegsS m (mv_prog v) payload -> mem_inv psegsS m -> u8_pre vA v payload ->
  0 <= kind < 2^31 -> 1 <= cap <= 65535 ->
  rw_cells psegsS m D [CB (Z.to_nat cap) junk] -> 0 < D -> D + cap < 2^64 ->
  (D + cap <= vA \/ vA + VSIZE <= D) -> (D + cap <= lo \/ sp <= D) -> (D + cap <= mv_prog v \/ mv_prog v + mv_prog_len v <= D) ->
  (forall k p n, hget_res (set_pc v (u8_pc v)) payload kind = Some (k, p, n) -> p <> 0 ->
     bytes_at psegsS m p hsrc /\ Z.of_nat (length hsrc) = n
     /\ (p + n <= D \/ D + cap <= p) /\ (p + n <= vA \/ vA + VSIZE <= p) /\ (p + n <= lo \/ sp <= p)) ->
  stk psegsS m lo sp -> lo + STAGE_DEPTHP <= sp -> AddrPS.img_hi <= lo -> sp mod 8 = 0 ->
  sp <= vA -> mv_prog v + mv_prog_len v <= lo ->
  evt psegsS (P_stage_postW x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc sp vA D v payload cap lo m
               (fst (stage_res v payload cap kind hsrc)) (snd (stage_res v payload cap kind hsrc)))
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 D) (Z_to_bv 64 cap) (Z_to_bv 64 kind) x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_STAGE_BYTES) fc None m (seg_rom psegsS)).
Proof.
  intros. eapply evt_mono; [eapply P_dsl_stage_spec; eassumption|].
  intros ms' PO. unfold P_stage_post, P_stageW in PO. exact PO.
Qed.
