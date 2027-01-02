(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Stdio_pure.           
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_u16_u64.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_V4_SUB14_walk S_V2_SUB0_walk.   
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
Definition S_FMT_OBJ_SHORT : Z := AddrPS.a_target_run_18.    
Definition S_FMT_OBJ_RANGE : Z := AddrPS.a_target_run_26.    
Definition S_FMT_OBJ_UNSUP : Z := AddrPS.a_target_run_27.    
Definition S_FMT_OBJ_DEAD : Z := AddrPS.a_target_run_34.     
Definition S_FMT_OBJ_KIND : Z := AddrPS.a_target_run_35.     
Definition S_FMT_OBJ : Z := AddrPS.a_target_run_36.          
Definition S_OBJ_SHORT_RA : Z := (addr! (AddrPS.f_target_run + 0x6a4)).    
Definition S_OBJ_U64_RA : Z := (addr! (AddrPS.f_target_run + 0x980)).      
Definition S_OBJ_KIND_RA : Z := (addr! (AddrPS.f_target_run + 0xc08)).     
Definition S_OBJ_UNSUP_RA : Z := (addr! (AddrPS.f_target_run + 0x9ec)).    
Definition S_OBJ_END : Z := (addr! (AddrPS.f_target_run + 0xcbc)).         
Definition S_OBJ_SER_RA : Z := (addr! (AddrPS.f_target_run + 0x9d0)).      

 
Definition u64_atS (payload : list byte) (pc : Z) : Z := u32_at payload pc + 4294967296 * u32_at payload (pc + 4).
Lemma u64_atS_range : forall payload pc, 0 <= u64_atS payload pc < 2^64.
Proof. intros payload pc. unfold u64_atS. pose proof (u32_at_range payload pc). pose proof (u32_at_range payload (pc + 4)). lia. Qed.
Lemma u16_fun_inS : forall fe payload pc, 0 <= pc -> pc + 2 <= fe -> u16_fun fe payload pc = (zbyte_at payload pc + 256 * zbyte_at payload (pc + 1), pc + 2).
Proof.
  intros fe payload pc H0 H. unfold u16_fun, obyte.
  replace (pc <? fe) with true by (symmetry; apply Z.ltb_lt; lia). cbn [fst snd].
  replace (pc + 1 <? fe) with true by (symmetry; apply Z.ltb_lt; lia). cbn [fst snd]. f_equal. lia.
Qed.
Lemma u64_fun_inS : forall fe payload pc, 0 <= pc -> pc + 8 <= fe -> u64_fun fe payload pc = (u64_atS payload pc, pc + 8).
Proof.
  intros fe payload pc H0 H. unfold u64_fun. rewrite !u16_fun_inS by lia. cbn [fst snd].
  rewrite ?u16_fun_inS by lia. cbn [fst snd]. rewrite ?u16_fun_inS by lia. cbn [fst snd]. rewrite ?u16_fun_inS by lia. cbn [fst snd].
  unfold u64_atS, u32_at. f_equal; [| lia].
  replace (pc + 2 + 1) with (pc + 3) by lia. replace (pc + 2 + 2) with (pc + 4) by lia. replace (pc + 2 + 2 + 1) with (pc + 5) by lia.
  replace (pc + 4 + 1) with (pc + 5) by lia. replace (pc + 4 + 2) with (pc + 6) by lia. replace (pc + 4 + 3) with (pc + 7) by lia.
  replace (pc + 2 + 2 + 2) with (pc + 6) by lia. replace (pc + 6 + 1) with (pc + 7) by lia. lia.
Qed.
Lemma lor_pow2S : forall k x y, 0 <= k -> 0 <= x < 2^k -> 0 <= y -> Z.lor (y * 2^k) x = x + y * 2^k.
Proof.
  intros k x y Hk Hx Hy.
  assert (L : Z.land (y * 2^k) x = 0).
  { apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0.
    destruct (Z_lt_dec n k).
    - rewrite Z.mul_pow2_bits_low by lia. reflexivity.
    - assert (T : Z.testbit x n = false).
      { apply Z.testbit_false; [lia|]. rewrite Z.div_small; [reflexivity|]. split; [lia|].
        apply Z.lt_le_trans with (2^k); [lia|]. apply Z.pow_le_mono_r; lia. }
      rewrite T. apply Bool.andb_false_r. }
  rewrite <- Z.lxor_lor by exact L. rewrite <- Z.add_nocarry_lxor by exact L. lia.
Qed.
Definition obj_mismS (sn want_n h' want_h : Z) : Z := Z.lor (Z.lxor sn want_n) (Z.lxor h' want_h).
Lemma obj_mismS_zero : forall sn want_n h' want_h, 0 <= sn -> 0 <= want_n -> 0 <= h' -> 0 <= want_h ->
  (obj_mismS sn want_n h' want_h =? 0) = ((want_n =? sn) && (want_h =? h')).
Proof.
  intros sn want_n h' want_h H1 H2 H3 H4. unfold obj_mismS.
  pose proof (proj2 (Z.lxor_nonneg sn want_n) ltac:(lia)) as L1. pose proof (proj2 (Z.lxor_nonneg h' want_h) ltac:(lia)) as L2.
  pose proof (Z.lor_nonneg (Z.lxor sn want_n) (Z.lxor h' want_h)) as L3.
  destruct (Z.eqb_spec want_n sn) as [E1|N1]; destruct (Z.eqb_spec want_h h') as [E2|N2]; cbn [andb].
  - subst. rewrite !Z.lxor_nilpotent. reflexivity.
  - apply Z.eqb_neq. intros X. apply Z.lor_eq_0_iff in X. destruct X as [_ X]. apply Z.lxor_eq in X. lia.
  - apply Z.eqb_neq. intros X. apply Z.lor_eq_0_iff in X. destruct X as [X _]. apply Z.lxor_eq in X. lia.
  - apply Z.eqb_neq. intros X. apply Z.lor_eq_0_iff in X. destruct X as [X _]. apply Z.lxor_eq in X. lia.
Qed.
Lemma obj_mismS_range : forall sn want_n h' want_h, 0 <= sn < 2^64 -> 0 <= want_n < 2^64 -> 0 <= h' < 2^64 -> 0 <= want_h < 2^64 ->
  0 <= obj_mismS sn want_n h' want_h < 2^64.
Proof.
  intros sn want_n h' want_h H1 H2 H3 H4. unfold obj_mismS.
  apply lor_lt_pow2; apply PropExec.Z_lxor_range; lia.
Qed.
Lemma obj_want_nS : forall b0 b1 b2 b3, 0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
  Z.lor (Z.lor (256 * b1) b0) (Z.land (Z.shiftl (Z.lor (256 * b3) b2) 16) 18446744073709551615) = b0 + 256 * b1 + 65536 * (b2 + 256 * b3).
Proof.
  intros b0 b1 b2 b3 B0 B1 B2 B3.
  rewrite (Z.mul_comm 256 b1), (Z.mul_comm 256 b3). change 256 with (2^8).
  rewrite !(lor_pow2S 8) by lia.
  rewrite land_ones64, Z.shiftl_mul_pow2, Z.mod_small by lia.
  rewrite Z.lor_comm. rewrite (lor_pow2S 16) by lia. lia.
Qed.

Local Ltac unf := unfold slregs, S_FNV_PRIME, S_FNV_BASIS, S_VH_OFF, S_VH_END, S_JOIN, S_DSL_VNOTE, S_DSL_SERIALIZE, S_DSL_U64, S_V_OBJ, S_T_FAIL,
                         S_FMT_OBJ_SHORT, S_FMT_OBJ_RANGE, S_FMT_OBJ_UNSUP, S_FMT_OBJ_DEAD, S_FMT_OBJ_KIND, S_FMT_OBJ, S_STR_EMPTY, S_STR_TRUNC,
                         S_STR_PASS, S_STR_FAIL, S_OBJ_SHORT_RA, S_OBJ_U64_RA, S_OBJ_KIND_RA, S_OBJ_UNSUP_RA, S_OBJ_END, S_OBJ_SER_RA in *.

 
Lemma junk4_C4S : forall bs : list byte, length bs = 4%nat -> cells_bytes [C4 (Z_to_bv 64 (zjunk bs))] = bs.
Proof.
  intros bs L. cbn [cells_bytes cbytes app]. unfold le4. rewrite app_nil_r.
  pose proof (bytes_le_to_Z_nonneg bs) as N0.
  assert (R : 0 <= zjunk bs < 2^32).
  { unfold zjunk. rewrite bytes_le_to_Z_le_val in *. pose proof (le_val_range (map bv_unsigned bs) (bytes_ok_map bs)) as R.
    rewrite length_map, L in R. cbn in R. lia. }
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite Z.mod_small by lia. unfold zjunk. rewrite <- L. apply Z_to_le_bytes_to_Z.
Qed.

Lemma line_recast_serS : forall m A (line : list byte), rw_cells psegsS m A [CB 240 line] ->
  rw_cells psegsS m A (ser_cells (zjunk (firstn 8 line)) (zjunk (firstn 8 (skipn 8 line))) (zjunk (firstn 4 (skipn 16 line))) (skipn 20 line)).
Proof.
  intros m A line H.
  assert (L : length line = 240%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  unfold ser_cells. eapply rw_cells_recast; [exact H| | | reflexivity].
  - cbn. rewrite length_skipn. lia.
  - change (cells_bytes [C8 (Z_to_bv 64 (zjunk (firstn 8 line))); C8 (Z_to_bv 64 (zjunk (firstn 8 (skipn 8 line)))); C4 (Z_to_bv 64 (zjunk (firstn 4 (skipn 16 line)))); CB 220 (skipn 20 line)])
      with (cells_bytes [C8 (Z_to_bv 64 (zjunk (firstn 8 line)))] ++ cells_bytes [C8 (Z_to_bv 64 (zjunk (firstn 8 (skipn 8 line))))] ++ cells_bytes [C4 (Z_to_bv 64 (zjunk (firstn 4 (skipn 16 line))))] ++ (skipn 20 line ++ [])).
    rewrite !junk8_C8, junk4_C4S by (rewrite ?length_firstn, ?length_skipn; lia). cbn [cells_bytes cbytes app]. rewrite !app_nil_r.
    assert (E : forall l : list byte, firstn 8 l ++ (firstn 8 (skipn 8 l) ++ (firstn 4 (skipn 16 l) ++ skipn 20 l)) = l).
    { intros l. replace (skipn 20 l) with (skipn 4 (skipn 16 l)) by (rewrite skipn_skipn; reflexivity).
      rewrite (firstn_skipn 4 (skipn 16 l)).
      replace (skipn 16 l) with (skipn 8 (skipn 8 l)) by (rewrite skipn_skipn; reflexivity).
      rewrite (firstn_skipn 8 (skipn 8 l)). apply firstn_skipn. }
    rewrite <- ?app_assoc. first [apply E| symmetry; apply E].
Qed.

 
Definition obj_scr (z0 z8 : Z) (scr : list byte) (z48 z56 z64 : Z) : list cell :=
  [C8 (Z_to_bv 64 z0); C8 (Z_to_bv 64 z8); CB 32 scr; C8 (Z_to_bv 64 z48); C8 (Z_to_bv 64 z56); C8 (Z_to_bv 64 z64)].

 
Lemma tr_S6a : forall (Q : machine_state -> Prop) (SPF lo : Z) (v : vmc) (payload : list byte) (line : list byte)
    (z0 z8 z48 z56 z64 : Z) (scr : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x12 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= lo -> lo + 32 <= SPF -> SPF + S_TR_FRAME <= 2^64 -> VAT psegsS m (SPF + 480) v -> vmc_wf v -> mem_inv psegsS m ->
  u8ro psegsS m (mv_prog v) payload -> opnd_pre (SPF + 480) v payload -> mv_prog v + mv_prog_len v <= lo -> stk psegsS m lo SPF ->
  rw_cells psegsS m (SPF + 240) [CB 240 line] -> rw_cells psegsS m SPF (obj_scr z0 z8 scr z48 z56 z64) ->
  let slot := zbyte_at payload (mv_pc v) in let kind := zbyte_at payload (mv_pc v + 1) in
  let want_h := u64_atS payload (mv_pc v + 6) in
  let b0 := zbyte_at payload (mv_pc v + 2) in let b1 := zbyte_at payload (mv_pc v + 3) in let b2 := zbyte_at payload (mv_pc v + 4) in let b3 := zbyte_at payload (mv_pc v + 5) in
   
  (mv_frame_end v - mv_pc v < 14 ->
     evt psegsS Q (MS (slregs SPF (Z_to_bv 64 S_OBJ_SHORT_RA) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (SPF + 480)) (Z_to_bv 64 S_FMT_OBJ_SHORT) (Z_to_bv 64 (mv_frame_end v - mv_pc v))
                          (Z_to_bv 64 (mv_pc v)) (Z_to_bv 64 (mv_pc v - 1)) (Z_to_bv 64 13) x16 x17 x20 x25 x26 x28 x29 x30 x31) F (Z_to_bv 64 S_DSL_VNOTE) fc None m (seg_rom psegsS))) ->
   
  (forall (m' : word -> option byte) (fmt ra : Z) (y13 y14 y26 : word) (kd p n : Z), 14 <= mv_frame_end v - mv_pc v ->
     (16 <= slot /\ fmt = S_FMT_OBJ_RANGE /\ ra = S_T_FAIL
      \/ slot < 16 /\ nth_error (mv_h v) (Z.to_nat slot) = Some (kd, p, n) /\ kd = 0 /\ fmt = S_FMT_OBJ_DEAD /\ ra = S_T_FAIL
      \/ slot < 16 /\ nth_error (mv_h v) (Z.to_nat slot) = Some (kd, p, n) /\ kd <> 0 /\ kd <> kind /\ fmt = S_FMT_OBJ_KIND /\ ra = S_OBJ_KIND_RA
         /\ y13 = Z_to_bv 64 kind /\ y14 = Z_to_bv 64 kd) ->
     VAT psegsS m' (SPF + 480) (set_pc v (mv_pc v + 14)) -> u8ro psegsS m' (mv_prog v) payload ->
     rw_cells psegsS m' (SPF + 240) [CB 240 line] -> rw_cells psegsS m' SPF (obj_scr z0 z8 scr b2 (256 * b1) b0) ->
     munch [(SPF + 480 + 16, SPF + 480 + 24); (SPF - 32, SPF); (SPF + 48, SPF + 72)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> stk psegsS m' lo SPF ->
     evt psegsS Q (MS (slregs SPF (Z_to_bv 64 ra) x3 x4 x5 x6 x7 (Z_to_bv 64 (256 * b3)) (Z_to_bv 64 (SPF + 480)) (Z_to_bv 64 fmt) (Z_to_bv 64 slot) y13 y14
                         (Z_to_bv 64 13) x16 x17 (Z_to_bv 64 slot) (Z_to_bv 64 kind) y26 x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DSL_VNOTE) fc None m' (seg_rom psegsS))) ->
   
  (forall (m' : word -> option byte) (p n : Z), 14 <= mv_frame_end v - mv_pc v -> slot < 16 -> nth_error (mv_h v) (Z.to_nat slot) = Some (kind, p, n) -> kind <> 0 ->
     VAT psegsS m' (SPF + 480) (set_pc v (mv_pc v + 14)) -> u8ro psegsS m' (mv_prog v) payload ->
     rw_cells psegsS m' (SPF + 240) (ser_cells S_FNV_BASIS 0 0 (skipn 20 line)) -> rw_cells psegsS m' SPF (obj_scr z0 z8 scr b2 (256 * b1) b0) ->
     munch [(SPF + 480 + 16, SPF + 480 + 24); (SPF - 32, SPF); (SPF + 48, SPF + 72); (SPF + 240, SPF + 260)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> stk psegsS m' lo SPF ->
     evt psegsS Q (MS (slregs SPF (Z_to_bv 64 S_OBJ_SER_RA) x3 x4 x5 x6 x7 (Z_to_bv 64 (256 * b3)) (Z_to_bv 64 kind) (Z_to_bv 64 p) (Z_to_bv 64 n) (Z_to_bv 64 (SPF + 240)) (Z_to_bv 64 kind)
                         (Z_to_bv 64 13) x16 x17 (Z_to_bv 64 slot) (Z_to_bv 64 kind) (Z_to_bv 64 want_h) x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DSL_SERIALIZE) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (mv_prog v)) (Z_to_bv 64 (mv_frame_end v)) x12 (Z_to_bv 64 (mv_pc v)) (Z_to_bv 64 (mv_pc v - 1))
                       x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_V_OBJ) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros LO0 LO SPB V WF MI PB PRE PLO ST HL SCR. cbv zeta. intros K1 K2 K5. unfold S_TR_FRAME in SPB. unfold obj_scr in SCR. unf.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R5. pose proof (wf_h_len v WF) as HLEN. pose proof (wf_h v WF) as HWF.
  unfold zu64 in R1, R2, R5. unfold NHANDLES in HLEN.
  pose proof PRE as (_ & _ & _ & PL & LE & FE & _).
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(SPF + 480 + 16, SPF + 480 + 24); (SPF - 32, SPF); (SPF + 48, SPF + 72)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. zstep. zstep.
  destruct (Z.lt_ge_cases (mv_frame_end v - mv_pc v) 14) as [LT|GE].
  { br_f Br. clear Br.   zstep. zstep. zstep. zstep. zstep. apply (K1 LT). }
  br_t Br. clear Br.
  vat_open V.
   
  zstep. br_f Br. clear Br. zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (c0 & NB0 & ZB0).
  pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v) c0 (wa (mv_prog v + mv_pc v)) PB NB0 ltac:(lia) eq_refl) as RD0.
  pose proof (zbyte_at_range payload (mv_pc v)) as BR0.
  zstep. cbn beta. rewrite <- ZB0. replace (mv_pc v - 1 + 2) with (mv_pc v + 1) in V |- * by lia. zstep. zstep. br_t Br. clear Br.
   
  zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (c1 & NB1 & ZB1).
  pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v + 1) c1 (wa (mv_prog v + (mv_pc v + 1))) PB NB1 ltac:(lia) eq_refl) as RD1.
  pose proof (zbyte_at_range payload (mv_pc v + 1)) as BR1.
  zstep. cbn beta. rewrite <- ZB1. replace (mv_pc v + 1 + 1) with (mv_pc v + 2) in V |- * by lia. zstep. br_f Br. clear Br.
   
  zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v + 2) ltac:(lia) ltac:(lia)) as (c2 & NB2 & ZB2).
  pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v + 2) c2 (wa (mv_prog v + (mv_pc v + 2))) PB NB2 ltac:(lia) eq_refl) as RD2.
  pose proof (zbyte_at_range payload (mv_pc v + 2)) as BR2.
  zstep. cbn beta. rewrite <- ZB2. replace (mv_pc v + 2 + 1) with (mv_pc v + 3) in V |- * by lia. zstep. zstep. br_f Br. clear Br.
   
  zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v + 3) ltac:(lia) ltac:(lia)) as (c3 & NB3 & ZB3).
  pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v + 3) c3 (wa (mv_prog v + (mv_pc v + 3))) PB NB3 ltac:(lia) eq_refl) as RD3.
  pose proof (zbyte_at_range payload (mv_pc v + 3)) as BR3.
  zstep. cbn beta. rewrite <- ZB3. replace (mv_pc v + 3 + 1) with (mv_pc v + 4) in V |- * by lia. zstep. zstep. zstep. br_f Br. clear Br.
   
  zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v + 4) ltac:(lia) ltac:(lia)) as (c4 & NB4 & ZB4).
  pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v + 4) c4 (wa (mv_prog v + (mv_pc v + 4))) PB NB4 ltac:(lia) eq_refl) as RD4.
  pose proof (zbyte_at_range payload (mv_pc v + 4)) as BR4.
  zstep. cbn beta. rewrite <- ZB4. replace (mv_pc v + 4 + 1) with (mv_pc v + 5) in V |- * by lia. zstep. zstep. br_f Br. clear Br.
   
  zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v + 5) ltac:(lia) ltac:(lia)) as (c5 & NB5 & ZB5).
  pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v + 5) c5 (wa (mv_prog v + (mv_pc v + 5))) PB NB5 ltac:(lia) eq_refl) as RD5.
  pose proof (zbyte_at_range payload (mv_pc v + 5)) as BR5.
  zstep. cbn beta. rewrite <- ZB5. replace (mv_pc v + 5 + 1) with (mv_pc v + 6) in V |- * by lia. zstep.
  rewrite !Z.shiftl_mul_pow2 in * by lia. change (2 ^ 8) with 256 in *.
  rewrite ?(Z.mul_comm (zbyte_at payload (mv_pc v + 3)) 256), ?(Z.mul_comm (zbyte_at payload (mv_pc v + 5)) 256) in *.
   
  zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegsS mx (SPF + 480) (set_pc v (mv_pc v + 6))) by (unfold set_pc; vat_close; exact V) end. clear V.
  eapply evt_cut; [eapply (P_dsl_u64_spec SPF (SPF + 480) (set_pc v (mv_pc v + 6)) payload lo);
    [exact V1| exact PB| exact MI| apply opnd_pre_pc; [exact PRE| cbn; lia]| exact ST| lia| lia| cbn; lia]|].
  cbv beta. intros ms1 (y1 & y11 & y12 & y13 & y14 & m' & -> & MU' & WM' & MI' & V' & PB' & ST').
  rewrite (ret_pc_even (addr! (AddrPS.f_target_run + 0x980))) by (cbn; lia). cbn [mv_frame_end mv_pc set_pc].
  change (VAT psegsS m' (SPF + 480) (set_pc v (snd (u64_fun (mv_frame_end v) payload (mv_pc v + 6))))) in V'.
  rewrite (u64_fun_inS (mv_frame_end v) payload (mv_pc v + 6)) in V' |- * by lia. cbn [fst snd] in V' |- *.
  replace (mv_pc v + 6 + 8) with (mv_pc v + 14) in V' by lia.
  pose proof (u64_atS_range payload (mv_pc v + 6)) as WHR.
  assert (MU2 : munch [(SPF + 480 + 16, SPF + 480 + 24); (SPF - 32, SPF); (SPF + 48, SPF + 72)] m m').
  { eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MU']. unfold sub_fp. cbn. intros x Hx. tauto. }
  assert (WM2 : wmono psegsS m m') by (eapply wmono_trans; [exact WM| exact WM']).
  assert (HL2 : rw_cells psegsS m' (SPF + 240) [CB 240 line]) by (eapply rw_cells_transport; [exact HL| exact MU'| exact WM'| cbn; lia]).
  match type of SCR with rw_cells _ ?mx SPF ?cs =>
    assert (SCR2 : rw_cells psegsS m' SPF cs) by (eapply rw_cells_transport; [exact SCR| exact MU'| exact WM'| cbn; lia]) end.
  clear MU WM MI HL SCR MU'. rename MI' into MI. rename WM' into WMx.
   
  zstep.
  destruct (Z.lt_ge_cases (zbyte_at payload (mv_pc v)) 16) as [SL|SG].
  2:{ br_f Br. clear Br.   zstep. zstep. zstep. zstep. zstep. zstep.
      eapply (K2 m' _ _ y13 y14 x26 0 0 0); [lia| left; unf; repeat split; lia| exact V'| exact PB'| exact HL2| exact SCR2| exact MU2| exact WM2| exact MI| exact ST']. }
  br_t Br. clear Br.
   
  destruct (nth_error (mv_h v) (Z.to_nat (zbyte_at payload (mv_pc v)))) as [[[kd p] n]|] eqn:NTH.
  2:{ exfalso. apply nth_error_None in NTH. lia. }
  pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
  pose proof V' as V2.
  apply (proj1 (VAT_hsplit psegsS _ (SPF + 480) (set_pc v (mv_pc v + 14)) HLEN)) in V2. destruct V2 as (VLO & VH & VHI). cbn [mv_h set_pc] in VH.
  destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
  apply (proj1 (hcells_split3 psegsS _ (SPF + 480 + 192) pre (kd, p, n) post)) in VH. destruct VH as (VH1 & VE & VH2).
  rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE.
  zstep. zstep. zstep. zstep. zstep.
  match goal with |- context [Z_to_bv 64 (SPF + 672 + ?e)] =>
    replace (SPF + 672 + e) with (SPF + 672 + 24 * zbyte_at payload (mv_pc v))
      by (rewrite ?land_ones64, ?Z.shiftl_mul_pow2, ?Z.mod_small by lia; change (2^5) with 32; change (2^3) with 8; rewrite ?Z.mod_small by lia; lia) end.
  replace (SPF + 480 + 192 + 24 * zbyte_at payload (mv_pc v)) with (SPF + 672 + 24 * zbyte_at payload (mv_pc v)) in VE by lia.
  remember (SPF + 672 + 24 * zbyte_at payload (mv_pc v)) as hA eqn:EhA.
  zstep. rewrite (sx32_small kd) by lia.
   
  zstep.
  destruct (Z.eq_dec kd 0) as [KD0|KDN].
  { br_t Br. clear Br. subst kd.   zstep. zstep. zstep. zstep. zstep.
    eapply (K2 m' _ _ y13 (Z_to_bv 64 0) _ 0 p n); [lia| right; left; unf; repeat split; first [lia| exact NTH]| exact V'| exact PB'| exact HL2| exact SCR2| exact MU2| exact WM2| exact MI| exact ST']. }
  br_f Br. clear Br.
   
  zstep.
  destruct (Z.eq_dec kd (zbyte_at payload (mv_pc v + 1))) as [KE|KNE].
  2:{ br_t Br. clear Br.   zstep. zstep. zstep. zstep. zstep. zstep.
      eapply (K2 m' _ _ _ _ _ kd p n); [lia| right; right; unf; repeat split; first [lia| exact NTH| reflexivity]| exact V'| exact PB'| exact HL2| exact SCR2| exact MU2| exact WM2| exact MI| exact ST']. }
  br_f Br. clear Br. subst kd.
   
  pose proof (conj PB' I) as PBsave. pose proof (munch_refl [(SPF + 240, SPF + 260)] m') as MUs. pose proof (wmono_refl psegsS m') as WMs.
  assert (MU3 : munch [(SPF + 480 + 16, SPF + 480 + 24); (SPF - 32, SPF); (SPF + 48, SPF + 72); (SPF + 240, SPF + 260)] m m').
  { eapply munch_weaken; [| exact MU2]. unfold sub_fp. cbn. intros x Hx. tauto. }
  clear MU2.
  zstep. zstep.
  apply line_recast_serS in HL2. unfold ser_cells in HL2.
  zstep. zstep. zstep. zstep. zstep. zstep.
  destruct PBsave as [PB'' _].
  eapply (K5 _ p n); [lia| lia| first [exact NTH| reflexivity]| lia| | | | | exact MU3| first [exact WM2| eapply wmono_trans; [exact WM2| exact WMs]]| exact MI| exact ST'].
  - first [exact V'| unfold VAT in V' |- *; eapply rw_cells_transport; [exact V'| exact MUs| exact WMs| rewrite vcells_size; cbn; lia]].
  - first [exact PB''| eapply (u8ro_transport psegsS _ m'); [exact PB''| exact MUs| cbn; lia]].
  - unfold ser_cells. exact HL2.
  - first [exact SCR2| eapply rw_cells_transport; [exact SCR2| exact MUs| exact WMs| cbn; lia]].
Qed.

 
Lemma tr_O_stubS : forall (Q : machine_state -> Prop) (a : Z) (R : bvmap 5 word) (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  In a [S_OBJ_KIND_RA; S_OBJ_UNSUP_RA] ->
  evt psegsS Q (MS R F (Z_to_bv 64 S_T_FAIL) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS R F (Z_to_bv 64 a) fc None m (seg_rom psegsS)).
Proof.
  intros Q a R F fc m HIN K. unf.
  destruct HIN as [<-|[<-|[]]]; (zstep; exact K).
Qed.

 
Lemma tr_S6e : forall (Q : machine_state -> Prop) (SPF mism : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word),
  0 <= mism < 2^64 ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 (Z_to_bv 64 mism) x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                 F (Z_to_bv 64 (if mism =? 0 then S_JOIN else S_T_FAIL)) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 (Z_to_bv 64 mism) x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_OBJ_END) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros MR K. unf.
  zstep. destruct (Z.eqb_spec mism 0) as [E|NE].
  - br_f Br. clear Br. zstep. exact K.
  - br_t Br. clear Br. exact K.
Qed.



Lemma tr_S6b : forall (Q : machine_state -> Prop) (SPF r h n t slot kind want_h b0 b1 b2 b3 : Z) (rest : list byte)
    (z0 z8 : Z) (scr : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SPF -> SPF + S_TR_FRAME <= 2^64 -> mem_inv psegsS m -> 0 <= r < 2^64 ->
  (r = 0 -> rw_cells psegsS m (SPF + 240) (ser_cells h n t rest) /\ 0 <= h < 2^64 /\ 0 <= n < 2^64 /\ (t = 0 \/ t = 1)) ->
  (r = 0 -> rw_cells psegsS m SPF (obj_scr z0 z8 scr b2 (256 * b1) b0)) ->
  0 <= slot < 256 -> 0 <= kind < 256 -> 0 <= want_h < 2^64 -> 0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
  let want_n := b0 + 256 * b1 + 65536 * (b2 + 256 * b3) in let h' := ser_hS h t in let mism := obj_mismS n want_n h' want_h in
   
  (r <> 0 ->
     evt psegsS Q (MS (slregs SPF (Z_to_bv 64 S_OBJ_UNSUP_RA) x3 x4 x5 x6 x7 (Z_to_bv 64 (256 * b3)) (Z_to_bv 64 (SPF + 480)) (Z_to_bv 64 S_FMT_OBJ_UNSUP)
                         (Z_to_bv 64 slot) (Z_to_bv 64 kind) x14 x15 x16 x17 (Z_to_bv 64 slot) (Z_to_bv 64 kind) (Z_to_bv 64 want_h) x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DSL_VNOTE) fc None m (seg_rom psegsS))) ->
   
  (forall m', r = 0 ->
     rw_cells psegsS m' SPF (obj_scr (sfx_strS (negb (t =? 0))) (pf_strS (mism =? 0)) scr b2 (256 * b1) b0) ->
     rw_cells psegsS m' (SPF + 240) (ser_cells h' n t rest) ->
     munch [(SPF, SPF + 16); (SPF + 240, SPF + 248)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (slregs SPF (Z_to_bv 64 S_OBJ_END) x3 x4 x5 x6 x7 (Z_to_bv 64 mism) (Z_to_bv 64 (SPF + 480)) (Z_to_bv 64 S_FMT_OBJ)
                         (Z_to_bv 64 slot) (Z_to_bv 64 kind) (Z_to_bv 64 want_n) (Z_to_bv 64 want_h) (Z_to_bv 64 n) (Z_to_bv 64 h')
                         (Z_to_bv 64 slot) (Z_to_bv 64 kind) (Z_to_bv 64 want_h) x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DSL_VNOTE) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 (Z_to_bv 64 (256 * b3)) (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 slot) (Z_to_bv 64 kind) (Z_to_bv 64 want_h) x28 x29 x30 x31)
                  F (Z_to_bv 64 S_OBJ_SER_RA) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB MI RR PSC SCR SR KR WR B0 B1 B2 B3. cbv zeta. intros K1 K2. unfold S_TR_FRAME in SPB.
  unfold obj_scr in SCR. unf.
   
  zstep.
  destruct (Z.eq_dec r 0) as [R0|RN].
  2:{ br_f Br. clear Br.   zstep. zstep. zstep. zstep. zstep. zstep. apply (K1 RN). }
  br_t Br. clear Br. subst r.
  destruct (PSC eq_refl) as (HS & HR & NR & TR). clear PSC. unfold ser_cells in HS. specialize (SCR eq_refl).
  pose proof (munch_refl [(SPF, SPF + 16); (SPF + 240, SPF + 248)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. rewrite (sx32_small t) by lia. zstep. zstep. zstep. zstep. zstep.
  replace (Z.b2z (0 <? t)) with t in * by (destruct TR as [-> | ->]; reflexivity).
  replace (Z.land (Z.lxor h t * 1099511628211) 18446744073709551615) with (ser_hS h t) in * by (unfold ser_hS, S_FNV_PRIME; rewrite land_ones64; reflexivity).
  replace (Z_to_bv 64 (Z.lxor h t * 1099511628211) : word) with (Z_to_bv 64 (ser_hS h t) : word) in * by (unfold ser_hS, S_FNV_PRIME; apply Z_to_bv_mod64).
  assert (HR' : 0 <= ser_hS h t < 2^64) by (unfold ser_hS; apply Z.mod_pos_bound; lia).
  set (h' := ser_hS h t) in *.
  zstep.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
  assert (JOIN : forall (sfx : Z) (y10 : word), sfx = sfx_strS (negb (t =? 0)) ->
    evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 (Z_to_bv 64 (256 * b3)) y10 (Z_to_bv 64 (Z.lxor h t)) (Z_to_bv 64 sfx) x13 x14 x15 x16 (Z_to_bv 64 h')
                       (Z_to_bv 64 slot) (Z_to_bv 64 kind) (Z_to_bv 64 want_h) x28 x29 x30 x31)
                    F (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0xc54))) fc None mx (seg_rom psegsS))) end.
  2:{ destruct (Z.eq_dec t 0) as [T0|T1].
      - br_t Br. clear Br. zstep. zstep. eapply (JOIN S_STR_EMPTY); subst t; reflexivity.
      - br_f Br. clear Br. zstep. zstep. zstep. eapply (JOIN S_STR_TRUNC). unfold sfx_strS. replace (t =? 0) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. }
  intros sfx y10 ESFX. unf.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (obj_want_nS b0 b1 b2 b3) in * by lia.
  set (want_n := b0 + 256 * b1 + 65536 * (b2 + 256 * b3)) in *.
  assert (WNR : 0 <= want_n < 2^32) by (subst want_n; lia).
  change (Z.lor (Z.lxor n want_n) (Z.lxor h' want_h)) with (obj_mismS n want_n h' want_h) in *.
  pose proof (obj_mismS_range n want_n h' want_h ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as MMR.
  set (mism := obj_mismS n want_n h' want_h) in *.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
  assert (JOIN2 : forall (z10 z11 : word),
    evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 (Z_to_bv 64 mism) z10 z11 (Z_to_bv 64 sfx) x13 (Z_to_bv 64 want_n) (Z_to_bv 64 (pf_strS (mism =? 0)))
                       (Z_to_bv 64 n) (Z_to_bv 64 h') (Z_to_bv 64 slot) (Z_to_bv 64 kind) (Z_to_bv 64 want_h) x28 x29 x30 x31)
                    F (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0xc98))) fc None mx (seg_rom psegsS))) end.
  2:{ zstep. destruct (Z.eq_dec mism 0) as [M0|M1].
      - br_f Br. clear Br. zstep. zstep. zstep. rewrite M0 in JOIN2 |- *. cbn [Z.eqb pf_strS] in JOIN2. unf. apply JOIN2.
      - br_t Br. clear Br. zstep. zstep. replace (mism =? 0) with false in JOIN2 by (symmetry; apply Z.eqb_neq; exact M1). cbn [pf_strS] in JOIN2. unf. apply JOIN2. }
  intros z10 z11. unf.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  subst sfx. eapply (K2 _ eq_refl); [exact SCR| exact HS| exact MU| exact WM| exact MI].
Qed.
