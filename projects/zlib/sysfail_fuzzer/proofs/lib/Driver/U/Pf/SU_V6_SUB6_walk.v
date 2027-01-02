(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Stdio_pure.           
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg AllocationControlWalk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU.                
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 U_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_ser_callS.           
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_tr_V SU_V4_SUB14_walk.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
Definition SU_FMT_OBJ_SHORT : Z := AddrUS.a_target_run_18.    
Definition SU_FMT_OBJ_RANGE : Z := AddrUS.a_target_run_25.    
Definition SU_FMT_OBJ_UNSUP : Z := AddrUS.a_target_run_28.    
Definition SU_FMT_OBJ_DEAD : Z := AddrUS.a_target_run_34.     
Definition SU_FMT_OBJ_KIND : Z := AddrUS.a_target_run_35.     
Definition SU_FMT_OBJ : Z := AddrUS.a_target_run_36.          
Definition SU_OBJ_KIND_RA : Z := (addr! (AddrUS.f_target_run + 0x914)).     
Definition SU_OBJ_UNSUP_RA : Z := (addr! (AddrUS.f_target_run + 0x7f4)).    
Definition SU_OBJ_END : Z := (addr! (AddrUS.f_target_run + 0x9a4)).         

 
Lemma land_ones64O : forall x, Z.land x 18446744073709551615 = x mod 2^64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia. Qed.
Lemma lor_pow2O : forall k x y, 0 <= k -> 0 <= x < 2^k -> 0 <= y -> Z.lor (y * 2^k) x = x + y * 2^k.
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
 
Lemma obj_want_hO : forall lo hi, 0 <= lo < 2^32 -> 0 <= hi < 2^32 ->
  Z.lor (Z.land (Z.shiftl hi 32) 18446744073709551615) lo = lo + 4294967296 * hi.
Proof.
  intros lo hi Hlo Hhi. rewrite land_ones64O, Z.shiftl_mul_pow2 by lia. rewrite Z.mod_small by lia.
  rewrite (lor_pow2O 32 lo hi) by lia. lia.
Qed.
Definition obj_mismSU (sn want_n h' want_h : Z) : Z := Z.lor (Z.lxor sn want_n) (Z.lxor h' want_h).
Lemma obj_mismSU_zero : forall sn want_n h' want_h, 0 <= sn -> 0 <= want_n -> 0 <= h' -> 0 <= want_h ->
  (obj_mismSU sn want_n h' want_h =? 0) = ((want_n =? sn) && (want_h =? h')).
Proof.
  intros sn want_n h' want_h H1 H2 H3 H4. unfold obj_mismSU.
  pose proof (proj2 (Z.lxor_nonneg sn want_n) ltac:(lia)) as L1. pose proof (proj2 (Z.lxor_nonneg h' want_h) ltac:(lia)) as L2.
  pose proof (Z.lor_nonneg (Z.lxor sn want_n) (Z.lxor h' want_h)) as L3.
  destruct (Z.eqb_spec want_n sn) as [E1|N1]; destruct (Z.eqb_spec want_h h') as [E2|N2]; cbn [andb].
  - subst. rewrite !Z.lxor_nilpotent. reflexivity.
  - apply Z.eqb_neq. intros X. apply Z.lor_eq_0_iff in X. destruct X as [_ X]. apply Z.lxor_eq in X. lia.
  - apply Z.eqb_neq. intros X. apply Z.lor_eq_0_iff in X. destruct X as [X _]. apply Z.lxor_eq in X. lia.
  - apply Z.eqb_neq. intros X. apply Z.lor_eq_0_iff in X. destruct X as [X _]. apply Z.lxor_eq in X. lia.
Qed.
Lemma obj_mismSU_range : forall sn want_n h' want_h, 0 <= sn < 2^64 -> 0 <= want_n < 2^64 -> 0 <= h' < 2^64 -> 0 <= want_h < 2^64 ->
  0 <= obj_mismSU sn want_n h' want_h < 2^64.
Proof.
  intros sn want_n h' want_h H1 H2 H3 H4. unfold obj_mismSU.
  apply lor_lt_pow2; apply PropExec.Z_lxor_range; lia.
Qed.

Local Ltac unf := unfold slregsSU, SU_FNV_PRIME, SU_FNV_BASIS, SU_VH_OFF, SU_VH_END, SU_JOIN, SU_FAIL_TAIL, SU_DSL_VNOTE, SU_DSL_SERIALIZE, SU_V_OBJ,
                         SU_FMT_OBJ_SHORT, SU_FMT_OBJ_RANGE, SU_FMT_OBJ_UNSUP, SU_FMT_OBJ_DEAD, SU_FMT_OBJ_KIND, SU_FMT_OBJ,
                         SU_ser_callS.SU_STR_EMPTY, SU_ser_callS.SU_STR_TRUNC, SU_STR_PASS, SU_STR_FAIL, SU_R_SHORT,
                         SU_OBJ_KIND_RA, SU_OBJ_UNSUP_RA, SU_OBJ_END, ArmStmtSU.SU_SER_RA_OBJ in *.

 
Lemma junk4_C4O : forall bs : list byte, length bs = 4%nat -> cells_bytes [C4 (Z_to_bv 64 (zjunk bs))] = bs.
Proof.
  intros bs L. cbn [cells_bytes cbytes app]. unfold le4. rewrite app_nil_r.
  pose proof (bytes_le_to_Z_nonneg bs) as N0.
  assert (R : 0 <= zjunk bs < 2^32).
  { unfold zjunk. rewrite bytes_le_to_Z_le_val in *. pose proof (le_val_range (map bv_unsigned bs) (bytes_ok_map bs)) as R.
    rewrite length_map, L in R. cbn in R. lia. }
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite Z.mod_small by lia. unfold zjunk. rewrite <- L. apply Z_to_le_bytes_to_Z.
Qed.

Lemma line_recast_serSU : forall m A (line : list byte), rw_cells psegsUS m A [CB 240 line] ->
  rw_cells psegsUS m A (ser_cells (zjunk (firstn 8 line)) (zjunk (firstn 8 (skipn 8 line))) (zjunk (firstn 4 (skipn 16 line))) (skipn 20 line)).
Proof.
  intros m A line H.
  assert (L : length line = 240%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  unfold ser_cells. eapply rw_cells_recast; [exact H| | | reflexivity].
  - cbn. rewrite length_skipn. lia.
  - change (cells_bytes [C8 (Z_to_bv 64 (zjunk (firstn 8 line))); C8 (Z_to_bv 64 (zjunk (firstn 8 (skipn 8 line)))); C4 (Z_to_bv 64 (zjunk (firstn 4 (skipn 16 line)))); CB 220 (skipn 20 line)])
      with (cells_bytes [C8 (Z_to_bv 64 (zjunk (firstn 8 line)))] ++ cells_bytes [C8 (Z_to_bv 64 (zjunk (firstn 8 (skipn 8 line))))] ++ cells_bytes [C4 (Z_to_bv 64 (zjunk (firstn 4 (skipn 16 line))))] ++ (skipn 20 line ++ [])).
    rewrite !junk8_C8, junk4_C4O by (rewrite ?length_firstn, ?length_skipn; lia). cbn [cells_bytes cbytes app]. rewrite !app_nil_r.
    assert (E : forall l : list byte, firstn 8 l ++ (firstn 8 (skipn 8 l) ++ (firstn 4 (skipn 16 l) ++ skipn 20 l)) = l).
    { intros l. replace (skipn 20 l) with (skipn 4 (skipn 16 l)) by (rewrite skipn_skipn; reflexivity).
      rewrite (firstn_skipn 4 (skipn 16 l)).
      replace (skipn 16 l) with (skipn 8 (skipn 8 l)) by (rewrite skipn_skipn; reflexivity).
      rewrite (firstn_skipn 8 (skipn 8 l)). apply firstn_skipn. }
    rewrite <- ?app_assoc. first [apply E| symmetry; apply E].
Qed.



Definition obj_scrU (z0 z8 : Z) (scr : list byte) (z48 z56 : Z) : list cell :=
  [C8 (Z_to_bv 64 z0); C8 (Z_to_bv 64 z8); CB 32 scr; C8 (Z_to_bv 64 z48); C8 (Z_to_bv 64 z56)].

 
Lemma tr_S6aSU : forall (Q : machine_state -> Prop) (SPF rep lo : Z) (v : vmc) (payload : list byte) (line : list byte)
    (z0 z8 z48 z56 : Z) (scr : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= lo -> lo + 32 <= SPF -> SPF + SU_TR_FRAME <= 2^64 -> mv_prog v + mv_prog_len v <= lo ->
  rd_okSU SPF lo v payload m ->
  rw_cells psegsUS m (SPF + 192) [CB 240 line] -> rw_cells psegsUS m SPF (obj_scrU z0 z8 scr z48 z56) ->
  let slot := zbyte_at payload (mv_pc v) in let kind := zbyte_at payload (mv_pc v + 1) in
  let want_n := u32_at4SU payload (mv_pc v + 2) in
  let wlo := u32_at4SU payload (mv_pc v + 6) in let whi := u32_at4SU payload (mv_pc v + 10) in
   
  (mv_frame_end v - mv_pc v < 14 ->
     evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 SU_R_SHORT) x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 432)) (Z_to_bv 64 SU_FMT_OBJ_SHORT)
                          x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_DSL_VNOTE) fc None m (seg_rom psegsUS))) ->
   
  (forall (m' : word -> option byte) (fmt ra : Z) (y13 y14 : word) (kd p n : Z), 14 <= mv_frame_end v - mv_pc v ->
     (16 <= slot /\ fmt = SU_FMT_OBJ_RANGE /\ ra = SU_FAIL_TAIL
      \/ slot < 16 /\ nth_error (mv_h v) (Z.to_nat slot) = Some (kd, p, n) /\ kd = 0 /\ fmt = SU_FMT_OBJ_DEAD /\ ra = SU_FAIL_TAIL
      \/ slot < 16 /\ nth_error (mv_h v) (Z.to_nat slot) = Some (kd, p, n) /\ kd <> 0 /\ kd <> kind /\ fmt = SU_FMT_OBJ_KIND /\ ra = SU_OBJ_KIND_RA
         /\ y13 = Z_to_bv 64 kind /\ y14 = Z_to_bv 64 kd) ->
     rd_okSU SPF lo (set_pc v (mv_pc v + 14)) payload m' ->
     rw_cells psegsUS m' (SPF + 192) [CB 240 line] -> rw_cells psegsUS m' SPF (obj_scrU z0 z8 scr z48 wlo) ->
     munch [(SPF + 432 + 16, SPF + 432 + 24); (SPF - 32, SPF); (SPF + 48, SPF + 64)] m m' -> wmono psegsUS m m' ->
     evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 ra) x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 432)) (Z_to_bv 64 fmt) (Z_to_bv 64 slot) y13 y14
                         x15 x16 x17 (Z_to_bv 64 kind) (Z_to_bv 64 want_n) (Z_to_bv 64 slot) x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_DSL_VNOTE) fc None m' (seg_rom psegsUS))) ->
   
  (forall (m' : word -> option byte) (p n : Z), 14 <= mv_frame_end v - mv_pc v -> slot < 16 -> nth_error (mv_h v) (Z.to_nat slot) = Some (kind, p, n) -> kind <> 0 ->
     rd_okSU SPF lo (set_pc v (mv_pc v + 14)) payload m' ->
     rw_cells psegsUS m' (SPF + 192) (ser_cells SU_FNV_BASIS 0 0 (skipn 20 line)) -> rw_cells psegsUS m' SPF (obj_scrU z0 z8 scr whi wlo) ->
     munch [(SPF + 432 + 16, SPF + 432 + 24); (SPF - 32, SPF); (SPF + 48, SPF + 64); (SPF + 192, SPF + 212)] m m' -> wmono psegsUS m m' ->
     evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 ArmStmtSU.SU_SER_RA_OBJ) x3 x4 x5 x6 x7 (Z_to_bv 64 kind) (Z_to_bv 64 p) (Z_to_bv 64 n)
                         (Z_to_bv 64 (SPF + 192)) (Z_to_bv 64 kind) x15 x16 x17 (Z_to_bv 64 kind) (Z_to_bv 64 want_n) (Z_to_bv 64 slot) x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_DSL_SERIALIZE) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 SU_V_OBJ) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros LO0 LO SPB PLO RD HL SCR. cbv zeta. intros K1 K2 K5.
  pose proof RD as (V & WF & MI & PB & PRE & ST).
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_h_len v WF) as HLEN. pose proof (wf_h v WF) as HWF.
  unfold zu64 in R1, R2. unfold NHANDLES in HLEN.
  pose proof PRE as (_ & _ & _ & _ & PL & LE & FE & _).
  pose proof (zbyte_at_range payload (mv_pc v)) as BRs. pose proof (zbyte_at_range payload (mv_pc v + 1)) as BRk.
  pose proof (u32_at4SU_range payload (mv_pc v + 2)) as WNR. pose proof (u32_at4SU_range payload (mv_pc v + 6)) as WLR.
  pose proof (u32_at4SU_range payload (mv_pc v + 10)) as WHR.
  unfold obj_scrU in SCR. unf. unfold SU_TR_FRAME in *.
  vat_open V.
   
  zstep. zstep. zstep. zstep. zstep.
  destruct (Z.lt_ge_cases (mv_frame_end v - mv_pc v) 14) as [LT|GE].
  { br_f Br. clear Br.   zstep. zstep. zstep. zstep. zstep. apply (K1 LT). }
  br_t Br. clear Br. clear V.
   
  zstep. zstep.
  eapply evt_cut; [eapply (dsl_u8_spec (SPF + 432) v payload m); [exact (proj1 RD)| exact PB| exact MI| exact PRE]|].
  cbv beta. intros ms1 (y11 & y12 & y13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1).
  rewrite (ret_pc_even (addr! (AddrUS.f_target_run + 0x64c))) by (cbn; lia).
  rewrite (u8_val_inSU v payload) by lia.
  pose proof (rd_ok_u8SU SPF lo v payload m m1 RD ltac:(lia) ltac:(lia) V1 PB1 MI1 MU1 WM1) as RD1. clear V1 PB1.
  assert (HL1 : rw_cells psegsUS m1 (SPF + 192) [CB 240 line]) by (eapply (cells_u8SU SPF); [exact HL| exact MU1| exact WM1| cbn; lia]).
  match type of SCR with rw_cells _ _ SPF ?cs =>
    assert (SCR1 : rw_cells psegsUS m1 SPF cs) by (eapply (cells_u8SU SPF); [exact SCR| exact MU1| exact WM1| cbn; lia]) end.
  pose proof RD1 as (V1 & WF1 & _ & PB1 & PRE1 & ST1).
   
  zstep. zstep. zstep.
  eapply evt_cut; [eapply (dsl_u8_spec (SPF + 432) (set_pc v (mv_pc v + 1)) payload m1); [exact V1| exact PB1| exact MI1| exact PRE1]|].
  cbv beta. intros ms2 (z11 & z12 & z13 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2).
  rewrite (ret_pc_even (addr! (AddrUS.f_target_run + 0x658))) by (cbn; lia).
  rewrite (u8_val_inSU (set_pc v (mv_pc v + 1)) payload) by (rewrite set_pc_pcSU, set_pc_feSU; lia). rewrite set_pc_pcSU.
  pose proof (rd_ok_u8SU SPF lo (set_pc v (mv_pc v + 1)) payload m1 m2 RD1 ltac:(rewrite set_pc_pcSU, set_pc_feSU; lia) ltac:(lia) V2 PB2 MI2 MU2 WM2) as RD2.
  rewrite set_pc_set_pcSU, set_pc_pcSU in RD2. replace (mv_pc v + 1 + 1) with (mv_pc v + 2) in RD2 by lia. clear V2 PB2.
  assert (HL2 : rw_cells psegsUS m2 (SPF + 192) [CB 240 line]) by (eapply (cells_u8SU SPF); [exact HL1| exact MU2| exact WM2| cbn; lia]).
  match type of SCR1 with rw_cells _ _ SPF ?cs =>
    assert (SCR2 : rw_cells psegsUS m2 SPF cs) by (eapply (cells_u8SU SPF); [exact SCR1| exact MU2| exact WM2| cbn; lia]) end.
  assert (MUa : munch [(SPF + 432 + 16, SPF + 432 + 24); (SPF - 32, SPF); (SPF + 48, SPF + 64)] m m2).
  { eapply munch_weaken; [| eapply munch_trans; [exact MU1| exact MU2]]. unfold sub_fp. cbn. intros x Hx. tauto. }
  assert (WMa : wmono psegsUS m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
  clear MU1 MU2 HL HL1 SCR SCR1.
  pose proof RD2 as (V2 & WF2 & _ & PB2 & PRE2 & ST2).
   
  zstep. zstep. zstep.
  eapply evt_cut; [eapply (dsl_u32_spec SPF (SPF + 432) (set_pc v (mv_pc v + 2)) payload lo); [exact V2| exact PB2| exact MI2| exact PRE2| exact ST2| lia| lia| vmcbn; lia]|].
  cbv beta. intros ms3 (w1 & w11 & w12 & w13 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3 & ST3).
  rewrite (ret_pc_even (addr! (AddrUS.f_target_run + 0x664))) by (cbn; lia).
  destruct (rd_ok_u32SU SPF lo (set_pc v (mv_pc v + 2)) payload m2 m3 RD2 ltac:(vmcbn; lia) V3 PB3 MI3 ST3) as (EV3 & RD3).
  rewrite EV3. rewrite set_pc_set_pcSU, set_pc_pcSU in RD3. replace (mv_pc v + 2 + 4) with (mv_pc v + 6) in RD3 by lia. rewrite set_pc_pcSU.
  assert (HL3 : rw_cells psegsUS m3 (SPF + 192) [CB 240 line]) by (eapply rw_cells_transport; [exact HL2| exact MU3| exact WM3| cbn; lia]).
  match type of SCR2 with rw_cells _ _ SPF ?cs =>
    assert (SCR3 : rw_cells psegsUS m3 SPF cs) by (eapply rw_cells_transport; [exact SCR2| exact MU3| exact WM3| cbn; lia]) end.
  assert (MUb : munch [(SPF + 432 + 16, SPF + 432 + 24); (SPF - 32, SPF); (SPF + 48, SPF + 64)] m m3).
  { eapply munch_trans; [exact MUa|]. eapply munch_weaken; [| exact MU3]. unfold sub_fp. cbn. intros x Hx. tauto. }
  assert (WMb : wmono psegsUS m m3) by (eapply wmono_trans; [exact WMa| exact WM3]).
  clear MUa MU3 HL2 SCR2 V3 PB3.
  pose proof RD3 as (V3 & WF3 & _ & PB3 & PRE3 & ST3').
   
  zstep. zstep. zstep.
  eapply evt_cut; [eapply (dsl_u32_spec SPF (SPF + 432) (set_pc v (mv_pc v + 6)) payload lo); [exact V3| exact PB3| exact MI3| exact PRE3| exact ST3'| lia| lia| vmcbn; lia]|].
  cbv beta. intros ms4 (u1 & u11 & u12 & u13 & m4 & -> & MU4 & WM4 & MI4 & V4 & PB4 & ST4).
  rewrite (ret_pc_even (addr! (AddrUS.f_target_run + 0x670))) by (cbn; lia).
  destruct (rd_ok_u32SU SPF lo (set_pc v (mv_pc v + 6)) payload m3 m4 RD3 ltac:(vmcbn; lia) V4 PB4 MI4 ST4) as (EV4 & RD4).
  rewrite EV4. rewrite set_pc_set_pcSU, set_pc_pcSU in RD4. replace (mv_pc v + 6 + 4) with (mv_pc v + 10) in RD4 by lia. rewrite set_pc_pcSU.
  assert (HL4 : rw_cells psegsUS m4 (SPF + 192) [CB 240 line]) by (eapply rw_cells_transport; [exact HL3| exact MU4| exact WM4| cbn; lia]).
  match type of SCR3 with rw_cells _ _ SPF ?cs =>
    assert (SCR4 : rw_cells psegsUS m4 SPF cs) by (eapply rw_cells_transport; [exact SCR3| exact MU4| exact WM4| cbn; lia]) end.
  assert (MUc : munch [(SPF + 432 + 16, SPF + 432 + 24); (SPF - 32, SPF); (SPF + 48, SPF + 64)] m m4).
  { eapply munch_trans; [exact MUb|]. eapply munch_weaken; [| exact MU4]. unfold sub_fp. cbn. intros x Hx. tauto. }
  assert (WMc : wmono psegsUS m m4) by (eapply wmono_trans; [exact WMb| exact WM4]).
  clear MUb MU4 HL3 SCR3 V4 PB4 RD1 RD2 RD3.
  destruct RD4 as (V4 & WF4 & MI4' & PB4 & PRE4 & ST4').
   
  pose proof (conj V4 (conj PB4 ST4')) as SAVE4. clear V4 PB4 ST4'.
  pose proof (munch_refl [(SPF + 56, SPF + 64)] m4) as MUs4. pose proof (wmono_refl psegsUS m4) as WMs4.
  zstep.
  destruct SAVE4 as (V4 & PB4 & ST4').
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    assert (V4' : VAT psegsUS mx (SPF + 432) (set_pc v (mv_pc v + 10)))
      by (unfold VAT in V4 |- *; eapply rw_cells_transport; [exact V4| exact MUs4| exact WMs4| rewrite vcells_size; cbn; lia]);
    assert (PB4' : u8ro psegsUS mx (mv_prog v) payload) by (eapply (u8ro_transport psegsUS _ m4); [exact PB4| exact MUs4| cbn; lia]);
    assert (ST4'' : stk psegsUS mx lo SPF) by (eapply stk_transport_disjoint; [exact ST4'| exact MUs4| exact WMs4| cbn; lia]);
    assert (RD4' : rd_okSU SPF lo (set_pc v (mv_pc v + 10)) payload mx)
      by (split; [exact V4'|]; split; [exact WF4|]; split; [exact MI4'|]; split; [exact PB4'|]; split; [exact PRE4| exact ST4''])
  end.
  clear V4 PB4 ST4' MUs4 WMs4.
   
  zstep. zstep.
  eapply evt_cut; [eapply (dsl_u32_spec SPF (SPF + 432) (set_pc v (mv_pc v + 10)) payload lo); [exact V4'| exact PB4'| exact MI4'| exact PRE4| exact ST4''| lia| lia| vmcbn; lia]|].
  cbv beta. intros ms5 (q1 & q11 & q12 & q13 & m5 & -> & MU5 & WM5 & MI5 & V5 & PB5 & ST5).
  rewrite (ret_pc_even (addr! (AddrUS.f_target_run + 0x67c))) by (cbn; lia).
  destruct (rd_ok_u32SU SPF lo (set_pc v (mv_pc v + 10)) payload _ m5 RD4' ltac:(vmcbn; lia) V5 PB5 MI5 ST5) as (EV5 & RD5).
  rewrite EV5. rewrite set_pc_set_pcSU, set_pc_pcSU in RD5. replace (mv_pc v + 10 + 4) with (mv_pc v + 14) in RD5 by lia. rewrite set_pc_pcSU.
  assert (HL5 : rw_cells psegsUS m5 (SPF + 192) [CB 240 line]) by (eapply rw_cells_transport; [exact HL4| exact MU5| exact WM5| cbn; lia]).
  match type of SCR4 with rw_cells _ _ SPF ?cs =>
    assert (SCR5 : rw_cells psegsUS m5 SPF cs) by (eapply rw_cells_transport; [exact SCR4| exact MU5| exact WM5| cbn; lia]) end.
  assert (MU6 : munch [(SPF + 432 + 16, SPF + 432 + 24); (SPF - 32, SPF); (SPF + 48, SPF + 64)] m m5).
  { eapply munch_trans; [exact MUc|]. eapply munch_weaken; [| exact MU5]. unfold sub_fp. cbn. intros x Hx. tauto. }
  assert (WM6 : wmono psegsUS m m5) by (eapply wmono_trans; [exact WMc| exact WM5]).
  clear MUc MU5 HL4 V5 PB5 RD4'.
   
  zstep.
  destruct (Z.lt_ge_cases (zbyte_at payload (mv_pc v)) 16) as [SL|SG].
  2:{ br_f Br. clear Br.   zstep. zstep. zstep. zstep. zstep. zstep.
      eapply (K2 m5 _ _ q13 x14 0 0 0); [lia| left; unf; repeat split; lia| exact RD5| exact HL5| exact SCR5| exact MU6| exact WM6]. }
  br_t Br. clear Br.
   
  destruct (nth_error (mv_h v) (Z.to_nat (zbyte_at payload (mv_pc v)))) as [[[kd p] n]|] eqn:NTH.
  2:{ exfalso. apply nth_error_None in NTH. lia. }
  pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
  pose proof (proj1 RD5) as V6.
  apply (proj1 (VAT_hsplit psegsUS _ (SPF + 432) (set_pc v (mv_pc v + 14)) HLEN)) in V6. destruct V6 as (VLO & VH & VHI).
  rewrite set_pc_hSU in VH.
  destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
  apply (proj1 (hcells_split3 psegsUS _ (SPF + 432 + 192) pre (kd, p, n) post)) in VH. destruct VH as (VH1 & VE & VH2).
  rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE. clear VLO VHI VH1 VH2.
  replace (SPF + 432 + 192 + 24 * zbyte_at payload (mv_pc v)) with (SPF + 624 + 24 * zbyte_at payload (mv_pc v)) in VE by lia.
   
  zstep. zstep. zstep. rewrite (sl24SU (zbyte_at payload (mv_pc v))) by lia. zstep. zstep. br_f Br. clear Br.
  remember (SPF + 624 + 24 * zbyte_at payload (mv_pc v)) as hA eqn:EhA.
   
  zstep. rewrite (sx32_small kd) by lia.
   
  zstep.
  destruct (Z.eq_dec kd 0) as [KD0|KDN].
  { br_t Br. clear Br. subst kd. subst hA.   zstep. zstep. zstep. zstep. zstep.
    eapply (K2 m5 _ _ q13 _ 0 p n); [lia| right; left; unf; repeat split; first [lia| exact NTH]| exact RD5| exact HL5| exact SCR5| exact MU6| exact WM6]. }
  br_f Br. clear Br.
   
  zstep. br_f Br. clear Br.
  zstep.
  destruct (Z.eq_dec kd (zbyte_at payload (mv_pc v + 1))) as [KE|KNE].
  2:{ br_t Br. clear Br. subst hA.   zstep. zstep. zstep. zstep. zstep. zstep.
      eapply (K2 m5 _ _ _ _ kd p n); [lia| right; right; unf; repeat split; first [lia| exact NTH| reflexivity]| exact RD5| exact HL5| exact SCR5| exact MU6| exact WM6]. }
  br_f Br. clear Br. subst kd.
   
  destruct RD5 as (V5 & WF5 & MI5' & PB5 & PRE5 & ST5').
  assert (MU7 : munch [(SPF + 432 + 16, SPF + 432 + 24); (SPF - 32, SPF); (SPF + 48, SPF + 64); (SPF + 192, SPF + 212)] m m5).
  { eapply munch_weaken; [| exact MU6]. unfold sub_fp. cbn. intros x Hx. tauto. }
  clear MU6.
   
  pose proof (conj V5 (conj PB5 ST5')) as SAVE5. clear PB5 ST5'.
  pose proof (munch_refl [(SPF + 48, SPF + 64); (SPF + 192, SPF + 212)] m5) as MUs. pose proof (wmono_refl psegsUS m5) as WMs.
  zstep. zstep. zstep. subst hA.
  apply line_recast_serSU in HL5. unfold ser_cells in HL5.
  zstep. zstep. zstep. zstep. zstep. zstep.
  destruct SAVE5 as (V5' & PB5 & ST5').
  eapply (K5 _ p n); [lia| lia| first [exact NTH| reflexivity]| lia| | | | exact MU7| exact WM6].
  - split; [unfold VAT in V5' |- *; eapply rw_cells_transport; [exact V5'| exact MUs| exact WMs| rewrite vcells_size; cbn; lia]|].
    split; [exact WF5|]. split; [exact MI5'|].
    split; [eapply (u8ro_transport psegsUS _ m5); [exact PB5| exact MUs| cbn; lia]|].
    split; [exact PRE5| eapply stk_transport_disjoint; [exact ST5'| exact MUs| exact WMs| cbn; lia]].
  - unfold ser_cells. exact HL5.
  - exact SCR5.
Qed.

 
Lemma tr_O_stubSU : forall (Q : machine_state -> Prop) (a : Z) (R : bvmap 5 word) (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  In a [SU_OBJ_KIND_RA; SU_OBJ_UNSUP_RA] ->
  evt psegsUS Q (MS R F (Z_to_bv 64 SU_FAIL_TAIL) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS R F (Z_to_bv 64 a) fc None m (seg_rom psegsUS)).
Proof.
  intros Q a R F fc m HIN K. unf.
  destruct HIN as [<-|[<-|[]]]; (zstep; exact K).
Qed.

 
Lemma tr_S6eSU : forall (Q : machine_state -> Prop) (SPF rep mism : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x27 x28 x29 x30 x31 : word),
  0 <= mism < 2^64 ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 (Z_to_bv 64 mism) x27 x28 x29 x30 x31)
                 F (Z_to_bv 64 (if mism =? 0 then SU_JOIN else SU_FAIL_TAIL)) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 (Z_to_bv 64 mism) x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 SU_OBJ_END) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros MR K. unf.
  zstep. destruct (Z.eqb_spec mism 0) as [E|NE].
  - br_f Br. clear Br. zstep. exact K.
  - br_t Br. clear Br. exact K.
Qed.

 
Lemma tr_S6bSU : forall (Q : machine_state -> Prop) (SPF rep r h n t slot kind want_n wlo whi : Z) (rest : list byte)
    (z0 z8 : Z) (scr : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SPF -> SPF + SU_TR_FRAME <= 2^64 -> mem_inv psegsUS m -> 0 <= r < 2^64 ->
  (r = 0 -> rw_cells psegsUS m (SPF + 192) (ser_cells h n t rest) /\ 0 <= h < 2^64 /\ 0 <= n < 2^64 /\ (t = 0 \/ t = 1)) ->
  (r = 0 -> rw_cells psegsUS m SPF (obj_scrU z0 z8 scr whi wlo)) ->
  0 <= slot < 256 -> 0 <= kind < 256 -> 0 <= want_n < 2^32 -> 0 <= wlo < 2^32 -> 0 <= whi < 2^32 ->
  let want_h := wlo + 4294967296 * whi in let h' := SU_ser_callS.ser_hSU h t in let mism := obj_mismSU n want_n h' want_h in
   
  (r <> 0 ->
     evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 SU_OBJ_UNSUP_RA) x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 432)) (Z_to_bv 64 SU_FMT_OBJ_UNSUP)
                         (Z_to_bv 64 slot) (Z_to_bv 64 kind) x14 x15 x16 x17 (Z_to_bv 64 kind) (Z_to_bv 64 want_n) (Z_to_bv 64 slot) x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_DSL_VNOTE) fc None m (seg_rom psegsUS))) ->
   
  (forall m', r = 0 ->
     rw_cells psegsUS m' SPF (obj_scrU (SU_ser_callS.sfx_strSU (negb (t =? 0))) (pf_strSU (mism =? 0)) scr whi wlo) ->
     rw_cells psegsUS m' (SPF + 192) (ser_cells h' n t rest) ->
     munch [(SPF, SPF + 16); (SPF + 192, SPF + 200)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 SU_OBJ_END) x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 432)) (Z_to_bv 64 SU_FMT_OBJ)
                         (Z_to_bv 64 slot) (Z_to_bv 64 kind) (Z_to_bv 64 want_n) (Z_to_bv 64 want_h) (Z_to_bv 64 n) (Z_to_bv 64 h')
                         (Z_to_bv 64 kind) (Z_to_bv 64 mism) (Z_to_bv 64 slot) x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_DSL_VNOTE) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 kind) (Z_to_bv 64 want_n) (Z_to_bv 64 slot) x28 x29 x30 x31)
                  F (Z_to_bv 64 ArmStmtSU.SU_SER_RA_OBJ) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB MI RR PSC SCR SR KR WNR WLR WHR. cbv zeta. intros K1 K2. unfold SU_TR_FRAME in SPB.
  unfold obj_scrU in SCR. unf.
   
  zstep.
  destruct (Z.eq_dec r 0) as [R0|RN].
  2:{ br_f Br. clear Br.   zstep. zstep. zstep. zstep. zstep. zstep. apply (K1 RN). }
  br_t Br. clear Br. subst r.
  destruct (PSC eq_refl) as (HS & HR & NR & TR). clear PSC. unfold ser_cells in HS. specialize (SCR eq_refl).
  pose proof (munch_refl [(SPF, SPF + 16); (SPF + 192, SPF + 200)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. rewrite (sx32_small t) by lia. zstep. zstep. zstep. zstep. zstep.
  replace (Z.b2z (0 <? t)) with t in * by (destruct TR as [-> | ->]; reflexivity).
  replace (Z.land (Z.lxor h t * 1099511628211) 18446744073709551615) with (SU_ser_callS.ser_hSU h t) in *
    by (unfold SU_ser_callS.ser_hSU, SU_FNV_PRIME; rewrite land_ones64O; reflexivity).
  replace (Z_to_bv 64 (Z.lxor h t * 1099511628211) : word) with (Z_to_bv 64 (SU_ser_callS.ser_hSU h t) : word) in *
    by (unfold SU_ser_callS.ser_hSU, SU_FNV_PRIME; apply Z_to_bv_mod64).
  assert (HR' : 0 <= SU_ser_callS.ser_hSU h t < 2^64) by (unfold SU_ser_callS.ser_hSU; apply Z.mod_pos_bound; lia).
  set (h' := SU_ser_callS.ser_hSU h t) in *.
  zstep.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
  assert (JOIN : forall (sfx : Z) (y10 : word), sfx = SU_ser_callS.sfx_strSU (negb (t =? 0)) ->
    evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 y10 (Z_to_bv 64 (Z.lxor h t)) (Z_to_bv 64 sfx) x13 x14 x15 x16 (Z_to_bv 64 h')
                       (Z_to_bv 64 kind) (Z_to_bv 64 want_n) (Z_to_bv 64 slot) x28 x29 x30 x31)
                    F (Z_to_bv 64 (addr! (AddrUS.f_target_run + 0x948))) fc None mx (seg_rom psegsUS))) end.
  2:{ destruct (Z.eq_dec t 0) as [T0|T1].
      - br_t Br. clear Br. zstep. zstep. eapply (JOIN SU_ser_callS.SU_STR_EMPTY); subst t; reflexivity.
      - br_f Br. clear Br. zstep. zstep. zstep. eapply (JOIN SU_ser_callS.SU_STR_TRUNC). unfold SU_ser_callS.sfx_strSU.
        replace (t =? 0) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. }
  intros sfx y10 ESFX. unf.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (obj_want_hO wlo whi) in * by lia.
  set (want_h := wlo + 4294967296 * whi) in *.
  assert (WHR' : 0 <= want_h < 2^64) by (subst want_h; lia).
  change (Z.lor (Z.lxor n want_n) (Z.lxor h' want_h)) with (obj_mismSU n want_n h' want_h) in *.
  pose proof (obj_mismSU_range n want_n h' want_h ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as MMR.
  set (mism := obj_mismSU n want_n h' want_h) in *.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
  assert (JOIN2 : forall (z10 z11 : word),
    evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 z10 z11 (Z_to_bv 64 sfx) (Z_to_bv 64 (pf_strSU (mism =? 0))) (Z_to_bv 64 want_n) (Z_to_bv 64 want_h)
                       (Z_to_bv 64 n) (Z_to_bv 64 h') (Z_to_bv 64 kind) (Z_to_bv 64 mism) (Z_to_bv 64 slot) x28 x29 x30 x31)
                    F (Z_to_bv 64 (addr! (AddrUS.f_target_run + 0x984))) fc None mx (seg_rom psegsUS))) end.
  2:{ zstep. destruct (Z.eq_dec mism 0) as [M0|M1].
      - br_f Br. clear Br. zstep. zstep. zstep. rewrite M0 in JOIN2 |- *. cbn [Z.eqb pf_strSU] in JOIN2. unf. apply JOIN2.
      - br_t Br. clear Br. zstep. zstep. replace (mism =? 0) with false in JOIN2 by (symmetry; apply Z.eqb_neq; exact M1). cbn [pf_strSU] in JOIN2. unf. apply JOIN2. }
  intros z10 z11. unf.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  subst sfx. eapply (K2 _ eq_refl); [exact SCR| exact HS| exact MU| exact WM| exact MI].
Qed.
