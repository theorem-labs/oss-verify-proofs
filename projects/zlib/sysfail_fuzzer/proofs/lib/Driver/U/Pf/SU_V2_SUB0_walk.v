(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Stdio_pure.           
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_ser_callS.       
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_V3_SUB23_walk.   
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
Definition SU_SNAP_LOOP : Z := (addr! (AddrUS.f_target_run + 0x32c)).   Definition SU_SNAP_LOADS : Z := (addr! (AddrUS.f_target_run + 0x340)).
Definition SU_SNAP_INIT : Z := (addr! (AddrUS.f_target_run + 0x368)).   Definition SU_SNAP_ITER : Z := (addr! (AddrUS.f_target_run + 0x370)).
Definition SU_SNAP_RET : Z := (addr! (AddrUS.f_target_run + 0x394)).    Definition SU_SNAP_NOSER_RA : Z := (addr! (AddrUS.f_target_run + 0x3b0)).
Definition SU_SNAP_NEXT : Z := (addr! (AddrUS.f_target_run + 0x400)).
Definition SU_FMT_SNAP_SLOT_NONE : Z := AddrUS.a_target_run_7.    
Definition SU_FMT_SNAP_SLOT : Z := AddrUS.a_target_run_10.        

Local Ltac unf := unfold slregsSU, SU_FNV_PRIME, SU_FNV_BASIS, SU_VH_OFF, SU_VH_END, SU_JOIN, SU_DSL_VNOTE, SU_DSL_SERIALIZE, SU_V_SNAP,
                         SU_FMT_SNAP, SU_FMT_SNAP_SLOT_NONE, SU_FMT_SNAP_SLOT, SU_STR_EMPTY, SU_STR_TRUNC, SU_SNAP_LOOP, SU_SNAP_LOADS,
                         SU_SNAP_INIT, SU_SNAP_ITER, SU_SNAP_RET, SU_SNAP_NOSER_RA, SU_SNAP_NEXT in *.

 
Lemma junk4_C4Snap : forall bs : list byte, length bs = 4%nat -> cells_bytes [C4 (Z_to_bv 64 (zjunk bs))] = bs.
Proof.
  intros bs L. cbn [cells_bytes cbytes app]. unfold le4. rewrite app_nil_r.
  pose proof (bytes_le_to_Z_nonneg bs) as N0.
  assert (R : 0 <= zjunk bs < 2^32).
  { unfold zjunk. rewrite bytes_le_to_Z_le_val in *. pose proof (le_val_range (map bv_unsigned bs) (bytes_ok_map bs)) as R.
    rewrite length_map, L in R. cbn in R. lia. }
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite Z.mod_small by lia. unfold zjunk. rewrite <- L. apply SUSpFrame.Z_to_le_bytes_to_Z.
Qed.

Lemma line_recast_serSnap : forall m A (line : list byte), rw_cells psegsUS m A [CB 240 line] ->
  rw_cells psegsUS m A (ser_cells (zjunk (firstn 8 line)) (zjunk (firstn 8 (skipn 8 line))) (zjunk (firstn 4 (skipn 16 line))) (skipn 20 line)).
Proof.
  intros m A line H.
  assert (L : length line = 240%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  unfold ser_cells. eapply rw_cells_recast; [exact H| | | reflexivity].
  - cbn. rewrite length_skipn. lia.
  - change (cells_bytes [C8 (Z_to_bv 64 (zjunk (firstn 8 line))); C8 (Z_to_bv 64 (zjunk (firstn 8 (skipn 8 line)))); C4 (Z_to_bv 64 (zjunk (firstn 4 (skipn 16 line)))); CB 220 (skipn 20 line)])
      with (cells_bytes [C8 (Z_to_bv 64 (zjunk (firstn 8 line)))] ++ cells_bytes [C8 (Z_to_bv 64 (zjunk (firstn 8 (skipn 8 line))))] ++ cells_bytes [C4 (Z_to_bv 64 (zjunk (firstn 4 (skipn 16 line))))] ++ (skipn 20 line ++ [])).
    rewrite !junk8_C8, junk4_C4Snap by (rewrite ?length_firstn, ?length_skipn; lia). cbn [cells_bytes cbytes app]. rewrite !app_nil_r.
    assert (E : forall l : list byte, firstn 8 l ++ (firstn 8 (skipn 8 l) ++ (firstn 4 (skipn 16 l) ++ skipn 20 l)) = l).
    { intros l. replace (skipn 20 l) with (skipn 4 (skipn 16 l)) by (rewrite skipn_skipn; reflexivity).
      rewrite (firstn_skipn 4 (skipn 16 l)).
      replace (skipn 16 l) with (skipn 8 (skipn 8 l)) by (rewrite skipn_skipn; reflexivity).
      rewrite (firstn_skipn 8 (skipn 8 l)). apply firstn_skipn. }
    rewrite <- ?app_assoc. first [apply E| symmetry; apply E].
Qed.



Lemma tr_snap_loopSU : forall (post pre : list (Z * Z * Z)) (Q : machine_state -> Prop) (SPF rep hA acc : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SPF -> SPF + SU_TR_FRAME <= 2^64 -> hA = SPF + 624 + 24 * Z.of_nat (length pre) ->
  rw_cells psegsUS m hA (hcells post) ->
  (length pre + length post = 16)%nat -> post <> [] ->
  Forall (fun e : Z * Z * Z => let '(kd, _, _) := e in 0 <= kd < 2^31) post ->
  0 <= acc <= Z.of_nat (length pre) ->
  (forall y12 : word,
     evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 1008)) (Z_to_bv 64 (acc + live_cntSU 0 post)) y12 x13 x14
                          x15 x16 x17 x20 x25 x27 x28 x29 x30 x31) F (Z_to_bv 64 SU_SNAP_LOADS) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 (Z_to_bv 64 hA) (Z_to_bv 64 acc) x12 x13 x14
                       x15 x16 x17 x20 x25 x27 x28 x29 x30 x31) F (Z_to_bv 64 SU_SNAP_LOOP) fc None m (seg_rom psegsUS)).
Proof.
  induction post as [|e post IH]; intros pre Q SPF rep hA acc m F fc x1 x3 x4 x5 x6 x7 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31
    SP0 SPB EhA RW LEN NE FA ACC K; [exfalso; apply NE; reflexivity|].
  unfold SU_TR_FRAME in SPB. unf.
  change (e :: post) with ([] ++ e :: post) in RW. apply (proj1 (hcells_split3 psegsUS _ _ [] e post)) in RW. destruct RW as (_ & VE & RW2). cbn [Datatypes.length Z.of_nat] in VE, RW2.
  rewrite Z.mul_0_r, Z.add_0_r in VE, RW2. unfold hcell in VE.
  destruct e as [[kd p] n]. apply Forall_cons_iff in FA. destruct FA as [KD FA]. cbn [fst snd] in KD.
  cbn [Datatypes.length] in LEN.
   
  zstep. rewrite (sx32_small kd) by lia. zstep. zstep. zstep.
  assert (BE : Z.b2z (0 <? kd) = (if live_hitSU 0 kd then 1 else 0)).
  { unfold live_hitSU. cbn [Z.eqb orb andb]. destruct (Z.ltb_spec 0 kd); destruct (Z.eqb_spec kd 0); cbn; lia. }
  rewrite BE.
  set (b := if live_hitSU 0 kd then 1 else 0) in *.
  assert (BR : 0 <= b <= 1) by (subst b; destruct (live_hitSU 0 kd); lia).
  rewrite (swrap32_idSU (acc + b)) by lia.
   
  zstep.
  destruct post as [|e' post'].
  - cbn [Datatypes.length Nat.add] in LEN. br_f Br. clear Br. cbn [live_cntSU] in K. rewrite Z.add_0_r in K. subst b.
    replace (hA + 24) with (SPF + 1008) by lia. apply K.
  - cbn [Datatypes.length Nat.add] in LEN. br_t Br. clear Br.
    eapply (IH (pre ++ [(kd, p, n)]) Q SPF rep (hA + 24)); try first [exact SP0| unfold SU_TR_FRAME; exact SPB| discriminate| exact FA| lia].
    + rewrite length_app. cbn [Datatypes.length Nat.add]. lia.
    + replace (hA + 24) with (hA + Z.of_nat 24) by lia. exact RW2.
    + rewrite length_app. cbn [Datatypes.length Nat.add]. lia.
    + rewrite length_app. cbn [Datatypes.length Nat.add]. pose proof (live_cnt_rangeSU 0 (e' :: post')) as LR. lia.
    + intros y12. cbn [live_cntSU] in K. subst b. rewrite <- Z.add_assoc. apply K.
Qed.



Lemma tr_VS_headSU : forall (Q : machine_state -> Prop) (SPF rep : Z) (v : vmc) (z0 : Z) (scr : list byte) (k : suconst) (af : Z)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SPF -> SPF + SU_TR_FRAME <= 2^64 -> VAT psegsUS m (SPF + 432) v -> vmc_wf v -> mem_inv psegsUS m ->
  rw_cells psegsUS m SPF [C8 (Z_to_bv 64 z0); CB 56 scr] -> SUCONSTS m SPF k af ->
  let live := live_cntSU 0 (mv_h v) in
  (forall m', munch [(SPF, SPF + 8)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' SPF [C8 (Z_to_bv 64 live); CB 56 scr] -> VAT psegsUS m' (SPF + 432) v ->
     evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 SU_SNAP_INIT) x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 432)) (Z_to_bv 64 SU_FMT_SNAP)
                          (Z_to_bv 64 (mv_digest v)) (Z_to_bv 64 (mv_steps v)) (Z_to_bv 64 (mv_n_ok v)) (Z_to_bv 64 (mv_n_liberr v)) (Z_to_bv 64 (mv_n_skip v))
                          (Z_to_bv 64 (mv_last_rc v)) x20 x25 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_DSL_VNOTE) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 SU_V_SNAP) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB V WF MI SCR BC. cbv zeta. intros K. unfold SU_TR_FRAME in SPB.
  unfold SUCONSTS, const_cellsSU, SU_BAND_OFF in BC. unf.
  pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF. unfold NHANDLES in HL.
  pose proof (wf_digest v WF) as R1. pose proof (wf_steps v WF) as R2. pose proof (wf_n_ok v WF) as R3. pose proof (wf_n_liberr v WF) as R4.
  pose proof (wf_n_skip v WF) as R5. pose proof (wf_last_rc v WF) as R6. unfold zu64, zi31 in R1, R2, R3, R4, R5, R6.
  pose proof (munch_refl [(SPF, SPF + 8)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. zstep.
  pose proof V as V0. apply (proj1 (VAT_hsplit psegsUS _ (SPF + 432) v HL)) in V0. destruct V0 as (VLO & VH & VHI).
  assert (E624 : SPF + 624 = SPF + 624 + 24 * Z.of_nat (@Datatypes.length (Z * Z * Z) [])) by (cbn [Datatypes.length Z.of_nat]; lia).
  assert (ACC0 : 0 <= 0 <= Z.of_nat (@Datatypes.length (Z * Z * Z) [])) by (cbn [Datatypes.length Z.of_nat]; lia).
  eapply (tr_snap_loopSU (mv_h v) [] Q SPF rep (SPF + 624)); [exact SP0| unfold SU_TR_FRAME; exact SPB| exact E624| replace (SPF + 624) with (SPF + 432 + 192) by lia; exact VH
    | rewrite HL; reflexivity| intros E0; rewrite E0 in HL; cbn in HL; lia
    | eapply Forall_impl; [| exact HWF]; intros [[kd' p'] n'] H; cbn in H |- *; unfold zi31, zu64 in H; lia
    | exact ACC0|].
  intros y12. unf. rewrite Z.add_0_l.
  pose proof (live_cnt_rangeSU 0 (mv_h v)) as GR. rewrite HL in GR. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in GR.
  set (live := live_cntSU 0 (mv_h v)) in *.
  clear VLO VH VHI. vat_open V.
   
  zstep. rewrite (sx32_small (mv_last_rc v)) by lia. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  eapply K; [exact MU| exact WM| exact MI| exact SCR| vat_close; exact V].
Qed.

 
Lemma tr_VS_initSU : forall (Q : machine_state -> Prop) (SPF rep : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 0) (Z_to_bv 64 (SPF + 624)) x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 SU_SNAP_ITER) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31) F (Z_to_bv 64 SU_SNAP_INIT) fc None m (seg_rom psegsUS)).
Proof. intros until x31. intros K. unf. zstep. zstep. exact K. Qed.

 
Lemma tr_N_stubSU : forall (Q : machine_state -> Prop) (R : bvmap 5 word) (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  evt psegsUS Q (MS R F (Z_to_bv 64 SU_SNAP_NEXT) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS R F (Z_to_bv 64 SU_SNAP_NOSER_RA) fc None m (seg_rom psegsUS)).
Proof. intros Q R F fc m K. unf. zstep. exact K. Qed.

 
Lemma tr_VS_nextSU : forall (Q : machine_state -> Prop) (SPF rep i : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SPF -> SPF + SU_TR_FRAME <= 2^64 -> 0 <= i < 16 ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 (i + 1)) (Z_to_bv 64 (SPF + 624 + 24 * (i + 1))) x27 x28 x29 x30 x31)
                 F (Z_to_bv 64 (if i + 1 <? 16 then SU_SNAP_ITER else SU_JOIN)) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 i) (Z_to_bv 64 (SPF + 624 + 24 * i)) x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 SU_SNAP_NEXT) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB IR K. unfold SU_TR_FRAME in SPB. unf.
  zstep. replace (SPF + 624 + 24 * i + 24) with (SPF + 624 + 24 * (i + 1)) by lia.
  zstep. rewrite (swrap32_idSU (i + 1)) by lia.
  zstep. destruct (Z.lt_ge_cases (i + 1) 16) as [LT|GE].
  - br_t Br. clear Br. replace (i + 1 <? 16) with true in K by (symmetry; apply Z.ltb_lt; lia). exact K.
  - br_f Br. clear Br. replace (i + 1 <? 16) with false in K by (symmetry; apply Z.ltb_ge; lia). zstep. exact K.
Qed.

 
Lemma tr_VS_iterSU : forall (Q : machine_state -> Prop) (SPF rep i kd p n h0 n0 t0 : Z) (rest : list byte) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SPF -> SPF + SU_TR_FRAME <= 2^64 -> VAT psegsUS m (SPF + 432) v -> vmc_wf v -> mem_inv psegsUS m -> 0 <= i < 16 ->
  nth_error (mv_h v) (Z.to_nat i) = Some (kd, p, n) -> rw_cells psegsUS m (SPF + 192) (ser_cells h0 n0 t0 rest) ->
  (kd = 0 ->
     evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 i)
                          (Z_to_bv 64 (SPF + 624 + 24 * i)) x27 x28 x29 x30 x31) F (Z_to_bv 64 SU_SNAP_NEXT) fc None m (seg_rom psegsUS))) ->
  (kd <> 0 -> forall m', rw_cells psegsUS m' (SPF + 192) (ser_cells SU_FNV_BASIS 0 0 rest) -> munch [(SPF + 192, SPF + 212)] m m' -> wmono psegsUS m m' ->
     mem_inv psegsUS m' -> VAT psegsUS m' (SPF + 432) v ->
     evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 SU_SNAP_RET) x3 x4 x5 x6 x7 (Z_to_bv 64 kd) (Z_to_bv 64 p) (Z_to_bv 64 n)
                          (Z_to_bv 64 (SPF + 192)) x14 x15 x16 x17 (Z_to_bv 64 i) (Z_to_bv 64 (SPF + 624 + 24 * i)) x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_DSL_SERIALIZE) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 i)
                       (Z_to_bv 64 (SPF + 624 + 24 * i)) x27 x28 x29 x30 x31) F (Z_to_bv 64 SU_SNAP_ITER) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB V WF MI IR NTH HS KD KL. unfold SU_TR_FRAME in SPB. unf. unfold ser_cells in HS.
  pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF. unfold NHANDLES in HL.
  pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
  pose proof (munch_refl [(SPF + 192, SPF + 212)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  pose proof V as V0.
  apply (proj1 (VAT_hsplit psegsUS m (SPF + 432) v HL)) in V0. destruct V0 as (VLO & VH & VHI).
  destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
  apply (proj1 (hcells_split3 psegsUS m (SPF + 432 + 192) pre (kd, p, n) post)) in VH. destruct VH as (VH1 & VE & VH2).
  rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE.
  replace (SPF + 432 + 192 + 24 * i) with (SPF + 624 + 24 * i) in VE by lia.
  remember (SPF + 624 + 24 * i) as hA eqn:EhA.
   
  zstep. rewrite (sx32_small kd) by lia. zstep.
  destruct (Z.eq_dec kd 0) as [K0|KN].
  { br_t Br. clear Br. subst kd. apply (KD eq_refl). }
  br_f Br. clear Br.
   
  clear VLO VH1 VH2 VHI. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  eapply (KL KN); [exact HS| exact MU| exact WM| exact MI|].
  unfold VAT in V |- *. eapply rw_cells_transport; [exact V| exact MU| exact WM| rewrite vcells_size; cbn; lia].
Qed.

 
Lemma tr_VS_retSU : forall (Q : machine_state -> Prop) (SPF rep i r kd p n h n' t : Z) (rest : list byte) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SPF -> SPF + SU_TR_FRAME <= 2^64 -> VAT psegsUS m (SPF + 432) v -> vmc_wf v -> mem_inv psegsUS m -> 0 <= i < 16 ->
  nth_error (mv_h v) (Z.to_nat i) = Some (kd, p, n) -> 0 <= r < 2^64 ->
  (r = 0 -> rw_cells psegsUS m (SPF + 192) (ser_cells h n' t rest) /\ 0 <= h < 2^64 /\ 0 <= n' < 2^64 /\ (t = 0 \/ t = 1)) ->
  (r <> 0 ->
     evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 SU_SNAP_NOSER_RA) x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 432)) (Z_to_bv 64 SU_FMT_SNAP_SLOT_NONE)
                          (Z_to_bv 64 i) (Z_to_bv 64 kd) x14 x15 x16 x17 (Z_to_bv 64 i) (Z_to_bv 64 (SPF + 624 + 24 * i)) x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_DSL_VNOTE) fc None m (seg_rom psegsUS))) ->
  (r = 0 -> forall m', rw_cells psegsUS m' (SPF + 192) (ser_cells (ser_hSU h t) n' t rest) -> munch [(SPF + 192, SPF + 200)] m m' -> wmono psegsUS m m' ->
     mem_inv psegsUS m' -> VAT psegsUS m' (SPF + 432) v ->
     evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 SU_SNAP_NEXT) x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 432)) (Z_to_bv 64 SU_FMT_SNAP_SLOT)
                          (Z_to_bv 64 i) (Z_to_bv 64 kd) (Z_to_bv 64 n') (Z_to_bv 64 (ser_hSU h t)) (Z_to_bv 64 (sfx_strSU (negb (t =? 0)))) x17
                          (Z_to_bv 64 i) (Z_to_bv 64 (SPF + 624 + 24 * i)) x27 x28 x29 x30 x31) F (Z_to_bv 64 SU_DSL_VNOTE) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 SU_SNAP_RET) x3 x4 x5 x6 x7 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 i)
                       (Z_to_bv 64 (SPF + 624 + 24 * i)) x27 x28 x29 x30 x31) F (Z_to_bv 64 SU_SNAP_RET) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB V WF MI IR NTH RR PSC KN KS. unfold SU_TR_FRAME in SPB. unf.
  pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF. unfold NHANDLES in HL.
  pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
  pose proof V as V0.
  apply (proj1 (VAT_hsplit psegsUS m (SPF + 432) v HL)) in V0. destruct V0 as (VLO & VH & VHI).
  destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
  apply (proj1 (hcells_split3 psegsUS m (SPF + 432 + 192) pre (kd, p, n) post)) in VH. destruct VH as (VH1 & VE & VH2).
  rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE.
  replace (SPF + 432 + 192 + 24 * i) with (SPF + 624 + 24 * i) in VE by lia.
  remember (SPF + 624 + 24 * i) as hA eqn:EhA. clear VLO VH1 VH2 VHI.
   
  zstep.
  destruct (Z.eq_dec r 0) as [R0|RN].
  2:{ br_f Br. clear Br.  
      zstep. rewrite (sx32_small kd) by lia. zstep. zstep. zstep. zstep. zstep. apply (KN RN). }
  br_t Br. clear Br. subst r.
  destruct (PSC eq_refl) as (HS & HR & NR & TR). clear PSC. unfold ser_cells in HS.
  pose proof (munch_refl [(SPF + 192, SPF + 200)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. rewrite (sx32_small t) by lia. zstep. zstep. zstep. zstep. zstep.
  replace (Z.b2z (0 <? t)) with t in * by (destruct TR as [-> | ->]; reflexivity).
  replace (Z_to_bv 64 (Z.lxor h t * 1099511628211) : word) with (Z_to_bv 64 (ser_hSU h t) : word) in * by (unfold ser_hSU, SU_FNV_PRIME; apply Z_to_bv_mod64).
   
  zstep.
  destruct (Z.eq_dec t 0) as [T0|T1].
  - br_t Br. clear Br. zstep. zstep. zstep. rewrite (sx32_small kd) by lia. zstep. zstep. zstep. zstep. zstep. zstep.
    subst t. cbn [Z.eqb negb sfx_strSU] in KS. unf. eapply (KS eq_refl); [exact HS| exact MU| exact WM| exact MI|].
    unfold VAT in V |- *. eapply rw_cells_transport; [exact V| exact MU| exact WM| rewrite vcells_size; cbn; lia].
  - br_f Br. clear Br. zstep. zstep. zstep. zstep. rewrite (sx32_small kd) by lia. zstep. zstep. zstep. zstep. zstep. zstep.
    replace (t =? 0) with false in KS by (symmetry; apply Z.eqb_neq; exact T1). cbn [negb sfx_strSU] in KS. unf. eapply (KS eq_refl); [exact HS| exact MU| exact WM| exact MI|].
    unfold VAT in V |- *. eapply rw_cells_transport; [exact V| exact MU| exact WM| rewrite vcells_size; cbn; lia].
Qed.
