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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Stdio_pure.           
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_V4_SUB14_walk S_V3_SUB23_walk.   
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
Definition S_SNAP_LOOP : Z := (addr! (AddrPS.f_target_run + 0x49c)).   Definition S_SNAP_LOADS : Z := (addr! (AddrPS.f_target_run + 0x4b0)).
Definition S_SNAP_INIT : Z := (addr! (AddrPS.f_target_run + 0x4dc)).   Definition S_SNAP_ITER : Z := (addr! (AddrPS.f_target_run + 0x4e4)).
Definition S_SNAP_RET : Z := (addr! (AddrPS.f_target_run + 0x508)).    Definition S_SNAP_NOSER_RA : Z := (addr! (AddrPS.f_target_run + 0x524)).
Definition S_SNAP_NEXT : Z := (addr! (AddrPS.f_target_run + 0x568)).
Definition S_FMT_SNAP : Z := AddrPS.a_target_run_7.              
Definition S_FMT_SNAP_SLOT_NONE : Z := AddrPS.a_target_run_8.    
Definition S_FMT_SNAP_SLOT : Z := AddrPS.a_target_run_9.         
Definition S_STR_TRUNC : Z := AddrPS.a_target_run_5.             
Definition S_STR_EMPTY : Z := AddrPS.a_target_run_6.             
Definition sfx_strS (trunc : bool) : Z := if trunc then S_STR_TRUNC else S_STR_EMPTY.
Definition ser_hS (h t : Z) : Z := (Z.lxor h t * S_FNV_PRIME) mod 2^64.

 
Lemma swrap32_idS : forall z, -2^31 <= z < 2^31 -> bv_swrap 32 z = z.
Proof.
  intros z Hz. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

Local Ltac unf := unfold slregs, S_FNV_PRIME, S_FNV_BASIS, S_VH_OFF, S_VH_END, S_JOIN, S_DSL_VNOTE, S_DSL_SERIALIZE, S_V_SNAP,
                         S_FMT_SNAP, S_FMT_SNAP_SLOT_NONE, S_FMT_SNAP_SLOT, S_STR_EMPTY, S_STR_TRUNC, S_SNAP_LOOP, S_SNAP_LOADS,
                         S_SNAP_INIT, S_SNAP_ITER, S_SNAP_RET, S_SNAP_NOSER_RA, S_SNAP_NEXT in *.



Lemma tr_snap_loopS : forall (post pre : list (Z * Z * Z)) (Q : machine_state -> Prop) (SPF hA acc : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SPF -> SPF + S_TR_FRAME <= 2^64 -> hA = SPF + 672 + 24 * Z.of_nat (length pre) ->
  rw_cells psegsS m hA (hcells post) ->
  (length pre + length post = 16)%nat -> post <> [] ->
  Forall (fun e : Z * Z * Z => let '(kd, _, _) := e in 0 <= kd < 2^31) post ->
  0 <= acc <= Z.of_nat (length pre) ->
  (forall y11 : word,
     evt psegsS Q (MS (slregs SPF x1 x3 x4 (Z_to_bv 64 (acc + live_cnt 0 post)) x6 x7 x8 (Z_to_bv 64 (SPF + 1056)) y11 x12 x13 x14
                          x15 x16 x17 x20 x25 x26 x28 x29 x30 x31) F (Z_to_bv 64 S_SNAP_LOADS) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 (Z_to_bv 64 acc) x6 x7 x8 (Z_to_bv 64 hA) x11 x12 x13 x14
                       x15 x16 x17 x20 x25 x26 x28 x29 x30 x31) F (Z_to_bv 64 S_SNAP_LOOP) fc None m (seg_rom psegsS)).
Proof.
  induction post as [|e post IH]; intros pre Q SPF hA acc m F fc x1 x3 x4 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31
    SP0 SPB EhA RW LEN NE FA ACC K; [exfalso; apply NE; reflexivity|].
  unfold S_TR_FRAME in SPB. unf.
  change (e :: post) with ([] ++ e :: post) in RW. apply (proj1 (hcells_split3 psegsS _ _ [] e post)) in RW. destruct RW as (_ & VE & RW2). cbn [Datatypes.length Z.of_nat] in VE, RW2.
  rewrite Z.mul_0_r, Z.add_0_r in VE, RW2. unfold hcell in VE.
  destruct e as [[kd p] n]. apply Forall_cons_iff in FA. destruct FA as [KD FA]. cbn [fst snd] in KD.
  cbn [Datatypes.length] in LEN.
   
  zstep. rewrite (sx32_small kd) by lia. zstep. zstep. zstep.
  assert (BE : Z.b2z (0 <? kd) = (if live_hit 0 kd then 1 else 0)).
  { unfold live_hit. cbn [Z.eqb orb andb]. destruct (Z.ltb_spec 0 kd); destruct (Z.eqb_spec kd 0); cbn; lia. }
  rewrite BE.
  set (b := if live_hit 0 kd then 1 else 0) in *.
  assert (BR : 0 <= b <= 1) by (subst b; destruct (live_hit 0 kd); lia).
  rewrite (swrap32_idS (acc + b)) by lia.
   
  zstep.
  destruct post as [|e' post'].
  - cbn [Datatypes.length Nat.add] in LEN. br_f Br. clear Br. cbn [live_cnt] in K. rewrite Z.add_0_r in K. subst b.
    replace (hA + 24) with (SPF + 1056) by lia. apply K.
  - cbn [Datatypes.length Nat.add] in LEN. br_t Br. clear Br.
    eapply (IH (pre ++ [(kd, p, n)]) Q SPF (hA + 24)); try first [exact SP0| unfold S_TR_FRAME; exact SPB| discriminate| exact FA| lia].
    + rewrite length_app. cbn [Datatypes.length Nat.add]. lia.
    + replace (hA + 24) with (hA + Z.of_nat 24) by lia. exact RW2.
    + rewrite length_app. cbn [Datatypes.length Nat.add]. lia.
    + rewrite length_app. cbn [Datatypes.length Nat.add]. pose proof (live_cnt_range 0 (e' :: post')) as LR. lia.
    + intros y11. cbn [live_cnt] in K. subst b. rewrite <- Z.add_assoc. apply K.
Qed.



Lemma tr_VS_headS : forall (Q : machine_state -> Prop) (SPF : Z) (v : vmc) (z0 : Z) (scr : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SPF -> SPF + S_TR_FRAME <= 2^64 -> VAT psegsS m (SPF + 480) v -> vmc_wf v -> mem_inv psegsS m ->
  rw_cells psegsS m SPF [C8 (Z_to_bv 64 z0); CB 64 scr] ->
  let live := live_cnt 0 (mv_h v) in
  (forall m', munch [(SPF, SPF + 8)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' SPF [C8 (Z_to_bv 64 live); CB 64 scr] -> VAT psegsS m' (SPF + 480) v ->
     evt psegsS Q (MS (slregs SPF (Z_to_bv 64 S_SNAP_INIT) x3 x4 (Z_to_bv 64 live) x6 x7 x8 (Z_to_bv 64 (SPF + 480)) (Z_to_bv 64 S_FMT_SNAP)
                          (Z_to_bv 64 (mv_digest v)) (Z_to_bv 64 (mv_steps v)) (Z_to_bv 64 (mv_n_ok v)) (Z_to_bv 64 (mv_n_liberr v)) (Z_to_bv 64 (mv_n_skip v))
                          (Z_to_bv 64 (mv_last_rc v)) x20 (Z_to_bv 64 S_STR_EMPTY) (Z_to_bv 64 S_STR_TRUNC) x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DSL_VNOTE) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_V_SNAP) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB V WF MI SCR. cbv zeta. intros K. unfold S_TR_FRAME in SPB. unf.
  pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF. unfold NHANDLES in HL.
  pose proof (wf_digest v WF) as R1. pose proof (wf_steps v WF) as R2. pose proof (wf_n_ok v WF) as R3. pose proof (wf_n_liberr v WF) as R4.
  pose proof (wf_n_skip v WF) as R5. pose proof (wf_last_rc v WF) as R6. unfold zu64, zi31 in R1, R2, R3, R4, R5, R6.
  pose proof (munch_refl [(SPF, SPF + 8)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. zstep. zstep. zstep. zstep. zstep.
  pose proof V as V0. apply (proj1 (VAT_hsplit psegsS _ (SPF + 480) v HL)) in V0. destruct V0 as (VLO & VH & VHI).
  assert (E672 : SPF + 672 = SPF + 672 + 24 * Z.of_nat (@Datatypes.length (Z * Z * Z) [])) by (cbn [Datatypes.length Z.of_nat]; lia).
  assert (ACC0 : 0 <= 0 <= Z.of_nat (@Datatypes.length (Z * Z * Z) [])) by (cbn [Datatypes.length Z.of_nat]; lia).
  eapply (tr_snap_loopS (mv_h v) [] Q SPF (SPF + 672)); [exact SP0| unfold S_TR_FRAME; exact SPB| exact E672| replace (SPF + 672) with (SPF + 480 + 192) by lia; exact VH
    | rewrite HL; reflexivity| intros E0; rewrite E0 in HL; cbn in HL; lia
    | eapply Forall_impl; [| exact HWF]; intros [[kd' p'] n'] H; cbn in H |- *; unfold zi31, zu64 in H; lia
    | exact ACC0|].
  intros y11. unf. rewrite Z.add_0_l.
  pose proof (live_cnt_range 0 (mv_h v)) as GR. rewrite HL in GR. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in GR.
  set (live := live_cnt 0 (mv_h v)) in *.
  clear VLO VH VHI. vat_open V.
   
  zstep. rewrite (sx32_small (mv_last_rc v)) by lia. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  eapply K; [exact MU| exact WM| exact MI| exact SCR| vat_close; exact V].
Qed.

 
Lemma tr_VS_initS : forall (Q : machine_state -> Prop) (SPF : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 672)) x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 0) x25 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_SNAP_ITER) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31) F (Z_to_bv 64 S_SNAP_INIT) fc None m (seg_rom psegsS)).
Proof. intros until x31. intros K. unf. zstep. zstep. exact K. Qed.

 
Lemma tr_N_stubS : forall (Q : machine_state -> Prop) (R : bvmap 5 word) (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  evt psegsS Q (MS R F (Z_to_bv 64 S_SNAP_NEXT) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS R F (Z_to_bv 64 S_SNAP_NOSER_RA) fc None m (seg_rom psegsS)).
Proof. intros Q R F fc m K. unf. zstep. exact K. Qed.

 
Lemma tr_VS_nextS : forall (Q : machine_state -> Prop) (SPF i : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SPF -> SPF + S_TR_FRAME <= 2^64 -> 0 <= i < 16 ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 672 + 24 * (i + 1))) x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 (i + 1)) x25 x26 x28 x29 x30 x31)
                 F (Z_to_bv 64 (if i + 1 <? 16 then S_SNAP_ITER else S_JOIN)) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 672 + 24 * i)) x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 i) x25 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_SNAP_NEXT) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB IR K. unfold S_TR_FRAME in SPB. unf.
  zstep. replace (SPF + 672 + 24 * i + 24) with (SPF + 672 + 24 * (i + 1)) by lia.
  zstep. rewrite (swrap32_idS (i + 1)) by lia.
  zstep. destruct (Z.lt_ge_cases (i + 1) 16) as [LT|GE].
  - br_t Br. clear Br. replace (i + 1 <? 16) with true in K by (symmetry; apply Z.ltb_lt; lia). exact K.
  - br_f Br. clear Br. replace (i + 1 <? 16) with false in K by (symmetry; apply Z.ltb_ge; lia). zstep. exact K.
Qed.



Lemma tr_VS_iterS : forall (Q : machine_state -> Prop) (SPF i kd p n h0 n0 t0 : Z) (rest : list byte) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SPF -> SPF + S_TR_FRAME <= 2^64 -> VAT psegsS m (SPF + 480) v -> vmc_wf v -> mem_inv psegsS m -> 0 <= i < 16 ->
  nth_error (mv_h v) (Z.to_nat i) = Some (kd, p, n) -> rw_cells psegsS m (SPF + 240) (ser_cells h0 n0 t0 rest) ->
  (kd = 0 ->
     evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 672 + 24 * i)) (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 i)
                          (Z_to_bv 64 S_STR_EMPTY) (Z_to_bv 64 S_STR_TRUNC) x28 x29 x30 x31) F (Z_to_bv 64 S_SNAP_NEXT) fc None m (seg_rom psegsS))) ->
  (kd <> 0 -> forall m', rw_cells psegsS m' (SPF + 240) (ser_cells S_FNV_BASIS 0 0 rest) -> munch [(SPF + 240, SPF + 260)] m m' -> wmono psegsS m m' ->
     mem_inv psegsS m' -> VAT psegsS m' (SPF + 480) v ->
     evt psegsS Q (MS (slregs SPF (Z_to_bv 64 S_SNAP_RET) x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 672 + 24 * i)) (Z_to_bv 64 kd) (Z_to_bv 64 p) (Z_to_bv 64 n)
                          (Z_to_bv 64 (SPF + 240)) x14 x15 x16 x17 (Z_to_bv 64 i) (Z_to_bv 64 S_STR_EMPTY) (Z_to_bv 64 S_STR_TRUNC) x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DSL_SERIALIZE) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 672 + 24 * i)) x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 i)
                       (Z_to_bv 64 S_STR_EMPTY) (Z_to_bv 64 S_STR_TRUNC) x28 x29 x30 x31) F (Z_to_bv 64 S_SNAP_ITER) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB V WF MI IR NTH HS KD KL. unfold S_TR_FRAME in SPB. unf. unfold ser_cells in HS.
  pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF. unfold NHANDLES in HL.
  pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
  pose proof (munch_refl [(SPF + 240, SPF + 260)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  pose proof V as V0.
  apply (proj1 (VAT_hsplit psegsS m (SPF + 480) v HL)) in V0. destruct V0 as (VLO & VH & VHI).
  destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
  apply (proj1 (hcells_split3 psegsS m (SPF + 480 + 192) pre (kd, p, n) post)) in VH. destruct VH as (VH1 & VE & VH2).
  rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE.
  replace (SPF + 480 + 192 + 24 * i) with (SPF + 672 + 24 * i) in VE by lia.
  remember (SPF + 672 + 24 * i) as hA eqn:EhA.
   
  zstep. rewrite (sx32_small kd) by lia. zstep.
  destruct (Z.eq_dec kd 0) as [K0|KN].
  { br_t Br. clear Br. subst kd. apply (KD eq_refl). }
  br_f Br. clear Br.
   
  clear VLO VH1 VH2 VHI. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  eapply (KL KN); [exact HS| exact MU| exact WM| exact MI|].
  unfold VAT in V |- *. eapply rw_cells_transport; [exact V| exact MU| exact WM| rewrite vcells_size; cbn; lia].
Qed.



Lemma tr_VS_retS : forall (Q : machine_state -> Prop) (SPF i r kd p n h n' t : Z) (rest : list byte) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SPF -> SPF + S_TR_FRAME <= 2^64 -> VAT psegsS m (SPF + 480) v -> vmc_wf v -> mem_inv psegsS m -> 0 <= i < 16 ->
  nth_error (mv_h v) (Z.to_nat i) = Some (kd, p, n) -> 0 <= r < 2^64 ->
  (r = 0 -> rw_cells psegsS m (SPF + 240) (ser_cells h n' t rest) /\ 0 <= h < 2^64 /\ 0 <= n' < 2^64 /\ (t = 0 \/ t = 1)) ->
  (r <> 0 ->
     evt psegsS Q (MS (slregs SPF (Z_to_bv 64 S_SNAP_NOSER_RA) x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 672 + 24 * i)) (Z_to_bv 64 (SPF + 480)) (Z_to_bv 64 S_FMT_SNAP_SLOT_NONE)
                          (Z_to_bv 64 i) (Z_to_bv 64 kd) x14 x15 x16 x17 (Z_to_bv 64 i) (Z_to_bv 64 S_STR_EMPTY) (Z_to_bv 64 S_STR_TRUNC) x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DSL_VNOTE) fc None m (seg_rom psegsS))) ->
  (r = 0 -> forall m', rw_cells psegsS m' (SPF + 240) (ser_cells (ser_hS h t) n' t rest) -> munch [(SPF + 240, SPF + 248)] m m' -> wmono psegsS m m' ->
     mem_inv psegsS m' -> VAT psegsS m' (SPF + 480) v ->
     evt psegsS Q (MS (slregs SPF (Z_to_bv 64 S_SNAP_NEXT) x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 672 + 24 * i)) (Z_to_bv 64 (SPF + 480)) (Z_to_bv 64 S_FMT_SNAP_SLOT)
                          (Z_to_bv 64 i) (Z_to_bv 64 kd) (Z_to_bv 64 n') (Z_to_bv 64 (ser_hS h t)) (Z_to_bv 64 (sfx_strS (negb (t =? 0)))) x17 (Z_to_bv 64 i)
                          (Z_to_bv 64 S_STR_EMPTY) (Z_to_bv 64 S_STR_TRUNC) x28 x29 x30 x31) F (Z_to_bv 64 S_DSL_VNOTE) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (slregs SPF (Z_to_bv 64 S_SNAP_RET) x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 672 + 24 * i)) (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 i)
                       (Z_to_bv 64 S_STR_EMPTY) (Z_to_bv 64 S_STR_TRUNC) x28 x29 x30 x31) F (Z_to_bv 64 S_SNAP_RET) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB V WF MI IR NTH RR PSC KN KS. unfold S_TR_FRAME in SPB. unf.
  pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF. unfold NHANDLES in HL.
  pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
  pose proof V as V0.
  apply (proj1 (VAT_hsplit psegsS m (SPF + 480) v HL)) in V0. destruct V0 as (VLO & VH & VHI).
  destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
  apply (proj1 (hcells_split3 psegsS m (SPF + 480 + 192) pre (kd, p, n) post)) in VH. destruct VH as (VH1 & VE & VH2).
  rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE.
  replace (SPF + 480 + 192 + 24 * i) with (SPF + 672 + 24 * i) in VE by lia.
  remember (SPF + 672 + 24 * i) as hA eqn:EhA. clear VLO VH1 VH2 VHI.
   
  zstep.
  destruct (Z.eq_dec r 0) as [R0|RN].
  2:{ br_f Br. clear Br.  
      zstep. rewrite (sx32_small kd) by lia. zstep. zstep. zstep. zstep. zstep. apply (KN RN). }
  br_t Br. clear Br. subst r.
  destruct (PSC eq_refl) as (HS & HR & NR & TR). clear PSC. unfold ser_cells in HS.
  pose proof (munch_refl [(SPF + 240, SPF + 248)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. rewrite (sx32_small t) by lia. zstep. zstep. zstep. zstep. zstep.
  replace (Z.b2z (0 <? t)) with t in * by (destruct TR as [-> | ->]; reflexivity).
  replace (Z_to_bv 64 (Z.lxor h t * 1099511628211) : word) with (Z_to_bv 64 (ser_hS h t) : word) in * by (unfold ser_hS, S_FNV_PRIME; apply Z_to_bv_mod64).
   
  zstep. zstep.
  destruct (Z.eq_dec t 0) as [T0|T1].
  - br_t Br. clear Br. zstep. rewrite (sx32_small kd) by lia. zstep. zstep. zstep. zstep. zstep. zstep.
    subst t. cbn [Z.eqb negb sfx_strS] in KS. unf. eapply (KS eq_refl); [exact HS| exact MU| exact WM| exact MI|].
    unfold VAT in V |- *. eapply rw_cells_transport; [exact V| exact MU| exact WM| rewrite vcells_size; cbn; lia].
  - br_f Br. clear Br. zstep. zstep. rewrite (sx32_small kd) by lia. zstep. zstep. zstep. zstep. zstep. zstep.
    replace (t =? 0) with false in KS by (symmetry; apply Z.eqb_neq; exact T1). cbn [negb sfx_strS] in KS. unf. eapply (KS eq_refl); [exact HS| exact MU| exact WM| exact MI|].
    unfold VAT in V |- *. eapply rw_cells_transport; [exact V| exact MU| exact WM| rewrite vcells_size; cbn; lia].
Qed.
