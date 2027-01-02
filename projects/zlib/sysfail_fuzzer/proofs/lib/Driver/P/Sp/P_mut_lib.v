(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_pieces.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import HgetModelS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P_DSL_REPORT : Z := AddrPS.f_dsl_report.
Definition P_REPORT_LOOP : Z := (addr! (AddrPS.f_dsl_report + 0x24)).
Definition P_DSL_HPUT : Z := AddrPS.f_dsl_hput.
Definition P_HPUT_RET : Z := (addr! (AddrPS.f_dsl_hput + 0x64)).      
Definition P_FMT_REPORT : Z := AddrPS.a_dsl_report_2.    
Definition P_DSL_NOTE' : Z := AddrPS.f_dsl_note.      
Definition P_FNV_BASIS_CELL : Z := AddrPS.a_dsl_report_1.  

Lemma nth_error_nth' {A} : forall (l : list A) i d, (i < length l)%nat -> nth_error l i = Some (nth i l d).
Proof. intros l i d H. rewrite (nth_error_nth' l d H). reflexivity. Qed.

Lemma land_ones64' : forall x, Z.land x 18446744073709551615 = x mod 2^64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia. Qed.

Lemma land15_mod : forall x, 0 <= x -> Z.land x 15 = x mod 16.
Proof. intros x Hx. change 15 with (Z.ones 4). rewrite Z.land_ones by lia. reflexivity. Qed.

 
 
 
Lemma unsigned_lit8' : forall b, 0 <= b < 256 -> bv_unsigned (Z_to_bv 8 b) = b.
Proof. intros b H. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8)%Z with 256. apply Z.mod_small. exact H. Qed.
Lemma fnv_step_mul' : forall h b, (Z_to_bv 64 (Z.lxor h b * 1099511628211) : word) = Z_to_bv 64 (DslBytes.fnv_step h b).
Proof. intros h b. unfold DslBytes.fnv_step, DslBytes.m64. change DslBytes.ones64 with (Z.ones 64). rewrite Z.land_ones by lia. unfold DslBytes.fnv_prime. rewrite Z.mul_comm. symmetry. apply Z_to_bv_mod64. Qed.
Lemma fnv_step_range'' : forall h b, 0 <= DslBytes.fnv_step h b < 2^64.
Proof. intros h b. unfold DslBytes.fnv_step, DslBytes.m64. change DslBytes.ones64 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. Qed.

 
Lemma tr_report_loop : forall (post pre : list Z) (Q : machine_state -> Prop) (A E h C : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  u8ro psegsS m A (F_fmt_fp_lib.zb (pre ++ post)) -> Forall (fun c => 0 <= c < 256) (pre ++ post) -> post <> [] ->
  E = A + zlength (pre ++ post) -> 0 <= A -> E < 2^64 -> 0 <= h < 2^64 -> C = A + zlength pre ->
  (forall y5 : word,
     evt psegsS Q (MS (mkR x1 x2 x3 x4 y5 x6 x7 x8 x9 x10 (Z_to_bv 64 E) x12 (Z_to_bv 64 E) x14 (Z_to_bv 64 (DslBytes.fnv_fold h post)) x16 (Z_to_bv 64 1099511628211)
                        x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 (addr! (AddrPS.f_dsl_report + 0x38))) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 E) x12 (Z_to_bv 64 C) x14 (Z_to_bv 64 h) x16 (Z_to_bv 64 1099511628211)
                     x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 P_REPORT_LOOP) fc None m (seg_rom psegsS)).
Proof.
  induction post as [|b post IH]; intros pre Q A E h C m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    PB BY NE EE A0 EB HR EC K; [exfalso; apply NE; reflexivity|]. unfold P_REPORT_LOOP in *. subst C.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB. unfold F_fmt_fp_lib.zb in PBB. rewrite length_map in PBB.
  assert (BYb : 0 <= b < 256) by (apply Forall_app in BY; destruct BY as [_ BY2]; apply Forall_cons_iff in BY2; tauto).
  assert (LEN : zlength (pre ++ b :: post) = zlength pre + 1 + zlength post) by (unfold zlength; rewrite length_app; cbn [length]; lia).
  pose proof (zlength_nonneg' pre) as LP. pose proof (zlength_nonneg' post) as LQ.
  assert (NB : nth_error (F_fmt_fp_lib.zb (pre ++ b :: post)) (Z.to_nat (zlength pre)) = Some (Z_to_bv 8 b : byte)).
  { unfold F_fmt_fp_lib.zb. rewrite nth_error_map. unfold zlength. rewrite Nat2Z.id, nth_error_app2, Nat.sub_diag by lia. reflexivity. }
  pose proof (u8ro_read psegsS _ A (F_fmt_fp_lib.zb (pre ++ b :: post)) (zlength pre) (Z_to_bv 8 b) (wa (A + zlength pre)) PB NB ltac:(lia) eq_refl) as RD0.
   
  zstep. cbn beta. rewrite (unsigned_lit8' b) by lia.
  zstep. zstep. zstep. rewrite fnv_step_mul'. pose proof (fnv_step_range'' h b) as HR1.
  zstep.
  destruct post as [|b' post'].
  - replace (zlength (@nil Z)) with 0 in * by reflexivity.
    br_f_by Br ltac:(rewrite ?land_ones64', ?Z.mod_small in Br by lia; lia). clear Br. cbn [DslBytes.fnv_fold fold_left] in K. replace (A + zlength pre + 1) with E by lia. apply K.
  - br_t_by Br ltac:(rewrite ?land_ones64', ?Z.mod_small in Br by lia; pose proof (zlength_nonneg' post'); unfold zlength in *; cbn [Datatypes.length] in *; lia). clear Br.
    rewrite ?land_ones64', ?Z.mod_small by lia.
    eapply (IH (pre ++ [b])); try first [exact A0| exact EB| exact HR1| discriminate].
    + rewrite <- app_assoc. cbn [app]. exact PB.
    + rewrite <- app_assoc. cbn [app]. exact BY.
    + rewrite <- app_assoc. cbn [app]. exact EE.
    + unfold zlength. rewrite length_app. cbn [length]. lia.
    + intros y5. cbn [DslBytes.fnv_fold fold_left] in K. apply K.
Qed.

 
Lemma tr_report : forall (Q : machine_state -> Prop) (vA wA rcv pA : Z) (bs : list Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  u8ro psegsS m pA (F_fmt_fp_lib.zb bs) -> Forall (fun c => 0 <= c < 256) bs -> 0 <= pA -> pA + zlength bs < 2^64 -> 0 <= rcv < 2^64 -> mem_inv psegsS m ->
  (forall y5 y17 : word,
     evt psegsS Q (MS (mkR x1 x2 x3 x4 y5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 P_FMT_REPORT) (Z_to_bv 64 wA) (Z_to_bv 64 rcv) (Z_to_bv 64 (zlength bs))
                          (Z_to_bv 64 (DslBytes.fnv64 bs)) (Z_to_bv 64 rcv) y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 P_DSL_NOTE') fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 wA) (Z_to_bv 64 rcv) (Z_to_bv 64 pA) (Z_to_bv 64 (zlength bs)) x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_DSL_REPORT) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros PB BY A0 AB RB MI K. unfold P_DSL_REPORT, P_DSL_NOTE', P_FMT_REPORT in *.
  pose proof (zlength_nonneg' bs) as LB.
   
  zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec (zlength bs) 0) as [Z0|NZ].
  - br_t Br. clear Br.  
    zstep. zstep. zstep. zstep. zstep.
    assert (E : bs = []) by (destruct bs; [reflexivity| unfold zlength in Z0; cbn in Z0; lia]). subst bs.
    change (DslBytes.fnv64 []) with 1469598103934665603 in K. apply K.
  - br_f Br. clear Br.
     
    zstep. zstep. zstep. zstep. zstep.
    eapply (tr_report_loop bs [] Q pA (pA + zlength bs) 1469598103934665603 pA m F fc); try first [exact PB| exact BY| lia| reflexivity].
    + intros E. subst bs. apply NZ. reflexivity.
    + unfold zlength. cbn [length app]. lia.
    + intros y5.   zstep. zstep. zstep. zstep. zstep.
      unfold DslBytes.fnv64. change DslBytes.fnv_basis with 1469598103934665603. apply K.
Qed.

 
 
 
 
Definition hput_frame (x20 x19 x18 x9 x8 x1 : word) : list cell := [C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

Lemma tr_hput1 : forall (Q : machine_state -> Prop) (sp vA lo kind p n : Z) (v : vmc) (payload : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsS m vA v -> vmc_wf v -> mem_inv psegsS m -> sp + 48 <= vA -> vA + 648 <= 2^64 -> sp mod 16 = 0 ->
  u8ro psegsS m (mv_prog v) payload -> Z.of_nat (length payload) = mv_prog_len v -> mv_prog v + mv_prog_len v <= lo ->
  mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v ->
  stk psegsS m lo sp -> AddrPS.img_hi <= lo -> lo + 48 <= sp ->
  0 <= kind < 2^31 -> 0 <= p < 2^64 -> 0 <= n < 2^64 ->
  let slot := chb v payload mod 16 in let v' := set_pc v (chpc v) in
  (forall (m' : word -> option byte) (y12 : word),
     VAT psegsS m' vA v' -> rw_cells psegsS m' (sp - 48) (hput_frame x20 x19 x18 x9 x8 x1) -> stk psegsS m' lo (sp - 48) ->
     munch [(vA + 16, vA + 24); (sp - 48, sp)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 P_HPUT_RET) (Z_to_bv 64 (sp - 48)) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 p) (Z_to_bv 64 vA) (Z_to_bv 64 slot) y12
                          (Z_to_bv 64 n) x14 x15 x16 x17 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 slot) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 S_DSL_HCLEAR) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 p) (Z_to_bv 64 n) x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_DSL_HPUT) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros V WF MI SV VB SP16 PB PL PLO PCFE FEPL ST LO0 LO KI PR NR. cbv zeta. intros K.
  unfold P_DSL_HPUT, P_HPUT_RET, S_DSL_HCLEAR in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R5. unfold zu64 in R1, R2, R5.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB. pose proof (chb_range v payload) as CBR.
  assert (LOz : 0 <= lo) by (destruct ST as [? _]; assumption).
  pose proof (munch_refl [(vA + 16, vA + 24); (sp - 48, sp)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  vat_open V.
   
  zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep. zstep.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  assert (JOIN : forall mj (y10 y11 y12 : word),
    VAT psegsS mj vA (set_pc v (chpc v)) -> rw_cells psegsS mj (sp - 48) (hput_frame x20 x19 x18 x9 x8 x1) -> stk psegsS mj lo (sp - 48) ->
    munch [(vA + 16, vA + 24); (sp - 48, sp)] m mj -> wmono psegsS m mj -> mem_inv psegsS mj ->
    evt psegsS Q (MS (mkR x1 (Z_to_bv 64 (sp - 48)) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 p) y10 y11 y12
                          (Z_to_bv 64 n) x14 x15 x16 x17 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 (chb v payload mod 16)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 (addr! (AddrPS.f_dsl_hput + 0x58))) fc None mj (seg_rom psegsS))).
  { intros mj y10 y11 y12 V1 FR1 ST1 MU1 WM1 MI1.   zstep. zstep. zstep.
    eapply K; [exact V1| exact FR1| exact ST1| exact MU1| exact WM1| exact MI1]. }
  unfold chb, chpc in *.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
  - br_f Br. clear Br.
     
    zstep. zstep. zstep. zstep.
    destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (bb & NB & ZB).
    pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v) bb (wa (mv_prog v + mv_pc v)) PB NB ltac:(lia) eq_refl) as RD.
    zstep. cbn beta. rewrite <- ZB. zstep. rewrite land15_mod by (apply zbyte_at_range). zstep.
    eapply JOIN; [unfold set_pc; vat_close; exact V| exact FR| exact ST| exact MU| exact WM| exact MI].
  - br_t Br. clear Br.   zstep.
    change (Z_to_bv 64 0) with (Z_to_bv 64 (0 mod 16) : word).
    eapply JOIN; [| exact FR| exact ST| exact MU| exact WM| exact MI].
    replace (set_pc v (mv_pc v)) with v by (destruct v; reflexivity). vat_close. exact V.
Qed.

 
 
 
Lemma set_nth_split' {A} : forall (l : list A) i v, (i < length l)%nat -> set_nth i l v = firstn i l ++ v :: skipn (S i) l.
Proof.
  intros l. induction l as [|a l IH]; intros i v H; cbn in H; [lia|].
  destruct i as [|i]; cbn; [reflexivity|]. rewrite IH by lia. reflexivity.
Qed.

Lemma tr_hput2 : forall (Q : machine_state -> Prop) (sq vA lo kind p n slot : Z) (v : vmc)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (ra s0 s1 s2 s3 s4 : word) (x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsS m vA v -> vmc_wf v -> mem_inv psegsS m -> sq + 96 <= vA -> vA + 648 <= 2^64 ->
  rw_cells psegsS m sq (hput_frame s4 s3 s2 s1 s0 ra) -> stk psegsS m lo sq -> AddrPS.img_hi <= lo -> lo <= sq ->
  0 <= kind < 2^31 -> 0 <= p < 2^64 -> 0 <= n < 2^64 -> 0 <= slot < 16 ->
  (forall (m' : word -> option byte) (y10 : word),
     VAT psegsS m' vA (set_h v (set_nth (Z.to_nat slot) (mv_h v) (kind, p, n))) -> stk psegsS m' lo (sq + 48) ->
     munch [(vA + 192 + 24 * slot, vA + 192 + 24 * slot + 24)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR ra (Z_to_bv 64 (sq + 48)) x3 x4 x5 x6 x7 s0 s1 y10 x11 x12 x13 x14 x15 x16 x17 s2 s3 s4 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (ret_pc ra) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 P_HPUT_RET) (Z_to_bv 64 sq) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 p) x10 x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 slot) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_HPUT_RET) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros V WF MI SV VB FR ST LO0 LO KI PR NR SR K. unfold P_HPUT_RET in *.
  pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF. unfold NHANDLES in HL.
  assert (LOz : 0 <= lo) by (destruct ST as [? _]; assumption).
  pose proof (munch_refl [(vA + 192 + 24 * slot, vA + 192 + 24 * slot + 24)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  apply (proj1 (VAT_hsplit psegsS m vA v HL)) in V. destruct V as (VLO & VH & VHI).
  destruct (nth_error_split (mv_h v) (Z.to_nat slot) (nth (Z.to_nat slot) (mv_h v) hzero) ltac:(apply nth_error_nth'; lia)) as (pre & post & EHS & LPRE).
  rewrite EHS in VH. apply (proj1 (hcells_split3 psegsS m (vA + 192) pre _ post)) in VH. destruct VH as (VH1 & VE & VH2).
  rewrite LPRE, Z2Nat.id in VE, VH2 by lia.
  destruct (nth (Z.to_nat slot) (mv_h v) hzero) as [[kd p0] n0] eqn:EE. unfold hcell in VE.
  remember (vA + 24 * slot) as hB eqn:EhB.
  replace (vA + 192 + 24 * slot) with (hB + 192) in VE, MU by lia.
  replace (vA + 192 + 24 * slot + 24) with (hB + 192 + 24) in MU by lia.
   
  zstep. zstep. zstep. zstep.
  match goal with |- context [Z_to_bv 64 (vA + ?e)] =>
    replace (vA + e) with hB by (rewrite !Z.shiftl_mul_pow2 by lia; rewrite ?land_ones64'; rewrite ?(Z.mod_small (slot * 2 ^ 3)), ?(Z.mod_small (slot * 2 ^ 5)) by lia; lia) end.
   
  pose proof (conj VLO (conj VH1 (conj VH2 (conj VHI FR)))) as KEEP. clear VLO VH1 VH2 VHI FR.
  zstep. zstep. zstep.
  destruct KEEP as (VLO & VH1 & VH2 & VHI & FR).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    assert (FR' : rw_cells psegsS mx sq (hput_frame s4 s3 s2 s1 s0 ra)) by (eapply rw_cells_transport; [exact FR| exact MU| exact WM| cbn; lia]);
    assert (V' : VAT psegsS mx vA (set_h v (set_nth (Z.to_nat slot) (mv_h v) (kind, p, n)))) end.
  { assert (HC : set_nth (Z.to_nat slot) (mv_h v) (kind, p, n) = pre ++ (kind, p, n) :: post).
    { rewrite set_nth_split' by lia. rewrite EHS at 1. rewrite firstn_app, LPRE, firstn_all2, Nat.sub_diag by lia. cbn [firstn]. rewrite app_nil_r.
      rewrite EHS. rewrite skipn_app, LPRE. replace (S (Z.to_nat slot) - Z.to_nat slot)%nat with 1%nat by lia.
      rewrite (skipn_all2 pre) by lia. reflexivity. }
    assert (HCL : length (set_nth (Z.to_nat slot) (mv_h v) (kind, p, n)) = NHANDLES) by (rewrite length_set_nth; unfold NHANDLES; lia).
    apply (proj2 (VAT_hsplit psegsS _ vA (set_h v (set_nth (Z.to_nat slot) (mv_h v) (kind, p, n))) HCL)).
    cbn [mv_h set_h]. rewrite HC.
    split; [| split].
    - eapply rw_cells_transport; [exact VLO| exact MU| exact WM| cbn; lia].
    - apply (proj2 (hcells_split3 psegsS _ (vA + 192) pre (kind, p, n) post)). rewrite LPRE, Z2Nat.id by lia.
      split; [| split].
      + eapply rw_cells_transport; [exact VH1| exact MU| exact WM| cbn; rewrite hcells_size, LPRE, Nat2Z.inj_mul, Z2Nat.id by lia; cbn; lia].
      + unfold hcell. replace (vA + 192 + 24 * slot) with (hB + 192) by lia. assumption.
      + eapply rw_cells_transport; [exact VH2| exact MU| exact WM| cbn; lia].
    - eapply rw_cells_transport; [exact VHI| exact MU| exact WM| cbn; lia]. }
  clear FR. rename FR' into FR.
   
  unfold hput_frame in FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST (sq + 48). zstep.
  replace (hB + 192) with (vA + 192 + 24 * slot) in MU by lia. replace (hB + 192 + 24) with (vA + 192 + 24 * slot + 24) in MU by lia.
  eapply K; [exact V'| exact ST| exact MU| exact WM| exact MI].
Qed.
