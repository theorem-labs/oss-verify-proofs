(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Bytes.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require dsl_frame_hdr_spec_r2.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
#[local] Abbreviation hbyte := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hbyte_r2 (only parsing).
#[local] Abbreviation frame_hdr_fun := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.frame_hdr_fun_r2 (only parsing).
#[local] Abbreviation hdr_raw := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_raw_r2 (only parsing).
#[local] Abbreviation hdr_pc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_pc_r2 (only parsing).
#[local] Abbreviation hdr_fe := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_fe_r2 (only parsing).
#[local] Abbreviation hdr_post_vmc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_post_vmc_r2 (only parsing).
#[local] Abbreviation hdr_pre := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.fetch_pre_r2 (only parsing).
#[local] Abbreviation FRAME_HDR_STMT := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.dsl_frame_hdr_spec_r2_stmt (only parsing).

 
Definition SU_U0_BODY : Z := (addr! (AddrUS.f_target_run + 0x9b0)).    
Definition SU_U0_T98 : Z := (addr! (AddrUS.f_target_run + 0x9fc)).     
Definition SU_U0_TAIL : Z := (addr! (AddrUS.f_target_run + 0xa08)).    
Definition SU_FMT_UNREACHED : Z := AddrUS.a_target_run_37.             

Local Ltac unf := unfold slregsSU, SU_VH_OFF, SU_VH_END, SU_FNV_BASIS, SU_FNV_PRIME, SU_U0_BODY, SU_U0_T98, SU_U0_TAIL, SU_TD_HEAD,
  SU_UNREACHED, SU_DSL_VNOTE, SU_FMT_UNREACHED in *.

 
Lemma tr_U0_entrySU : forall (Q : machine_state -> Prop) (SPF rep : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 0) x25 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 SU_U0_BODY) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 SU_UNREACHED) fc None m (seg_rom psegsUS)).
Proof. intros until x31. intros K. unf. zstep. exact K. Qed.

 
Lemma tr_U0_t98SU : forall (Q : machine_state -> Prop) (SPF rep lo n : Z) (v1 : vmc) (payload : list byte) (m0 m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x25 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SPF -> SPF + 1184 <= 2^64 -> VAT psegsUS m (SPF + 432) v1 -> vmc_wf v1 -> mem_inv psegsUS m ->
  munch [(SPF + 432 + 16, SPF + 432 + 40); (SPF - 32, SPF)] m0 m -> wmono psegsUS m0 m -> stk psegsUS m lo SPF -> lo <= SPF ->
  u8ro psegsUS m (mv_prog v1) payload -> Z.of_nat (length payload) = mv_prog_len v1 ->
  (mv_prog v1 + mv_prog_len v1 <= SPF + 432 \/ SPF + 432 + VSIZE <= mv_prog v1) ->
  (forall (m' : word -> option byte), mv_frame_end v1 < mv_prog_len v1 ->
     VAT psegsUS m' (SPF + 432) (set_pc v1 (mv_frame_end v1)) -> u8ro psegsUS m' (mv_prog v1) payload -> stk psegsUS m' lo SPF ->
     munch [(SPF + 432 + 16, SPF + 432 + 40); (SPF - 32, SPF)] m0 m' -> wmono psegsUS m0 m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 (Z_to_bv 64 (mv_prog_len v1)) (Z_to_bv 64 (mv_frame_end v1)) x12 x13 x14 x15 x16 x17
                          (Z_to_bv 64 n) x25 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_U0_BODY) fc None m' (seg_rom psegsUS))) ->
  (forall (m' : word -> option byte), mv_prog_len v1 <= mv_frame_end v1 ->
     VAT psegsUS m' (SPF + 432) (set_pc v1 (mv_frame_end v1)) -> u8ro psegsUS m' (mv_prog v1) payload -> stk psegsUS m' lo SPF ->
     munch [(SPF + 432 + 16, SPF + 432 + 40); (SPF - 32, SPF)] m0 m' -> wmono psegsUS m0 m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 (Z_to_bv 64 (mv_prog_len v1)) (Z_to_bv 64 (mv_frame_end v1)) x12 x13 x14 x15 x16 x17
                          (Z_to_bv 64 n) x25 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_U0_TAIL) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 (Z_to_bv 64 (mv_frame_end v1)) x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 n) x25 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 SU_U0_T98) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB V WF MI MU WM ST LOS PB PL SEP K1 K2. unf. unfold VSIZE in SEP.
  pose proof (wf_prog_len v1 WF) as R1. pose proof (wf_frame_end v1 WF) as R2. pose proof (wf_prog v1 WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  vat_open V.
   
  zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_frame_end v1) (mv_prog_len v1)) as [LT|GE].
  - br_t Br. clear Br. eapply K1; [exact LT| vat_close; exact V| exact PB| exact ST| exact MU| exact WM| exact MI].
  - br_f Br. clear Br. eapply K2; [exact GE| vat_close; exact V| exact PB| exact ST| exact MU| exact WM| exact MI].
Qed.



Definition utail_vmcSU (v : vmc) (n : Z) : vmc :=
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v) (mv_saw_liberr v) (mv_last_rc v) (mv_n_chk v + n) (mv_n_fail v + n)
      1 (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (mv_digest v) (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).

Lemma tr_U0_tailSU : forall (Q : machine_state -> Prop) (SPF rep n : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x25 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SPF -> SPF + 1184 <= 2^64 -> 0 <= n -> mv_n_chk v + n < 2^64 -> mv_n_fail v + n < 2^64 ->
  VAT psegsUS m (SPF + 432) v -> vmc_wf v -> mem_inv psegsUS m ->
  (n = 0 -> evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 n) x25 x27 x28 x29 x30 x31)
                               F (Z_to_bv 64 SU_TD_HEAD) fc None m (seg_rom psegsUS))) ->
  (forall (m' : word -> option byte), n <> 0 ->
     VAT psegsUS m' (SPF + 432) (utail_vmcSU v n) -> munch [(SPF + 552, SPF + 572)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 SU_TD_HEAD) x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 432)) (Z_to_bv 64 SU_FMT_UNREACHED)
                          (Z_to_bv 64 n) (Z_to_bv 64 (mv_step_max v)) x14 x15 x16 x17 (Z_to_bv 64 n) x25 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_DSL_VNOTE) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 n) x25 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 SU_U0_TAIL) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB N0 B1 B2 V WF MI K0 K1. unf.
  pose proof (munch_refl [(SPF + 552, SPF + 572)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  pose proof (wf_n_chk v WF) as R1. pose proof (wf_n_fail v WF) as R2. pose proof (wf_step_max v WF) as R3. unfold zu64 in R1, R2, R3.
   
  zstep. destruct (Z.eq_dec n 0) as [E0|NE0].
  { br_t Br. clear Br. apply (K0 E0). }
  br_f Br. clear Br.
  vat_open V.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  eapply (K1 _ NE0); [unfold utail_vmcSU; vat_close; exact V| exact MU| exact WM| exact MI].
Qed.

 
 
 
Lemma hbyte_rangeSU : forall pl payload pc, 0 <= pc <= pl ->
  0 <= fst (hbyte pl payload pc) < 256 /\ pc <= snd (hbyte pl payload pc) <= pl.
Proof.
  intros pl payload pc H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hbyte_r2.
  destruct (Z.ltb_spec pc pl); cbn [fst snd].
  - pose proof (zbyte_at_range payload pc). lia.
  - lia.
Qed.

Lemma frame_hdr_fun_boundsSU : forall pl payload pc0, 0 <= pc0 <= pl ->
  0 <= hdr_raw pl payload pc0 < 256 /\ pc0 <= hdr_pc pl payload pc0 <= hdr_fe pl payload pc0 /\ hdr_fe pl payload pc0 <= pl.
Proof.
  intros pl payload pc0 H0.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_raw_r2,
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_pc_r2,
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_fe_r2,
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.frame_hdr_fun_r2.
  pose proof (hbyte_rangeSU pl payload pc0 H0) as [R1 P1].
  destruct (hbyte pl payload pc0) as [raw pc1]; cbn [fst snd] in R1, P1.
  pose proof (hbyte_rangeSU pl payload pc1 ltac:(lia)) as [R2 P2].
  destruct (hbyte pl payload pc1) as [lenb pc2]; cbn [fst snd] in R2, P2.
  destruct (lenb =? 255).
  - pose proof (hbyte_rangeSU pl payload pc2 ltac:(lia)) as [R3 P3].
    destruct (hbyte pl payload pc2) as [lo pc3]; cbn [fst snd] in R3, P3.
    pose proof (hbyte_rangeSU pl payload pc3 ltac:(lia)) as [R4 P4].
    destruct (hbyte pl payload pc3) as [hi pc4]; cbn [fst snd] in R4, P4.
    destruct (Z.leb_spec (lo + 256 * hi) (pl - pc4)); lia.
  - destruct (Z.leb_spec lenb (pl - pc2)); lia.
Qed.

Lemma hdr_post_wfSU : forall v payload, vmc_wf v -> mv_pc v <= mv_prog_len v -> vmc_wf (hdr_post_vmc v payload).
Proof.
  intros v payload WF LE. pose proof (wf_pc v WF) as R1. pose proof (wf_prog_len v WF) as R2. unfold zu64 in R1, R2.
  pose proof (frame_hdr_fun_boundsSU (mv_prog_len v) payload (mv_pc v) ltac:(lia)) as (A & B & C).
  destruct WF; split; cbn; try assumption; unfold zu64; lia.
Qed.

 
 
 
Definition ucntSU (pl : Z) (payload : list byte) (pc : Z) : Z :=
  let '(raw, pc', fe) := frame_hdr_fun pl payload pc in
  if raw =? 255 then (if fe =? pc' then 1 else if Z.lor (zbyte_at payload pc') 8 =? 8 then 0 else 1) else 0.

Lemma ucnt_rangeSU : forall pl payload pc, 0 <= ucntSU pl payload pc <= 1.
Proof.
  intros. unfold ucntSU. destruct (frame_hdr_fun pl payload pc) as [[raw pc'] fe].
  destruct (raw =? 255); [| lia]. destruct (fe =? pc'); [lia|]. destruct (Z.lor (zbyte_at payload pc') 8 =? 8); lia.
Qed.

Lemma hdr_fe_gtSU : forall pl payload pc, 0 <= pc < pl -> pc < hdr_fe pl payload pc.
Proof.
  intros pl payload pc H.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_fe_r2,
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.frame_hdr_fun_r2.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hbyte_r2 at 1.
  replace (pc <? pl) with true by (symmetry; apply Z.ltb_lt; lia).
  pose proof (hbyte_rangeSU pl payload (pc + 1) ltac:(lia)) as [R2 P2]. destruct (hbyte pl payload (pc + 1)) as [lenb pc2]. cbn [fst snd] in R2, P2.
  destruct (lenb =? 255).
  - pose proof (hbyte_rangeSU pl payload pc2 ltac:(lia)) as [R3 P3]. destruct (hbyte pl payload pc2) as [lo8 pc3]. cbn [fst snd] in R3, P3.
    pose proof (hbyte_rangeSU pl payload pc3 ltac:(lia)) as [R4 P4]. destruct (hbyte pl payload pc3) as [hi8 pc4]. cbn [fst snd] in R4, P4.
    destruct (Z.leb_spec (lo8 + 256 * hi8) (pl - pc4)); lia.
  - destruct (Z.leb_spec lenb (pl - pc2)); lia.
Qed.

 
Definition ubody_vmcSU (v : vmc) (payload : list byte) : vmc :=
  let v1 := hdr_post_vmc v payload in set_pc v1 (mv_frame_end v1).

Lemma ubody_wfSU : forall v payload, vmc_wf v -> mv_pc v <= mv_prog_len v -> vmc_wf (ubody_vmcSU v payload).
Proof.
  intros v payload WF LE. pose proof (hdr_post_wfSU v payload WF LE) as W1. unfold ubody_vmcSU.
  pose proof (wf_frame_end _ W1) as R. destruct W1; split; cbn in *; try assumption.
Qed.

Local Ltac fix_ret :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?q)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 q)) with (Z_to_bv 64 q) by (symmetry; apply ret_pc_even; [lia| reflexivity])
  end.

Section Body.
  Hypothesis frame_hdr : FRAME_HDR_STMT.

   
  Lemma tr_U0_bodySU : forall (Q : machine_state -> Prop) (SPF rep lo n : Z) (v : vmc) (payload : list byte) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x25 x27 x28 x29 x30 x31 : word),
    AddrUS.img_hi <= SPF -> SPF + 1184 <= 2^64 -> 0 <= n -> n + 1 < 2^64 ->
    stk psegsUS m lo SPF -> lo + 32 <= SPF -> mv_prog v + mv_prog_len v <= lo ->
    VAT psegsUS m (SPF + 432) v -> u8ro psegsUS m (mv_prog v) payload -> mem_inv psegsUS m -> hdr_pre (SPF + 432) v payload ->
    mv_pc v < mv_prog_len v ->
     
    (forall (m' : word -> option byte) (y1 y10 y11 y12 y13 y14 : word), hdr_fe (mv_prog_len v) payload (mv_pc v) < mv_prog_len v ->
       VAT psegsUS m' (SPF + 432) (ubody_vmcSU v payload) -> u8ro psegsUS m' (mv_prog v) payload -> stk psegsUS m' lo SPF ->
       munch [(SPF + 432 + 16, SPF + 432 + 40); (SPF - 32, SPF)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       evt psegsUS Q (MS (slregsSU SPF rep y1 x3 x4 x5 x6 x7 y10 y11 y12 y13 y14 x15 x16 x17
                            (Z_to_bv 64 (n + ucntSU (mv_prog_len v) payload (mv_pc v))) x25 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 SU_U0_BODY) fc None m' (seg_rom psegsUS))) ->
     
    (forall (m' : word -> option byte) (y1 y10 y11 y12 y13 y14 : word), mv_prog_len v <= hdr_fe (mv_prog_len v) payload (mv_pc v) ->
       VAT psegsUS m' (SPF + 432) (ubody_vmcSU v payload) -> u8ro psegsUS m' (mv_prog v) payload -> stk psegsUS m' lo SPF ->
       munch [(SPF + 432 + 16, SPF + 432 + 40); (SPF - 32, SPF)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       evt psegsUS Q (MS (slregsSU SPF rep y1 x3 x4 x5 x6 x7 y10 y11 y12 y13 y14 x15 x16 x17
                            (Z_to_bv 64 (n + ucntSU (mv_prog_len v) payload (mv_pc v))) x25 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 SU_U0_TAIL) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 n) x25 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_U0_BODY) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros SP0 SPB N0 N1 ST LO SEPP V PB MI PRE PCLT K1 K2.
    pose proof PRE as (WF & AL & VP & VB & PL & PCPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_pc v WF) as R3. pose proof (wf_prog_len v WF) as R4. pose proof (wf_prog v WF) as R5. unfold zu64 in R3, R4, R5.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    pose proof (frame_hdr_fun_boundsSU (mv_prog_len v) payload (mv_pc v) ltac:(lia)) as (HB1 & HB2 & HB3).
    pose proof (hdr_fe_gtSU (mv_prog_len v) payload (mv_pc v) ltac:(lia)) as HG.
     
    assert (T98 : forall (c : Z) (mq : word -> option byte) (z1 w10 w12 w13 w14 : word), c = n + ucntSU (mv_prog_len v) payload (mv_pc v) ->
      VAT psegsUS mq (SPF + 432) (hdr_post_vmc v payload) -> mem_inv psegsUS mq ->
      munch [(SPF + 432 + 16, SPF + 432 + 40); (SPF - 32, SPF)] m mq -> wmono psegsUS m mq ->
      u8ro psegsUS mq (mv_prog v) payload -> stk psegsUS mq lo SPF ->
      evt psegsUS Q (MS (slregsSU SPF rep z1 x3 x4 x5 x6 x7 w10 (Z_to_bv 64 (hdr_fe (mv_prog_len v) payload (mv_pc v))) w12 w13 w14
                           x15 x16 x17 (Z_to_bv 64 c) x25 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_U0_T98) fc None mq (seg_rom psegsUS))).
    { intros c mq z1 w10 w12 w13 w14 -> Vq MIq MUq WMq PBq STq.
      eapply (tr_U0_t98SU Q SPF rep lo (n + ucntSU (mv_prog_len v) payload (mv_pc v)) (hdr_post_vmc v payload) payload m mq F fc);
        [lia| lia| exact Vq| apply (hdr_post_wfSU v payload WF); lia| exact MIq| exact MUq| exact WMq| exact STq| lia| exact PBq| exact PL| exact SEP| |].
      - intros m' LT V' PB' ST' MU' WM' MI'. eapply K1; [exact LT| exact V'| exact PB'| exact ST'| exact MU'| exact WM'| exact MI'].
      - intros m' GE V' PB' ST' MU' WM' MI'. eapply K2; [exact GE| exact V'| exact PB'| exact ST'| exact MU'| exact WM'| exact MI']. }
    unfold slregsSU, SU_VH_OFF, SU_VH_END, SU_FNV_BASIS, SU_FNV_PRIME, SU_U0_BODY in K1, K2, T98 |- *.
     
    zstep. zstep.
    eapply evt_cut.
    { eapply (frame_hdr SPF (SPF + 432) v payload lo m F fc); [exact V| exact PB| exact MI| exact PRE| exact ST| lia| lia| lia]. }
    intros ms' (y11 & y12 & y13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1 & ST1).
    fix_ret.
    vat_open V1. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_post_vmc_r2 in V1. vmcbn_in V1.
    set (raw := hdr_raw (mv_prog_len v) payload (mv_pc v)) in *.
    set (pc' := hdr_pc (mv_prog_len v) payload (mv_pc v)) in *.
    set (fe := hdr_fe (mv_prog_len v) payload (mv_pc v)) in *.
    assert (UC : ucntSU (mv_prog_len v) payload (mv_pc v) =
                 (if raw =? 255 then (if fe =? pc' then 1 else if Z.lor (zbyte_at payload pc') 8 =? 8 then 0 else 1) else 0)).
    { unfold ucntSU. subst raw pc' fe.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_raw_r2,
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_pc_r2,
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_fe_r2.
      destruct (frame_hdr_fun (mv_prog_len v) payload (mv_pc v)) as [[a b] c]. reflexivity. }
     
    zstep. zstep.
    destruct (Z.eqb_spec raw 255) as [E255|N255].
    2:{  
        br_t Br. clear Br.
        apply (T98 n); [rewrite UC; replace (raw =? 255) with false by (symmetry; apply Z.eqb_neq; exact N255); lia
                       | vat_close; exact V1| exact MI1| exact MU1| exact WM1| exact PB1| exact ST1]. }
    br_f Br. clear Br.
     
    zstep. zstep.
    destruct (Z.eqb_spec fe pc') as [EQ|NE].
    { br_t Br. clear Br.   zstep.
      apply (T98 (n + 1)); [rewrite UC; replace (raw =? 255) with true by (symmetry; apply Z.eqb_eq; exact E255);
                             replace (fe =? pc') with true by (symmetry; apply Z.eqb_eq; exact EQ); lia
                           | vat_close; exact V1| exact MI1| exact MU1| exact WM1| exact PB1| exact ST1]. }
    br_f Br. clear Br.
    assert (PCLT' : pc' < mv_prog_len v) by lia.
     
    zstep. zstep. zstep. br_f K2b. clear K2b.
     
    zstep. zstep. zstep. rewrite (ptr_guard_xor (mv_prog v) (mv_prog v + pc')) by lia.
    zstep. br_f K3. clear K3.
    zstep. br_f K4. clear K4.
     
    destruct (nth_error_in payload pc' ltac:(lia) ltac:(lia)) as (b & NB & ZB).
    pose proof (u8ro_read psegsUS _ (mv_prog v) payload pc' b (wa (mv_prog v + pc')) PB1 NB ltac:(lia) eq_refl) as RD.
    pose proof (zbyte_at_range payload pc') as BR.
    pose proof (Bytes.lor_lt_pow2 (zbyte_at payload pc') 8 8 ltac:(change (2^8) with 256; lia) ltac:(cbn; lia)) as LR. change (2^8) with 256 in LR.
    zstep. zstep. zstep. zstep. rewrite <- ZB.
    destruct (Z.eqb_spec (Z.lor (zbyte_at payload pc') 8) 8) as [B8|NB8].
    - br_t Br. clear Br.
      apply (T98 n); [rewrite UC; replace (raw =? 255) with true by (symmetry; apply Z.eqb_eq; exact E255);
                      replace (fe =? pc') with false by (symmetry; apply Z.eqb_neq; exact NE);
                      replace (Z.lor (zbyte_at payload pc') 8 =? 8) with true by (symmetry; apply Z.eqb_eq; exact B8); lia
                     | vat_close; exact V1| exact MI1| exact MU1| exact WM1| exact PB1| exact ST1].
    - br_f Br. clear Br.   zstep.
      apply (T98 (n + 1)); [rewrite UC; replace (raw =? 255) with true by (symmetry; apply Z.eqb_eq; exact E255);
                            replace (fe =? pc') with false by (symmetry; apply Z.eqb_neq; exact NE);
                            replace (Z.lor (zbyte_at payload pc') 8 =? 8) with false by (symmetry; apply Z.eqb_neq; exact NB8); lia
                           | vat_close; exact V1| exact MI1| exact MU1| exact WM1| exact PB1| exact ST1].
  Qed.

   
  Fixpoint uloopvSU (fuel : nat) (v : vmc) (payload : list byte) (n : Z) : Z * vmc :=
    match fuel with
    | O => (n, v)
    | S f => let n' := n + ucntSU (mv_prog_len v) payload (mv_pc v) in
             let v' := ubody_vmcSU v payload in
             if hdr_fe (mv_prog_len v) payload (mv_pc v) <? mv_prog_len v then uloopvSU f v' payload n' else (n', v')
    end.

  Lemma ubody_factsSU : forall v payload, vmc_wf v -> 0 <= mv_pc v < mv_prog_len v ->
    mv_prog (ubody_vmcSU v payload) = mv_prog v /\ mv_prog_len (ubody_vmcSU v payload) = mv_prog_len v
    /\ mv_pc (ubody_vmcSU v payload) = hdr_fe (mv_prog_len v) payload (mv_pc v)
    /\ mv_frame_end (ubody_vmcSU v payload) = hdr_fe (mv_prog_len v) payload (mv_pc v)
    /\ mv_pc v < mv_pc (ubody_vmcSU v payload) <= mv_prog_len v.
  Proof.
    intros v payload WF PC. unfold ubody_vmcSU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_post_vmc_r2. cbn.
    pose proof (hdr_fe_gtSU (mv_prog_len v) payload (mv_pc v) PC). pose proof (frame_hdr_fun_boundsSU (mv_prog_len v) payload (mv_pc v) ltac:(lia)).
    repeat split; try reflexivity; lia.
  Qed.

  Lemma tr_U0_loopSU : forall (fuel : nat) (Q : machine_state -> Prop) (SPF rep lo n : Z) (v : vmc) (payload : list byte) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x25 x27 x28 x29 x30 x31 : word),
    AddrUS.img_hi <= SPF -> SPF + 1184 <= 2^64 -> 0 <= n -> n + Z.of_nat fuel < 2^63 ->
    mv_prog_len v - mv_pc v <= Z.of_nat fuel ->
    stk psegsUS m lo SPF -> lo + 32 <= SPF -> mv_prog v + mv_prog_len v <= lo ->
    VAT psegsUS m (SPF + 432) v -> u8ro psegsUS m (mv_prog v) payload -> mem_inv psegsUS m -> hdr_pre (SPF + 432) v payload ->
    mv_pc v < mv_prog_len v ->
    (forall (m' : word -> option byte) (y1 y10 y11 y12 y13 y14 : word),
       let '(n', v') := uloopvSU fuel v payload n in
       VAT psegsUS m' (SPF + 432) v' -> u8ro psegsUS m' (mv_prog v) payload -> stk psegsUS m' lo SPF ->
       munch [(SPF + 432 + 16, SPF + 432 + 40); (SPF - 32, SPF)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       evt psegsUS Q (MS (slregsSU SPF rep y1 x3 x4 x5 x6 x7 y10 y11 y12 y13 y14 x15 x16 x17 (Z_to_bv 64 n') x25 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 SU_U0_TAIL) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 n) x25 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_U0_BODY) fc None m (seg_rom psegsUS)).
  Proof.
    induction fuel as [|f IH]; intros until x31; intros SP0 SPB N0 NF FU ST LO SEPP V PB MI PRE PCLT K; [exfalso; cbn in FU; lia|].
    pose proof PRE as (WF & _ & _ & _ & PL & PCPL & PP & SEP).
    pose proof (wf_pc v WF) as R3. unfold zu64 in R3.
    pose proof (ucnt_rangeSU (mv_prog_len v) payload (mv_pc v)) as C.
    pose proof (ubody_factsSU v payload WF ltac:(lia)) as (E1 & E2 & E3 & E4 & E5).
    eapply (tr_U0_bodySU Q SPF rep lo n v payload m F fc); try assumption; try lia.
    -  
      intros m' y1 y10 y11 y12 y13 y14 LT V' PB' ST' MU' WM' MI'.
      cbn [uloopvSU] in K. replace (hdr_fe (mv_prog_len v) payload (mv_pc v) <? mv_prog_len v) with true in K by (symmetry; apply Z.ltb_lt; exact LT).
      eapply (IH Q SPF rep lo (n + ucntSU (mv_prog_len v) payload (mv_pc v)) (ubody_vmcSU v payload) payload m' F fc);
        [exact SP0| exact SPB| lia| rewrite Nat2Z.inj_succ in NF; lia| rewrite E2, E3; cbn in FU; lia
        | exact ST'| exact LO| rewrite E1, E2; exact SEPP
        | exact V'| rewrite E1; exact PB'| exact MI'| | rewrite E3, E2; exact LT|].
      + destruct PRE as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8). split; [apply ubody_wfSU; [exact A1| lia]|].
        rewrite E1, E2, E3.
        pose proof (frame_hdr_fun_boundsSU (mv_prog_len v) payload (mv_pc v) ltac:(lia)). repeat split; try assumption; lia.
      + intros m'' z1 z10 z11 z12 z13 z14.
        destruct (uloopvSU f (ubody_vmcSU v payload) payload (n + ucntSU (mv_prog_len v) payload (mv_pc v))) as [n' v'] eqn:EU.
        intros V'' PB'' ST'' MU'' WM'' MI''. rewrite E1 in PB''.
        eapply K; [exact V''| exact PB''| exact ST''| | eapply wmono_trans; [exact WM'| exact WM'']| exact MI''].
        eapply munch_trans; [exact MU'| exact MU''].
    -  
      intros m' y1 y10 y11 y12 y13 y14 GE V' PB' ST' MU' WM' MI'.
      cbn [uloopvSU] in K. replace (hdr_fe (mv_prog_len v) payload (mv_pc v) <? mv_prog_len v) with false in K by (symmetry; apply Z.ltb_ge; exact GE).
      eapply K; [exact V'| exact PB'| exact ST'| exact MU'| exact WM'| exact MI'].
  Qed.
End Body.

 
Lemma uloopv_factsSU : forall fuel v payload n, vmc_wf v -> 0 <= mv_pc v < mv_prog_len v -> 0 <= n ->
  mv_prog_len v - mv_pc v <= Z.of_nat fuel ->
  n <= fst (uloopvSU fuel v payload n) <= n + Z.of_nat fuel
  /\ vmc_wf (snd (uloopvSU fuel v payload n))
  /\ mv_prog (snd (uloopvSU fuel v payload n)) = mv_prog v /\ mv_prog_len (snd (uloopvSU fuel v payload n)) = mv_prog_len v
  /\ mv_pc (snd (uloopvSU fuel v payload n)) = mv_prog_len v
  /\ mv_h (snd (uloopvSU fuel v payload n)) = mv_h v /\ mv_n_chk (snd (uloopvSU fuel v payload n)) = mv_n_chk v
  /\ mv_n_fail (snd (uloopvSU fuel v payload n)) = mv_n_fail v /\ mv_step_max (snd (uloopvSU fuel v payload n)) = mv_step_max v
  /\ mv_arena (snd (uloopvSU fuel v payload n)) = mv_arena v /\ mv_budget (snd (uloopvSU fuel v payload n)) = mv_budget v.
Proof.
  induction fuel as [|f IH]; intros v payload n WF PC N FU; [cbn in FU; lia|].
  pose proof (ubody_factsSU v payload WF PC) as (E1 & E2 & E3 & E4 & E5).
  pose proof (ucnt_rangeSU (mv_prog_len v) payload (mv_pc v)) as C.
  pose proof (ubody_wfSU v payload WF ltac:(lia)) as WF'.
  assert (EH : mv_h (ubody_vmcSU v payload) = mv_h v /\ mv_n_chk (ubody_vmcSU v payload) = mv_n_chk v /\ mv_n_fail (ubody_vmcSU v payload) = mv_n_fail v
               /\ mv_step_max (ubody_vmcSU v payload) = mv_step_max v /\ mv_arena (ubody_vmcSU v payload) = mv_arena v /\ mv_budget (ubody_vmcSU v payload) = mv_budget v)
    by (unfold ubody_vmcSU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_post_vmc_r2; cbn; repeat split; reflexivity).
  destruct EH as (H1 & H2 & H3 & H4 & H5 & H6).
  cbn [uloopvSU]. destruct (Z.ltb_spec (hdr_fe (mv_prog_len v) payload (mv_pc v)) (mv_prog_len v)) as [LT|GE].
  - specialize (IH (ubody_vmcSU v payload) payload (n + ucntSU (mv_prog_len v) payload (mv_pc v)) WF' ltac:(lia) ltac:(lia) ltac:(rewrite E2, E3; rewrite Nat2Z.inj_succ in FU; lia)).
    rewrite E1, E2, H1, H2, H3, H4, H5, H6 in IH. rewrite Nat2Z.inj_succ.
    destruct IH as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & I10 & I11).
    split; [lia|]. split; [exact I2|]. repeat (split; [assumption|]). assumption.
  - cbn [fst snd]. rewrite Nat2Z.inj_succ. rewrite H1, H2, H3, H4, H5, H6, E1, E2, E3.
    split; [lia|]. split; [exact WF'|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
    repeat (split; [reflexivity|]). reflexivity.
Qed.
