(* SPDX-License-Identifier: MIT *)
(* av_refstruct_unref(objp) with *objp = NULL as an FnForm2 contract (2026-11-17): returns with the heap view
   unchanged.  Engine run: Harness/NativeExecution/LibRulesEnt.v.  The same path is proved in the allocation work's
   Codec/Alloc/Un.v (S_refstruct_unref_null, stack 8192, awaiting promotion); this copy has the rule's stack bound
   256 and is to be reconciled with it. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps Hoare SeqExec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.images Require Plain.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Text.avcodec Require part01.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBFrame.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import FnBaseH.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Impl0.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import LibRulesEnt.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Log Require Import AvLog.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Impl0.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
Import ListNotations.
Open Scope Z_scope.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation ztbl := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

(* the contract: the pointer cell holds NULL and lies outside the callee's stack allowance (256 bytes, 32 used) *)
Definition RU_STK : Z := 256.
Section spec. Context {rc : RunCeil}.
Definition S_rsu_null : scontract Z :=
  SC RU_STK (fun a => [a]) (fun _ a x => a <= x < a + 8)
     (fun h a => 0 <= a /\ a + 8 <= 2 ^ 64 /\ h8 h a 0)
     (fun h a h' r => hsame (fun _ => False) h h')
     s_noexit.
End spec.

Section c. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.

Theorem rsu_null_holds : s_holds API S_rsu_null RU_ENTRY.
Proof.
intros [fx L A regs mem md] a ((Hfrm & Harg & Hcp) & Hfp & (Ha0 & Ha1 & Hz)).
cbn [s_fx s_L s_A s_regs s_mem s_md hs h_L h_A h_mem h_md sc_stk sc_a sc_fp sc_pre S_rsu_null] in *.
destruct Hcp as (HMR & HWF & Hbd & Hret & Hsp16 & Hceil & Hsp63 & Hstkw & Htp & Herr & _).
unfold h8 in *. cbn [h_mem] in *.
pose proof YM05.alloc_ceiling_val as ACV.
pose proof (bv_unsigned_in_range 64 (getr regs 2)) as Rsp. change (bv_modulus 64) with (2 ^ 64) in Rsp. fold (spZ regs) in Rsp.
set (sp := spZ regs) in *. unfold RU_STK in *.
assert (Hdis : a + 8 <= sp - 32 \/ sp <= a).
{ destruct (Z_le_gt_dec sp a) as [|G]; [right; assumption|]. left.
  destruct (Z_le_gt_dec (a + 8) (sp - 32)) as [|G2]; [assumption|]. exfalso.
  apply (Hfp (Z.max a (sp - 256)) ltac:(lia)). left. fold sp. lia. }
set (E0 := h_env regs fp_regs (fun _ => Z_to_bv 64 0)).
assert (G10 : getr regs (Z_to_bv 5 (10 + Z.of_nat 0)) = Z_to_bv 64 a) by exact (Harg 0%nat a eq_refl ltac:(lia)).
assert (B10 : base_val E0 (Some 10%nat) = a).
{ cbn [base_val]. unfold E0. rewrite h_ew_r by lia. change (Z_to_bv 5 (Z.of_nat 10)) with (Z_to_bv 5 (10 + Z.of_nat 0)).
  rewrite G10. rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus; cbn; lia. }
assert (B2 : base_val E0 (Some 2%nat) = sp).
{ cbn [base_val]. unfold E0. rewrite h_ew_r by lia. reflexivity. }
set (ms0 := @mkst fx regs (Z_to_bv 64 RU_ENTRY) mem (seg_rom zsegs)).
assert (HS0 : st_okB zsegs E0 ru_inv ms0).
{ split; [split|].
  - unfold st_okF. cbn [ru_inv bss bx_e sx_ss ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts resv_denot].
    rewrite frs_h. split; [apply h_fregs_ok|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact Hfrm|]. split; [reflexivity|]. split; [apply h_regs_ok|]. split.
    + split; [reflexivity|]. split.
      * constructor; [|constructor; [|constructor]]; unfold region_ok;
          cbn [ru_stack ru_cell r_base r_lo r_hi r_wlo r_whi r_chunks]; rewrite ?B2, ?B10; cbn [base_val].
        -- split; [lia|]. split; [lia|]. split; [intros o Ho; apply Hstkw; lia | constructor].
        -- split; [lia|]. split; [lia|]. split; [intros o Ho; lia|]. constructor; [|constructor].
           apply (chunk8_lit E0 mem a 0 a 0); [lia | lia | exact Hz].
      * cbn [pairwise_disjoint all_disjoint]. unfold extent_disjoint.
        cbn [ru_stack ru_cell r_base r_lo r_hi]. rewrite ?B2, ?B10. cbn [base_val].
        repeat match goal with |- _ /\ _ => split end; try exact I; lia.
    + split; [exact I | split; exact I].
  - split; [constructor|]. split; [constructor|]. split; [constructor|]. intros i j x y _ Hi. destruct i; discriminate.
  - split; [constructor|]. split; constructor. }
destruct (exploreB_frame zsegs ztbl OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl_ok _ _ _ ru_inv _ E0 ms0 (ruE_eq zsegs) HS0 ru_sk_lt)
  as (Lf & ms1 & E1 & HL & Hm1 & HS1 & HA1 & _ & _ & _ & Hf1).
destruct HL as [<-|[]].
destruct (mr_model B MR LAWS _ _ _ _ HMR) as (Hh0 & Hlz & _).
apply (SR_msteps zsegs ms0 ms1 md _ Hh0 Hlz Hm1).
pose proof HS1 as ((HF1 & _) & _).
pose proof (st_okF_regs_ok zsegs E1 _ ms1 HF1) as R1.
pose proof HF1 as (Hfr1 & _ & _ & _ & Hfrm1 & _ & _ & HM1 & _).
destruct Lru_shape as (Lpc & Lrv & Lfr & Lkeep & (cs & Lstk)).
assert (EA : forall n, (n < 210)%nat -> ew E1 n = ew E0 n) by exact (proj1 HA1).
set (regs1 := ms_regs ms1) in *. set (mem1 := ms_mem ms1) in *.
assert (RG : forall n, In n lib_keep -> getr regs1 (Z_to_bv 5 (Z.of_nat n)) = getr regs (Z_to_bv 5 (Z.of_nat n))).
{ intros n Hn. rewrite forallb_forall in Lkeep. pose proof (Lkeep n Hn) as Hk. apply sv_eqb_eq in Hk.
  rewrite (R1 _).
  assert (Hg : sr_get (ss_regs (bss Lru)) (Z_to_bv 5 (Z.of_nat n)) = nth n (ss_regs (bss Lru)) (SLit 0)).
  { cbn in Hn. repeat (destruct Hn as [<-|Hn]; [vm_compute; reflexivity|]). destruct Hn. }
  assert (Hlt : (n < 32)%nat) by (cbn in Hn; repeat (destruct Hn as [<-|Hn]; [lia|]); destruct Hn).
  change (ss_regs (sx_ss (bx_e Lru))) with (ss_regs (bss Lru)).
  rewrite Hg, Hk, denot_off0, EA by lia. unfold E0. apply h_ew_r. exact Hlt. }
assert (G1 : getr regs1 1%bv = getr regs 1%bv) by exact (RG 1%nat ltac:(cbn; tauto)).
assert (Hret1 : ret_ok (getr regs1 1%bv)) by (rewrite G1; exact Hret).
pose proof (ret_step_z E1 (bss Lru) ms1 HF1 Lrv ltac:(rewrite Lpc; vm_compute; reflexivity) Hret1) as Hm2.
apply (SR_msteps zsegs _ _ md _ Hh0 Hlz Hm2). apply SR_ret.
assert (B21 : base_val E1 (Some 2%nat) = sp) by (cbn [base_val]; rewrite EA by lia; exact B2).
(* the frame: memory outside the 32-byte frame unchanged *)
assert (OUT : forall x, 0 <= x < 2 ^ 64 -> ~ (sp - 32 <= x < sp) -> mem1 (Z_to_bv 64 x) = mem (Z_to_bv 64 x)).
{ intros x Hx Hn. apply Hf1; [exact Hx|]. split.
  - intros t Ht. unfold skB in Ht. cbn [ru_inv bss bx_e sx_ss ss_mem skeleton map] in Ht.
    destruct Ht as [<-|[<-|[]]]; cbn [skel ru_stack ru_cell r_base r_lo r_hi r_wlo r_whi];
      rewrite ?B2, ?B10; cbn [base_val]; lia.
  - intros q []. }
assert (W2 : forall x, sp - 32 <= x < sp -> writable_at zsegs mem1 x).
{ intros x Hx. assert (Hin : In (YP09.mkRegion (Some 2%nat) (-32) 0 (-32) 0 cs) (ss_mem (bss Lru))) by exact (nth_error_In _ _ Lstk).
  destruct (mem_ok_region zsegs E1 mem1 _ _ HM1 Hin) as (_ & _ & Hw & _). cbn [r_base r_wlo r_whi] in Hw. rewrite B21 in Hw.
  replace x with (sp + (x - sp)) by lia. apply Hw. lia. }
exists (FS (fp_of ms1) L A regs1 mem1 md). left.
split; [unfold f_at; cbn [s_fx s_regs s_mem s_md]; change (getr (ms_regs ms1) 1%bv) with (getr regs1 1%bv); rewrite G1; reflexivity|].
split; [|split].
- split; [split|split].
  + exact Hfrm1.
  + intros r. change (reg_get (ms_fregs ms1) r = reg_get (@fp_regs fx) r).
    rewrite (Hfr1 r). change (ss_fregs (sx_ss (bx_e Lru))) with (ss_fregs (bss Lru)). rewrite Lfr, frs_get, denot_off0, EA by (pose proof (ridx_lt32 r); lia).
    unfold E0. rewrite (h_ew_fp regs fp_regs (fun _ => Z_to_bv 64 0) (ridx r) (ridx_lt32 r)), ridx_bv. reflexivity.
  + intros r Hr. unfold callee_saved in Hr. cbn [s_regs].
    assert (Hn : exists n : nat, r = Z.of_nat n /\ In n lib_keep).
    { exists (Z.to_nat r). split; [lia|]. unfold lib_keep.
      assert (C : r = 2 \/ r = 3 \/ r = 4 \/ r = 8 \/ r = 9 \/ r = 18 \/ r = 19 \/ r = 20 \/ r = 21 \/ r = 22 \/ r = 23 \/ r = 24 \/
                  r = 25 \/ r = 26 \/ r = 27) by lia.
      repeat (destruct C as [->|C]; [cbn; tauto|]). subst r. cbn. tauto. }
    destruct Hn as (n & -> & Hn). exact (RG n Hn).
  + apply (MR_after API AX L A mem mem1 md (fun x => sp - 32 <= x < sp) HMR).
    * intros x. lia.
    * intros y Hy. rewrite <- (Z_to_bv_bv_unsigned 64 y). apply OUT; [apply bv_unsigned_in_range | exact Hy].
    * intros x Hx Ho. pose proof (mr_owned_low B MR LAWS _ _ _ _ x HMR Ho). lia.
    * intros x Hx _. exact (W2 x Hx).
- intros x Hx. cbn [s_regs s_mem sc_stk S_rsu_null] in *. unfold scratch_k, RU_STK in Hx. fold sp in Hx. destruct Hx as [Hx|Hx].
  + destruct (Z_lt_ge_dec x (sp - 32)) as [Lo|Hi]; [|apply W2; lia].
    assert (Hm : mem1 (Z_to_bv 64 x) = mem (Z_to_bv 64 x)) by (apply OUT; lia).
    unfold writable_at, wview in *. rewrite Hm. apply Hstkw. lia.
  + assert (Hm : mem1 (Z_to_bv 64 x) = mem (Z_to_bv 64 x)) by (apply OUT; lia).
    unfold writable_at, wview in *. rewrite Hm. apply Herr. exact Hx.
- exists (HS L A mem md). split.
  + split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. cbn [h_mem s_mem s_regs]. intros x Hx Hn.
    assert (Hq : mem1 (Z_to_bv 64 x) = mem (Z_to_bv 64 x)).
    { apply OUT; [exact Hx|]. intros Hin. apply Hn. left. cbn [sc_stk S_rsu_null]. unfold RU_STK. fold sp. lia. }
    destruct (mbyte_of_eqL mem mem1 x Hq) as [Q1 Q2]. split; [symmetry; exact Q1 | exact Q2].
  + cbn [sc_ret S_rsu_null]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros x _ _. split; [reflexivity | tauto].
Qed.
End c.
End NativeWorldImage.
