(* SPDX-License-Identifier: MIT *)
(* av_log(avctx, 16, fmt) under the fuzzer harness's log level as an FnForm2 contract: Y216Spec.S_av_log with the
   stack bound AvLogEnt.AL_STK and the precondition av_log_pre, proved on the run image (2026-11-17). *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LibEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AvLogEnt.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec Y216Impl0.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
Import ListNotations.
Open Scope Z_scope.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation ztbl := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

(* ---------- av_log's precondition ----------
   What the walked path reads (AvLogEnt): the context's class pointer is the codec-context class, whose version and
   log_level_offset_offset fields have this build's values; the context's log_level_offset (+8) is 0; the callback
   pointer av_log_callback is av_log_default_callback; av_log_level is 0 (the fuzzer harness sets AV_LOG_PANIC).
   The context lies below the allocator ceiling and apart from the class and the two globals. *)
Section spec. Context {rc : RunCeil}.
Definition av_log_pre (h : hstate) (c : Z) : Prop :=
  4096 <= c /\ c + 12 <= alloc_ceiling /\ (c + 12 <= AL_CLS \/ AL_LVL + 4 <= c) /\
  h8 h c AL_CLS /\ h4 h (c + 8) 0 /\ h4 h (AL_CLS + 24) AL_VER /\ h4 h (AL_CLS + 28) 8 /\
  h8 h AL_CBP AL_CB /\ h4 h AL_LVL 0.
Lemma av_log_pre_local : forall h h' c, av_log_pre h c -> h_L h' = h_L h -> h_A h' = h_A h -> h_md h' = h_md h ->
  (forall a, 0 <= a < alloc_ceiling -> mbyte zsegs (h_mem h') a = mbyte zsegs (h_mem h) a) -> av_log_pre h' c.
Proof.
intros h h' c (H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8) _ _ _ E. pose proof YM05.alloc_ceiling_val as ACV.
unfold av_log_pre, h8, h4, fld8, fld4, word_mem in *. unfold AL_CLS, AL_LVL, AL_CBP in *.
repeat (split; [first [assumption | intros k Hk; rewrite E by lia; auto]|]).
intros k Hk; rewrite E by lia; auto.
Qed.
End spec.

Lemma ret_step_z {fx : FPState} : forall E S ms, st_okF zsegs E S ms -> ss_resv S = None ->
  clookup ztbl (ss_pc S) = Some 0x8067 -> ret_ok (getr (ms_regs ms) 1) ->
  msteps zsegs ms (@mkst (fp_of ms) (ms_regs ms) (getr (ms_regs ms) 1) (ms_mem ms) (seg_rom zsegs)).
Proof.
intros E S ms HS Hrv Hl Hret.
pose proof (st_okF_mkst zsegs E S ms HS Hrv) as Hms.
assert (Hf : fetch_word zsegs (Z_to_bv 64 (ss_pc S)) = Some (0x00008067%bv : bv 32)).
{ rewrite <- (Z_to_bv_bv_unsigned 32 (0x00008067%bv : bv 32)). apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl_ok. exact Hl. }
assert (Hst : RiscvSemantics.step zsegs ms = MachineOk (@mkst (fp_of ms) (ms_regs ms) (getr (ms_regs ms) 1) (ms_mem ms) (seg_rom zsegs))).
{ rewrite Hms at 1. rewrite (@step_jalr_x0 (fp_of ms) zsegs (ms_regs ms) _ (ms_mem ms) (seg_rom zsegs) _ 1%bv 0%bv (getr (ms_regs ms) 1) Hf
    ltac:(reflexivity) OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.decode_ret eq_refl).
  change (bv_signed (0%bv : bv 12)) with 0. unfold ret_ok in Hret. rewrite Hret. reflexivity. }
pose proof HS as (_ & _ & Ssv & _).
eapply mst_step; [exact Ssv | exact Hst | apply mst_refl].
Qed.

Lemma mbyte_of_eqL : forall (m m' : word -> option byte) a, m' (Z_to_bv 64 a) = m (Z_to_bv 64 a) ->
  mbyte zsegs m' a = mbyte zsegs m a /\ (writable_at zsegs m a <-> writable_at zsegs m' a).
Proof. intros m m' a H. split; [unfold mbyte; rewrite H; reflexivity|]. unfold writable_at, wview. rewrite H. tauto. Qed.
Lemma chunk4_lit : forall E m base off a v, a = base + off -> 0 <= v < 2 ^ 32 -> fld4 m a v ->
  chunk_ok zsegs E m base (mkChunk off (CVal 4 (SLit v))).
Proof.
intros E m base off a v -> Hv Hf i Hi. unfold c_len in Hi. cbn [c_val cv_len c_off] in Hi |- *.
exists (Z_to_bv 8 (le_byte v 4 (Z.to_nat i))). split.
- cbn [cbyte sv_denot]. rewrite byte4 by lia. reflexivity.
- replace (base + off + i) with (base + off + Z.of_nat (Z.to_nat i)) by lia. apply Hf. lia.
Qed.
Lemma chunk8_lit : forall E m base off a v, a = base + off -> 0 <= v < 2 ^ 64 -> fld8 m a v ->
  chunk_ok zsegs E m base (mkChunk off (CVal 8 (SLit v))).
Proof.
intros E m base off a v -> Hv Hf i Hi. unfold c_len in Hi. cbn [c_val cv_len c_off] in Hi |- *.
exists (Z_to_bv 8 (le_byte v 8 (Z.to_nat i))). split.
- cbn [cbyte sv_denot]. rewrite byte8 by lia. rewrite Z2Nat.id by lia. reflexivity.
- replace (base + off + i) with (base + off + Z.of_nat (Z.to_nat i)) by lia. apply Hf. lia.
Qed.

Section c. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.

Theorem av_log_holds : s_holds API (@S_av_log native_image_ctx AL_STK av_log_pre) AV_LOG.
Proof.
intros [fx L A regs mem md] [[c lvl] fmt] ((Hfrm & Harg & Hcp) & Hfp & (Hp & Hlvl)).
cbn [s_fx s_L s_A s_regs s_mem s_md hs h_L h_A h_mem h_md sc_stk sc_a sc_fp sc_pre S_av_log] in *. subst lvl.
destruct Hcp as (HMR & HWF & Hbd & Hret & Hsp16 & Hceil & Hsp63 & Hstkw & Htp & Herr & _).
destruct Hp as (Hc0 & Hc1 & Hdj & Hcls & Hoff & Hver & Hoo & Hcb & Hlv). unfold h8, h4 in *. cbn [h_mem] in *.
pose proof YM05.alloc_ceiling_val as ACV.
pose proof (bv_unsigned_in_range 64 (getr regs 2)) as Rsp. change (bv_modulus 64) with (2 ^ 64) in Rsp. fold (spZ regs) in Rsp.
set (sp := spZ regs) in *. unfold AL_STK in *.
set (E0 := h_env regs fp_regs (fun _ => Z_to_bv 64 0)).
assert (G10 : getr regs (Z_to_bv 5 (10 + Z.of_nat 0)) = Z_to_bv 64 c) by exact (Harg 0%nat c eq_refl ltac:(lia)).
assert (G11 : getr regs (Z_to_bv 5 (10 + Z.of_nat 1)) = Z_to_bv 64 16) by exact (Harg 1%nat 16 eq_refl ltac:(lia)).
assert (B10 : base_val E0 (Some 10%nat) = c).
{ cbn [base_val]. unfold E0. rewrite h_ew_r by lia. change (Z_to_bv 5 (Z.of_nat 10)) with (Z_to_bv 5 (10 + Z.of_nat 0)).
  rewrite G10. rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus; cbn; lia. }
assert (B2 : base_val E0 (Some 2%nat) = sp).
{ cbn [base_val]. unfold E0. rewrite h_ew_r by lia. reflexivity. }
assert (RO : regs_ok E0 al_regs regs).
{ intros r. destruct (reg_cases r) as (m & Hlt & ->).
  do 32 (destruct m as [|m]; [
    lazymatch goal with |- getr ?rr ?r = _ =>
      let v := eval vm_compute in (sr_get al_regs r) in change (getr rr r = sv_denot E0 v) end;
    first [reflexivity | rewrite denot_off0; reflexivity | exact G11] |]).
  lia. }
set (ms0 := @mkst fx regs (Z_to_bv 64 AV_LOG) mem (seg_rom zsegs)).
assert (HS0 : st_okB zsegs E0 al_inv ms0).
{ split; [split|].
  - unfold st_okF. cbn [al_inv bss bx_e sx_ss ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts resv_denot].
    rewrite frs_h. split; [apply h_fregs_ok|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact Hfrm|]. split; [reflexivity|]. split; [exact RO|]. split.
    + split; [reflexivity|]. split.
      * constructor; [|constructor; [|constructor; [|constructor; [|constructor]]]]; unfold region_ok;
          cbn [al_stack al_ctx al_cls al_glb r_base r_lo r_hi r_wlo r_whi r_chunks]; rewrite ?B2, ?B10; cbn [base_val].
        -- split; [lia|]. split; [lia|]. split; [intros o Ho; apply Hstkw; lia | constructor].
        -- split; [lia|]. split; [lia|]. split; [intros o Ho; lia|]. constructor; [|constructor; [|constructor]].
           ++ apply (chunk8_lit E0 mem c 0 c AL_CLS); [lia | unfold AL_CLS; lia | exact Hcls].
           ++ apply (chunk4_lit E0 mem c 8 (c + 8) 0); [lia | lia | exact Hoff].
        -- split; [unfold AL_CLS; lia|]. split; [unfold AL_CLS; lia|]. split; [intros o Ho; lia|]. constructor; [|constructor; [|constructor]].
           ++ apply (chunk4_lit E0 mem 0 (AL_CLS + 24) (AL_CLS + 24) AL_VER); [lia | unfold AL_VER; lia | exact Hver].
           ++ apply (chunk4_lit E0 mem 0 (AL_CLS + 28) (AL_CLS + 28) 8); [lia | lia | exact Hoo].
        -- split; [unfold AL_CBP; lia|]. split; [unfold AL_LVL; lia|]. split; [intros o Ho; lia|]. constructor; [|constructor; [|constructor]].
           ++ apply (chunk8_lit E0 mem 0 AL_CBP AL_CBP AL_CB); [lia | unfold AL_CB; lia | exact Hcb].
           ++ apply (chunk4_lit E0 mem 0 AL_LVL AL_LVL 0); [lia | lia | exact Hlv].
      * cbn [pairwise_disjoint all_disjoint al_mem]. unfold extent_disjoint.
        cbn [al_stack al_ctx al_cls al_glb r_base r_lo r_hi]. rewrite ?B2, ?B10. cbn [base_val].
        unfold AL_CLS, AL_CBP, AL_LVL in *.
        repeat match goal with |- _ /\ _ => split end; try exact I; lia.
    + split; [|split; exact I]. cbn [atoms_ok f_atoms]. split; [|exact I]. unfold afact_ok. cbn [af_lo af_hi af_al2].
      change (bv_unsigned (ew E0 10)) with (base_val E0 (Some 10%nat)). rewrite B10.
      split; [lia|]. split; [change (2 ^ 0) with 1; apply Z.mod_1_r | lia].
  - split; [constructor|]. split; [constructor|]. split; [constructor|]. intros i j x y _ Hi. destruct i; discriminate.
  - split; [constructor|]. split; constructor. }
destruct (exploreB_frame zsegs ztbl OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl_ok _ _ _ al_inv _ E0 ms0 (alE_eq zsegs) HS0 al_sk_lt)
  as (Lf & ms1 & E1 & HL & Hm1 & HS1 & HA1 & _ & _ & _ & Hf1).
destruct HL as [<-|[]].
destruct (mr_model B MR LAWS _ _ _ _ HMR) as (Hh0 & Hlz & _).
apply (SR_msteps zsegs ms0 ms1 md _ Hh0 Hlz Hm1).
pose proof HS1 as ((HF1 & _) & _).
pose proof (st_okF_regs_ok zsegs E1 _ ms1 HF1) as R1.
pose proof HF1 as (Hfr1 & _ & _ & _ & Hfrm1 & _ & _ & HM1 & _).
destruct Lal_shape as (Lpc & Lrv & Lfr & Lkeep & (cs & Lstk)).
assert (EA : forall n, (n < 210)%nat -> ew E1 n = ew E0 n) by exact (proj1 HA1).
set (regs1 := ms_regs ms1) in *. set (mem1 := ms_mem ms1) in *.
assert (RG : forall n, In n al_keep -> getr regs1 (Z_to_bv 5 (Z.of_nat n)) = getr regs (Z_to_bv 5 (Z.of_nat n))).
{ intros n Hn. rewrite forallb_forall in Lkeep. pose proof (Lkeep n Hn) as Hk. apply sv_eqb_eq in Hk.
  rewrite (R1 _).
  assert (Hg : sr_get (ss_regs (bss Lal)) (Z_to_bv 5 (Z.of_nat n)) = nth n (ss_regs (bss Lal)) (SLit 0)).
  { cbn in Hn. repeat (destruct Hn as [<-|Hn]; [vm_compute; reflexivity|]). destruct Hn. }
  assert (Hlt : (n < 32)%nat) by (cbn in Hn; repeat (destruct Hn as [<-|Hn]; [lia|]); destruct Hn).
  change (ss_regs (sx_ss (bx_e Lal))) with (ss_regs (bss Lal)).
  rewrite Hg, Hk, denot_off0, EA by lia. unfold E0. apply h_ew_r. exact Hlt. }
assert (G1 : getr regs1 1%bv = getr regs 1%bv) by exact (RG 1%nat ltac:(cbn; tauto)).
assert (Hret1 : ret_ok (getr regs1 1%bv)) by (rewrite G1; exact Hret).
pose proof (ret_step_z E1 (bss Lal) ms1 HF1 Lrv ltac:(rewrite Lpc; vm_compute; reflexivity) Hret1) as Hm2.
apply (SR_msteps zsegs _ _ md _ Hh0 Hlz Hm2). apply SR_ret.
assert (B21 : base_val E1 (Some 2%nat) = sp) by (cbn [base_val]; rewrite EA by lia; exact B2).
(* the frame: memory outside the stack area unchanged *)
assert (OUT : forall a, 0 <= a < 2 ^ 64 -> ~ (sp - 6320 <= a < sp) -> mem1 (Z_to_bv 64 a) = mem (Z_to_bv 64 a)).
{ intros a Ha Hn. apply Hf1; [exact Ha|]. split.
  - intros t Ht. unfold skB in Ht. cbn [al_inv bss bx_e sx_ss ss_mem skeleton map al_mem] in Ht.
    destruct Ht as [<-|[<-|[<-|[<-|[]]]]]; cbn [skel al_stack al_ctx al_cls al_glb r_base r_lo r_hi r_wlo r_whi];
      rewrite ?B2, ?B10; cbn [base_val]; lia.
  - intros q []. }
assert (W2 : forall a, sp - 6320 <= a < sp -> writable_at zsegs mem1 a).
{ intros a Ha. assert (Hin : In (YP09.mkRegion (Some 2%nat) (-6320) 0 (-6320) 0 cs) (ss_mem (bss Lal))) by exact (nth_error_In _ _ Lstk).
  destruct (mem_ok_region zsegs E1 mem1 _ _ HM1 Hin) as (_ & _ & Hw & _). cbn [r_base r_wlo r_whi] in Hw. rewrite B21 in Hw.
  replace a with (sp + (a - sp)) by lia. apply Hw. lia. }
exists (FS (fp_of ms1) L A regs1 mem1 md). left.
split; [unfold f_at; cbn [s_fx s_regs s_mem s_md]; change (getr (ms_regs ms1) 1%bv) with (getr regs1 1%bv); rewrite G1; reflexivity|].
split; [|split].
- split; [split|split].
  + exact Hfrm1.
  + intros r. change (reg_get (ms_fregs ms1) r = reg_get (@fp_regs fx) r).
    rewrite (Hfr1 r). change (ss_fregs (sx_ss (bx_e Lal))) with (ss_fregs (bss Lal)). rewrite Lfr, frs_get, denot_off0, EA by (pose proof (ridx_lt32 r); lia).
    unfold E0. rewrite (h_ew_fp regs fp_regs (fun _ => Z_to_bv 64 0) (ridx r) (ridx_lt32 r)), ridx_bv. reflexivity.
  + intros r Hr. unfold callee_saved in Hr. cbn [s_regs].
    assert (Hn : exists n : nat, r = Z.of_nat n /\ In n al_keep).
    { exists (Z.to_nat r). split; [lia|]. unfold al_keep.
      assert (C : r = 2 \/ r = 3 \/ r = 4 \/ r = 8 \/ r = 9 \/ r = 18 \/ r = 19 \/ r = 20 \/ r = 21 \/ r = 22 \/ r = 23 \/ r = 24 \/
                  r = 25 \/ r = 26 \/ r = 27) by lia.
      repeat (destruct C as [->|C]; [cbn; tauto|]). subst r. cbn. tauto. }
    destruct Hn as (n & -> & Hn). exact (RG n Hn).
  + apply (MR_after API AX L A mem mem1 md (fun a => sp - 6320 <= a < sp) HMR).
    * intros a. lia.
    * intros y Hy. rewrite <- (Z_to_bv_bv_unsigned 64 y). apply OUT; [apply bv_unsigned_in_range | exact Hy].
    * intros a Ha Ho. pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR Ho). lia.
    * intros a Ha _. exact (W2 a Ha).
- intros x Hx. cbn [s_regs s_mem sc_stk S_av_log] in *. unfold scratch_k, AL_STK in Hx. fold sp in Hx. destruct Hx as [Hx|Hx]; [apply W2; lia|].
  assert (Hm : mem1 (Z_to_bv 64 x) = mem (Z_to_bv 64 x)) by (apply OUT; lia).
  unfold writable_at, wview in *. rewrite Hm. apply Herr. exact Hx.
- exists (HS L A mem md). split.
  + split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. cbn [h_mem s_mem s_regs]. intros a Ha Hn.
    assert (Hq : mem1 (Z_to_bv 64 a) = mem (Z_to_bv 64 a)).
    { apply OUT; [exact Ha|]. intros Hin. apply Hn. left. cbn [sc_stk S_av_log]. unfold AL_STK. fold sp. lia. }
    destruct (mbyte_of_eqL mem mem1 a Hq) as [Q1 Q2]. split; [symmetry; exact Q1 | exact Q2].
  + cbn [sc_ret S_av_log]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros a _ _. split; [reflexivity | tauto].
Qed.
End c.
End NativeWorldImage.
