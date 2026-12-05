From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZScalar.
(* SCRATCH, runtime receipt pending. Copied provider; unchanged statements. *)

(* SPDX-License-Identifier: MIT *)
(** av_refstruct_unref(objp) with *objp = NULL: the contract [FfgbSpec.S_rs_unref_null] with stack bound 32, by one
    engine run (the eight bytes of *objp are loaded one by one, assembled, found zero; the function returns). *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps Hoare.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.images Require Plain.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBLoop ExtBFrame EngBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import FnBaseH.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Impl0.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import MRUser FnInv FnRet.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbArith Gb2Spec Gb2Eng Gb2SpecN.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import FfgbRo.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import ImgRo.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FfgbSpec.
Import ListNotations.
Open Scope Z_scope.

Definition RU_RET : Z := FFGB_RS_UNREF + 224.
Definition rutbl : ctable := Eval vm_compute in build_table Plain.M.loaded_segments FFGB_RS_UNREF 57 TEmpty.
Definition rstk : YP09.region := YP09.mkRegion (Some 2%nat) (-32) 0 (-32) 0 [].
Definition robj : YP09.region := YP09.mkRegion (Some 10%nat) 0 8 0 0 [mkChunk 0 (CVal 8 (SLit 0))].
Definition ru_inv : bx := BX (SX (mkSST FFGB_RS_UNREF h_regs frs [rstk; robj] None (mkFacts [] [] [])) (XS [] [])) [] [] [] 210.
Definition ruLeaves : list bx :=
  Eval vm_compute in match exploreB Plain.M.loaded_segments rutbl 300 [RU_RET] 4 ru_inv with Some l => l | None => [] end.
Definition Lru : bx := nth 0 ruLeaves ru_inv.

Lemma zdec_c : forall lo a hi, lo <= a < hi \/ ~ (lo <= a < hi).
Proof. intros. scalar_lia. Qed.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation ztbl := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Lemma rutbl_def : rutbl = build_table Plain.M.loaded_segments FFGB_RS_UNREF 57 TEmpty.
Proof. vm_compute. reflexivity. Qed.
Lemma rutbl_in_z : forallb (fun k => match clookup rutbl (FFGB_RS_UNREF + 4 * Z.of_nat k), clookup ztbl (FFGB_RS_UNREF + 4 * Z.of_nat k) with
  | Some a, Some b => Z.eqb a b | None, _ => true | _, _ => false end) (seq 0 57) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma rutbl_ok_z : table_ok zsegs rutbl.
Proof.
intros q w H. apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl_ok.
pose proof H as H0. rewrite rutbl_def in H0.
destruct (build_table_keys Plain.M.loaded_segments 57 FFGB_RS_UNREF TEmpty q w ltac:(unfold FFGB_RS_UNREF; scalar_lia) H0) as [H1|(k & Hk & ->)].
- unfold clookup in H1. destruct (0 <=? q); [destruct (ckey q); cbn in H1; discriminate | discriminate].
- pose proof rutbl_in_z as C. rewrite forallb_forall in C. specialize (C k (proj2 (in_seq 57 0 k) ltac:(clear - Hk; lia))).
  rewrite H in C. destruct (clookup ztbl (FFGB_RS_UNREF + 4 * Z.of_nat k)) as [b|]; [|discriminate].
  apply Z.eqb_eq in C. subst. reflexivity.
Qed.
Lemma ruE_eq : exploreB zsegs rutbl 300 [RU_RET] 4 ru_inv = Some [Lru].
Proof. vm_compute. reflexivity. Qed.
Lemma U64c : forall a, 0 <= a < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 a) = a.
Proof. intros a Ha. rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus; cbn; clear - Ha; lia. Qed.
Section c. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.

Theorem rs_unref_null_holds : s_holds API (S_rs_unref_null 32) FFGB_RS_UNREF.
Proof.
intros [fx L A regs mem md] p ((Hfrm & Harg & Hcp) & Hfp & Hpre).
cbn [s_fx s_L s_A s_regs s_mem s_md hs h_L h_A h_mem h_md sc_stk sc_a sc_fp sc_pre S_rs_unref_null] in Hfrm, Harg, Hcp, Hfp, Hpre |- *.
destruct Hpre as (Hp0 & Hp1 & H0).
destruct Hcp as (HMR & HWF & Hbd & Hret & Hsp16 & Hceil & Hsp63 & Hstkw & Htp & Herr & _).
pose proof YM05.alloc_ceiling_val as ACV.
set (sp := spZ regs) in *.
pose proof (bv_unsigned_in_range 64 (getr regs 2)) as Rsp. change (bv_modulus 64) with (2 ^ 64) in Rsp. fold (spZ regs) sp in Rsp.
assert (G10 : getr regs 10%bv = Z_to_bv 64 p) by exact (Harg 0%nat p eq_refl ltac:(scalar_lia)).
set (E0 := h_env regs fp_regs (fun _ => Z_to_bv 64 0)).
assert (B2 : base_val E0 (Some 2%nat) = sp) by (cbn [base_val]; unfold E0; rewrite h_ew_r by scalar_lia; reflexivity).
assert (B10 : base_val E0 (Some 10%nat) = p).
{ cbn [base_val]. unfold E0. rewrite h_ew_r by scalar_lia. change (Z_to_bv 5 (Z.of_nat 10)) with (Z_to_bv 5 (10 + Z.of_nat 0)).
  rewrite (Harg 0%nat p eq_refl ltac:(scalar_lia)). apply U64c. scalar_lia. }
assert (NSp : forall x, p <= x < p + 8 -> ~ (sp - 32 <= x < sp)) by (intros x Hx Hs; apply (Hfp x Hx); left; exact Hs).
assert (Sp : p + 8 <= sp - 32 \/ sp <= p).
{ destruct (Z_le_gt_dec (p + 8) (sp - 32)) as [|G]; [left; scalar_lia|]. right.
  destruct (Z_le_gt_dec sp p) as [|G2]; [scalar_lia|]. exfalso. apply (NSp (Z.max p (sp - 32))); scalar_lia. }
set (s0 := FS fx L A regs mem md).
set (W := fun _ : Z => False).
assert (Wdec : forall a, W a \/ ~ W a) by (intros a; right; intros []).
assert (Wrange : forall a, scratch_k B 32 (s_regs s0) a \/ W a -> 0 <= a < 2 ^ 64)
  by (intros a [Ha|[]]; unfold scratch_k in Ha; change (s_regs s0) with regs in Ha; fold sp in Ha; destruct ERRNO_LOW; scalar_lia).
set (Ex := fun (_ : layout) (_ : astate) (_ : Z) => False).
set (ms0 := @mkst fx regs (Z_to_bv 64 FFGB_RS_UNREF) mem (seg_rom zsegs)).
assert (HFI0 : FI API s0 E0 210 32 W Ex L A md E0 ru_inv ms0).
{ split; [|split; [apply env_agree_refl|split; [exact HMR|split; [|split; [|split]]]]].
  - split; [split|].
    + unfold st_okF. cbn [ru_inv bss bx_e sx_ss ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts resv_denot].
      rewrite frs_h. split; [apply h_fregs_ok|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact Hfrm|]. split; [reflexivity|]. split; [apply h_regs_ok|]. split.
      * split; [reflexivity|]. split.
        -- constructor; [|constructor; [|constructor]]; unfold region_ok; cbn [rstk robj r_base r_lo r_hi r_wlo r_whi r_chunks].
           ++ rewrite B2. split; [scalar_lia|]. split; [scalar_lia|]. split; [intros o Ho; apply Hstkw; scalar_lia | constructor].
           ++ rewrite B10. split; [scalar_lia|]. split; [scalar_lia|]. split; [intros o Ho; scalar_lia|]. constructor; [|constructor].
              apply (chunkv8_ok E0 _ p 0 (SLit 0) 0); [scalar_lia | reflexivity | rewrite Z.add_0_r; exact H0].
        -- cbn [pairwise_disjoint all_disjoint]. unfold extent_disjoint. cbn [rstk robj r_base r_lo r_hi]. rewrite B2, B10.
           repeat split; scalar_lia.
      * split; [exact I|]. split; exact I.
    + split; [constructor|]. split; [constructor|]. split; [constructor|]. intros i j x y _ Hi. destruct i; discriminate.
    + split; [constructor|]. split; constructor.
  - intros a _ _ _ _. cbn. split; [reflexivity | tauto].
  - intros x Hx. unfold scratch_k in Hx. change (s_regs s0) with regs in Hx. fold sp in Hx. destruct Hx as [Hx|Hx]; [apply Hstkw; exact Hx | apply Herr; exact Hx].
  - intros x [].
  - split; [exact Hfrm | intros r; reflexivity]. }
destruct (mr_model B MR LAWS _ _ _ _ HMR) as (Hh0 & Hlz & _).
change (SR zsegs (mkCfg ms0 md) (fc_out (to_fc API (S_rs_unref_null 32)) s0 p)).
assert (SK : skB ru_inv = [(Some 2%nat, -32, 0, -32, 0); (Some 10%nat, 0, 8, 0, 0)]) by (vm_compute; reflexivity).
apply (FI_seg API AX rutbl rutbl_ok_z s0 E0 210 32 W Ex Wdec Wrange L A md E0 ru_inv ms0 Lru 300 [RU_RET] 4 _ HFI0 ruE_eq
  ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; scalar_lia) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
- intros a (b & lo & hi & wl & wh & Ht & Ha). rewrite SK in Ht.
  destruct Ht as [Hq|[Hq|[]]]; injection Hq as <- <- <- <- <-; rewrite ?B2, ?B10 in Ha; cbn [base_val] in Ha;
    first [scalar_lia | left; unfold scratch_k; change (s_regs s0) with regs; fold sp; left; scalar_lia].
- intros a (b & lo & hi & wl & wh & Ht & Ha). right. rewrite SK in Ht.
  destruct Ht as [Hq|[Hq|[]]]; injection Hq as <- <- <- <- <-; rewrite ?B2, ?B10 in Ha; cbn [base_val] in Ha; intros Ho; try scalar_lia.
  pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR Ho). scalar_lia.
- exact Hh0.
- exact Hlz.
- intros E1 ms1 HFI1 HA1.
  assert (EA : forall n, (n < 210)%nat -> ew E1 n = ew E0 n) by exact (proj1 HA1).
  apply (FI_ret API rutbl rutbl_ok_z s0 E0 210 32 W Ex L A md E1 Lru ms1 _ HFI1 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
  + replace (sr_get (ss_regs (bss Lru)) 1%bv) with (SOff 1 0) by (vm_compute; reflexivity).
    rewrite denot_off0, EA by scalar_lia. unfold E0. rewrite h_ew_r by scalar_lia. reflexivity.
  + exact Hret.
  + intros r Hr. unfold callee_saved in Hr.
    assert (Hn : exists n : nat, r = Z.of_nat n /\ (n < 32)%nat) by (exists (Z.to_nat r); scalar_lia).
    destruct Hn as (n & -> & Hn).
    assert (Hv : sr_get (ss_regs (bss Lru)) (Z_to_bv 5 (Z.of_nat n)) = SOff n 0).
    { assert (Hc : n = 2%nat \/ n = 3%nat \/ n = 4%nat \/ n = 8%nat \/ n = 9%nat \/ (18 <= n <= 27)%nat) by scalar_lia.
      destruct Hc as [->|[->|[->|[->|[->|Hc]]]]]; try (vm_compute; reflexivity).
      do 18 (destruct n as [|n]; [scalar_lia|]). do 10 (destruct n as [|n]; [vm_compute; reflexivity|]). scalar_lia. }
    rewrite Hv, denot_off0, EA by scalar_lia. unfold E0. apply h_ew_r. exact Hn.
  + exact Hh0.
  + exact Hlz.
  + intros s' SL SA Smd Smem Sregs Hstd Hscr HW Hout.
    pose proof HFI1 as (HS1 & _).
    pose proof HS1 as ((HF1 & _) & _).
    pose proof (st_okF_regs_ok zsegs E1 _ ms1 HF1) as R1.
    set (memF := ms_mem ms1) in *.
    set (eA := errno_addr B).
    set (h' := HS L A (mmerge (sp - 32) sp mem (mmerge eA (eA + 4) mem memF)) md).
    exists s'. left. split; [reflexivity|].
    split; [exact Hstd|]. split; [exact Hscr|].
    exists h'. split.
    * split; [rewrite SL; reflexivity|]. split; [rewrite SA; reflexivity|]. split; [rewrite Smd; reflexivity|].
      intros a Ha Hn. unfold scratch_k in Hn. cbn [s_regs s0 sc_stk S_rs_unref_null] in Hn. fold sp in Hn.
      assert (Q : mmerge (sp - 32) sp mem (mmerge eA (eA + 4) mem memF) (Z_to_bv 64 a) = memF (Z_to_bv 64 a)).
      { rewrite mmerge_out by (rewrite U64c by exact Ha; scalar_lia). apply mmerge_out. rewrite U64c by exact Ha. unfold eA. scalar_lia. }
      rewrite Smem. destruct (mb_eq' memF _ a Q) as [Q1 Q2]. cbn [h_mem h']. split; [exact Q1 | tauto].
    * cbn [sc_ret S_rs_unref_null].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. cbn [h_mem h' hs s0 s_mem].
         intros a Ha _. destruct (zdec_c (sp - 32) a sp) as [Wq|Wq].
         { apply mb_eq'. apply mmerge_in. rewrite U64c by exact Ha. exact Wq. }
         destruct (zdec_c eA a (eA + 4)) as [Er|Er].
         { apply mb_eq'. rewrite mmerge_out by (rewrite U64c by exact Ha; exact Wq). apply mmerge_in. rewrite U64c by exact Ha. exact Er. }
         assert (Q : mmerge (sp - 32) sp mem (mmerge eA (eA + 4) mem memF) (Z_to_bv 64 a) = memF (Z_to_bv 64 a)).
         { rewrite mmerge_out by (rewrite U64c by exact Ha; exact Wq). apply mmerge_out. rewrite U64c by exact Ha. exact Er. }
         destruct (mb_eq' memF _ _ Q) as [Q1 Q2].
         destruct (Hout a Ha ltac:(unfold scratch_k; change (s_regs s0) with regs; fold sp; unfold eA in Er; scalar_lia) (fun q => q) ltac:(unfold Ex; tauto)) as [Q3 Q4].
         rewrite Smem in Q3, Q4. cbn [s_mem s0] in Q3, Q4. split; [congruence|]. rewrite Q4. exact Q2.
Qed.
End c.
End NativeWorldImage.
