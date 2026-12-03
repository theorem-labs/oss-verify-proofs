(* SPDX-License-Identifier: MIT *)
(* av_frame_apply_cropping(frame, flags) (CropEnt.CR_ENTRY) on the zero-crop path of a three-plane frame of pixel format 47
   as an FnForm2 contract (2026-11-17): returns 0 with the heap view unchanged.  As compiled there is no early
   return on this path: the function calls av_pix_fmt_desc_get, reads the descriptor (flags, nb_components,
   log2_chroma_w/h, the component planes and steps), computes the three plane offsets (all 0), and WRITES BACK
   data[0..2] (+0), width, height (-0) and the four crop fields (0).  So the frame cells must be writable and not
   allocator-owned and the descriptor bytes must be the image's.  Engine runs: Harness/NativeExecution/CropEnt.v
   (one per value of flags & 1). *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBLoop ExtBFrame ZdenBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import FnBaseH.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import MRUser FnInv FnRet.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbArith Gb2Spec Gb2Eng Gb2SpecN.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import CropEnt.
Import ListNotations.
Open Scope Z_scope.


Lemma cr_off_den : forall E n, sv_denot E (cr_off n) = Z_to_bv 64 0.
Proof. intros E n. rewrite zden_ok. reflexivity. Qed.
Lemma cr_add_den : forall E a n, sv_denot E (SAlu ALU_ADD (SOff a 0) (cr_off n)) = ew E a.
Proof.
intros E a n. rewrite zden_ok. cbn [zden]. change (zden E (cr_off n)) with 0. rewrite Z.add_0_r, zc_u.
unfold zalu64, zalu_raw. rewrite zc_u. change (zcanon 0) with 0. rewrite Z.add_0_r, zc_u. unfold u. apply Z_to_bv_bv_unsigned.
Qed.
Lemma cond_b_ok : forall E, acond_ok E (mkAC (if negb (bv_eqb (sv_denot E cr_t) (sv_denot E (SLit 0))) then BC_NE else BC_EQ) cr_t (SLit 0)).
Proof.
intros E. unfold acond_ok. cbn [ac_a ac_b]. destruct (bv_eqb (sv_denot E cr_t) (sv_denot E (SLit 0))) eqn:Q; cbn [negb ac_c branch_taken]; rewrite Q; reflexivity.
Qed.
Lemma cz_ok : forall E, conds_ok E cr_cz.
Proof.
intros E. unfold cr_cz. cbn [map conds_ok]. unfold acond_ok. cbn [ac_c ac_a ac_b branch_taken]. rewrite !cr_off_den.
repeat split; reflexivity.
Qed.
Lemma fld8_bytes : forall segs (m1 m2 : word -> option byte) a z x, word_mem segs m1 a z -> word_mem segs m2 a z -> a <= x < a + 8 ->
  mbyte segs m1 x = mbyte segs m2 x.
Proof. intros segs m1 m2 a z x H1 H2 Hx. replace x with (a + Z.of_nat (Z.to_nat (x - a))) by lia. rewrite H1, H2 by lia. reflexivity. Qed.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation ztbl := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Lemma fld4_bytes : forall (m1 m2 : word -> option byte) a z x, fld4 m1 a z -> fld4 m2 a z -> a <= x < a + 4 ->
  mbyte zsegs m1 x = mbyte zsegs m2 x.
Proof. intros m1 m2 a z x H1 H2 Hx. replace x with (a + Z.of_nat (Z.to_nat (x - a))) by lia. rewrite H1, H2 by lia. reflexivity. Qed.

Lemma U64f : forall a, 0 <= a < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 a) = a.
Proof. intros a Ha. rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus; cbn; lia. Qed.
Lemma crE_eq : forall b, exploreB zsegs ztbl 600 [CR_RET] 2 (cr_invb b) = Some [Lcr b].
Proof. intros [|]; vm_compute; reflexivity. Qed.
Lemma cr_img_some : forall i, 0 <= i < 112 -> img_byte zsegs (CR_DESC + i) <> None.
Proof.
assert (C : forallb (fun k => match img_byte zsegs (CR_DESC + Z.of_nat k) with Some _ => true | None => false end) (seq 0 112) = true)
  by (vm_compute; reflexivity).
intros i Hi. rewrite forallb_forall in C. specialize (C (Z.to_nat i) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in C by lia.
destruct (img_byte zsegs (CR_DESC + i)); [discriminate | discriminate C].
Qed.

(* ---------- the contract ----------
   Arguments: the frame f, the flags fl, and as ghosts the three plane pointers, the three linesizes, width and height. *)
Definition crop_W (f x : Z) : Prop := f <= x < f + 32 \/ f + 104 <= x < f + 112 \/ f + 344 <= x < f + 376.
Definition CropArgs : Type := (Z * Z * Z * Z * Z * Z * Z * Z * Z * Z)%type.
Section spec. Context {rc : RunCeil}.
Definition crop_pre (h : hstate) (a : CropArgs) : Prop :=
  let '(f, fl, d0, d1, d2, l0, l1, l2, w, ht) := a in
  0 <= f /\ f + 376 < 2 ^ 64 /\ 0 <= fl < 2 ^ 64 /\
  1 <= d0 < 2 ^ 64 /\ 1 <= d1 < 2 ^ 64 /\ 1 <= d2 < 2 ^ 64 /\
  0 <= l0 < 2 ^ 32 /\ 0 <= l1 < 2 ^ 32 /\ 0 <= l2 < 2 ^ 32 /\ 1 <= w < 2 ^ 31 /\ 1 <= ht < 2 ^ 31 /\
  h8 h f d0 /\ h8 h (f + 8) d1 /\ h8 h (f + 16) d2 /\ h8 h (f + 24) 0 /\
  h4 h (f + 64) l0 /\ h4 h (f + 68) l1 /\ h4 h (f + 72) l2 /\
  h4 h (f + 104) w /\ h4 h (f + 108) ht /\ h4 h (f + 116) 47 /\
  h8 h (f + 344) 0 /\ h8 h (f + 352) 0 /\ h8 h (f + 360) 0 /\ h8 h (f + 368) 0 /\
  (forall x, crop_W f x -> writable_at zsegs (h_mem h) x /\ ~ owned B (h_L h) (h_A h) x) /\
  img_same h CR_DESC 112 /\
  (f + 376 <= CR_DESC \/ CR_DESC + 112 <= f).
Definition S_crop0 : scontract CropArgs :=
  SC 512 (fun a => let '(f, fl, _, _, _, _, _, _, _, _) := a in [f; fl])
     (fun _ a x => let '(f, _, _, _, _, _, _, _, _, _) := a in f <= x < f + 376)
     crop_pre
     (fun h a h' r => r = 0 /\ hsame (fun _ => False) h h')
     s_noexit.
End spec.

Section c. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.

Theorem crop0_holds : s_holds API S_crop0 CR_ENTRY.
Proof.
intros [fx L A regs mem md] [[[[[[[[[f fl] d0] d1] d2] l0] l1] l2] w] ht] ((Hfrm & Harg & Hcp) & Hfp & Hpre).
cbn [s_fx s_L s_A s_regs s_mem s_md hs h_L h_A h_mem h_md sc_stk sc_a sc_fp sc_pre S_crop0 crop_pre] in Hfrm, Harg, Hcp, Hfp, Hpre |- *.
destruct Hpre as (Hf0 & Hf1 & Rfl & Rd0 & Rd1 & Rd2 & Rl0 & Rl1 & Rl2 & Rw & Rh & Hd0 & Hd1 & Hd2 & Hd3 & Hl0 & Hl1 & Hl2 &
  Hw & Hht & Hfmt & Hc0 & Hc1 & Hc2 & Hc3 & HWp & Img & Dd).
unfold h8, h4 in *. cbn [h_mem h_L h_A] in *.
pose proof Hcp as Hcp0.
destruct Hcp as (HMR & HWF & Hbd & Hret & Hsp16 & Hceil & Hsp63 & Hstkw & Htp & Herr & _).
pose proof YM05.alloc_ceiling_val as ACV.
set (sp := spZ regs) in *.
pose proof (bv_unsigned_in_range 64 (getr regs 2)) as Rsp. change (bv_modulus 64) with (2 ^ 64) in Rsp. fold (spZ regs) sp in Rsp.
assert (G10 : getr regs (Z_to_bv 5 (10 + Z.of_nat 0)) = Z_to_bv 64 f) by exact (Harg 0%nat f eq_refl ltac:(lia)).
set (xs := fun i : nat => Z_to_bv 64 (nth i [d0; d1; d2; l0; l1; l2; w; ht] 0)).
set (E0 := h_env regs fp_regs xs).
assert (XU : forall (i : nat) v, nth_error [d0; d1; d2; l0; l1; l2; w; ht] i = Some v -> 0 <= v < 2 ^ 64 ->
  ew E0 (200 + i) = Z_to_bv 64 v /\ u E0 (200 + i) = v).
{ intros i v Hi Hv. assert (Q : ew E0 (200 + i) = Z_to_bv 64 v).
  { unfold E0. rewrite h_ew_x. unfold xs. rewrite (nth_error_nth _ _ _ Hi). reflexivity. }
  split; [exact Q|]. unfold u. rewrite Q. apply U64f. exact Hv. }
destruct (XU 0%nat d0 eq_refl ltac:(lia)) as [X0 U0]. destruct (XU 1%nat d1 eq_refl ltac:(lia)) as [X1 U1].
destruct (XU 2%nat d2 eq_refl ltac:(lia)) as [X2 U2]. destruct (XU 3%nat l0 eq_refl ltac:(lia)) as [X3 U3].
destruct (XU 4%nat l1 eq_refl ltac:(lia)) as [X4 U4]. destruct (XU 5%nat l2 eq_refl ltac:(lia)) as [X5 U5].
destruct (XU 6%nat w eq_refl ltac:(lia)) as [X6 U6]. destruct (XU 7%nat ht eq_refl ltac:(lia)) as [X7 U7].
cbn [Nat.add] in X0, X1, X2, X3, X4, X5, X6, X7, U0, U1, U2, U3, U4, U5, U6, U7.
assert (B2 : base_val E0 (Some 2%nat) = sp) by (cbn [base_val]; unfold E0; rewrite h_ew_r by lia; reflexivity).
assert (B10 : base_val E0 (Some 10%nat) = f).
{ cbn [base_val]. unfold E0. rewrite h_ew_r by lia. change (Z_to_bv 5 (Z.of_nat 10)) with (Z_to_bv 5 (10 + Z.of_nat 0)).
  rewrite G10. apply U64f. lia. }
assert (Sf : f + 376 <= sp - 512 \/ sp <= f).
{ destruct (Z_le_gt_dec (f + 376) (sp - 512)) as [|G]; [left; lia|]. right.
  destruct (Z_le_gt_dec sp f) as [|G2]; [lia|]. exfalso. apply (Hfp (Z.max f (sp - 512)) ltac:(lia)). left. fold sp. lia. }
set (s0 := FS fx L A regs mem md).
set (W := crop_W f).
assert (Wdec : forall a, W a \/ ~ W a) by (intros a; unfold W, crop_W; lia).
assert (Wrange : forall a, scratch_k B 512 (s_regs s0) a \/ W a -> 0 <= a < 2 ^ 64)
  by (intros a [Ha|Ha]; [unfold scratch_k in Ha; change (s_regs s0) with regs in Ha; fold sp in Ha; destruct ERRNO_LOW; lia | unfold W, crop_W in Ha; lia]).
set (Ex := fun (_ : layout) (_ : astate) (_ : Z) => False).
set (ms0 := @mkst fx regs (Z_to_bv 64 CR_ENTRY) mem (seg_rom zsegs)).
set (b := negb (bv_eqb (sv_denot E0 cr_t) (sv_denot E0 (SLit 0)))).
destruct (cr_side b) as (Sd1 & Sd2 & Sd3 & Sd4 & Sd5 & SK).
assert (HFI0 : FI API s0 E0 210 512 W Ex L A md E0 (cr_invb b) ms0).
{ split; [|split; [apply env_agree_refl|split; [exact HMR|split; [|split; [|split]]]]].
  - split; [split|].
    + unfold st_okF. cbn [cr_invb cr_inv bss bx_e sx_ss ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts resv_denot].
      rewrite frs_h. split; [apply h_fregs_ok|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact Hfrm|]. split; [reflexivity|]. split; [apply h_regs_ok|]. split.
      * split; [reflexivity|]. split.
        -- unfold cr_mem. repeat (apply Forall_cons); try apply Forall_nil;
             unfold region_ok; cbn [cr_stack cr_data cr_ls cr_wh cr_crop cr_desc r_base r_lo r_hi r_wlo r_whi r_chunks];
             rewrite ?B2, ?B10; cbn [base_val]; unfold CR_DESC in *.
           ++ split; [lia|]. split; [lia|]. split; [intros o Ho; apply Hstkw; lia | constructor].
           ++ split; [lia|]. split; [lia|]. split; [intros o Ho; apply HWp; unfold crop_W; lia|].
              repeat (apply Forall_cons); try apply Forall_nil.
              ** apply (chunkv8_ok E0 _ f 0 (SOff 200 0) d0); [lia | rewrite denot_off0; exact X0 | rewrite Z.add_0_r; exact Hd0].
              ** apply (chunkv8_ok E0 _ f 8 (SOff 201 0) d1); [lia | rewrite denot_off0; exact X1 | exact Hd1].
              ** apply (chunkv8_ok E0 _ f 16 (SOff 202 0) d2); [lia | rewrite denot_off0; exact X2 | exact Hd2].
              ** apply (chunkv8_ok E0 _ f 24 (SLit 0) 0); [lia | reflexivity | exact Hd3].
           ++ split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
              repeat (apply Forall_cons); try apply Forall_nil.
              ** apply (chunkv4_ok E0 _ f 64 (SOff 203 0) l0); [lia | rewrite denot_off0; exact X3 | exact Hl0].
              ** apply (chunkv4_ok E0 _ f 68 (SOff 204 0) l1); [lia | rewrite denot_off0; exact X4 | exact Hl1].
              ** apply (chunkv4_ok E0 _ f 72 (SOff 205 0) l2); [lia | rewrite denot_off0; exact X5 | exact Hl2].
           ++ split; [lia|]. split; [lia|]. split; [intros o Ho; apply HWp; unfold crop_W; lia|].
              repeat (apply Forall_cons); try apply Forall_nil.
              ** apply (chunkv4_ok E0 _ f 104 (SOff 206 0) w); [lia | rewrite denot_off0; exact X6 | exact Hw].
              ** apply (chunkv4_ok E0 _ f 108 (SOff 207 0) ht); [lia | rewrite denot_off0; exact X7 | exact Hht].
              ** apply (chunkv4_ok E0 _ f 116 (SLit 47) 47); [lia | reflexivity | exact Hfmt].
           ++ split; [lia|]. split; [lia|]. split; [intros o Ho; apply HWp; unfold crop_W; lia|].
              repeat (apply Forall_cons); try apply Forall_nil.
              ** apply (chunkv8_ok E0 _ f 344 (SLit 0) 0); [lia | reflexivity | exact Hc0].
              ** apply (chunkv8_ok E0 _ f 352 (SLit 0) 0); [lia | reflexivity | exact Hc1].
              ** apply (chunkv8_ok E0 _ f 360 (SLit 0) 0); [lia | reflexivity | exact Hc2].
              ** apply (chunkv8_ok E0 _ f 368 (SLit 0) 0); [lia | reflexivity | exact Hc3].
           ++ split; [lia|]. split; [lia|]. split; [intros o Ho; lia|]. constructor; [|constructor].
              intros i Hi. cbn [c_len c_val cv_len c_off] in Hi |- *. cbn [cbyte].
              rewrite Z.add_0_l. pose proof (Img i Hi) as Q. pose proof (cr_img_some i Hi) as S.
              fold CR_DESC.
              destruct (img_byte zsegs (CR_DESC + i)) as [bb|] eqn:Eb; [|contradiction].
              exists bb. split; [reflexivity|]. cbn [hs h_mem s_mem] in Q. fold CR_DESC in Q. rewrite Eb in Q. exact Q.
        -- cbn [pairwise_disjoint all_disjoint cr_mem]. unfold extent_disjoint.
           cbn [cr_stack cr_data cr_ls cr_wh cr_crop cr_desc r_base r_lo r_hi]. rewrite ?B2, ?B10. cbn [base_val].
           unfold CR_DESC in *. repeat split; lia.
      * split; [|split; [|exact I]].
        -- cbn [atoms_ok f_atoms cr_atoms]. unfold afact_ok. cbn [af_lo af_hi af_al2].
           fold (u E0 200) (u E0 201) (u E0 202) (u E0 206) (u E0 207). rewrite U0, U1, U2, U6, U7, !Z.mod_1_r. repeat split; lia.
        -- cbn [f_conds conds_ok]. split; [exact (cond_b_ok E0) | exact (cz_ok E0)].
    + split; [constructor|]. split; [constructor|]. split; [constructor|]. intros i j x y _ Hi. destruct i; discriminate.
    + split; [constructor|]. split; constructor.
  - intros a _ _ _ _. cbn. split; [reflexivity | tauto].
  - intros x Hx. unfold scratch_k in Hx. change (s_regs s0) with regs in Hx. fold sp in Hx. destruct Hx as [Hx|Hx]; [apply Hstkw; exact Hx | apply Herr; exact Hx].
  - intros x Hx. exact (proj1 (HWp x Hx)).
  - split; [exact Hfrm | intros r; reflexivity]. }
destruct (mr_model B MR LAWS _ _ _ _ HMR) as (Hh0 & Hlz & _).
change (SR zsegs (mkCfg ms0 md) (fc_out (to_fc API S_crop0) s0 (f, fl, d0, d1, d2, l0, l1, l2, w, ht))).
destruct (Lcr_shape b) as (Lpc & Lrv & Lfr & Lret & La0 & Lkeep & Ldata & Lwh & Lcrop).
apply (FI_seg API AX ztbl OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl_ok s0 E0 210 512 W Ex Wdec Wrange L A md E0 (cr_invb b) ms0 (Lcr b) 600 [CR_RET] 2 _ HFI0 (crE_eq b)
  Sd1 Sd2 ltac:(apply Nat.leb_le; exact Sd3) Sd4 Sd5).
- intros a (bb & lo & hi & wl & wh & Ht & Ha). rewrite SK in Ht.
  destruct Ht as [Hq|[Hq|[Hq|[Hq|[Hq|[Hq|[]]]]]]]; injection Hq as <- <- <- <- <-;
    rewrite ?B2, ?B10 in Ha; cbn [base_val] in Ha;
    first [lia | left; unfold scratch_k; change (s_regs s0) with regs; fold sp; left; lia | right; unfold W, crop_W; lia].
- intros a (bb & lo & hi & wl & wh & Ht & Ha). right. rewrite SK in Ht.
  destruct Ht as [Hq|[Hq|[Hq|[Hq|[Hq|[Hq|[]]]]]]]; injection Hq as <- <- <- <- <-;
    rewrite ?B2, ?B10 in Ha; cbn [base_val] in Ha; intros Ho; try lia;
    first [ pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR Ho); lia
          | exact (proj2 (HWp a ltac:(unfold crop_W; lia)) Ho) ].
- exact Hh0.
- exact Hlz.
- intros E1 ms1 HFI1 HA1.
  assert (EA : forall n, (n < 210)%nat -> ew E1 n = ew E0 n) by exact (proj1 HA1).
  assert (KP : forall n, In n lib_keep -> sv_denot E1 (sr_get (ss_regs (bss (Lcr b))) (Z_to_bv 5 (Z.of_nat n))) = getr regs (Z_to_bv 5 (Z.of_nat n))).
  { intros n Hn. rewrite forallb_forall in Lkeep. pose proof (Lkeep n Hn) as Hk'. apply sv_eqb_eq in Hk'.
    assert (Hlt : (n < 32)%nat) by (cbn in Hn; repeat (destruct Hn as [<-|Hn]; [lia|]); destruct Hn).
    rewrite Hk', denot_off0, EA by lia. unfold E0. apply h_ew_r. exact Hlt. }
  apply (FI_ret API ztbl OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl_ok s0 E0 210 512 W Ex L A md E1 (Lcr b) ms1 _ HFI1 Lret Lrv).
  + exact (KP 1%nat ltac:(cbn; tauto)).
  + exact Hret.
  + intros r Hr. unfold callee_saved in Hr.
    assert (Hn : exists n : nat, r = Z.of_nat n /\ In n lib_keep).
    { exists (Z.to_nat r). split; [lia|]. unfold lib_keep.
      assert (C : r = 2 \/ r = 3 \/ r = 4 \/ r = 8 \/ r = 9 \/ r = 18 \/ r = 19 \/ r = 20 \/ r = 21 \/ r = 22 \/ r = 23 \/ r = 24 \/
                  r = 25 \/ r = 26 \/ r = 27) by lia.
      repeat (destruct C as [->|C]; [cbn; tauto|]). subst r. cbn. tauto. }
    destruct Hn as (n & -> & Hn). exact (KP n Hn).
  + exact Hh0.
  + exact Hlz.
  + intros s' SL SA Smd Smem Sregs Hstd Hscr HW Hout.
    pose proof HFI1 as (HS1 & _ & _ & _ & _ & HW1 & _).
    pose proof HS1 as ((HF1 & _) & _). pose proof HF1 as (_ & _ & _ & _ & _ & _ & _ & HM1 & _).
    pose proof (st_okF_regs_ok zsegs E1 _ ms1 HF1) as R1.
    set (memF := ms_mem ms1) in *.
    assert (B10' : base_val E1 (Some 10%nat) = f) by (cbn [base_val]; rewrite EA by lia; exact B10).
    assert (CH : forall r, nth_error (ss_mem (bss (Lcr b))) (match r_lo r with 0 => 1 | 104 => 3 | _ => 4 end) = Some r ->
       r_base r = Some 10%nat -> Forall (chunk_ok zsegs E1 memF f) (r_chunks r)).
    { intros r Hr Hb. destruct (mem_ok_region zsegs E1 memF _ r HM1 (nth_error_In _ _ Hr)) as (_ & _ & _ & Hch).
      rewrite Hb, B10' in Hch. exact Hch. }
    pose proof (CH cr_data' Ldata eq_refl) as Cd. pose proof (CH cr_wh' Lwh eq_refl) as Cw. pose proof (CH cr_crop' Lcrop eq_refl) as Cc.
    cbn [cr_data' cr_wh' cr_crop' r_chunks] in Cd, Cw, Cc. rewrite Forall_forall in Cd, Cw, Cc.
    assert (EQW : forall x, W x -> mbyte zsegs memF x = mbyte zsegs mem x).
    { intros x Hx. unfold W, crop_W in Hx.
      assert (D8 : forall off v z, In (mkChunk off (CVal 8 v)) [mkChunk 16 (CVal 8 (SAlu ALU_ADD (SOff 202 0) (cr_off 205))); mkChunk 8 (CVal 8 (SAlu ALU_ADD (SOff 201 0) (cr_off 204)));
            mkChunk 0 (CVal 8 (SAlu ALU_ADD (SOff 200 0) (cr_off 203))); mkChunk 24 (CVal 8 (SLit 0))] \/
            In (mkChunk off (CVal 8 v)) [mkChunk 368 (CVal 8 (SLit 0)); mkChunk 360 (CVal 8 (SLit 0)); mkChunk 352 (CVal 8 (SLit 0)); mkChunk 344 (CVal 8 (SLit 0))] ->
          0 <= z < 2 ^ 64 -> sv_denot E1 v = Z_to_bv 64 z -> word_mem zsegs mem (f + off) z -> f + off <= x < f + off + 8 ->
          mbyte zsegs memF x = mbyte zsegs mem x).
      { intros off v z Hin Hz Hv Hm Hxx. apply (fld8_bytes zsegs memF mem (f + off) z x); [|exact Hm | exact Hxx].
        apply (chunk_fld8 E1 memF f off v z Hz Hv). destruct Hin as [Hin|Hin]; [exact (Cd _ Hin) | exact (Cc _ Hin)]. }
      assert (D4 : forall off v z, In (mkChunk off (CVal 4 v)) [mkChunk 108 (CVal 4 (SOff 207 0)); mkChunk 104 (CVal 4 (SOff 206 0)); mkChunk 116 (CVal 4 (SLit 47))] ->
          0 <= z < 2 ^ 32 -> sv_denot E1 v = Z_to_bv 64 z -> fld4 mem (f + off) z -> f + off <= x < f + off + 4 ->
          mbyte zsegs memF x = mbyte zsegs mem x).
      { intros off v z Hin Hz Hv Hm Hxx. apply (fld4_bytes memF mem (f + off) z x); [|exact Hm | exact Hxx].
        apply (chunk_fld4 E1 memF f off v z Hz Hv). exact (Cw _ Hin). }
      destruct (Z_lt_ge_dec x (f + 8)) as [?|?]; [apply (D8 0 (SAlu ALU_ADD (SOff 200 0) (cr_off 203)) d0); [cbn; tauto | lia | rewrite cr_add_den, EA by lia; exact X0 | rewrite Z.add_0_r; exact Hd0 | lia]|].
      destruct (Z_lt_ge_dec x (f + 16)) as [?|?]; [apply (D8 8 (SAlu ALU_ADD (SOff 201 0) (cr_off 204)) d1); [cbn; tauto | lia | rewrite cr_add_den, EA by lia; exact X1 | exact Hd1 | lia]|].
      destruct (Z_lt_ge_dec x (f + 24)) as [?|?]; [apply (D8 16 (SAlu ALU_ADD (SOff 202 0) (cr_off 205)) d2); [cbn; tauto | lia | rewrite cr_add_den, EA by lia; exact X2 | exact Hd2 | lia]|].
      destruct (Z_lt_ge_dec x (f + 32)) as [?|?]; [apply (D8 24 (SLit 0) 0); [cbn; tauto | lia | reflexivity | exact Hd3 | lia]|].
      destruct (Z_lt_ge_dec x (f + 108)) as [?|?]; [apply (D4 104 (SOff 206 0) w); [cbn; tauto | lia | rewrite denot_off0, EA by lia; exact X6 | exact Hw | lia]|].
      destruct (Z_lt_ge_dec x (f + 112)) as [?|?]; [apply (D4 108 (SOff 207 0) ht); [cbn; tauto | lia | rewrite denot_off0, EA by lia; exact X7 | exact Hht | lia]|].
      destruct (Z_lt_ge_dec x (f + 352)) as [?|?]; [apply (D8 344 (SLit 0) 0); [cbn; tauto | lia | reflexivity | exact Hc0 | lia]|].
      destruct (Z_lt_ge_dec x (f + 360)) as [?|?]; [apply (D8 352 (SLit 0) 0); [cbn; tauto | lia | reflexivity | exact Hc1 | lia]|].
      destruct (Z_lt_ge_dec x (f + 368)) as [?|?]; [apply (D8 360 (SLit 0) 0); [cbn; tauto | lia | reflexivity | exact Hc2 | lia]|].
      apply (D8 368 (SLit 0) 0); [cbn; tauto | lia | reflexivity | exact Hc3 | lia]. }
    exists s'. left. split; [reflexivity|].
    split; [exact Hstd|]. split; [exact Hscr|].
    exists (HS L A mem md). split.
    * split; [rewrite SL; reflexivity|]. split; [rewrite SA; reflexivity|]. split; [rewrite Smd; reflexivity|].
      intros a Ha Hn. cbn [h_mem]. rewrite Smem. fold memF.
      destruct (Wdec a) as [Wa|Wa].
      -- split; [symmetry; exact (EQW a Wa)|]. split; intros _; [exact (HW1 a Wa) | exact (proj1 (HWp a Wa))].
      -- destruct (Hout a Ha Hn Wa ltac:(unfold Ex; tauto)) as [Q3 Q4]. rewrite Smem in Q3, Q4. cbn [s_mem s0] in Q3, Q4.
         fold memF in Q3, Q4. split; [symmetry; exact Q3 | exact Q4].
    * cbn [sc_ret S_crop0]. split.
      -- rewrite Sregs. rewrite (R1 10%bv). change (ss_regs (sx_ss (bx_e (Lcr b)))) with (ss_regs (bss (Lcr b))). rewrite La0. reflexivity.
      -- split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros a _ _. split; [reflexivity | tauto].
Qed.
End c.
End NativeWorldImage.
Print Assumptions crop0_holds.
