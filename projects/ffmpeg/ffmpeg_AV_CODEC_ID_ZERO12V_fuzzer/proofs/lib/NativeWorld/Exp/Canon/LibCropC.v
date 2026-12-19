(* LibCropC: PROVED: cropP_holds (S_cropP fmt desc, premise the computation CROP_CHK fmt desc = true).
   Content: the generic zero-crop contract proof: av_frame_apply_cropping meets S_cropP fmt desc whenever the
   computation CROP_CHK fmt desc passes (ranges, regions, the 112 descriptor bytes, both engine runs).
   Template of the canonical decode-rule set (ProofKit, FFmpeg/Composition/Canon), rendered into a decoder root by
   stage_canon.py as theories/Harness/NativeExecution/Canon/LibCropC.v (logical NativeWorld.Exp.Canon.LibCropC); the only
   substitutions are ZERO12V_fuzzer (binary tag) and ZERO12V (codec library tag).
   Stage D of revision 3 (runs/sets-rev3b, B068 link 2): source runs/sets-rev3/canon/src/lib/LibCropC.v.in, written by
   runs/sets-rev3/canon/scripts/edit_lib.py from the candidate runs/lib-rules2/templates/LibCropC.v.in (job lib-rules2;
   scratch modules of runs/cljr-control-root/theories/LibRules).  No Admitted / Axiom; assumptions: Rocq
   primitives, Classical_Prop.classic, FunctionalExtensionality.functional_extensionality_dep (the latter two
   only through the root allocator proofs). *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link Require Import Crop.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.EngBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require YN2j.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.LibCrop.
Local Notation S_cropP := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.LibCrop.S_cropP (only parsing).
Local Notation crop_preP := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.LibCrop.crop_preP (only parsing).

(* ---------- parametric engine states (CCropEnt411 with PIXFMT7 -> fmt, CR_DESC7 -> desc) ---------- *)
Definition cr_whP (fmt : Z) : YP09.region := YP09.mkRegion (Some 10%nat) 104 120 104 112
  [mkChunk 104 (CVal 4 (SOff 206 0)); mkChunk 108 (CVal 4 (SOff 207 0)); mkChunk 116 (CVal 4 (SLit fmt))].
Definition cr_descP (desc : Z) : YP09.region := YP09.mkRegion None desc (desc + 112) desc desc [mkChunk desc (CImg 112)].
Definition cr_memP (fmt desc : Z) : list YP09.region := [cr_stack; cr_data; cr_ls; cr_whP fmt; cr_crop; cr_descP desc].
Definition cr_invP (fmt desc : Z) (cs : list acond) : bx :=
  BX (SX (mkSST CR_ENTRY h_regs OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.EngBase.frs (cr_memP fmt desc) None (mkFacts cr_atoms cs [])) (XS [] [])) [] [] [] 210.
Definition cr_invbP (fmt desc : Z) (b : bool) : bx := cr_invP fmt desc (mkAC (if b then BC_NE else BC_EQ) cr_t (SLit 0) :: cr_cz).
Definition cr_whP' (fmt : Z) : YP09.region := YP09.mkRegion (Some 10%nat) 104 120 104 112
  [mkChunk 108 (CVal 4 (SOff 207 0)); mkChunk 104 (CVal 4 (SOff 206 0)); mkChunk 116 (CVal 4 (SLit fmt))].

(* ---------- decidable equalities used by the check ---------- *)
Fixpoint svs_eqb (a b : list sv) : bool :=
  match a, b with [], [] => true | x :: a', y :: b' => sv_eqb x y && svs_eqb a' b' | _, _ => false end.
Lemma svs_eqb_eq : forall a b, svs_eqb a b = true -> a = b.
Proof.
induction a as [|x a IH]; intros [|y b] H; cbn in H; try discriminate; [reflexivity|].
apply andb_prop in H as [H1 H2]. apply sv_eqb_eq in H1. rewrite H1, (IH b H2). reflexivity.
Qed.
Fixpoint chunks_eqb' (a b : list chunk) : bool :=
  match a, b with [], [] => true | x :: a', y :: b' => YN2j.chunk_eqb x y && chunks_eqb' a' b' | _, _ => false end.
Lemma chunks_eqb'_eq : forall a b, chunks_eqb' a b = true -> a = b.
Proof.
induction a as [|x a IH]; intros [|y b] H; cbn in H; try discriminate; [reflexivity|].
apply andb_prop in H as [H1 H2]. apply YN2j.chunk_eqb_eq in H1. rewrite H1, (IH b H2). reflexivity.
Qed.
Definition region_eqb' (a b : YP09.region) : bool :=
  YN2j.obase_eqb' (r_base a) (r_base b) && (r_lo a =? r_lo b) && (r_hi a =? r_hi b) && (r_wlo a =? r_wlo b) &&
  (r_whi a =? r_whi b) && chunks_eqb' (r_chunks a) (r_chunks b).
Lemma region_eqb'_eq : forall a b, region_eqb' a b = true -> a = b.
Proof.
intros [ba la ha wla wha ca] [bb lb hb wlb whb cb] H. unfold region_eqb' in H. cbn [r_base r_lo r_hi r_wlo r_whi r_chunks] in H.
apply andb_prop in H as [H Hc]. apply andb_prop in H as [H Hwh]. apply andb_prop in H as [H Hwl].
apply andb_prop in H as [H Hh]. apply andb_prop in H as [Hb Hl].
apply Z.eqb_eq in Hl, Hh, Hwl, Hwh. apply chunks_eqb'_eq in Hc.
destruct ba, bb; cbn in Hb; try discriminate; [apply Nat.eqb_eq in Hb|]; subst; reflexivity.
Qed.
Definition oreg_eqb (o : option YP09.region) (r : YP09.region) : bool := match o with Some r' => region_eqb' r' r | None => false end.
Lemma oreg_eqb_eq : forall o r, oreg_eqb o r = true -> o = Some r.
Proof. intros [r'|] r H; cbn in H; [rewrite (region_eqb'_eq _ _ H); reflexivity | discriminate]. Qed.

(* ---------- the leaf shape (CCropEnt411.Lcr7_shape and cr_side7 as one boolean) ---------- *)
Definition leaf_shapeb (fmt desc : Z) (b : bool) (L : bx) : bool :=
  (ss_pc (bss L) =? CR_RET) && match ss_resv (bss L) with None => true | Some _ => false end &&
  svs_eqb (ss_fregs (bss L)) OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.EngBase.frs &&
  match clookup ztbl (ss_pc (bss L)) with Some w => w =? 0x8067 | None => false end &&
  sv_eqb (sr_get (ss_regs (bss L)) 10%bv) (SLit 0) &&
  forallb (fun n => sv_eqb (sr_get (ss_regs (bss L)) (Z_to_bv 5 (Z.of_nat n))) (SOff n 0)) lib_keep &&
  oreg_eqb (nth_error (ss_mem (bss L)) 1) cr_data' && oreg_eqb (nth_error (ss_mem (bss L)) 3) (cr_whP' fmt) &&
  oreg_eqb (nth_error (ss_mem (bss L)) 4) cr_crop' &&
  sk_lt (bx_fl (cr_invbP fmt desc b)) (skB (cr_invbP fmt desc b)) (xbB (cr_invbP fmt desc b)) &&
  match xbB (cr_invbP fmt desc b) with [] => true | _ => false end &&
  Nat.leb 210 (bx_fl (cr_invbP fmt desc b)) &&
  regs_atoms_lt (bx_fl (cr_invbP fmt desc b)) (ss_fregs (bss (cr_invbP fmt desc b))).
Lemma cr_skP : forall fmt desc b,
  skB (cr_invbP fmt desc b) = [(Some 2%nat, -64, 0, -64, 0); (Some 10%nat, 0, 32, 0, 32); (Some 10%nat, 64, 76, 0, 0);
     (Some 10%nat, 104, 120, 104, 112); (Some 10%nat, 344, 376, 344, 376);
     (None, desc, desc + 112, desc, desc)].
Proof. intros fmt desc b. reflexivity. Qed.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation ztbl := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Definition crop_leafb (fmt desc : Z) (b : bool) : bool :=
  match exploreB zsegs ztbl 600 [CR_RET] 2 (cr_invbP fmt desc b) with Some [L] => leaf_shapeb fmt desc b L | _ => false end.
(* THE PER-FORMAT CHECK (a computation): format literal range, descriptor range, the 112
   descriptor bytes are image bytes, and both engine runs end in one leaf of the zero-crop shape *)
Definition CROP_CHK (fmt desc : Z) : bool :=
  (0 <=? fmt) && (fmt <? 2 ^ 32) && (0 <=? desc) && (desc + 112 <=? 2 ^ 32) &&
  regions_wf (cr_memP fmt desc) &&
  forallb (fun k => match img_byte zsegs (desc + Z.of_nat k) with Some _ => true | None => false end) (seq 0 112) &&
  crop_leafb fmt desc true && crop_leafb fmt desc false.

Lemma crop_leafb_ok : forall fmt desc b, crop_leafb fmt desc b = true ->
  exists L, exploreB zsegs ztbl 600 [CR_RET] 2 (cr_invbP fmt desc b) = Some [L] /\
  ss_pc (bss L) = CR_RET /\ ss_resv (bss L) = None /\ ss_fregs (bss L) = OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.EngBase.frs /\
  clookup ztbl (ss_pc (bss L)) = Some 0x8067 /\
  sr_get (ss_regs (bss L)) 10%bv = SLit 0 /\
  forallb (fun n => sv_eqb (sr_get (ss_regs (bss L)) (Z_to_bv 5 (Z.of_nat n))) (SOff n 0)) lib_keep = true /\
  nth_error (ss_mem (bss L)) 1 = Some cr_data' /\ nth_error (ss_mem (bss L)) 3 = Some (cr_whP' fmt) /\
  nth_error (ss_mem (bss L)) 4 = Some cr_crop' /\
  sk_lt (bx_fl (cr_invbP fmt desc b)) (skB (cr_invbP fmt desc b)) (xbB (cr_invbP fmt desc b)) = true /\
  xbB (cr_invbP fmt desc b) = [] /\ Nat.leb 210 (bx_fl (cr_invbP fmt desc b)) = true /\
  ss_fregs (bss L) = ss_fregs (bss (cr_invbP fmt desc b)) /\
  regs_atoms_lt (bx_fl (cr_invbP fmt desc b)) (ss_fregs (bss (cr_invbP fmt desc b))) = true.
Proof.
intros fmt desc b H. unfold crop_leafb in H.
destruct (exploreB zsegs ztbl 600 [CR_RET] 2 (cr_invbP fmt desc b)) as [[|L [|L' l]]|]; try discriminate.
exists L. unfold leaf_shapeb in H.
apply andb_prop in H as [H A13]. apply andb_prop in H as [H A12]. apply andb_prop in H as [H A11].
apply andb_prop in H as [H A10]. apply andb_prop in H as [H A9]. apply andb_prop in H as [H A8].
apply andb_prop in H as [H A7]. apply andb_prop in H as [H A6]. apply andb_prop in H as [H A5].
apply andb_prop in H as [H A4]. apply andb_prop in H as [H A3]. apply andb_prop in H as [A1 A2].
apply Z.eqb_eq in A1.
assert (Rv : ss_resv (bss L) = None) by (destruct (ss_resv (bss L)); [discriminate | reflexivity]).
apply svs_eqb_eq in A3.
assert (Cl : clookup ztbl (ss_pc (bss L)) = Some 0x8067)
  by (destruct (clookup ztbl (ss_pc (bss L))) as [w|]; [apply Z.eqb_eq in A4; subst w; reflexivity | discriminate]).
apply sv_eqb_eq in A5. apply oreg_eqb_eq in A7, A8, A9.
assert (Xb : xbB (cr_invbP fmt desc b) = []) by (destruct (xbB (cr_invbP fmt desc b)); [reflexivity | discriminate]).
split; [reflexivity|]. split; [exact A1|]. split; [exact Rv|]. split; [exact A3|]. split; [exact Cl|]. split; [exact A5|].
split; [exact A6|]. split; [exact A7|]. split; [exact A8|]. split; [exact A9|]. split; [exact A10|]. split; [exact Xb|].
split; [exact A12|]. split; [rewrite A3; reflexivity | exact A13].
Qed.

Section c. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.
Variables (fmt desc : Z).
Hypothesis CHK : CROP_CHK fmt desc = true.

Lemma chk_parts : 0 <= fmt < 2 ^ 32 /\ 0 <= desc /\ desc + 112 <= 2 ^ 32 /\
  (forall i, 0 <= i < 112 -> img_byte zsegs (desc + i) <> None) /\
  (forall b, crop_leafb fmt desc b = true).
Proof.
pose proof CHK as H. unfold CROP_CHK in H.
apply andb_prop in H as [H C8]. apply andb_prop in H as [H C7]. apply andb_prop in H as [H C6].
apply andb_prop in H as [H CW]. apply andb_prop in H as [H C4]. apply andb_prop in H as [H C3].
apply andb_prop in H as [C1 C2].
apply Z.leb_le in C1, C3, C4. apply Z.ltb_lt in C2.
split; [lia|]. split; [lia|]. split; [lia|].
split; [|intros [|]; assumption].
intros i Hi. rewrite forallb_forall in C6. specialize (C6 (Z.to_nat i) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in C6 by lia.
destruct (img_byte zsegs (desc + i)); [discriminate | discriminate C6].
Qed.
Lemma cr_wfP : regions_wf (cr_memP fmt desc) = true.
Proof.
pose proof CHK as H. unfold CROP_CHK in H.
repeat (apply andb_prop in H as [H ?]). assumption.
Qed.
Lemma cr_imgP_some : forall i, 0 <= i < 112 -> img_byte zsegs (desc + i) <> None.
Proof. exact (proj1 (proj2 (proj2 (proj2 chk_parts)))). Qed.
Lemma crop_leaf_ok : forall b,
  exists L, exploreB zsegs ztbl 600 [CR_RET] 2 (cr_invbP fmt desc b) = Some [L] /\
  ss_pc (bss L) = CR_RET /\ ss_resv (bss L) = None /\ ss_fregs (bss L) = OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.EngBase.frs /\
  clookup ztbl (ss_pc (bss L)) = Some 0x8067 /\
  sr_get (ss_regs (bss L)) 10%bv = SLit 0 /\
  forallb (fun n => sv_eqb (sr_get (ss_regs (bss L)) (Z_to_bv 5 (Z.of_nat n))) (SOff n 0)) lib_keep = true /\
  nth_error (ss_mem (bss L)) 1 = Some cr_data' /\ nth_error (ss_mem (bss L)) 3 = Some (cr_whP' fmt) /\
  nth_error (ss_mem (bss L)) 4 = Some cr_crop' /\
  sk_lt (bx_fl (cr_invbP fmt desc b)) (skB (cr_invbP fmt desc b)) (xbB (cr_invbP fmt desc b)) = true /\
  xbB (cr_invbP fmt desc b) = [] /\ Nat.leb 210 (bx_fl (cr_invbP fmt desc b)) = true /\
  ss_fregs (bss L) = ss_fregs (bss (cr_invbP fmt desc b)) /\
  regs_atoms_lt (bx_fl (cr_invbP fmt desc b)) (ss_fregs (bss (cr_invbP fmt desc b))) = true.
Proof. intros b. apply crop_leafb_ok. exact (proj2 (proj2 (proj2 (proj2 chk_parts))) b). Qed.

Theorem cropP_holds : s_holds API (S_cropP fmt desc) CR_ENTRY.
Proof.
intros [fx L A regs mem md] [[[[[[[[[f fl] d0] d1] d2] l0] l1] l2] w] ht] ((Hfrm & Harg & Hcp) & Hfp & Hpre).
cbn [s_fx s_L s_A s_regs s_mem s_md hs h_L h_A h_mem h_md sc_stk sc_a sc_fp sc_pre S_cropP crop_preP] in Hfrm, Harg, Hcp, Hfp, Hpre |- *.
destruct Hpre as (Hf0 & Hf1 & Rfl & Rd0 & Rd1 & Rd2 & Rl0 & Rl1 & Rl2 & Rw & Rh & Hd0 & Hd1 & Hd2 & Hd3 & Hl0 & Hl1 & Hl2 &
  Hw & Hht & Hfmt & Hc0 & Hc1 & Hc2 & Hc3 & HWp & Img & Dd).
unfold h8, h4 in *. cbn [h_mem h_L h_A] in *.
destruct chk_parts as (Fr & Dd0 & Dd1 & _ & _).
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
destruct (crop_leaf_ok b) as (Lb & LE & Lpc & Lrv & Lfr & Lret & La0 & Lkeep & Ldata & Lwh & Lcrop & Sd1 & Sd2 & Sd3 & Sd4 & Sd5).
pose proof (cr_skP fmt desc b) as SK.
assert (HFI0 : FI API s0 E0 210 512 W Ex L A md E0 (cr_invbP fmt desc b) ms0).
{ split; [|split; [apply env_agree_refl|split; [exact HMR|split; [|split; [|split]]]]].
  - split; [split|].
    + unfold st_okF. cbn [cr_invbP cr_invP bss bx_e sx_ss ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts resv_denot].
      rewrite frs_h. split; [apply h_fregs_ok|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact Hfrm|]. split; [reflexivity|]. split; [apply h_regs_ok|]. split.
      * split; [exact cr_wfP|]. split.
        -- unfold cr_memP. repeat (apply Forall_cons); try apply Forall_nil;
             unfold region_ok; cbn [cr_stack cr_data cr_ls cr_whP cr_crop cr_descP r_base r_lo r_hi r_wlo r_whi r_chunks];
             rewrite ?B2, ?B10; cbn [base_val].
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
              ** apply (chunkv4_ok E0 _ f 116 (SLit fmt) fmt); [lia | reflexivity | exact Hfmt].
           ++ split; [lia|]. split; [lia|]. split; [intros o Ho; apply HWp; unfold crop_W; lia|].
              repeat (apply Forall_cons); try apply Forall_nil.
              ** apply (chunkv8_ok E0 _ f 344 (SLit 0) 0); [lia | reflexivity | exact Hc0].
              ** apply (chunkv8_ok E0 _ f 352 (SLit 0) 0); [lia | reflexivity | exact Hc1].
              ** apply (chunkv8_ok E0 _ f 360 (SLit 0) 0); [lia | reflexivity | exact Hc2].
              ** apply (chunkv8_ok E0 _ f 368 (SLit 0) 0); [lia | reflexivity | exact Hc3].
           ++ split; [lia|]. split; [lia|]. split; [intros o Ho; lia|]. constructor; [|constructor].
              intros i Hi. cbn [c_len c_val cv_len c_off] in Hi |- *. cbn [cbyte].
              rewrite Z.add_0_l. pose proof (Img i Hi) as Q. pose proof (cr_imgP_some i Hi) as S.
              destruct (img_byte zsegs (desc + i)) as [bb|] eqn:Eb; [|contradiction].
              exists bb. split; [reflexivity|]. cbn [hs h_mem s_mem] in Q. exact Q.
        -- cbn [pairwise_disjoint all_disjoint cr_memP]. unfold extent_disjoint.
           cbn [cr_stack cr_data cr_ls cr_whP cr_crop cr_descP r_base r_lo r_hi]. rewrite ?B2, ?B10. cbn [base_val].
           repeat split; lia.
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
change (SR zsegs (mkCfg ms0 md) (fc_out (to_fc API (S_cropP fmt desc)) s0 (f, fl, d0, d1, d2, l0, l1, l2, w, ht))).
apply (FI_seg API AX ztbl OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl_ok s0 E0 210 512 W Ex Wdec Wrange L A md E0 (cr_invbP fmt desc b) ms0 Lb 600 [CR_RET] 2 _ HFI0 LE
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
  assert (KP : forall n, In n lib_keep -> sv_denot E1 (sr_get (ss_regs (bss Lb)) (Z_to_bv 5 (Z.of_nat n))) = getr regs (Z_to_bv 5 (Z.of_nat n))).
  { intros n Hn. rewrite forallb_forall in Lkeep. pose proof (Lkeep n Hn) as Hk'. apply sv_eqb_eq in Hk'.
    assert (Hlt : (n < 32)%nat) by (cbn in Hn; repeat (destruct Hn as [<-|Hn]; [lia|]); destruct Hn).
    rewrite Hk', denot_off0, EA by lia. unfold E0. apply h_ew_r. exact Hlt. }
  apply (FI_ret API ztbl OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl_ok s0 E0 210 512 W Ex L A md E1 Lb ms1 _ HFI1 Lret Lrv).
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
    assert (CH : forall r, nth_error (ss_mem (bss Lb)) (match r_lo r with 0 => 1 | 104 => 3 | _ => 4 end) = Some r ->
       r_base r = Some 10%nat -> Forall (chunk_ok zsegs E1 memF f) (r_chunks r)).
    { intros r Hr Hb. destruct (mem_ok_region zsegs E1 memF _ r HM1 (nth_error_In _ _ Hr)) as (_ & _ & _ & Hch).
      rewrite Hb, B10' in Hch. exact Hch. }
    pose proof (CH cr_data' Ldata eq_refl) as Cd. pose proof (CH (cr_whP' fmt) Lwh eq_refl) as Cw. pose proof (CH cr_crop' Lcrop eq_refl) as Cc.
    cbn [cr_data' cr_whP' cr_crop' r_chunks] in Cd, Cw, Cc. rewrite Forall_forall in Cd, Cw, Cc.
    assert (EQW : forall x, W x -> mbyte zsegs memF x = mbyte zsegs mem x).
    { intros x Hx. unfold W, crop_W in Hx.
      assert (D8 : forall off v z, In (mkChunk off (CVal 8 v)) [mkChunk 16 (CVal 8 (SAlu ALU_ADD (SOff 202 0) (cr_off 205))); mkChunk 8 (CVal 8 (SAlu ALU_ADD (SOff 201 0) (cr_off 204)));
            mkChunk 0 (CVal 8 (SAlu ALU_ADD (SOff 200 0) (cr_off 203))); mkChunk 24 (CVal 8 (SLit 0))] \/
            In (mkChunk off (CVal 8 v)) [mkChunk 368 (CVal 8 (SLit 0)); mkChunk 360 (CVal 8 (SLit 0)); mkChunk 352 (CVal 8 (SLit 0)); mkChunk 344 (CVal 8 (SLit 0))] ->
          0 <= z < 2 ^ 64 -> sv_denot E1 v = Z_to_bv 64 z -> word_mem zsegs mem (f + off) z -> f + off <= x < f + off + 8 ->
          mbyte zsegs memF x = mbyte zsegs mem x).
      { intros off v z Hin Hz Hv Hm Hxx. apply (fld8_bytes zsegs memF mem (f + off) z x); [|exact Hm | exact Hxx].
        apply (chunk_fld8 E1 memF f off v z Hz Hv). destruct Hin as [Hin|Hin]; [exact (Cd _ Hin) | exact (Cc _ Hin)]. }
      assert (D4 : forall off v z, In (mkChunk off (CVal 4 v)) [mkChunk 108 (CVal 4 (SOff 207 0)); mkChunk 104 (CVal 4 (SOff 206 0)); mkChunk 116 (CVal 4 (SLit fmt))] ->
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
    * cbn [sc_ret S_cropP]. split.
      -- rewrite Sregs. rewrite (R1 10%bv). change (ss_regs (sx_ss (bx_e Lb))) with (ss_regs (bss Lb)). rewrite La0. reflexivity.
      -- split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros a _ _. split; [reflexivity | tauto].
Qed.
End c.
End NativeWorldImage.
