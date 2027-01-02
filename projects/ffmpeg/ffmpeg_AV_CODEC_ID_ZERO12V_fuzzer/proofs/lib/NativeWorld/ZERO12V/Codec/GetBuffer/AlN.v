(* SPDX-License-Identifier: MIT *)
(** avcodec_align_dimensions2(ctx, &w, &h, linesize_align) (169 instructions at the avcodec_align_dimensions2 symbol,
    with av_pix_fmt_desc_get in the code table) as the corrected contract [Gb2SpecN.S_align_dims2_n] with the concrete
    precondition [Gb2SpecN.AL_PRE], stack bound 48, by one engine run in the shape of [FpsN]: the context fields
    (codec_id 200, pix_fmt 47, lowres 0) are literals, the descriptor and the switch-table entry for pix_fmt 47 are
    image-backed regions, so the switch, the codec-id tests and the stride loop run concretely; the run has a single
    leaf.  The two stored values (w + 15) & ~15 and (h + 31) & ~31 are FFALIGN(w, 16) and FFALIGN(h, 32) for every
    w, h in [1, 16384], checked by computation ([ZdenW.forall_range]).  Also: [AL_PRE] is local below the ceiling. *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBLoop ExtBFrame EngBase ZdenBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import FnBaseH.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Impl0.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import MRUser FnInv FnRet.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbArith Gb2Spec Gb2Eng Gb2SpecN ZdenW.
Import ListNotations.
Open Scope Z_scope.

Definition AL_RET : Z := ALIGN_DIMS + 388.
Definition altbl : ctable := Eval vm_compute in
  build_table Plain.M.loaded_segments CA_avcodec_align_dimensions2 169 (build_table Plain.M.loaded_segments CA_av_pix_fmt_desc_get 10 TEmpty).
Definition astk : YP09.region := YP09.mkRegion (Some 2%nat) (-48) 0 (-48) 0 [].
Definition actx : YP09.region := YP09.mkRegion (Some 10%nat) 24 724 24 24
  [mkChunk 24 (CVal 4 (SLit 200)); mkChunk 136 (CVal 4 (SLit 47)); mkChunk 720 (CVal 4 (SLit 0))].
Definition apw : YP09.region := YP09.mkRegion (Some 11%nat) 0 4 0 4 [mkChunk 0 (CVal 4 (SOff 200 0))].
Definition aph : YP09.region := YP09.mkRegion (Some 12%nat) 0 4 0 4 [mkChunk 0 (CVal 4 (SOff 201 0))].
Definition apa : YP09.region := YP09.mkRegion (Some 13%nat) 0 16 0 16 [].
Definition adesc : YP09.region := YP09.mkRegion None CA_pixdesc_yuv422p16 (CA_pixdesc_yuv422p16 + 112) CA_pixdesc_yuv422p16 CA_pixdesc_yuv422p16
  [mkChunk CA_pixdesc_yuv422p16 (CImg 112)].
Definition ajt : YP09.region := YP09.mkRegion None CA_align_jt47 (CA_align_jt47 + 4) CA_align_jt47 CA_align_jt47 [mkChunk CA_align_jt47 (CImg 4)].
Definition al_facts : facts := mkFacts [(200%nat, mkAF 1 16384 0); (201%nat, mkAF 1 16384 0)] [] [].
Definition al_inv : bx := BX (SX (mkSST ALIGN_DIMS h_regs frs [astk; actx; apw; aph; apa; adesc; ajt] None al_facts) (XS [] [])) [] [] [] 210.
Definition alLeaves : list bx :=
  Eval vm_compute in match exploreB Plain.M.loaded_segments altbl 400 [AL_RET] 8 al_inv with Some l => l | None => [] end.
Definition Lal2 : bx := nth 0 alLeaves al_inv.

Definition aw_t : sv := SAlu ALU_AND (SOff 200 15) (SLit 18446744073709551600).
Definition ah_t : sv := SAlu ALU_AND (SOff 201 31) (SLit 18446744073709551584).
Lemma aw_all : forallb (fun i => Z.eqb (evz (1 * Z.of_nat i) aw_t) (aw (1 * Z.of_nat i))) (seq 1 16384) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ah_all : forallb (fun i => Z.eqb (evz (1 * Z.of_nat i) ah_t) (ah (1 * Z.of_nat i))) (seq 1 16384) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma aw_ok : forall w, 1 <= w <= 16384 -> evz w aw_t = aw w.
Proof. intros w Hw. apply Z.eqb_eq. apply (forall_range (fun z => Z.eqb (evz z aw_t) (aw z)) 1 16384 w aw_all); [lia | cbn; lia | apply Z.mod_1_r]. Qed.
Lemma ah_ok : forall h, 1 <= h <= 16384 -> evz h ah_t = ah h.
Proof. intros h Hh. apply Z.eqb_eq. apply (forall_range (fun z => Z.eqb (evz z ah_t) (ah z)) 1 16384 h ah_all); [lia | cbn; lia | apply Z.mod_1_r]. Qed.

(* a wrapper lia cannot see through, so the many disjunctive placement facts do not blow up its case analysis *)
Inductive hide (P : Prop) : Prop := Hide : P -> hide P.
Lemma hide_i : forall P : Prop, P -> hide P. Proof. intros P H. exact (Hide P H). Qed.
Ltac djt := first [ lia | match goal with H : hide (_ \/ _) |- _ => let H' := fresh in pose proof H as H';
  destruct H' as [[H'|H']]; lia end ].
Lemma zdec_f : forall lo a hi, lo <= a < hi \/ ~ (lo <= a < hi).
Proof. intros. lia. Qed.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation ztbl := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Lemma altbl_def : altbl = build_table Plain.M.loaded_segments CA_avcodec_align_dimensions2 169
  (build_table Plain.M.loaded_segments CA_av_pix_fmt_desc_get 10 TEmpty).
Proof. vm_compute. reflexivity. Qed.
Lemma altbl_in_z : forallb (fun q => match clookup altbl q, clookup ztbl q with
  | Some a, Some b => Z.eqb a b | None, _ => true | _, _ => false end)
  (map (fun k => CA_avcodec_align_dimensions2 + 4 * Z.of_nat k) (seq 0 169) ++ map (fun k => CA_av_pix_fmt_desc_get + 4 * Z.of_nat k) (seq 0 10)) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma altbl_ok_z : table_ok zsegs altbl.
Proof.
intros q w H. apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl_ok.
assert (Hq : In q (map (fun k => CA_avcodec_align_dimensions2 + 4 * Z.of_nat k) (seq 0 169) ++ map (fun k => CA_av_pix_fmt_desc_get + 4 * Z.of_nat k) (seq 0 10))).
{ pose proof H as H0. rewrite altbl_def in H0.
  destruct (build_table_keys Plain.M.loaded_segments 169 CA_avcodec_align_dimensions2 _ q w ltac:(lia) H0) as [H1|(k & Hk & ->)].
  - destruct (build_table_keys Plain.M.loaded_segments 10 CA_av_pix_fmt_desc_get TEmpty q w ltac:(lia) H1) as [H2|(k & Hk & ->)].
    + unfold clookup in H2. destruct (0 <=? q); [destruct (ckey q); cbn in H2; discriminate | discriminate].
    + apply in_or_app. right. apply in_map_iff. exists k. split; [reflexivity | apply in_seq; lia].
  - apply in_or_app. left. apply in_map_iff. exists k. split; [reflexivity | apply in_seq; lia]. }
pose proof altbl_in_z as C. rewrite forallb_forall in C. specialize (C q Hq).
rewrite H in C. destruct (clookup ztbl q) as [b|]; [|discriminate]. apply Z.eqb_eq in C. subst. reflexivity.
Qed.
Lemma alE_eq : exploreB zsegs altbl 400 [AL_RET] 8 al_inv = Some [Lal2].
Proof. vm_compute. reflexivity. Qed.

Lemma U64f : forall a, 0 <= a < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 a) = a.
Proof. intros a Ha. rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus; cbn; lia. Qed.
Lemma img_some_d : forall i, 0 <= i < 112 -> img_byte zsegs (CA_pixdesc_yuv422p16 + i) <> None.
Proof.
assert (C : forallb (fun k => match img_byte zsegs (CA_pixdesc_yuv422p16 + Z.of_nat k) with Some _ => true | None => false end) (seq 0 112) = true)
  by (vm_compute; reflexivity).
intros i Hi. rewrite forallb_forall in C. specialize (C (Z.to_nat i) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in C by lia.
destruct (img_byte zsegs (CA_pixdesc_yuv422p16 + i)); [discriminate | discriminate C].
Qed.
Lemma img_some_j : forall i, 0 <= i < 4 -> img_byte zsegs (CA_align_jt47 + i) <> None.
Proof.
assert (C : forallb (fun k => match img_byte zsegs (CA_align_jt47 + Z.of_nat k) with Some _ => true | None => false end) (seq 0 4) = true)
  by (vm_compute; reflexivity).
intros i Hi. rewrite forallb_forall in C. specialize (C (Z.to_nat i) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in C by lia.
destruct (img_byte zsegs (CA_align_jt47 + i)); [discriminate | discriminate C].
Qed.
Lemma img_chunk : forall E m a n, (forall i, 0 <= i < n -> img_byte zsegs (a + i) <> None) ->
  (forall i, 0 <= i < n -> mbyte zsegs m (a + i) = img_byte zsegs (a + i)) ->
  chunk_ok zsegs E m 0 (mkChunk a (CImg n)).
Proof.
intros E m a n Hs Hi i Hn. cbn [c_len c_val cv_len c_off] in Hn |- *. cbn [cbyte]. rewrite Z.add_0_l.
pose proof (Hi i Hn) as Q. pose proof (Hs i Hn) as S.
destruct (img_byte zsegs (a + i)) as [b|] eqn:Eb; [|contradiction]. exists b. split; [reflexivity | exact Q].
Qed.

(* [AL_PRE] reads only memory below the allocation ceiling *)
Lemma AL_PRE_local : forall {rc : RunCeil} (h h' : hstate) (c : Z), AL_PRE PIXDESC47 AL_JT47 h c ->
  h_L h' = h_L h -> h_A h' = h_A h -> h_md h' = h_md h ->
  (forall a, 0 <= a < alloc_ceiling -> mbyte zsegs (h_mem h') a = mbyte zsegs (h_mem h) a) -> AL_PRE PIXDESC47 AL_JT47 h' c.
Proof.
intros rc h h' c (H0 & H1 & H24 & H136 & H720 & Hd & Hj & D1 & D2) _ _ _ Hm. pose proof YM05.alloc_ceiling_val as ACV.
unfold PIXDESC47, AL_JT47 in *.
split; [exact H0|]. split; [exact H1|].
split; [intros k Hk; unfold h4, fld4 in *; rewrite Hm by lia; exact (H24 k Hk)|].
split; [intros k Hk; unfold h4, fld4 in *; rewrite Hm by lia; exact (H136 k Hk)|].
split; [intros k Hk; unfold h4, fld4 in *; rewrite Hm by lia; exact (H720 k Hk)|].
split; [intros i Hi; rewrite Hm by lia; exact (Hd i Hi)|].
split; [intros i Hi; rewrite Hm by lia; exact (Hj i Hi)|].
split; assumption.
Qed.

Section c. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.

Theorem al_n_holds : s_holds API (S_align_dims2_n PIXDESC47 48 AL_JT47 (AL_PRE PIXDESC47 AL_JT47)) ALIGN_DIMS.
Proof.
intros [fx L A regs mem md] [[[[[ctx pw] ph] pa] w] ht] ((Hfrm & Harg & Hcp) & Hfp & Hpre).
cbn [s_fx s_L s_A s_regs s_mem s_md hs h_L h_A h_mem h_md sc_stk sc_a sc_fp sc_pre S_align_dims2_n] in Hfrm, Harg, Hcp, Hfp, Hpre |- *.
destruct Hpre as ((Hc0 & Hc1 & H24 & H136 & H720 & ImgD & ImgJ & Dcd & Dcj) & Hw4 & Hh4 & Hw & Hh & Hpw0 & Hpw1 & Hph0 & Hph1 & Hpa0 & Hpa1 &
  Wpw & Wph & Wpa & Npw & Nph & Npa & D12 & D13 & D23 & Dal).
unfold PIXDESC47, AL_JT47 in *.
apply hide_i in Dcd. apply hide_i in Dcj. apply hide_i in D12. apply hide_i in D13. apply hide_i in D23.
destruct Hcp as (HMR & HWF & Hbd & Hret & Hsp16 & Hceil & Hsp63 & Hstkw & Htp & Herr & _).
pose proof YM05.alloc_ceiling_val as ACV.
set (sp := spZ regs) in *.
pose proof (bv_unsigned_in_range 64 (getr regs 2)) as Rsp. change (bv_modulus 64) with (2 ^ 64) in Rsp. fold (spZ regs) sp in Rsp.
assert (Ra0 : forall i v, nth_error [ctx; pw; ph; pa] i = Some v -> (i < 8)%nat -> getr regs (Z_to_bv 5 (10 + Z.of_nat i)) = Z_to_bv 64 v)
  by exact Harg.
set (xs := fun i : nat => Z_to_bv 64 (match i with 0%nat => w | _ => ht end)).
set (E0 := h_env regs fp_regs xs).
assert (X0 : ew E0 200 = Z_to_bv 64 w) by exact (h_ew_x regs fp_regs xs 0).
assert (X1 : ew E0 201 = Z_to_bv 64 ht) by exact (h_ew_x regs fp_regs xs 1).
assert (Breg : forall (n : nat) v, (n < 4)%nat -> nth_error [ctx; pw; ph; pa] n = Some v -> 0 <= v < 2 ^ 64 ->
  bv_unsigned (ew E0 (10 + n)) = v).
{ intros n v Hn Hv Hr. unfold E0. rewrite h_ew_r by lia. replace (Z_to_bv 5 (Z.of_nat (10 + n))) with (Z_to_bv 5 (10 + Z.of_nat n)) by (f_equal; lia).
  rewrite (Ra0 n v Hv ltac:(lia)). apply U64f. exact Hr. }
assert (B2 : base_val E0 (Some 2%nat) = sp) by (cbn [base_val]; unfold E0; rewrite h_ew_r by lia; reflexivity).
assert (B10 : base_val E0 (Some 10%nat) = ctx) by (cbn [base_val]; exact (Breg 0%nat ctx ltac:(lia) eq_refl ltac:(lia))).
assert (B11 : base_val E0 (Some 11%nat) = pw) by (cbn [base_val]; exact (Breg 1%nat pw ltac:(lia) eq_refl ltac:(lia))).
assert (B12 : base_val E0 (Some 12%nat) = ph) by (cbn [base_val]; exact (Breg 2%nat ph ltac:(lia) eq_refl ltac:(lia))).
assert (B13 : base_val E0 (Some 13%nat) = pa) by (cbn [base_val]; exact (Breg 3%nat pa ltac:(lia) eq_refl ltac:(lia))).
assert (U200 : u E0 200 = w) by (unfold u; rewrite X0; apply U64f; lia).
assert (U201 : u E0 201 = ht) by (unfold u; rewrite X1; apply U64f; lia).
assert (NS : forall x, al_cells pw ph pa x -> ~ (sp - 48 <= x < sp)) by (intros x Hx Hs; apply (Hfp x Hx); left; exact Hs).
assert (Sdj : forall p n, (forall x, p <= x < p + n -> al_cells pw ph pa x) -> 0 < n -> p + n <= sp - 48 \/ sp <= p).
{ intros p n Hin Hn. destruct (Z_le_gt_dec (p + n) (sp - 48)) as [|G]; [left; lia|]. right.
  destruct (Z_le_gt_dec sp p) as [|G2]; [lia|]. exfalso. apply (NS (Z.max p (sp - 48))); [apply Hin; lia | lia]. }
assert (Spw : pw + 4 <= sp - 48 \/ sp <= pw) by (apply Sdj; [intros x Hx; unfold al_cells; lia | lia]).
assert (Sph : ph + 4 <= sp - 48 \/ sp <= ph) by (apply Sdj; [intros x Hx; unfold al_cells; lia | lia]).
assert (Spa : pa + 16 <= sp - 48 \/ sp <= pa) by (apply Sdj; [intros x Hx; unfold al_cells; lia | lia]).
assert (Dc : forall p n, (forall x, p <= x < p + n -> al_cells pw ph pa x) -> 0 < n ->
  (p + n <= ctx + 24 \/ ctx + 724 <= p) /\ (p + n <= CA_pixdesc_yuv422p16 \/ CA_pixdesc_yuv422p16 + 112 <= p) /\
  (p + n <= CA_align_jt47 \/ CA_align_jt47 + 4 <= p)).
{ intros p n Hin Hn. split; [|split].
  - destruct (Z_le_gt_dec (p + n) (ctx + 24)) as [|G]; [left; lia|]. right.
    destruct (Z_le_gt_dec (ctx + 724) p) as [|G2]; [lia|]. exfalso.
    apply (proj1 (Dal (Z.max p (ctx + 24)) (Hin (Z.max p (ctx + 24)) ltac:(lia)))). lia.
  - destruct (Z_le_gt_dec (p + n) CA_pixdesc_yuv422p16) as [|G]; [left; lia|]. right.
    destruct (Z_le_gt_dec (CA_pixdesc_yuv422p16 + 112) p) as [|G2]; [lia|]. exfalso.
    apply (proj1 (proj2 (Dal (Z.max p CA_pixdesc_yuv422p16) (Hin (Z.max p CA_pixdesc_yuv422p16) ltac:(lia))))). lia.
  - destruct (Z_le_gt_dec (p + n) CA_align_jt47) as [|G]; [left; lia|]. right.
    destruct (Z_le_gt_dec (CA_align_jt47 + 4) p) as [|G2]; [lia|]. exfalso.
    apply (proj2 (proj2 (Dal (Z.max p CA_align_jt47) (Hin (Z.max p CA_align_jt47) ltac:(lia))))). lia. }
pose proof (Dc pw 4 ltac:(intros x Hx; unfold al_cells; lia) ltac:(lia)) as (Cw1 & Cw2 & Cw3).
pose proof (Dc ph 4 ltac:(intros x Hx; unfold al_cells; lia) ltac:(lia)) as (Ch1 & Ch2 & Ch3).
pose proof (Dc pa 16 ltac:(intros x Hx; unfold al_cells; lia) ltac:(lia)) as (Ca1 & Ca2 & Ca3).
clear Dal Dc Sdj.
apply hide_i in Spw. apply hide_i in Sph. apply hide_i in Spa. apply hide_i in Cw1. apply hide_i in Cw2. apply hide_i in Cw3.
apply hide_i in Ch1. apply hide_i in Ch2. apply hide_i in Ch3. apply hide_i in Ca1. apply hide_i in Ca2. apply hide_i in Ca3.
set (s0 := FS fx L A regs mem md).
set (W := fun a => al_cells pw ph pa a).
assert (Wdec : forall a, W a \/ ~ W a) by (intros a; unfold W, al_cells; lia).
assert (Wrange : forall a, scratch_k B 48 (s_regs s0) a \/ W a -> 0 <= a < 2 ^ 64)
  by (intros a [Ha|Ha]; [unfold scratch_k in Ha; change (s_regs s0) with regs in Ha; fold sp in Ha; destruct ERRNO_LOW; lia | unfold W, al_cells in Ha; lia]).
set (Ex := fun (_ : layout) (_ : astate) (_ : Z) => False).
set (ms0 := @mkst fx regs (Z_to_bv 64 ALIGN_DIMS) mem (seg_rom zsegs)).
assert (HFI0 : FI API s0 E0 210 48 W Ex L A md E0 al_inv ms0).
{ split; [|split; [apply env_agree_refl|split; [exact HMR|split; [|split; [|split]]]]].
  - split; [split|].
    + unfold st_okF. cbn [al_inv bss bx_e sx_ss ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts resv_denot].
      rewrite frs_h. split; [apply h_fregs_ok|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact Hfrm|]. split; [reflexivity|]. split; [apply h_regs_ok|]. split.
      * split; [reflexivity|]. split.
        -- constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor]]]]]]];
             unfold region_ok; cbn [astk actx apw aph apa adesc ajt r_base r_lo r_hi r_wlo r_whi r_chunks].
           ++ rewrite B2. split; [lia|]. split; [lia|]. split; [intros o Ho; apply Hstkw; lia | constructor].
           ++ rewrite B10. split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
              constructor; [|constructor; [|constructor; [|constructor]]].
              ** apply (chunkv4_ok E0 _ ctx 24 (SLit 200) 200); [lia | reflexivity | exact H24].
              ** apply (chunkv4_ok E0 _ ctx 136 (SLit 47) 47); [lia | reflexivity | exact H136].
              ** apply (chunkv4_ok E0 _ ctx 720 (SLit 0) 0); [lia | reflexivity | exact H720].
           ++ rewrite B11. split; [lia|]. split; [lia|]. split; [intros o Ho; apply Wpw; lia|]. constructor; [|constructor].
              apply (chunkv4_ok E0 _ pw 0 (SOff 200 0) w); [lia | rewrite denot_off0; exact X0 | rewrite Z.add_0_r; exact Hw4].
           ++ rewrite B12. split; [lia|]. split; [lia|]. split; [intros o Ho; apply Wph; lia|]. constructor; [|constructor].
              apply (chunkv4_ok E0 _ ph 0 (SOff 201 0) ht); [lia | rewrite denot_off0; exact X1 | rewrite Z.add_0_r; exact Hh4].
           ++ rewrite B13. split; [lia|]. split; [lia|]. split; [intros o Ho; apply Wpa; lia | constructor].
           ++ cbn [base_val]. split; [lia|]. split; [lia|]. split; [intros o Ho; lia|]. constructor; [|constructor].
              apply img_chunk; [exact img_some_d | exact ImgD].
           ++ cbn [base_val]. split; [lia|]. split; [lia|]. split; [intros o Ho; lia|]. constructor; [|constructor].
              apply img_chunk; [exact img_some_j | exact ImgJ].
        -- cbn [pairwise_disjoint all_disjoint]. unfold extent_disjoint.
           cbn [astk actx apw aph apa adesc ajt r_base r_lo r_hi]. rewrite B2, B10, B11, B12, B13. cbn [base_val].
           repeat split; djt.
      * split; [|split; [exact I | exact I]].
        cbn [atoms_ok al_facts f_atoms]. unfold afact_ok. cbn [af_lo af_hi af_al2].
        fold (u E0 200) (u E0 201). rewrite U200, U201, !Z.mod_1_r. repeat split; lia.
    + split; [constructor|]. split; [constructor|]. split; [constructor|]. intros i j x y _ Hi. destruct i; discriminate.
    + split; [constructor|]. split; constructor.
  - intros a _ _ _ _. cbn. split; [reflexivity | tauto].
  - intros x Hx. unfold scratch_k in Hx. change (s_regs s0) with regs in Hx. fold sp in Hx. destruct Hx as [Hx|Hx]; [apply Hstkw; exact Hx | apply Herr; exact Hx].
  - intros x Hx. unfold W, al_cells in Hx. destruct Hx as [Hx|[Hx|Hx]];
      [replace x with (pw + (x - pw)) by lia; apply Wpw | replace x with (ph + (x - ph)) by lia; apply Wph | replace x with (pa + (x - pa)) by lia; apply Wpa]; lia.
  - split; [exact Hfrm | intros r; reflexivity]. }
destruct (mr_model B MR LAWS _ _ _ _ HMR) as (Hh0 & Hlz & _).
change (SR zsegs (mkCfg ms0 md) (fc_out (to_fc API (S_align_dims2_n CA_pixdesc_yuv422p16 48 CA_align_jt47 (AL_PRE CA_pixdesc_yuv422p16 CA_align_jt47))) s0 (ctx, pw, ph, pa, w, ht))).
assert (SK : skB al_inv = [(Some 2%nat, -48, 0, -48, 0); (Some 10%nat, 24, 724, 24, 24); (Some 11%nat, 0, 4, 0, 4);
  (Some 12%nat, 0, 4, 0, 4); (Some 13%nat, 0, 16, 0, 16);
  (None, CA_pixdesc_yuv422p16, CA_pixdesc_yuv422p16 + 112, CA_pixdesc_yuv422p16, CA_pixdesc_yuv422p16);
  (None, CA_align_jt47, CA_align_jt47 + 4, CA_align_jt47, CA_align_jt47)]) by (vm_compute; reflexivity).
apply (FI_seg API AX altbl altbl_ok_z s0 E0 210 48 W Ex Wdec Wrange L A md E0 al_inv ms0 Lal2 400 [AL_RET] 8 _ HFI0 alE_eq
  ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; lia) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
- intros a (b & lo & hi & wl & wh & Ht & Ha). rewrite SK in Ht.
  destruct Ht as [Hq|[Hq|[Hq|[Hq|[Hq|[Hq|[Hq|[]]]]]]]]; injection Hq as <- <- <- <- <-;
    rewrite ?B2, ?B10, ?B11, ?B12, ?B13 in Ha; cbn [base_val] in Ha;
    first [lia | left; unfold scratch_k; change (s_regs s0) with regs; fold sp; left; lia | right; unfold W, al_cells; lia].
- intros a (b & lo & hi & wl & wh & Ht & Ha). right. rewrite SK in Ht.
  destruct Ht as [Hq|[Hq|[Hq|[Hq|[Hq|[Hq|[Hq|[]]]]]]]]; injection Hq as <- <- <- <- <-;
    rewrite ?B2, ?B10, ?B11, ?B12, ?B13 in Ha; cbn [base_val] in Ha; intros Ho; try lia.
  + pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR Ho). lia.
  + apply (Npw (a - pw)); [lia|]. replace (pw + (a - pw)) with a by lia. exact Ho.
  + apply (Nph (a - ph)); [lia|]. replace (ph + (a - ph)) with a by lia. exact Ho.
  + apply (Npa (a - pa)); [lia|]. replace (pa + (a - pa)) with a by lia. exact Ho.
- exact Hh0.
- exact Hlz.
- intros E1 ms1 HFI1 HA1.
  assert (EA : forall n, (n < 210)%nat -> ew E1 n = ew E0 n) by exact (proj1 HA1).
  apply (FI_ret API altbl altbl_ok_z s0 E0 210 48 W Ex L A md E1 Lal2 ms1 _ HFI1 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
  + replace (sr_get (ss_regs (bss Lal2)) 1%bv) with (SOff 1 0) by (vm_compute; reflexivity).
    rewrite denot_off0, EA by lia. unfold E0. rewrite h_ew_r by lia. reflexivity.
  + exact Hret.
  + intros r Hr. unfold callee_saved in Hr.
    assert (Hn : exists n : nat, r = Z.of_nat n /\ (n < 32)%nat) by (exists (Z.to_nat r); lia).
    destruct Hn as (n & -> & Hn).
    assert (Hv : sr_get (ss_regs (bss Lal2)) (Z_to_bv 5 (Z.of_nat n)) = SOff n 0).
    { assert (Hc : n = 2%nat \/ n = 3%nat \/ n = 4%nat \/ n = 8%nat \/ n = 9%nat \/ (18 <= n <= 27)%nat) by lia.
      destruct Hc as [->|[->|[->|[->|[->|Hc]]]]]; try (vm_compute; reflexivity).
      do 18 (destruct n as [|n]; [lia|]). do 10 (destruct n as [|n]; [vm_compute; reflexivity|]). lia. }
    rewrite Hv, denot_off0, EA by lia. unfold E0. apply h_ew_r. exact Hn.
  + exact Hh0.
  + exact Hlz.
  + intros s' SL SA Smd Smem Sregs Hstd Hscr HW Hout.
    pose proof HFI1 as (HS1 & _ & _ & _ & _ & HW1 & _).
    pose proof HS1 as ((HF1 & _) & _). pose proof HF1 as (_ & _ & _ & _ & _ & _ & _ & HM1 & _).
    set (memF := ms_mem ms1) in *.
    assert (CHK : forall k b ch, nth_error (ss_mem (bss Lal2)) k = Some ch -> r_base ch = Some b -> (b < 210)%nat ->
       Forall (chunk_ok zsegs E1 memF (base_val E0 (Some b))) (r_chunks ch)).
    { intros k b ch Hk Hb Hb2. destruct (mem_ok_region zsegs E1 memF _ ch HM1 (nth_error_In _ _ Hk)) as (_ & _ & _ & Hch).
      rewrite Hb in Hch. cbn [base_val] in Hch |- *. rewrite EA in Hch by exact Hb2. exact Hch. }
    pose proof (CHK 2%nat 11%nat (nth 2 (ss_mem (bss Lal2)) apw) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(lia)) as Cw. rewrite B11 in Cw.
    pose proof (CHK 3%nat 12%nat (nth 3 (ss_mem (bss Lal2)) aph) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(lia)) as Ch. rewrite B12 in Ch.
    pose proof (CHK 4%nat 13%nat (nth 4 (ss_mem (bss Lal2)) apa) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(lia)) as Ca. rewrite B13 in Ca.
    assert (RC2 : r_chunks (nth 2 (ss_mem (bss Lal2)) apw) = [mkChunk 0 (CVal 4 aw_t)]) by (vm_compute; reflexivity).
    assert (RC3 : r_chunks (nth 3 (ss_mem (bss Lal2)) aph) = [mkChunk 0 (CVal 4 ah_t)]) by (vm_compute; reflexivity).
    assert (RC4 : r_chunks (nth 4 (ss_mem (bss Lal2)) apa) =
      [mkChunk 12 (CVal 4 (SLit 8)); mkChunk 8 (CVal 4 (SLit 8)); mkChunk 4 (CVal 4 (SLit 8)); mkChunk 0 (CVal 4 (SLit 8))]) by (vm_compute; reflexivity).
    rewrite RC2 in Cw. rewrite RC3 in Ch. rewrite RC4 in Ca. rewrite Forall_forall in Cw, Ch, Ca.
    assert (U1 : u E1 200 = w) by (unfold u; rewrite EA by lia; exact U200).
    assert (U2 : u E1 201 = ht) by (unfold u; rewrite EA by lia; exact U201).
    pose proof (aw_facts w Hw) as AW. pose proof (ah_facts ht Hh) as AH.
    assert (Fw : fld4 memF pw (aw w)).
    { replace pw with (pw + 0) by lia. apply (chunk_fld4 E1 memF pw 0 aw_t (aw w)); [lia | | exact (Cw _ (or_introl eq_refl))].
      rewrite (denot_evz 200 E1 aw_t ltac:(vm_compute; reflexivity)), U1, aw_ok by exact Hw. reflexivity. }
    assert (Fh : fld4 memF ph (ah ht)).
    { replace ph with (ph + 0) by lia. apply (chunk_fld4 E1 memF ph 0 ah_t (ah ht)); [lia | | exact (Ch _ (or_introl eq_refl))].
      rewrite (denot_evz 201 E1 ah_t ltac:(vm_compute; reflexivity)), U2, ah_ok by exact Hh. reflexivity. }
    assert (Fa : forall i, 0 <= i < 4 -> fld4 memF (pa + 4 * i) 8).
    { intros i Hi. assert (Hc : i = 0 \/ i = 1 \/ i = 2 \/ i = 3) by lia.
      destruct Hc as [->|[->|[->| ->]]].
      - apply (chunk_fld4 E1 memF pa 0 (SLit 8) 8); [lia | reflexivity | apply Ca; right; right; right; left; reflexivity].
      - apply (chunk_fld4 E1 memF pa 4 (SLit 8) 8); [lia | reflexivity | apply Ca; right; right; left; reflexivity].
      - apply (chunk_fld4 E1 memF pa 8 (SLit 8) 8); [lia | reflexivity | apply Ca; right; left; reflexivity].
      - apply (chunk_fld4 E1 memF pa 12 (SLit 8) 8); [lia | reflexivity | apply Ca; left; reflexivity]. }
    set (eA := errno_addr B).
    set (h' := HS L A (mmerge (sp - 48) sp mem (mmerge eA (eA + 4) mem memF)) md).
    assert (NE : forall y, al_cells pw ph pa y -> ~ (eA <= y < eA + 4))
      by (intros y Hy He; apply (Hfp y Hy); right; exact He).
    assert (HPS : forall y, al_cells pw ph pa y -> mmerge (sp - 48) sp mem (mmerge eA (eA + 4) mem memF) (Z_to_bv 64 y) = memF (Z_to_bv 64 y)).
    { intros y Hy. assert (Hr : 0 <= y < 2 ^ 64) by (unfold al_cells in Hy; lia).
      rewrite mmerge_out by (rewrite U64f by exact Hr; apply NS; exact Hy). apply mmerge_out. rewrite U64f by exact Hr. apply NE. exact Hy. }
    assert (T4 : forall a z, (forall k, 0 <= k < 4 -> al_cells pw ph pa (a + k)) -> fld4 memF a z -> h4 h' a z).
    { intros a z H1 F k Hk. unfold h4, fld4, mbyte. cbn [h_mem h']. rewrite HPS by (apply H1; lia). exact (F k Hk). }
    assert (TW : forall a n, (forall k, 0 <= k < n -> al_cells pw ph pa (a + k)) -> wcells h' a n).
    { intros a n H1 i Hi. unfold writable_at, wview. cbn [h_mem h']. rewrite HPS by (apply H1; lia).
      pose proof (HW (a + i) ltac:(unfold W; apply H1; lia)) as Hw'. rewrite Smem in Hw'. exact Hw'. }
    exists s'. left. split; [reflexivity|].
    split; [exact Hstd|]. split; [exact Hscr|].
    exists h'. split.
    * split; [rewrite SL; reflexivity|]. split; [rewrite SA; reflexivity|]. split; [rewrite Smd; reflexivity|].
      intros a Ha Hn. unfold scratch_k in Hn. cbn [s_regs s0 sc_stk S_align_dims2_n] in Hn. fold sp in Hn.
      assert (Q : mmerge (sp - 48) sp mem (mmerge eA (eA + 4) mem memF) (Z_to_bv 64 a) = memF (Z_to_bv 64 a)).
      { rewrite mmerge_out by (rewrite U64f by exact Ha; lia). apply mmerge_out. rewrite U64f by exact Ha. unfold eA. lia. }
      rewrite Smem. destruct (mb_eq' memF _ a Q) as [Q1 Q2]. cbn [h_mem h']. split; [exact Q1 | tauto].
    * cbn [sc_ret S_align_dims2_n]. split; [|split; [|split; [|split; [|split; [|split]]]]].
      -- split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. cbn [h_mem h' hs s0 s_mem].
         intros a Ha Hn. destruct (zdec_f (sp - 48) a sp) as [Wq|Wq].
         { apply mb_eq'. apply mmerge_in. rewrite U64f by exact Ha. exact Wq. }
         destruct (zdec_f eA a (eA + 4)) as [Er|Er].
         { apply mb_eq'. rewrite mmerge_out by (rewrite U64f by exact Ha; exact Wq). apply mmerge_in. rewrite U64f by exact Ha. exact Er. }
         assert (Q : mmerge (sp - 48) sp mem (mmerge eA (eA + 4) mem memF) (Z_to_bv 64 a) = memF (Z_to_bv 64 a)).
         { rewrite mmerge_out by (rewrite U64f by exact Ha; exact Wq). apply mmerge_out. rewrite U64f by exact Ha. exact Er. }
         destruct (mb_eq' memF _ _ Q) as [Q1 Q2].
         destruct (Hout a Ha ltac:(unfold scratch_k; change (s_regs s0) with regs; fold sp; unfold eA in Er; lia) Hn ltac:(unfold Ex; tauto)) as [Q3 Q4].
         rewrite Smem in Q3, Q4. cbn [s_mem s0] in Q3, Q4. split; [congruence|]. rewrite Q4. exact Q2.
      -- apply T4; [intros k Hk; unfold al_cells; lia | exact Fw].
      -- apply T4; [intros k Hk; unfold al_cells; lia | exact Fh].
      -- intros i Hi. apply T4; [intros k Hk; unfold al_cells; lia | exact (Fa i Hi)].
      -- apply TW. intros k Hk. unfold al_cells. lia.
      -- apply TW. intros k Hk. unfold al_cells. lia.
      -- apply TW. intros k Hk. unfold al_cells. lia.
Qed.
End c.
End NativeWorldImage.
Print Assumptions al_n_holds.
Print Assumptions AL_PRE_local.
