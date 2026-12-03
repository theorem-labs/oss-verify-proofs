(* SPDX-License-Identifier: MIT *)
(** av_image_fill_plane_sizes(sizes, 47, h', linesizes) (75 instructions at the av_image_fill_plane_sizes symbol, with
    av_pix_fmt_desc_get inlined into the code table) as the corrected contract [Gb2SpecN.S_fill_plane_sizes_n], stack
    bound 48, proved by one engine run over the image:
      - the entry state carries the descriptor av_pix_fmt_descriptors[47] as an image-backed (CImg) region, so the
        descriptor loop (flags, log2_chroma_h, the four component planes) runs concretely;
      - the two overflow tests (mulhu of h' with linesize[0], and with linesize[1]) are entry facts, true because
        h' <= 16384 and the linesizes are <= 2^24, so the run has a single leaf: the return with 0;
      - the function-level frame invariant [FnInv.FI] carries the frame from the entry through the run
        ([FI_seg]) to the [ret] ([FnRet.FI_ret]).  Writes: the 48-byte frame (scratch) and the 32 size bytes (W). *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbArith Gb2Spec Gb2Eng Gb2SpecN.
Import ListNotations.
Open Scope Z_scope.

Definition FP_RET : Z := FILL_PLANE_SIZES + 120.
Definition fptbl : ctable := Eval vm_compute in
  build_table Plain.M.loaded_segments CA_av_image_fill_plane_sizes 75 (build_table Plain.M.loaded_segments CA_av_pix_fmt_desc_get 10 TEmpty).
Definition fp_rl : list sv := map (fun i => match i with 0 => SLit 0 | 11 => SLit 47 | _ => SOff i 0 end)%nat (seq 0 32).
Definition fstk : YP09.region := YP09.mkRegion (Some 2%nat) (-48) 0 (-48) 0 [].
Definition fps : YP09.region := YP09.mkRegion (Some 10%nat) 0 32 0 32 [].
Definition fpl : YP09.region := YP09.mkRegion (Some 13%nat) 0 32 0 0
  [mkChunk 0 (CVal 8 (SOff 200 0)); mkChunk 8 (CVal 8 (SOff 201 0)); mkChunk 16 (CVal 8 (SOff 201 0)); mkChunk 24 (CVal 8 (SLit 0))].
Definition fdesc : YP09.region := YP09.mkRegion None CA_pixdesc_yuv422p16 (CA_pixdesc_yuv422p16 + 112) CA_pixdesc_yuv422p16 CA_pixdesc_yuv422p16
  [mkChunk CA_pixdesc_yuv422p16 (CImg 112)].
Definition negh : sv := SAlu ALU_SUB (SLit 0) (SAluw ALU_SRA (SAlu ALU_SUB (SLit 0) (SOff 12 0)) (SLit 0)).
Definition fp_conds : list acond :=
  [mkAC BC_EQ (SMd M_MULHU (SOff 12 0) (SOff 200 0)) (SLit 0); mkAC BC_EQ (SMd M_MULHU negh (SOff 201 0)) (SLit 0)].
Definition fp_facts : facts := mkFacts [(12%nat, mkAF 32 16384 0); (200%nat, mkAF 1 (2^24) 0); (201%nat, mkAF 1 (2^24) 0)] fp_conds [].
Definition fp_inv : bx := BX (SX (mkSST FILL_PLANE_SIZES fp_rl frs [fstk; fps; fpl; fdesc] None fp_facts) (XS [] [])) [] [] [] 210.
Definition fpLeaves : list bx :=
  Eval vm_compute in match exploreB Plain.M.loaded_segments fptbl 300 [FP_RET] 6 fp_inv with Some l => l | None => [] end.
Definition Lfp : bx := nth 0 fpLeaves fp_inv.

Lemma fp_rl_ok : forall regs fr xs, getr regs 11%bv = Z_to_bv 64 47 -> regs_ok (h_env regs fr xs) fp_rl regs.
Proof.
intros regs fr xs H11 r. destruct (reg_cases r) as (m & Hlt & ->).
do 32 (destruct m as [|m]; [
  lazymatch goal with |- getr ?rr ?r = _ =>
    let v := eval vm_compute in (sr_get fp_rl r) in change (getr rr r = sv_denot (h_env regs fr xs) v) end;
  first [ reflexivity | rewrite denot_off0; reflexivity
        | cbn [sv_denot]; replace (Z_to_bv 5 (Z.of_nat 11)) with (11%bv : bv 5) by (apply bv_eq; reflexivity); exact H11 ] |]).
lia.
Qed.

(* ---------- arithmetic of the leaf's terms ---------- *)
Lemma modq : forall a q m r, 0 < m -> 0 <= r < m -> a = q * m + r -> a mod m = r.
Proof. intros a q m r Hm Hr ->. rewrite Z.add_comm, Z.mod_add by lia. apply Z.mod_small. exact Hr. Qed.
Lemma negh_zden : forall E, 1 <= u E 12 < 2 ^ 31 -> zden E negh = u E 12.
Proof.
intros E H. pose proof (u_range E 12) as R. unfold negh. cbn [zden]. rewrite Z.add_0_r.
set (h := u E 12) in *. clearbody h.
unfold zalu64, zalu32, zalu_raw, zcanon, zu32, M64, M32.
change (Z.land (0 mod 2 ^ 64 mod 2 ^ 32) 31) with 0. rewrite Z.shiftr_0_r.
rewrite !(Z.mod_small h (2 ^ 64)) by lia. change ((0 mod 2 ^ 64) mod 2 ^ 64) with 0. change (0 mod 2 ^ 64) with 0.
rewrite (modq (0 - h) (-1) (2 ^ 64) (2 ^ 64 - h)) by lia.
try rewrite (Z.mod_small (2 ^ 64 - h) (2 ^ 64)) by lia.
rewrite (modq (2 ^ 64 - h) (2 ^ 32 - 1) (2 ^ 32) (2 ^ 32 - h)) by lia.
assert (E3 : bv_swrap 32 (2 ^ 32 - h) = - h).
{ unfold bv_swrap, bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 32) with (2 ^ 32).
  replace (2 ^ 32 `div` 2) with (2 ^ 31) by reflexivity. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 32) with (2 ^ 32).
  rewrite (modq (2 ^ 32 - h + 2 ^ 31) 1 (2 ^ 32) (2 ^ 31 - h)) by lia. ring. }
rewrite E3.
assert (E4 : bv_swrap 32 (- h) = - h).
{ unfold bv_swrap, bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 32) with (2 ^ 32).
  replace (2 ^ 32 `div` 2) with (2 ^ 31) by reflexivity. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 32) with (2 ^ 32).
  rewrite (Z.mod_small (- h + 2 ^ 31) (2 ^ 32)) by lia. ring. }
rewrite E4.
rewrite (modq (- h) (-1) (2 ^ 64) (2 ^ 64 - h)) by lia.
try rewrite (Z.mod_small (2 ^ 64 - h) (2 ^ 64)) by lia.
apply (modq (0 - (2 ^ 64 - h)) (-1) (2 ^ 64) h); lia.
Qed.
Lemma zdec_f : forall lo a hi, lo <= a < hi \/ ~ (lo <= a < hi).
Proof. intros. lia. Qed.
Lemma mulhu_zero : forall a b, 1 <= a -> 1 <= b -> a * b < 2 ^ 64 -> zmd64 M_MULHU a b = 0.
Proof.
intros a b Ha Hb Hab. unfold zmd64, zmd_raw, zcanon, M64.
rewrite (Z.mod_small a (2 ^ 64)), (Z.mod_small b (2 ^ 64)) by nia. change (Z.of_N 64) with 64. rewrite Z.shiftr_div_pow2 by lia.
rewrite Z.div_small by nia. reflexivity.
Qed.
Lemma mul_small : forall a b, 1 <= a -> 1 <= b -> a * b < 2 ^ 64 -> zmd64 M_MUL a b = a * b.
Proof.
intros a b Ha Hb Hab. unfold zmd64, zmd_raw, zcanon, M64. rewrite (Z.mod_small a (2 ^ 64)), (Z.mod_small b (2 ^ 64)) by nia. apply Z.mod_small. nia.
Qed.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation ztbl := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Lemma fptbl_def : fptbl = build_table Plain.M.loaded_segments CA_av_image_fill_plane_sizes 75
  (build_table Plain.M.loaded_segments CA_av_pix_fmt_desc_get 10 TEmpty).
Proof. vm_compute. reflexivity. Qed.
Lemma fptbl_in_z : forallb (fun q => match clookup fptbl q, clookup ztbl q with
  | Some a, Some b => Z.eqb a b | None, _ => true | _, _ => false end)
  (map (fun k => CA_av_image_fill_plane_sizes + 4 * Z.of_nat k) (seq 0 75) ++ map (fun k => CA_av_pix_fmt_desc_get + 4 * Z.of_nat k) (seq 0 10)) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fptbl_ok_z : table_ok zsegs fptbl.
Proof.
intros q w H. apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl_ok.
assert (Hq : In q (map (fun k => CA_av_image_fill_plane_sizes + 4 * Z.of_nat k) (seq 0 75) ++ map (fun k => CA_av_pix_fmt_desc_get + 4 * Z.of_nat k) (seq 0 10))).
{ pose proof H as H0. rewrite fptbl_def in H0.
  destruct (build_table_keys Plain.M.loaded_segments 75 CA_av_image_fill_plane_sizes _ q w ltac:(lia) H0) as [H1|(k & Hk & ->)].
  - destruct (build_table_keys Plain.M.loaded_segments 10 CA_av_pix_fmt_desc_get TEmpty q w ltac:(lia) H1) as [H2|(k & Hk & ->)].
    + unfold clookup in H2. destruct (0 <=? q); [destruct (ckey q); cbn in H2; discriminate | discriminate].
    + apply in_or_app. right. apply in_map_iff. exists k. split; [reflexivity | apply in_seq; lia].
  - apply in_or_app. left. apply in_map_iff. exists k. split; [reflexivity | apply in_seq; lia]. }
pose proof fptbl_in_z as C. rewrite forallb_forall in C. specialize (C q Hq).
rewrite H in C. destruct (clookup ztbl q) as [b|]; [|discriminate]. apply Z.eqb_eq in C. subst. reflexivity.
Qed.
Lemma fpE_eq : exploreB zsegs fptbl 300 [FP_RET] 6 fp_inv = Some [Lfp].
Proof. vm_compute. reflexivity. Qed.

Lemma U64f : forall a, 0 <= a < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 a) = a.
Proof. intros a Ha. rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus; cbn; lia. Qed.
Lemma img_some : forall i, 0 <= i < 112 -> img_byte zsegs (CA_pixdesc_yuv422p16 + i) <> None.
Proof.
assert (C : forallb (fun k => match img_byte zsegs (CA_pixdesc_yuv422p16 + Z.of_nat k) with Some _ => true | None => false end) (seq 0 112) = true)
  by (vm_compute; reflexivity).
intros i Hi. rewrite forallb_forall in C. specialize (C (Z.to_nat i) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in C by lia.
destruct (img_byte zsegs (CA_pixdesc_yuv422p16 + i)); [discriminate | discriminate C].
Qed.

Section c. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.

Theorem fps_n_holds : s_holds API (S_fill_plane_sizes_n PIXDESC47 48) FILL_PLANE_SIZES.
Proof.
intros [fx L A regs mem md] [[[[[ps fmt] ha] pl] l0] l12] ((Hfrm & Harg & Hcp) & Hfp & Hpre).
cbn [s_fx s_L s_A s_regs s_mem s_md hs h_L h_A h_mem h_md sc_stk sc_a sc_fp sc_pre S_fill_plane_sizes_n] in Hfrm, Harg, Hcp, Hfp, Hpre |- *.
destruct Hpre as (-> & Hh & Hps0 & Hps1 & Hpl0 & Hpl1 & Hl0 & Hl1 & Hl2 & Hl3 & Rl0 & Rl12 & Wps & Dpp & Nps & Img & Dsd & Dld).
unfold PIXDESC47 in *.
pose proof Hcp as Hcp0.
destruct Hcp as (HMR & HWF & Hbd & Hret & Hsp16 & Hceil & Hsp63 & Hstkw & Htp & Herr & _).
pose proof YM05.alloc_ceiling_val as ACV.
set (sp := spZ regs) in *.
pose proof (bv_unsigned_in_range 64 (getr regs 2)) as Rsp. change (bv_modulus 64) with (2 ^ 64) in Rsp. fold (spZ regs) sp in Rsp.
assert (Ra0 : forall i v, nth_error [ps; 47; ha; pl] i = Some v -> (i < 8)%nat -> getr regs (Z_to_bv 5 (10 + Z.of_nat i)) = Z_to_bv 64 v)
  by exact Harg.
assert (G11 : getr regs 11%bv = Z_to_bv 64 47) by exact (Ra0 1%nat 47 eq_refl ltac:(lia)).
set (xs := fun i : nat => Z_to_bv 64 (match i with 0%nat => l0 | _ => l12 end)).
set (E0 := h_env regs fp_regs xs).
assert (X0 : ew E0 200 = Z_to_bv 64 l0) by exact (h_ew_x regs fp_regs xs 0).
assert (X1 : ew E0 201 = Z_to_bv 64 l12) by exact (h_ew_x regs fp_regs xs 1).
assert (Breg : forall (n : nat) v, (n < 4)%nat -> nth_error [ps; 47; ha; pl] n = Some v -> 0 <= v < 2 ^ 64 ->
  bv_unsigned (ew E0 (10 + n)) = v).
{ intros n v Hn Hv Hr. unfold E0. rewrite h_ew_r by lia. replace (Z_to_bv 5 (Z.of_nat (10 + n))) with (Z_to_bv 5 (10 + Z.of_nat n)) by (f_equal; lia).
  rewrite (Ra0 n v Hv ltac:(lia)). apply U64f. exact Hr. }
assert (B2 : base_val E0 (Some 2%nat) = sp) by (cbn [base_val]; unfold E0; rewrite h_ew_r by lia; reflexivity).
assert (B10 : base_val E0 (Some 10%nat) = ps) by (cbn [base_val]; exact (Breg 0%nat ps ltac:(lia) eq_refl ltac:(lia))).
assert (B13 : base_val E0 (Some 13%nat) = pl) by (cbn [base_val]; exact (Breg 3%nat pl ltac:(lia) eq_refl ltac:(lia))).
assert (U12 : u E0 12 = ha) by (unfold u; exact (Breg 2%nat ha ltac:(lia) eq_refl ltac:(lia))).
assert (U200 : u E0 200 = l0) by (unfold u; rewrite X0; apply U64f; lia).
assert (U201 : u E0 201 = l12) by (unfold u; rewrite X1; apply U64f; lia).
assert (NSps : forall x, ps <= x < ps + 32 -> ~ (sp - 48 <= x < sp)) by (intros x Hx Hs; apply (Hfp x (or_introl Hx)); left; exact Hs).
assert (NSpl : forall x, pl <= x < pl + 32 -> ~ (sp - 48 <= x < sp)) by (intros x Hx Hs; apply (Hfp x (or_intror Hx)); left; exact Hs).
assert (Sps : ps + 32 <= sp - 48 \/ sp <= ps).
{ destruct (Z_le_gt_dec (ps + 32) (sp - 48)) as [|G]; [left; lia|]. right.
  destruct (Z_le_gt_dec sp ps) as [|G2]; [lia|]. exfalso. apply (NSps (Z.max ps (sp - 48))); lia. }
assert (Spl : pl + 32 <= sp - 48 \/ sp <= pl).
{ destruct (Z_le_gt_dec (pl + 32) (sp - 48)) as [|G]; [left; lia|]. right.
  destruct (Z_le_gt_dec sp pl) as [|G2]; [lia|]. exfalso. apply (NSpl (Z.max pl (sp - 48))); lia. }
set (s0 := FS fx L A regs mem md).
set (W := fun a => ps <= a < ps + 32).
assert (Wdec : forall a, W a \/ ~ W a) by (intros a; unfold W; lia).
assert (Wrange : forall a, scratch_k B 48 (s_regs s0) a \/ W a -> 0 <= a < 2 ^ 64)
  by (intros a [Ha|Ha]; [unfold scratch_k in Ha; change (s_regs s0) with regs in Ha; fold sp in Ha; destruct ERRNO_LOW; lia | unfold W in Ha; lia]).
set (Ex := fun (_ : layout) (_ : astate) (_ : Z) => False).
set (ms0 := @mkst fx regs (Z_to_bv 64 FILL_PLANE_SIZES) mem (seg_rom zsegs)).
assert (HFI0 : FI API s0 E0 210 48 W Ex L A md E0 fp_inv ms0).
{ split; [|split; [apply env_agree_refl|split; [exact HMR|split; [|split; [|split]]]]].
  - split; [split|].
    + unfold st_okF. cbn [fp_inv bss bx_e sx_ss ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts resv_denot].
      rewrite frs_h. split; [apply h_fregs_ok|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact Hfrm|]. split; [reflexivity|]. split; [apply fp_rl_ok; exact G11|]. split.
      * split; [reflexivity|]. split.
        -- constructor; [|constructor; [|constructor; [|constructor; [|constructor]]]];
             unfold region_ok; cbn [fstk fps fpl fdesc r_base r_lo r_hi r_wlo r_whi r_chunks].
           ++ rewrite B2. split; [lia|]. split; [lia|]. split; [intros o Ho; apply Hstkw; lia | constructor].
           ++ rewrite B10. split; [lia|]. split; [lia|]. split; [intros o Ho; replace (ps + o) with (ps + o) by lia; apply Wps; lia | constructor].
           ++ rewrite B13. split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
              constructor; [|constructor; [|constructor; [|constructor; [|constructor]]]].
              ** apply (chunkv8_ok E0 _ pl 0 (SOff 200 0) l0); [lia | rewrite denot_off0; exact X0 | rewrite Z.add_0_r; exact Hl0].
              ** apply (chunkv8_ok E0 _ pl 8 (SOff 201 0) l12); [lia | rewrite denot_off0; exact X1 | exact Hl1].
              ** apply (chunkv8_ok E0 _ pl 16 (SOff 201 0) l12); [lia | rewrite denot_off0; exact X1 | exact Hl2].
              ** apply (chunkv8_ok E0 _ pl 24 (SLit 0) 0); [lia | reflexivity | exact Hl3].
           ++ cbn [base_val]. split; [lia|]. split; [lia|]. split; [intros o Ho; lia|]. constructor; [|constructor].
              intros i Hi. cbn [c_len c_val cv_len c_off] in Hi |- *. cbn [cbyte].
              rewrite Z.add_0_l. pose proof (Img i Hi) as Q. pose proof (img_some i Hi) as S.
              destruct (img_byte zsegs (CA_pixdesc_yuv422p16 + i)) as [b|] eqn:Eb; [|contradiction].
              exists b. split; [reflexivity|]. cbn [hs h_mem] in Q. exact Q.
        -- cbn [pairwise_disjoint all_disjoint]. unfold extent_disjoint.
           cbn [fstk fps fpl fdesc r_base r_lo r_hi]. rewrite B2, B10, B13. cbn [base_val].
           repeat split; lia.
      * split; [|split; [|exact I]].
        -- cbn [atoms_ok fp_facts f_atoms]. unfold afact_ok. cbn [af_lo af_hi af_al2].
           fold (u E0 12) (u E0 200) (u E0 201). rewrite U12, U200, U201, !Z.mod_1_r. repeat split; lia.
        -- cbn [fp_facts f_conds fp_conds conds_ok]. unfold acond_ok. cbn [ac_c ac_a ac_b branch_taken].
           rewrite !zden_ok. cbn [zden].
           rewrite (negh_zden E0) by lia. rewrite !Z.add_0_r, !zc_u, U12, U200, U201.
           rewrite (mulhu_zero ha l0) by nia. rewrite (mulhu_zero ha l12) by nia.
           split; [|split; [|exact I]]; vm_compute; reflexivity.
    + split; [constructor|]. split; [constructor|]. split; [constructor|]. intros i j x y _ Hi. destruct i; discriminate.
    + split; [constructor|]. split; constructor.
  - intros a _ _ _ _. cbn. split; [reflexivity | tauto].
  - intros x Hx. unfold scratch_k in Hx. change (s_regs s0) with regs in Hx. fold sp in Hx. destruct Hx as [Hx|Hx]; [apply Hstkw; exact Hx | apply Herr; exact Hx].
  - intros x Hx. unfold W in Hx. replace x with (ps + (x - ps)) by lia. apply Wps. lia.
  - split; [exact Hfrm | intros r; reflexivity]. }
destruct (mr_model B MR LAWS _ _ _ _ HMR) as (Hh0 & Hlz & _).
change (SR zsegs (mkCfg ms0 md) (fc_out (to_fc API (S_fill_plane_sizes_n CA_pixdesc_yuv422p16 48)) s0 (ps, 47, ha, pl, l0, l12))).
assert (SK : skB fp_inv = [(Some 2%nat, -48, 0, -48, 0); (Some 10%nat, 0, 32, 0, 32); (Some 13%nat, 0, 32, 0, 0);
  (None, CA_pixdesc_yuv422p16, CA_pixdesc_yuv422p16 + 112, CA_pixdesc_yuv422p16, CA_pixdesc_yuv422p16)]) by (vm_compute; reflexivity).
apply (FI_seg API AX fptbl fptbl_ok_z s0 E0 210 48 W Ex Wdec Wrange L A md E0 fp_inv ms0 Lfp 300 [FP_RET] 6 _ HFI0 fpE_eq
  ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; lia) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
- intros a (b & lo & hi & wl & wh & Ht & Ha). rewrite SK in Ht.
  destruct Ht as [Hq|[Hq|[Hq|[Hq|[]]]]]; injection Hq as <- <- <- <- <-;
    rewrite ?B2, ?B10, ?B13 in Ha; cbn [base_val] in Ha; first [lia | left; unfold scratch_k; change (s_regs s0) with regs; fold sp; left; lia | right; unfold W; lia].
- intros a (b & lo & hi & wl & wh & Ht & Ha). right. rewrite SK in Ht.
  destruct Ht as [Hq|[Hq|[Hq|[Hq|[]]]]]; injection Hq as <- <- <- <- <-;
    rewrite ?B2, ?B10, ?B13 in Ha; cbn [base_val] in Ha; intros Ho; try lia.
  + pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR Ho). lia.
  + apply (Nps (a - ps)); [lia|]. replace (ps + (a - ps)) with a by lia. exact Ho.
- exact Hh0.
- exact Hlz.
- intros E1 ms1 HFI1 HA1.
  assert (EA : forall n, (n < 210)%nat -> ew E1 n = ew E0 n) by exact (proj1 HA1).
  apply (FI_ret API fptbl fptbl_ok_z s0 E0 210 48 W Ex L A md E1 Lfp ms1 _ HFI1 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
  + replace (sr_get (ss_regs (bss Lfp)) 1%bv) with (SOff 1 0) by (vm_compute; reflexivity).
    rewrite denot_off0, EA by lia. unfold E0. rewrite h_ew_r by lia. reflexivity.
  + exact Hret.
  + intros r Hr. unfold callee_saved in Hr.
    assert (Hn : exists n : nat, r = Z.of_nat n /\ (n < 32)%nat) by (exists (Z.to_nat r); lia).
    destruct Hn as (n & -> & Hn).
    assert (Hv : sr_get (ss_regs (bss Lfp)) (Z_to_bv 5 (Z.of_nat n)) = SOff n 0).
    { assert (Hc : n = 2%nat \/ n = 3%nat \/ n = 4%nat \/ n = 8%nat \/ n = 9%nat \/ (18 <= n <= 27)%nat) by lia.
      destruct Hc as [->|[->|[->|[->|[->|Hc]]]]]; try (vm_compute; reflexivity).
      do 18 (destruct n as [|n]; [lia|]). do 10 (destruct n as [|n]; [vm_compute; reflexivity|]). lia. }
    rewrite Hv, denot_off0, EA by lia. unfold E0. apply h_ew_r. exact Hn.
  + exact Hh0.
  + exact Hlz.
  + intros s' SL SA Smd Smem Sregs Hstd Hscr HW Hout.
    pose proof HFI1 as (HS1 & _ & _ & _ & _ & HW1 & _).
    pose proof HS1 as ((HF1 & _) & _). pose proof HF1 as (_ & _ & _ & _ & _ & _ & _ & HM1 & _).
    pose proof (st_okF_regs_ok zsegs E1 _ ms1 HF1) as R1.
    set (memF := ms_mem ms1) in *.
    (* the size cells, read off the leaf *)
    set (r1 := nth 1 (ss_mem (bss Lfp)) fps).
    assert (Hr1 : In r1 (ss_mem (bss Lfp))) by (apply nth_In; vm_compute; lia).
    assert (Pr1 : r_base r1 = Some 10%nat /\ r_chunks r1 =
      [mkChunk 16 (CVal 8 (SMd M_MUL (SOff 201 0) negh)); mkChunk 8 (CVal 8 (SMd M_MUL (SOff 201 0) negh));
       mkChunk 0 (CVal 8 (SMd M_MUL (SOff 200 0) (SOff 12 0))); mkChunk 24 (CVal 8 (SLit 0))]) by (vm_compute; split; reflexivity).
    destruct (mem_ok_region zsegs E1 memF _ r1 HM1 Hr1) as (_ & _ & _ & Hch).
    destruct Pr1 as (Pb & Pc). rewrite Pb, Pc in Hch.
    assert (B10' : base_val E1 (Some 10%nat) = ps) by (cbn [base_val]; rewrite EA by lia; exact B10).
    rewrite B10' in Hch.
    assert (U1 : forall n, (n < 210)%nat -> u E1 n = u E0 n) by (intros n Hn; unfold u; rewrite EA by lia; reflexivity).
    assert (V0 : sv_denot E1 (SMd M_MUL (SOff 200 0) (SOff 12 0)) = Z_to_bv 64 (l0 * ha)).
    { rewrite zden_ok. cbn [zden]. rewrite !Z.add_0_r, !zc_u, !U1, U12, U200 by lia. rewrite mul_small by nia. first [reflexivity | f_equal; ring]. }
    assert (V1 : sv_denot E1 (SMd M_MUL (SOff 201 0) negh) = Z_to_bv 64 (l12 * ha)).
    { rewrite zden_ok. cbn [zden zalu64]. rewrite (negh_zden E1) by (rewrite U1, U12 by lia; lia).
      rewrite !Z.add_0_r, !zc_u, !U1, U12, U201 by lia. rewrite mul_small by nia. reflexivity. }
    rewrite Forall_forall in Hch.
    pose proof (Hch _ (or_introl eq_refl)) as C16. pose proof (Hch _ (or_intror (or_introl eq_refl))) as C8.
    pose proof (Hch _ (or_intror (or_intror (or_introl eq_refl)))) as C0.
    pose proof (Hch _ (or_intror (or_intror (or_intror (or_introl eq_refl))))) as C24.
    assert (F0 : fld8 memF ps (l0 * ha)) by (replace ps with (ps + 0) by lia; apply (chunk_fld8 E1 memF ps 0 (SMd M_MUL (SOff 200 0) (SOff 12 0)) (l0 * ha)); [nia | exact V0 | exact C0]).
    assert (F8 : fld8 memF (ps + 8) (l12 * ha)) by (apply (chunk_fld8 E1 memF ps 8 (SMd M_MUL (SOff 201 0) negh) (l12 * ha)); [nia | exact V1 | exact C8]).
    assert (F16 : fld8 memF (ps + 16) (l12 * ha)) by (apply (chunk_fld8 E1 memF ps 16 (SMd M_MUL (SOff 201 0) negh) (l12 * ha)); [nia | exact V1 | exact C16]).
    assert (F24 : fld8 memF (ps + 24) 0) by (apply (chunk_fld8 E1 memF ps 24 (SLit 0) 0); [lia | reflexivity | exact C24]).
    set (eA := errno_addr B).
    set (h' := HS L A (mmerge (sp - 48) sp mem (mmerge eA (eA + 4) mem memF)) md).
    assert (NE : forall y, ps <= y < ps + 32 -> ~ (eA <= y < eA + 4))
      by (intros y Hy He; apply (Hfp y (or_introl Hy)); right; exact He).
    assert (HPS : forall y, ps <= y < ps + 32 -> mmerge (sp - 48) sp mem (mmerge eA (eA + 4) mem memF) (Z_to_bv 64 y) = memF (Z_to_bv 64 y)).
    { intros y Hy. rewrite mmerge_out by (rewrite U64f by lia; apply NSps; exact Hy). apply mmerge_out. rewrite U64f by lia. apply NE. exact Hy. }
    assert (T8 : forall a z, ps <= a -> a + 8 <= ps + 32 -> fld8 memF a z -> h8 h' a z).
    { intros a z H1 H2 F k Hk. unfold mbyte. cbn [h_mem h']. rewrite HPS by lia. exact (F k Hk). }
    exists s'. left. split; [reflexivity|].
    split; [exact Hstd|]. split; [exact Hscr|].
    exists h'. split.
    * split; [rewrite SL; reflexivity|]. split; [rewrite SA; reflexivity|]. split; [rewrite Smd; reflexivity|].
      intros a Ha Hn. unfold scratch_k in Hn. cbn [s_regs s0 sc_stk S_fill_plane_sizes_n] in Hn. fold sp in Hn.
      assert (Q : mmerge (sp - 48) sp mem (mmerge eA (eA + 4) mem memF) (Z_to_bv 64 a) = memF (Z_to_bv 64 a)).
      { rewrite mmerge_out by (rewrite U64f by exact Ha; lia). apply mmerge_out. rewrite U64f by exact Ha. unfold eA. lia. }
      rewrite Smem. destruct (mb_eq' memF _ a Q) as [Q1 Q2]. cbn [h_mem h']. split; [exact Q1 | tauto].
    * cbn [sc_ret S_fill_plane_sizes_n]. split; [|split; [|split; [|split; [|split; [|split]]]]].
      -- rewrite Sregs. rewrite (R1 10%bv). replace (sr_get (ss_regs (sx_ss (bx_e Lfp))) 10%bv) with (SLit 0) by (vm_compute; reflexivity).
         reflexivity.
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
      -- apply T8; [lia | lia | exact F0].
      -- apply T8; [lia | lia | exact F8].
      -- apply T8; [lia | lia | exact F16].
      -- apply T8; [lia | lia | exact F24].
      -- intros i Hi. unfold writable_at, wview. cbn [h_mem h']. rewrite HPS by lia.
         pose proof (HW (ps + i) ltac:(unfold W; lia)) as Hw. rewrite Smem in Hw. exact Hw.
Qed.
End c.
End NativeWorldImage.
Print Assumptions fps_n_holds.
