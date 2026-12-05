(* SPDX-License-Identifier: MIT *)
(** av_image_check_size2(w, h, max_pixels, AV_PIX_FMT_NONE, 0, log_ctx), the positive case (61 instructions, with
    av_image_get_linesize(-1, w, 0) and av_pix_fmt_desc_get in the code table): [FfgbSpec.S_check_size2_pos], stack
    bound 128, by one engine run.  The four branch conditions of the success path (stride bound, stride * (h + 128)
    bound, max_pixels != INT64_MAX, w * h <= max_pixels) are entry facts proved from [size2_ok]. *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import FfgbRo.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import ImgRo.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FfgbSpec ZdenW.
Import ListNotations.
Open Scope Z_scope.
Definition CS_RET : Z := FFGB_CHECK_SIZE2 + 176.
Definition cstbl : ctable := Eval vm_compute in build_table Plain.M.loaded_segments FFGB_CHECK_SIZE2 61
  (build_table Plain.M.loaded_segments (FFGB_CHECK_SIZE2 - 0x528) 70 (build_table Plain.M.loaded_segments CA_av_pix_fmt_desc_get 10 TEmpty)).
Definition cs_rl : list sv := map (fun i => match i with 0 => SLit 0 | 13 => SLit (2 ^ 64 - 1) | 14 => SLit 0 | _ => SOff i 0 end)%nat (seq 0 32).
Definition sstk : YP09.region := YP09.mkRegion (Some 2%nat) (-128) 0 (-128) 0 [].
Definition stride_t : sv := SAlu ALU_SLL (SOff 10 0) (SLit 3).
Definition cs_conds : list acond :=
  [mkAC BC_GE (SLit 2147482622) stride_t;
   mkAC BC_LTU (SMd M_MUL (SAlu ALU_ADD stride_t (SLit 1024)) (SOff 11 128)) (SLit 2147483647);
   mkAC BC_NE (SOff 12 0) (SLit 9223372036854775807);
   mkAC BC_GE (SOff 12 0) (SMd M_MUL (SOff 11 0) (SOff 10 0))].
Definition cs_facts : facts := mkFacts [(10%nat, mkAF 1 (2^31-1) 0); (11%nat, mkAF 1 (2^31-1) 0); (12%nat, mkAF 0 (2^63-1) 0)] cs_conds [].
Definition cs_inv : bx := BX (SX (mkSST FFGB_CHECK_SIZE2 cs_rl frs [sstk] None cs_facts) (XS [] [])) [] [] [] 210.
Definition csLeaves : list bx :=
  Eval vm_compute in match exploreB Plain.M.loaded_segments cstbl 400 [CS_RET] 8 cs_inv with Some l => l | None => [] end.
Definition Lcs : bx := nth 0 csLeaves cs_inv.

Lemma cs_rl_ok : forall regs fr xs, getr regs 13%bv = Z_to_bv 64 (2 ^ 64 - 1) -> getr regs 14%bv = Z_to_bv 64 0 ->
  regs_ok (h_env regs fr xs) cs_rl regs.
Proof.
intros regs fr xs H13 H14 r. destruct (reg_cases r) as (m & Hlt & ->).
do 32 (destruct m as [|m]; [
  lazymatch goal with |- getr ?rr ?r = _ =>
    let v := eval vm_compute in (sr_get cs_rl r) in change (getr rr r = sv_denot (h_env regs fr xs) v) end;
  first [ reflexivity | rewrite denot_off0; reflexivity
        | cbn [sv_denot]; replace (Z_to_bv 5 (Z.of_nat 13)) with (13%bv : bv 5) by (apply bv_eq; reflexivity); exact H13
        | cbn [sv_denot]; replace (Z_to_bv 5 (Z.of_nat 14)) with (14%bv : bv 5) by (apply bv_eq; reflexivity); exact H14 ] |]).
lia.
Qed.
Lemma zdec_s : forall lo a hi, lo <= a < hi \/ ~ (lo <= a < hi).
Proof. intros. lia. Qed.
Lemma sgn_small : forall z, 0 <= z < 2 ^ 63 -> bv_signed (Z_to_bv 64 z) = z.
Proof. intros z Hz. rewrite Z_to_bv_signed. apply bv_swrap_small. unfold bv_half_modulus, bv_modulus. cbn. lia. Qed.
Lemma uns_small : forall z, 0 <= z < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 z) = z.
Proof. intros z Hz. rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus; cbn; lia. Qed.
Lemma ev_stride : forall E w, u E 10 = w -> 0 <= w < 2 ^ 31 -> zdenw E stride_t = 8 * w.
Proof.
intros E w H Hw. unfold stride_t. cbn [zdenw]. rewrite Z.add_0_r, H. unfold zalu64, zalu_raw, zcanon, M64.
rewrite !(Z.mod_small w (2 ^ 64)) by lia. change (Z.land ((3 mod 2 ^ 64) mod 2 ^ 64) 63) with 3. rewrite Z.shiftl_mul_pow2 by lia.
change (2 ^ 3) with 8. rewrite Z.mul_comm. apply Z.mod_small. lia.
Qed.
Lemma ev_prod : forall E w ht, u E 10 = w -> u E 11 = ht -> 0 <= w < 2 ^ 31 -> 0 <= ht < 2 ^ 31 ->
  zdenw E (SMd M_MUL (SAlu ALU_ADD stride_t (SLit 1024)) (SOff 11 128)) = (8 * w + 1024) * (ht + 128) mod 2 ^ 64.
Proof.
intros E w ht H1 H2 Hw Hh. cbn [zdenw]. rewrite (ev_stride E w H1 Hw), H2. unfold zmd64, zalu64, zmd_raw, zalu_raw, zcanon, M64.
repeat rewrite (Z.mod_small 1024 (2 ^ 64)) by lia. repeat rewrite (Z.mod_small (8 * w) (2 ^ 64)) by lia.
repeat rewrite (Z.mod_small (8 * w + 1024) (2 ^ 64)) by lia. repeat rewrite (Z.mod_small (ht + 128) (2 ^ 64)) by lia. reflexivity.
Qed.
Lemma ev_wh : forall E w ht, u E 10 = w -> u E 11 = ht -> 0 <= w < 2 ^ 31 -> 0 <= ht < 2 ^ 31 ->
  zdenw E (SMd M_MUL (SOff 11 0) (SOff 10 0)) = ht * w.
Proof.
intros E w ht H1 H2 Hw Hh. cbn [zdenw]. rewrite !Z.add_0_r, H1, H2. unfold zmd64, zmd_raw, zcanon, M64.
repeat rewrite (Z.mod_small w (2 ^ 64)) by lia. repeat rewrite (Z.mod_small ht (2 ^ 64)) by lia.
apply Z.mod_small. nia.
Qed.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation ztbl := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Lemma cstbl_def : cstbl = build_table Plain.M.loaded_segments FFGB_CHECK_SIZE2 61
  (build_table Plain.M.loaded_segments (FFGB_CHECK_SIZE2 - 0x528) 70 (build_table Plain.M.loaded_segments CA_av_pix_fmt_desc_get 10 TEmpty)).
Proof. vm_compute. reflexivity. Qed.
Definition cs_keys : list Z := map (fun k => FFGB_CHECK_SIZE2 + 4 * Z.of_nat k) (seq 0 61) ++
  map (fun k => FFGB_CHECK_SIZE2 - 0x528 + 4 * Z.of_nat k) (seq 0 70) ++ map (fun k => CA_av_pix_fmt_desc_get + 4 * Z.of_nat k) (seq 0 10).
Lemma cstbl_in_z : forallb (fun q => match clookup cstbl q, clookup ztbl q with
  | Some a, Some b => Z.eqb a b | None, _ => true | _, _ => false end) cs_keys = true.
Proof. vm_compute. reflexivity. Qed.
Lemma cstbl_ok_z : table_ok zsegs cstbl.
Proof.
intros q w H. apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl_ok.
assert (Hq : In q cs_keys).
{ pose proof H as H0. rewrite cstbl_def in H0. unfold cs_keys.
  destruct (build_table_keys Plain.M.loaded_segments 61 FFGB_CHECK_SIZE2 _ q w ltac:(unfold FFGB_CHECK_SIZE2; lia) H0) as [H1|(k & Hk & ->)].
  - destruct (build_table_keys Plain.M.loaded_segments 70 (FFGB_CHECK_SIZE2 - 0x528) _ q w ltac:(unfold FFGB_CHECK_SIZE2; lia) H1) as [H2|(k & Hk & ->)].
    + destruct (build_table_keys Plain.M.loaded_segments 10 CA_av_pix_fmt_desc_get TEmpty q w ltac:(lia) H2) as [H3|(k & Hk & ->)].
      * unfold clookup in H3. destruct (0 <=? q); [destruct (ckey q); cbn in H3; discriminate | discriminate].
      * apply in_or_app. right. apply in_or_app. right. apply in_map_iff. exists k. split; [reflexivity | apply in_seq; lia].
    + apply in_or_app. right. apply in_or_app. left. apply in_map_iff. exists k. split; [reflexivity | apply in_seq; lia].
  - apply in_or_app. left. apply in_map_iff. exists k. split; [reflexivity | apply in_seq; lia]. }
pose proof cstbl_in_z as C. rewrite forallb_forall in C. specialize (C q Hq).
rewrite H in C. destruct (clookup ztbl q) as [b|]; [|discriminate]. apply Z.eqb_eq in C. subst. reflexivity.
Qed.
Lemma csE_eq : exploreB zsegs cstbl 400 [CS_RET] 8 cs_inv = Some [Lcs].
Proof. vm_compute. reflexivity. Qed.

Section c. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.

Theorem check_size2_pos_holds : s_holds API (S_check_size2_pos 128) FFGB_CHECK_SIZE2.
Proof.
intros [fx L A regs mem md] [[[w ht] maxp] lc] ((Hfrm & Harg & Hcp) & Hfp & Hpre).
cbn [s_fx s_L s_A s_regs s_mem s_md hs h_L h_A h_mem h_md sc_stk sc_a sc_fp sc_pre S_check_size2_pos] in Hfrm, Harg, Hcp, Hfp, Hpre |- *.
destruct Hpre as ((Hw & Hh & Hst & Hmp) & _).
destruct Hcp as (HMR & HWF & Hbd & Hret & Hsp16 & Hceil & Hsp63 & Hstkw & Htp & Herr & _).
pose proof YM05.alloc_ceiling_val as ACV.
set (sp := spZ regs) in *.
pose proof (bv_unsigned_in_range 64 (getr regs 2)) as Rsp. change (bv_modulus 64) with (2 ^ 64) in Rsp. fold (spZ regs) sp in Rsp.
assert (Ra0 : forall i v, nth_error [w; ht; maxp; 2 ^ 64 - 1; 0; lc] i = Some v -> (i < 8)%nat -> getr regs (Z_to_bv 5 (10 + Z.of_nat i)) = Z_to_bv 64 v)
  by exact Harg.
assert (G13 : getr regs 13%bv = Z_to_bv 64 (2 ^ 64 - 1)) by exact (Ra0 3%nat _ eq_refl ltac:(lia)).
assert (G14 : getr regs 14%bv = Z_to_bv 64 0) by exact (Ra0 4%nat _ eq_refl ltac:(lia)).
set (E0 := h_env regs fp_regs (fun _ => Z_to_bv 64 0)).
assert (Ureg : forall (n : nat) v, (n < 3)%nat -> nth_error [w; ht; maxp; 2 ^ 64 - 1; 0; lc] n = Some v -> 0 <= v < 2 ^ 64 ->
  u E0 (10 + n) = v).
{ intros n v Hn Hv Hr. unfold u, E0. rewrite h_ew_r by lia. replace (Z_to_bv 5 (Z.of_nat (10 + n))) with (Z_to_bv 5 (10 + Z.of_nat n)) by (f_equal; lia).
  rewrite (Ra0 n v Hv ltac:(lia)). apply uns_small. exact Hr. }
assert (U10 : u E0 10 = w) by exact (Ureg 0%nat w ltac:(lia) eq_refl ltac:(lia)).
assert (U11 : u E0 11 = ht) by exact (Ureg 1%nat ht ltac:(lia) eq_refl ltac:(lia)).
assert (U12 : u E0 12 = maxp) by (apply (Ureg 2%nat maxp ltac:(lia) eq_refl); nia).
assert (B2 : base_val E0 (Some 2%nat) = sp) by (cbn [base_val]; unfold E0; rewrite h_ew_r by lia; reflexivity).
set (s0 := FS fx L A regs mem md).
set (W := fun _ : Z => False).
assert (Wdec : forall a, W a \/ ~ W a) by (intros a; right; intros []).
assert (Wrange : forall a, scratch_k B 128 (s_regs s0) a \/ W a -> 0 <= a < 2 ^ 64)
  by (intros a [Ha|[]]; unfold scratch_k in Ha; change (s_regs s0) with regs in Ha; fold sp in Ha; destruct ERRNO_LOW; lia).
set (Ex := fun (_ : layout) (_ : astate) (_ : Z) => False).
set (ms0 := @mkst fx regs (Z_to_bv 64 FFGB_CHECK_SIZE2) mem (seg_rom zsegs)).
assert (HFI0 : FI API s0 E0 210 128 W Ex L A md E0 cs_inv ms0).
{ split; [|split; [apply env_agree_refl|split; [exact HMR|split; [|split; [|split]]]]].
  - split; [split|].
    + unfold st_okF. cbn [cs_inv bss bx_e sx_ss ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts resv_denot].
      rewrite frs_h. split; [apply h_fregs_ok|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact Hfrm|]. split; [reflexivity|]. split; [apply cs_rl_ok; [exact G13 | exact G14]|]. split.
      * split; [reflexivity|]. split.
        -- constructor; [|constructor]; unfold region_ok; cbn [sstk r_base r_lo r_hi r_wlo r_whi r_chunks].
           rewrite B2. split; [lia|]. split; [lia|]. split; [intros o Ho; apply Hstkw; lia | constructor].
        -- cbn [pairwise_disjoint all_disjoint]. split; exact I.
      * split; [|split; [|exact I]].
        -- cbn [atoms_ok cs_facts f_atoms]. unfold afact_ok. cbn [af_lo af_hi af_al2].
           fold (u E0 10) (u E0 11) (u E0 12). rewrite U10, U11, U12, !Z.mod_1_r. repeat split; nia.
        -- cbn [cs_facts f_conds cs_conds conds_ok]. unfold acond_ok. cbn [ac_c ac_a ac_b branch_taken].
           rewrite !zdenw_ok. rewrite (ev_stride E0 w U10 ltac:(lia)), (ev_prod E0 w ht U10 U11 ltac:(lia) ltac:(lia)),
             (ev_wh E0 w ht U10 U11 ltac:(lia) ltac:(lia)). cbn [zdenw]. rewrite Z.add_0_r, U12.
           unfold bv_lts, bv_ltu, bv_eqb. unfold zcanon, M64.
           rewrite (Z.mod_small ((8 * w + 1024) * (ht + 128)) (2 ^ 64)) by nia.
           rewrite (Z.mod_small maxp (2 ^ 64)) by nia.
           rewrite !sgn_small by (try split; nia). rewrite !uns_small by (try split; nia).
           split; [apply negb_true_iff, Z.ltb_ge; lia|]. split; [apply Z.ltb_lt; lia|].
           split; [apply negb_true_iff, Z.eqb_neq; lia|]. split; [apply negb_true_iff, Z.ltb_ge; nia | exact I].
    + split; [constructor|]. split; [constructor|]. split; [constructor|]. intros i j x y _ Hi. destruct i; discriminate.
    + split; [constructor|]. split; constructor.
  - intros a _ _ _ _. cbn. split; [reflexivity | tauto].
  - intros x Hx. unfold scratch_k in Hx. change (s_regs s0) with regs in Hx. fold sp in Hx. destruct Hx as [Hx|Hx]; [apply Hstkw; exact Hx | apply Herr; exact Hx].
  - intros x [].
  - split; [exact Hfrm | intros r; reflexivity]. }
destruct (mr_model B MR LAWS _ _ _ _ HMR) as (Hh0 & Hlz & _).
change (SR zsegs (mkCfg ms0 md) (fc_out (to_fc API (S_check_size2_pos 128)) s0 (w, ht, maxp, lc))).
assert (SK : skB cs_inv = [(Some 2%nat, -128, 0, -128, 0)]) by (vm_compute; reflexivity).
apply (FI_seg API AX cstbl cstbl_ok_z s0 E0 210 128 W Ex Wdec Wrange L A md E0 cs_inv ms0 Lcs 400 [CS_RET] 8 _ HFI0 csE_eq
  ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; lia) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
- intros a (b & lo & hi & wl & wh & Ht & Ha). rewrite SK in Ht.
  destruct Ht as [Hq|[]]; injection Hq as <- <- <- <- <-; rewrite ?B2 in Ha; cbn [base_val] in Ha;
    first [lia | left; unfold scratch_k; change (s_regs s0) with regs; fold sp; left; lia].
- intros a (b & lo & hi & wl & wh & Ht & Ha). right. rewrite SK in Ht.
  destruct Ht as [Hq|[]]; injection Hq as <- <- <- <- <-; rewrite ?B2 in Ha; cbn [base_val] in Ha; intros Ho; try lia.
  pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR Ho). lia.
- exact Hh0.
- exact Hlz.
- intros E1 ms1 HFI1 HA1.
  assert (EA : forall n, (n < 210)%nat -> ew E1 n = ew E0 n) by exact (proj1 HA1).
  apply (FI_ret API cstbl cstbl_ok_z s0 E0 210 128 W Ex L A md E1 Lcs ms1 _ HFI1 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
  + replace (sr_get (ss_regs (bss Lcs)) 1%bv) with (SOff 1 0) by (vm_compute; reflexivity).
    rewrite denot_off0, EA by lia. unfold E0. rewrite h_ew_r by lia. reflexivity.
  + exact Hret.
  + intros r Hr. unfold callee_saved in Hr.
    assert (Hn : exists n : nat, r = Z.of_nat n /\ (n < 32)%nat) by (exists (Z.to_nat r); lia).
    destruct Hn as (n & -> & Hn).
    assert (Hv : sr_get (ss_regs (bss Lcs)) (Z_to_bv 5 (Z.of_nat n)) = SOff n 0).
    { assert (Hc : n = 2%nat \/ n = 3%nat \/ n = 4%nat \/ n = 8%nat \/ n = 9%nat \/ (18 <= n <= 27)%nat) by lia.
      destruct Hc as [->|[->|[->|[->|[->|Hc]]]]]; try (vm_compute; reflexivity).
      do 18 (destruct n as [|n]; [lia|]). do 10 (destruct n as [|n]; [vm_compute; reflexivity|]). lia. }
    rewrite Hv, denot_off0, EA by lia. unfold E0. apply h_ew_r. exact Hn.
  + exact Hh0.
  + exact Hlz.
  + intros s' SL SA Smd Smem Sregs Hstd Hscr HW Hout.
    pose proof HFI1 as (HS1 & _).
    pose proof HS1 as ((HF1 & _) & _).
    pose proof (st_okF_regs_ok zsegs E1 _ ms1 HF1) as R1.
    set (memF := ms_mem ms1) in *.
    set (eA := errno_addr B).
    set (h' := HS L A (mmerge (sp - 128) sp mem (mmerge eA (eA + 4) mem memF)) md).
    exists s'. left. split; [reflexivity|].
    split; [exact Hstd|]. split; [exact Hscr|].
    exists h'. split.
    * split; [rewrite SL; reflexivity|]. split; [rewrite SA; reflexivity|]. split; [rewrite Smd; reflexivity|].
      intros a Ha Hn. unfold scratch_k in Hn. cbn [s_regs s0 sc_stk S_check_size2_pos] in Hn. fold sp in Hn.
      assert (Q : mmerge (sp - 128) sp mem (mmerge eA (eA + 4) mem memF) (Z_to_bv 64 a) = memF (Z_to_bv 64 a)).
      { rewrite mmerge_out by (rewrite uns_small by exact Ha; lia). apply mmerge_out. rewrite uns_small by exact Ha. unfold eA. lia. }
      rewrite Smem. destruct (mb_eq' memF _ a Q) as [Q1 Q2]. cbn [h_mem h']. split; [exact Q1 | tauto].
    * cbn [sc_ret S_check_size2_pos]. split.
      -- rewrite Sregs. rewrite (R1 10%bv). replace (sr_get (ss_regs (sx_ss (bx_e Lcs))) 10%bv) with (SLit 0) by (vm_compute; reflexivity).
         reflexivity.
      -- split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. cbn [h_mem h' hs s0 s_mem].
         intros a Ha _. destruct (zdec_s (sp - 128) a sp) as [Wq|Wq].
         { apply mb_eq'. apply mmerge_in. rewrite uns_small by exact Ha. exact Wq. }
         destruct (zdec_s eA a (eA + 4)) as [Er|Er].
         { apply mb_eq'. rewrite mmerge_out by (rewrite uns_small by exact Ha; exact Wq). apply mmerge_in. rewrite uns_small by exact Ha. exact Er. }
         assert (Q : mmerge (sp - 128) sp mem (mmerge eA (eA + 4) mem memF) (Z_to_bv 64 a) = memF (Z_to_bv 64 a)).
         { rewrite mmerge_out by (rewrite uns_small by exact Ha; exact Wq). apply mmerge_out. rewrite uns_small by exact Ha. exact Er. }
         destruct (mb_eq' memF _ _ Q) as [Q1 Q2].
         destruct (Hout a Ha ltac:(unfold scratch_k; change (s_regs s0) with regs; fold sp; unfold eA in Er; lia) (fun q => q) ltac:(unfold Ex; tauto)) as [Q3 Q4].
         rewrite Smem in Q3, Q4. cbn [s_mem s0] in Q3, Q4. split; [congruence|]. rewrite Q4. exact Q2.
Qed.
End c.
End NativeWorldImage.
Print Assumptions check_size2_pos_holds.
