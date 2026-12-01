(* SPDX-License-Identifier: MIT *)
(** av_frame_move_ref(dst, src) (libavutil/frame.c, 42 instructions at LibRulesEnt.MV_ENTRY) on the profile the harness uses
    (src->extended_data == src->data) as an FnForm2 contract, stack bound 512 (2026-11-17).  Three engine segments
    (Harness/NativeExecution/LibRulesEnt.v) joined by two contract calls: memcpy(dst, src, 424) by
    [McpyN.memcpy_holds], memset(src, 0, 424) by [MsetN.memset0n_holds]; [FnInv.FI] carries the frame.  The source
    bytes are data stream 0 of the environment, so the copy is tracked by CData chunks. *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBLoop ExtBFrame.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import FnBaseH.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import MRUser FnInv FnRet.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbArith Gb2Spec Gb2Eng Gb2SpecN MsetN FpsN.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link Require Import McpyN.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import LibRulesEnt.
Import ListNotations.
Open Scope Z_scope.


(* the bytes get_frame_defaults leaves in a frame at s, as literal chunks relative to s *)
Definition mv_def (s : Z) : list chunk :=
  [mkChunk 416 (CVal 4 (SLit 0)); mkChunk 408 (CVal 8 (SLit 0)); mkChunk 296 (CVal 4 (SLit 0));
   mkChunk 288 (CVal 8 (SLit 8589934594)); mkChunk 280 (CVal 8 (SLit 8589934592)); mkChunk 276 (CVal 4 (SLit 0));
   mkChunk 152 (CVal 8 (SLit 4294967296)); mkChunk 144 (CVal 8 (SLit 9223372036854775808));
   mkChunk 136 (CVal 8 (SLit 9223372036854775808)); mkChunk 304 (CVal 8 (SLit 9223372036854775808));
   mkChunk 128 (CVal 4 (SLit 1)); mkChunk 124 (CVal 4 (SLit 0)); mkChunk 116 (CVal 4 (SLit 18446744073709551615));
   mkChunk 96 (CVal 8 (SLit s)); mkChunk 0 (CZero 96); mkChunk 104 (CZero 12); mkChunk 120 (CZero 4);
   mkChunk 132 (CZero 4); mkChunk 160 (CZero 116); mkChunk 300 (CZero 4); mkChunk 312 (CZero 96); mkChunk 420 (CZero 4)].
Definition MV_STK : Z := 512.

Section spec.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section c. Context {rc : RunCeil}.
Definition mv_fp (a : Z * Z) (x : Z) : Prop := let '(d, s) := a in d <= x < d + 424 \/ s <= x < s + 424.
(* pre: two disjoint 424-byte frames, writable and not allocator-owned (live user blocks qualify), the source
   readable with extended_data pointing at its own data array; the allocator is initialised (the callees' ABI).
   post: nothing changes outside the two frames; dst holds src's old bytes with extended_data redirected to dst;
   src holds get_frame_defaults' bytes; both stay writable. *)
Definition S_mvref : scontract (Z * Z) :=
  SC MV_STK (fun a => let '(d, s) := a in [d; s]) (fun _ a x => mv_fp a x)
     (fun h a => let '(d, s) := a in 0 <= d /\ 0 <= s /\ d + 424 < 2 ^ 64 /\ s + 424 < 2 ^ 64 /\
        (d + 424 <= s \/ s + 424 <= d) /\ wcells h d 424 /\ ncells h d 424 /\ wcells h s 424 /\ ncells h s 424 /\
        rcells h s 424 /\ h8 h (s + 96) s /\ st_init_done (h_A h) = true)
     (fun h a h' _ => let '(d, s) := a in hsame (mv_fp a) h h' /\ wcells h' d 424 /\ wcells h' s 424 /\
        (forall i, 0 <= i < 424 -> ~ (96 <= i < 104) -> mbyte zsegs (h_mem h') (d + i) = mbyte zsegs (h_mem h) (s + i)) /\
        h8 h' (d + 96) d /\
        forall E, Forall (chunk_ok zsegs E (h_mem h') s) (mv_def s))
     s_noexit.
End c.
End spec.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation ztbl := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

(* h_env with a data stream *)
Definition s_env (regs fregs : bvmap 5 word) (ds : list byte) : env :=
  mkEnv (ew (h_env regs fregs (fun _ => Z_to_bv 64 0))) (fun _ => ds).
Lemma s_regs_ok : forall regs fregs ds, regs_ok (s_env regs fregs ds) h_regs regs.
Proof.
intros regs fregs ds r. destruct (reg_cases r) as (m & Hlt & ->).
do 32 (destruct m as [|m]; [
  lazymatch goal with |- getr ?rr ?r = _ =>
    let v := eval vm_compute in (sr_get h_regs r) in change (getr rr r = sv_denot (s_env regs fregs ds) v) end;
  first [reflexivity | rewrite denot_off0; reflexivity] |]).
lia.
Qed.
Lemma s_fregs_ok : forall regs fregs ds, fregs_ok (s_env regs fregs ds) h_fregs fregs.
Proof.
intros regs fregs ds r. destruct (reg_cases r) as (m & Hlt & ->).
do 32 (destruct m as [|m]; [
  lazymatch goal with |- reg_get ?rr ?r = _ =>
    let v := eval vm_compute in (sfr_get h_fregs r) in change (reg_get rr r = sv_denot (s_env regs fregs ds) v) end;
  rewrite denot_off0; reflexivity |]).
lia.
Qed.
Lemma s_ew_r : forall regs fregs ds (n : nat), (n < 32)%nat -> ew (s_env regs fregs ds) n = getr regs (Z_to_bv 5 (Z.of_nat n)).
Proof. intros. unfold s_env. cbn [ew]. apply h_ew_r. assumption. Qed.

Lemma chunk8_sv : forall E m base off v z, 0 <= z < 2 ^ 64 -> sv_denot E v = Z_to_bv 64 z -> fld8 m (base + off) z ->
  chunk_ok zsegs E m base (mkChunk off (CVal 8 v)).
Proof.
intros E m base off v z Hz Hv Hf i Hi. unfold c_len in Hi. cbn [c_val cv_len c_off] in Hi |- *.
exists (Z_to_bv 8 (le_byte z 8 (Z.to_nat i))). split.
- cbn [cbyte]. rewrite Hv. rewrite byte8 by lia. rewrite Z2Nat.id by lia. reflexivity.
- replace (base + off + i) with (base + off + Z.of_nat (Z.to_nat i)) by lia. apply Hf. lia.
Qed.
Lemma chunk_ok_conv : forall E E' (m m' : word -> option byte) b c c', c_off c' = c_off c -> c_len c' = c_len c ->
  (forall i, 0 <= i < c_len c -> cbyte zsegs E (b + c_off c) (c_val c) i = cbyte zsegs E' (b + c_off c) (c_val c') i) ->
  (forall i, 0 <= i < c_len c -> mbyte zsegs m' (b + c_off c + i) = mbyte zsegs m (b + c_off c + i)) ->
  chunk_ok zsegs E m b c -> chunk_ok zsegs E' m' b c'.
Proof.
intros E E' m m' b c c' Ho Hl Hc Hm H i Hi. rewrite Ho. rewrite Hl in Hi. destruct (H i Hi) as (bb & B1 & B2).
exists bb. split; [rewrite <- Hc by exact Hi; exact B1 | rewrite Hm by exact Hi; exact B2].
Qed.
Definition conv_rel (E E' : env) (m m' : word -> option byte) (b : Z) (c c' : chunk) : Prop :=
  c_off c' = c_off c /\ c_len c' = c_len c /\
  (forall i, 0 <= i < c_len c -> cbyte zsegs E (b + c_off c) (c_val c) i = cbyte zsegs E' (b + c_off c) (c_val c') i) /\
  (forall i, 0 <= i < c_len c -> mbyte zsegs m' (b + c_off c + i) = mbyte zsegs m (b + c_off c + i)).
Lemma chunks_conv : forall E E' m m' b l l', Forall2 (conv_rel E E' m m' b) l l' ->
  Forall (chunk_ok zsegs E m b) l -> Forall (chunk_ok zsegs E' m' b) l'.
Proof.
intros E E' m m' b l l' H. induction H as [|c c' l l' (H1 & H2 & H3 & H4) _ IH]; intros HF; [constructor|].
inversion HF; subst. constructor; [exact (chunk_ok_conv E E' m m' b c c' H1 H2 H3 H4 ltac:(assumption)) | apply IH; assumption].
Qed.

Lemma in_combine_skel_n : forall (rs : smem) (cs : list (list (Z * Z) * list chunk)) r c,
  In (r, c) (combine rs cs) -> In (skel r, c) (combine (map skel rs) cs).
Proof.
induction rs as [|r0 rs IH]; intros cs r c H; destruct cs as [|c0 cs]; cbn in *; try contradiction.
destruct H as [H|H]; [injection H as <- <-; left; reflexivity | right; exact (IH cs r c H)].
Qed.

Section c. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.

Theorem mvref_holds : s_holds API S_mvref MV_ENTRY.
Proof.
intros [fx L A regs mem md] [d s] ((Hfrm & Harg & Hcp) & Hfp & Hpre).
cbn [s_fx s_L s_A s_regs s_mem s_md hs h_L h_A h_mem h_md sc_stk sc_a sc_fp sc_pre S_mvref mv_fp] in Hfrm, Harg, Hcp, Hfp, Hpre |- *.
destruct Hpre as (Hd0 & Hs0 & Hdn & Hsn & Hdisj & Wd & Nd & Ws & Ns & Rs & Hext & Hid).
unfold wcells, ncells, rcells, h8 in Wd, Nd, Ws, Ns, Rs, Hext. cbn [hs h_mem h_L h_A s_mem s_L s_A] in Wd, Nd, Ws, Ns, Rs, Hext, Hid.
destruct Hcp as (HMR & HWF & Hbd & Hret & Hsp16 & Hceil & Hsp63 & Hstkw & Htp & Herr & Hinit).
pose proof YM05.alloc_ceiling_val as ACV. unfold MV_STK in *.
set (sp := spZ regs) in *.
pose proof (bv_unsigned_in_range 64 (getr regs 2)) as Rsp. change (bv_modulus 64) with (2 ^ 64) in Rsp. fold (spZ regs) sp in Rsp.
assert (Ra0 : forall i v, nth_error [d; s] i = Some v -> (i < 8)%nat -> getr regs (Z_to_bv 5 (10 + Z.of_nat i)) = Z_to_bv 64 v)
  by exact Harg.
set (ds := rdl mem s 424).
set (E0 := s_env regs fp_regs ds).
assert (B2 : base_val E0 (Some 2%nat) = sp) by (cbn [base_val]; unfold E0; rewrite s_ew_r by lia; reflexivity).
assert (W10 : ew E0 10 = Z_to_bv 64 d).
{ unfold E0. rewrite s_ew_r by lia. exact (Ra0 0%nat d eq_refl ltac:(lia)). }
assert (W11 : ew E0 11 = Z_to_bv 64 s).
{ unfold E0. rewrite s_ew_r by lia. exact (Ra0 1%nat s eq_refl ltac:(lia)). }
assert (B10 : base_val E0 (Some 10%nat) = d) by (cbn [base_val]; rewrite W10; apply U64f; lia).
assert (B11 : base_val E0 (Some 11%nat) = s) by (cbn [base_val]; rewrite W11; apply U64f; lia).
assert (NSW : forall x, d <= x < d + 424 \/ s <= x < s + 424 -> ~ (sp - 512 <= x < sp) /\ ~ (errno_addr B <= x < errno_addr B + 4)).
{ intros x Hx. split; intros Hs; apply (Hfp x Hx); [left | right]; exact Hs. }
assert (Sd : d + 424 <= sp - 512 \/ sp <= d).
{ destruct (Z_le_gt_dec (d + 424) (sp - 512)) as [|G]; [left; lia|]. right.
  destruct (Z_le_gt_dec sp d) as [|G2]; [lia|]. exfalso. apply (proj1 (NSW (Z.max d (sp - 512)) ltac:(lia))). lia. }
assert (Ss : s + 424 <= sp - 512 \/ sp <= s).
{ destruct (Z_le_gt_dec (s + 424) (sp - 512)) as [|G]; [left; lia|]. right.
  destruct (Z_le_gt_dec sp s) as [|G2]; [lia|]. exfalso. apply (proj1 (NSW (Z.max s (sp - 512)) ltac:(lia))). lia. }
set (s0 := FS fx L A regs mem md).
set (W := fun a => d <= a < d + 424 \/ s <= a < s + 424).
assert (Wdec : forall a, W a \/ ~ W a) by (intros a; unfold W; lia).
assert (Wrange : forall a, scratch_k B 512 (s_regs s0) a \/ W a -> 0 <= a < 2 ^ 64)
  by (intros a [Ha|Ha]; [unfold scratch_k in Ha; change (s_regs s0) with regs in Ha; fold sp in Ha; destruct ERRNO_LOW; lia | unfold W in Ha; lia]).
set (Ex := fun (_ : layout) (_ : astate) (_ : Z) => False).
set (ms0 := @mkst fx regs (Z_to_bv 64 MV_ENTRY) mem (seg_rom zsegs)).
(* reading and writing the tracked chunks *)
assert (DSN : forall i, 0 <= i < 424 -> nth_error ds (Z.to_nat i) = mbyte zsegs mem (s + i)).
{ intros i Hi. unfold ds. rewrite rdl_nth by lia. rewrite Z2Nat.id by lia. destruct (Rs i Hi) as (b & Hb). rewrite Hb. reflexivity. }
assert (CK : forall E' (m' : word -> option byte) b', ew E' 11 = ew E0 11 -> ed E' = ed E0 ->
  (forall i, 0 <= i < 424 -> mbyte zsegs m' (b' + i) = mbyte zsegs mem (s + i)) -> Forall (chunk_ok zsegs E' m' b') mv_copy).
{ intros E' m' b' He Hd Hb. unfold mv_copy.
  assert (CD : forall off len, 0 <= off -> off + len <= 424 -> chunk_ok zsegs E' m' b' (mkChunk off (CData 0 off len))).
  { intros off len H1 H2 i Hi. cbn [c_len c_val cv_len c_off] in Hi |- *. destruct (Rs (off + i) ltac:(lia)) as (b & Hbb).
    exists b. split; [|rewrite <- Z.add_assoc, Hb by lia; exact Hbb].
    cbn [cbyte]. rewrite Hd. change (ed E0 0%nat) with ds. rewrite DSN by lia. exact Hbb. }
  constructor; [apply CD; lia|]. constructor; [|constructor; [apply CD; lia | constructor]].
  apply (chunk8_sv E' m' b' 96 (SOff 11 0) s); [lia | rewrite denot_off0, He; exact W11 |].
  intros k Hk. rewrite <- Z.add_assoc, Hb by lia. rewrite Z.add_assoc. exact (Hext k Hk). }
assert (BD : forall E' (m' : word -> option byte) b' off len, ed E' = ed E0 -> 0 <= off -> off + len <= 424 ->
  chunk_ok zsegs E' m' b' (mkChunk off (CData 0 off len)) -> forall i, 0 <= i < len -> mbyte zsegs m' (b' + (off + i)) = mbyte zsegs mem (s + (off + i))).
{ intros E' m' b' off len Hd H1 H2 Hc i Hi. destruct (Hc i ltac:(cbn; lia)) as (b & Q1 & Q2).
  cbn [c_val c_off cbyte] in Q1, Q2. rewrite Hd in Q1. change (ed E0 0%nat) with ds in Q1. rewrite DSN in Q1 by lia.
  rewrite Z.add_assoc, Q2, Q1. reflexivity. }
assert (HFI0 : FI API s0 E0 210 512 W Ex L A md E0 mv_inv ms0).
{ split; [|split; [apply env_agree_refl|split; [exact HMR|split; [|split; [|split]]]]].
  - split; [split|].
    + unfold st_okF. cbn [mv_inv bss bx_e sx_ss ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts resv_denot].
      rewrite frs_h. split; [apply s_fregs_ok|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact Hfrm|]. split; [reflexivity|]. split; [apply s_regs_ok|]. split.
      * split; [reflexivity|]. split.
        -- constructor; [|constructor; [|constructor; [|constructor]]];
             unfold region_ok; cbn [mv_stk mv_dst mv_src r_base r_lo r_hi r_wlo r_whi r_chunks].
           ++ rewrite B2. split; [lia|]. split; [lia|]. split; [intros o Ho; apply Hstkw; lia | constructor].
           ++ rewrite B10. split; [lia|]. split; [lia|]. split; [intros o Ho; apply Wd; lia | constructor].
           ++ rewrite B11. split; [lia|]. split; [lia|]. split; [intros o Ho; apply Ws; lia|].
              apply (CK E0 mem s eq_refl eq_refl). intros i Hi. reflexivity.
        -- cbn [pairwise_disjoint all_disjoint]. unfold extent_disjoint.
           cbn [mv_stk mv_dst mv_src r_base r_lo r_hi]. rewrite B2, B10, B11.
           repeat split; lia.
      * split; [exact I | split; exact I].
    + split; [constructor|]. split; [constructor|]. split; [constructor|]. intros i j x y _ Hi. destruct i; discriminate.
    + split; [constructor|]. split; constructor.
  - intros a _ _ _ _. cbn. split; [reflexivity | tauto].
  - intros x Hx. unfold scratch_k in Hx. change (s_regs s0) with regs in Hx. fold sp in Hx. destruct Hx as [Hx|Hx]; [apply Hstkw; exact Hx | apply Herr; exact Hx].
  - intros x Hx. unfold W in Hx. destruct Hx as [Hx|Hx]; [replace x with (d + (x - d)) by lia; apply Wd; lia | replace x with (s + (x - s)) by lia; apply Ws; lia].
  - split; [exact Hfrm | intros r; reflexivity]. }
destruct (mr_model B MR LAWS _ _ _ _ HMR) as (Hh0 & Hlz & _).
change (SR zsegs (mkCfg ms0 md) (fc_out (to_fc API S_mvref) s0 (d, s))).
(* the three regions' windows, in any environment that agrees with E0 below 210 *)
assert (WIN : forall E' S a, (forall n, (n < 210)%nat -> ew E' n = ew E0 n) ->
  skB S = [(Some 2%nat, -32, 0, -32, 0); (Some 10%nat, 0, 424, 0, 424); (Some 11%nat, 0, 424, 0, 424)] ->
  in_win E' S a -> (sp - 32 <= a < sp) \/ W a).
{ intros E' S a EA SK (b & lo & hi & wl & wh & Ht & Ha). rewrite SK in Ht.
  destruct Ht as [Hq|[Hq|[Hq|[]]]]; injection Hq as <- <- <- <- <-; cbn [base_val] in Ha; rewrite EA in Ha by lia;
    [change (bv_unsigned (ew E0 2)) with (base_val E0 (Some 2%nat)) in Ha; rewrite B2 in Ha; left; lia
    | change (bv_unsigned (ew E0 10)) with (base_val E0 (Some 10%nat)) in Ha; rewrite B10 in Ha; right; unfold W; lia
    | change (bv_unsigned (ew E0 11)) with (base_val E0 (Some 11%nat)) in Ha; rewrite B11 in Ha; right; unfold W; lia]. }
assert (WINS : forall a, (sp - 32 <= a < sp) \/ W a -> scratch_k B 512 (s_regs s0) a \/ W a).
{ intros a [Ha|Ha]; [left; unfold scratch_k; change (s_regs s0) with regs; fold sp; left; lia | right; exact Ha]. }
assert (WINO : forall (m' : word -> option byte), MR L A m' md -> forall a, (sp - 32 <= a < sp) \/ W a -> in_user L A a \/ ~ owned B L A a).
{ intros m' HMR' a Ha. right. intros Ho. destruct Ha as [Ha|[Ha|Ha]].
  - pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR' Ho). lia.
  - apply (Nd (a - d)); [lia|]. replace (d + (a - d)) with a by lia. exact Ho.
  - apply (Ns (a - s)); [lia|]. replace (s + (a - s)) with a by lia. exact Ho. }
assert (SK0 : forall S, skB S = skB mv_inv -> skB S = [(Some 2%nat, -32, 0, -32, 0); (Some 10%nat, 0, 424, 0, 424); (Some 11%nat, 0, 424, 0, 424)])
  by (intros S ->; vm_compute; reflexivity).
(* ===== segment 1: entry to the memcpy call ===== *)
apply (FI_seg API AX ztbl OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl_ok s0 E0 210 512 W Ex Wdec Wrange L A md E0 mv_inv ms0 Mv1 100 [MV_MCPY] 4 _ HFI0 (mv1_eq zsegs)
  ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; lia) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
- intros a Ha. apply WINS. exact (WIN E0 mv_inv a ltac:(reflexivity) (SK0 _ eq_refl) Ha).
- intros a Ha. apply (WINO mem HMR). exact (WIN E0 mv_inv a ltac:(reflexivity) (SK0 _ eq_refl) Ha).
- exact Hh0.
- exact Hlz.
- intros E1 ms1 HFI1 HA1.
  assert (EA1 : forall n, (n < 210)%nat -> ew E1 n = ew E0 n) by exact (proj1 HA1).
  assert (ED1 : ed E1 = ed E0) by exact (proj2 HA1).
  pose proof HFI1 as (HS1 & _ & HMR1 & Hout1 & Hscr1 & HW1 & Hfrm1 & Hfr1).
  pose proof HS1 as ((HF1 & _) & _). pose proof (st_okF_regs_ok zsegs E1 _ ms1 HF1) as R1.
  pose proof HF1 as (_ & _ & _ & _ & _ & _ & _ & HM1 & _).
  assert (RL1 : forall (r : reg) v, sr_get (ss_regs (bss Mv1)) r = v -> getr (ms_regs ms1) r = sv_denot E1 v) by (intros r v Hv; rewrite (R1 r); f_equal; exact Hv).
  assert (G1 : getr (ms_regs ms1) 1%bv = Z_to_bv 64 MV_R1) by (rewrite (RL1 1%bv (SLit MV_R1)) by (vm_compute; reflexivity); reflexivity).
  assert (G2 : getr (ms_regs ms1) 2%bv = Z_to_bv 64 (sp - 32)).
  { rewrite (RL1 2%bv (SOff 2 (-32))) by (vm_compute; reflexivity). cbn [sv_denot]. rewrite EA1 by lia.
    change (bv_unsigned (ew E0 2)) with (base_val E0 (Some 2%nat)). rewrite B2. reflexivity. }
  assert (Hspm : spZ (ms_regs ms1) = sp - 32) by (unfold spZ; rewrite G2; apply U64f; lia).
  (* the source bytes at the call are the entry bytes *)
  assert (SRC1 : forall i, 0 <= i < 424 -> mbyte zsegs (ms_mem ms1) (s + i) = mbyte zsegs mem (s + i)).
  { assert (Hin : In (YP09.mkRegion (Some 11%nat) 0 424 0 424 mv_copy) (ss_mem (bss Mv1))) by (vm_compute; tauto).
    destruct (mem_ok_region zsegs E1 (ms_mem ms1) _ _ HM1 Hin) as (_ & _ & _ & Hch). cbn [r_base r_chunks] in Hch.
    assert (Bs : base_val E1 (Some 11%nat) = s) by (cbn [base_val]; rewrite EA1 by lia; exact B11). rewrite Bs in Hch.
    unfold mv_copy in Hch. pose proof (Forall_inv Hch) as C1. pose proof (Forall_inv (Forall_inv_tail Hch)) as C2. pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail Hch))) as C3.
    intros i Hi. destruct (Z_lt_ge_dec i 96) as [L1|L1]; [|destruct (Z_lt_ge_dec i 104) as [L2|L2]].
    - exact (BD E1 (ms_mem ms1) s 0 96 ED1 ltac:(lia) ltac:(lia) C1 i ltac:(lia)).
    - pose proof (chunk_fld8 E1 (ms_mem ms1) s 96 (SOff 11 0) s ltac:(lia) ltac:(rewrite denot_off0, EA1 by lia; exact W11) C2) as F.
      replace (s + i) with (s + 96 + Z.of_nat (Z.to_nat (i - 96))) by lia.
      rewrite (F (Z.to_nat (i - 96)) ltac:(lia)). symmetry. apply Hext. lia.
    - replace i with (104 + (i - 104)) by lia. exact (BD E1 (ms_mem ms1) s 104 320 ED1 ltac:(lia) ltac:(lia) C3 (i - 104) ltac:(lia)). }
  (* ===== the memcpy call ===== *)
  apply (FI_call API s0 E0 210 512 W Ex Wrange (S_memcpy 0) MEMCPY (d, s, 424) L A md E1 Mv1 ms1 MV_R1 MV_K1 mv_cs1 [] [] _ (memcpy_holds API AX));
    cbn [sc_stk sc_a sc_pre sc_fp sc_ret sc_exit S_memcpy].
  + intros ? ? ? [].
  + exact HFI1.
  + vm_compute. reflexivity.
  + vm_compute. reflexivity.
  + vm_compute. reflexivity.
  + unfold MV_K1. lia.
  + vm_compute. reflexivity.
  + vm_compute. reflexivity.
  + exact G1.
  + unfold call_pre_k. rewrite Hspm.
    refine (conj HMR1 (conj HWF (conj Hbd (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))));
      [rewrite G1; vm_compute; reflexivity | rewrite Zminus_mod, Hsp16; reflexivity | lia | lia | | | | ].
    * intros x Hx. lia.
    * rewrite (RL1 4%bv (SOff 4 0)) by (vm_compute; reflexivity). rewrite denot_off0, EA1 by lia. unfold E0. rewrite s_ew_r by lia. exact Htp.
    * intros x Hx. apply Hscr1. unfold scratch_k. right. exact Hx.
    * intros Hf. congruence.
  + intros i v Hn Hi. destruct i as [|[|[|i]]]; cbn [nth_error] in Hn; try (destruct i; discriminate); injection Hn as <-.
    * replace (Z_to_bv 5 (10 + Z.of_nat 0)) with (10%bv : reg) by (apply bv_eq; reflexivity).
      rewrite (RL1 10%bv (SOff 10 0)) by (vm_compute; reflexivity). rewrite denot_off0, EA1 by lia. exact W10.
    * replace (Z_to_bv 5 (10 + Z.of_nat 1)) with (11%bv : reg) by (apply bv_eq; reflexivity).
      rewrite (RL1 11%bv (SOff 11 0)) by (vm_compute; reflexivity). rewrite denot_off0, EA1 by lia. exact W11.
    * replace (Z_to_bv 5 (10 + Z.of_nat 2)) with (12%bv : reg) by (apply bv_eq; reflexivity).
      rewrite (RL1 12%bv (SLit 424)) by (vm_compute; reflexivity). reflexivity.
  + unfold wcells, ncells, rcells. cbn [h_mem h_L h_A].
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Hdisj|].
    split; [intros i Hi; apply HW1; unfold W; lia|]. split; [exact Nd|].
    intros i Hi. rewrite (SRC1 i Hi). exact (Rs i Hi).
  + intros x Hx. unfold scratch_k. rewrite Hspm. intros [Hs|Hs]; [lia|]. exact (proj2 (NSW x Hx) Hs).
  + intros x Hx. unfold scratch_k in Hx |- *. rewrite Hspm in Hx. change (s_regs s0) with regs. fold sp. lia.
  + intros L2 A2 regs2 mem2 md2 h' HMR2 OL OA Omd Om Hrt.
    destruct Hrt as ((SL & SA & Smd & Smem) & Wz & Cp). cbn [h_L h_A h_md h_mem] in SL, SA, Smd, Smem, Cp.
    unfold wcells in Wz.
    assert (NS1 : forall x, 0 <= x < 2 ^ 64 -> ~ (errno_addr B <= x < errno_addr B + 4) -> ~ scratch_k B 0 (ms_regs ms1) x)
      by (intros x Hx He; unfold scratch_k; rewrite Hspm; lia).
    assert (T : forall x, 0 <= x < 2 ^ 64 -> ~ (errno_addr B <= x < errno_addr B + 4) -> ~ (d <= x < d + 424) ->
      mbyte zsegs mem2 x = mbyte zsegs (ms_mem ms1) x /\ (writable_at zsegs (ms_mem ms1) x <-> writable_at zsegs mem2 x)).
    { intros x Hx He Hc. destruct (Om x Hx (NS1 x Hx He)) as [O1 O2]. destruct (Smem x Hx Hc) as [S3 S4]. split; [congruence|]. rewrite S4. exact O2. }
    exists (fun _ => Z_to_bv 64 0). split; [|split; [|split]].
    * intros x Hx Hn Hw' Hex. split; [exact Hex|]. apply Smem; [exact Hx|]. intros Hc. apply Hw'. unfold W. lia.
    * intros x Hx Hn. assert (Hr : 0 <= x < 2 ^ 64) by (apply Wrange; exact Hx).
      destruct (zdec_f d x (d + 424)) as [Hi|Hi]; [replace x with (d + (x - d)) by lia; apply Wz; lia|].
      apply (proj1 (proj2 (Smem x Hr Hi))). destruct Hx as [Hx|Hx]; [exact (Hscr1 x Hx) | exact (HW1 x Hx)].
    * set (E2 := env_post E1 MV_K1 regs2 (fun _ => Z_to_bv 64 0)).
      assert (EA2 : forall n, (n < 210)%nat -> ew E2 n = ew E1 n) by exact (proj1 (env_post_agree E1 MV_K1 regs2 _)).
      assert (CB : combine (map skel (ss_mem (bss Mv1))) mv_cs1 = [((Some 2%nat, -32, 0, -32, 0), ([], []));
          ((Some 10%nat, 0, 424, 0, 424), ([(0, 424)], mv_copy)); ((Some 11%nat, 0, 424, 0, 424), ([], []))])
        by (vm_compute; reflexivity).
      assert (CS : forall r dr ad, In (r, (dr, ad)) (combine (ss_mem (bss Mv1)) mv_cs1) ->
        In ((r_base r, r_lo r, r_hi r, r_wlo r, r_whi r), (dr, ad)) (combine (map skel (ss_mem (bss Mv1))) mv_cs1))
        by (intros r dr ad H; exact (in_combine_skel_n _ _ r _ H)).
      assert (Bx2 : base_val E1 (Some 2%nat) = sp) by (cbn [base_val]; rewrite EA1 by lia; exact B2).
      assert (Bxd : base_val E1 (Some 10%nat) = d) by (cbn [base_val]; rewrite EA1 by lia; exact B10).
      assert (Bxs : base_val E1 (Some 11%nat) = s) by (cbn [base_val]; rewrite EA1 by lia; exact B11).
      unfold reentry_obl. split; [|split; [|split; [|split; [|split; [|split]]]]].
      -- intros r dr ad Hin o Ho Hd. pose proof (CS r dr ad Hin) as Hq. rewrite CB in Hq. cbn in Hq.
         destruct Hq as [Hq|[Hq|[Hq|[]]]]; injection Hq as Hb Hlo Hhi _ _ <- <-; rewrite <- Hb in *; rewrite <- Hlo, <- Hhi in Ho;
           rewrite ?Bx2, ?Bxd, ?Bxs.
         ++ apply T; destruct ERRNO_LOW; lia.
         ++ cbn in Hd. assert (Hx : (0 <=? o) && (o <? 424) = true) by (apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
            rewrite Hx in Hd. discriminate.
         ++ apply T; [lia | exact (proj2 (NSW (s + o) ltac:(lia))) | lia].
      -- intros r dr ad Hin o Ho Hd. pose proof (CS r dr ad Hin) as Hq. rewrite CB in Hq. cbn in Hq.
         destruct Hq as [Hq|[Hq|[Hq|[]]]]; injection Hq as Hb _ _ Hwl Hwh <- <-; try discriminate Hd.
         rewrite <- Hb, <- Hwl, <- Hwh in *. rewrite Bxd.
         apply (proj1 (proj2 (Om (d + o) ltac:(lia) (NS1 (d + o) ltac:(lia) (proj2 (NSW (d + o) ltac:(lia))))))). apply Wz. lia.
      -- intros r dr ad Hin. pose proof (CS r dr ad Hin) as Hq. rewrite CB in Hq. cbn in Hq.
         destruct Hq as [Hq|[Hq|[Hq|[]]]]; injection Hq as Hb _ _ _ _ <- <-; try exact (Forall_nil _).
         rewrite <- Hb. rewrite Bxd. apply (CK E2 mem2 d).
         ++ unfold E2. rewrite EA2 by lia. apply EA1. lia.
         ++ exact ED1.
         ++ intros i Hi. rewrite <- (proj1 (Om (d + i) ltac:(lia) (NS1 (d + i) ltac:(lia) (proj2 (NSW (d + i) ltac:(lia)))))).
            rewrite (Cp i Hi). exact (SRC1 i Hi).
      -- constructor.
      -- exact I.
      -- intros r y _ [].
      -- exact I.
    * intros ms2 HFI2. subst L2 A2 md2. rewrite SL, SA, Smd in HFI2. rewrite Smd.
      set (E2 := env_post E1 MV_K1 regs2 (fun _ => Z_to_bv 64 0)) in *.
      assert (EA2 : forall n, (n < 210)%nat -> ew E2 n = ew E0 n)
        by (intros n Hn; unfold E2; rewrite (proj1 (env_post_agree E1 MV_K1 regs2 _) n ltac:(unfold MV_K1; lia)); apply EA1; exact Hn).
      assert (ED2 : ed E2 = ed E0) by exact ED1.
      rewrite <- Pv2_eq in HFI2.
      pose proof HFI2 as (_ & _ & HMR2' & _).
      (* ===== segment 2: to the memset call ===== *)
      apply (FI_seg API AX ztbl OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl_ok s0 E0 210 512 W Ex Wdec Wrange L A md E2 Pv2 ms2 Mv2 100 [MV_MSET] 4 _ HFI2 (mv2_eq zsegs)
        ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; lia) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
      -- intros a Ha. apply WINS. exact (WIN E2 Pv2 a EA2 ltac:(vm_compute; reflexivity) Ha).
      -- intros a Ha. apply (WINO (ms_mem ms2) HMR2'). exact (WIN E2 Pv2 a EA2 ltac:(vm_compute; reflexivity) Ha).
      -- exact Hh0.
      -- exact Hlz.
      -- intros E3 ms3 HFI3 HA3.
         assert (EA3 : forall n, (n < 210)%nat -> ew E3 n = ew E0 n)
           by (intros n Hn; rewrite (proj1 HA3 n ltac:(vm_compute; lia)); apply EA2; exact Hn).
         assert (ED3 : ed E3 = ed E0) by (rewrite (proj2 HA3); exact ED2).
         pose proof HFI3 as (HS3 & _ & HMR3 & Hout3 & Hscr3 & HW3 & Hfrm3 & Hfr3).
         pose proof HS3 as ((HF3 & _) & _). pose proof (st_okF_regs_ok zsegs E3 _ ms3 HF3) as R3.
         assert (RL3 : forall (r : reg) v, sr_get (ss_regs (bss Mv2)) r = v -> getr (ms_regs ms3) r = sv_denot E3 v) by (intros r v Hv; rewrite (R3 r); f_equal; exact Hv).
         assert (G1' : getr (ms_regs ms3) 1%bv = Z_to_bv 64 MV_R2) by (rewrite (RL3 1%bv (SLit MV_R2)) by (vm_compute; reflexivity); reflexivity).
         assert (G2' : getr (ms_regs ms3) 2%bv = Z_to_bv 64 (sp - 32)).
         { rewrite (RL3 2%bv (SOff 2 (-32))) by (vm_compute; reflexivity). cbn [sv_denot]. rewrite EA3 by lia.
           change (bv_unsigned (ew E0 2)) with (base_val E0 (Some 2%nat)). rewrite B2. reflexivity. }
         assert (Hspm3 : spZ (ms_regs ms3) = sp - 32) by (unfold spZ; rewrite G2'; apply U64f; lia).
         (* ===== the memset call ===== *)
         apply (FI_call API s0 E0 210 512 W Ex Wrange (S_memset0n 0) MEMSET (s, 424) L A md E3 Mv2 ms3 MV_R2 MV_K2 mv_cs2 [] [] _ (memset0n_holds API AX));
           cbn [sc_stk sc_a sc_pre sc_fp sc_ret sc_exit S_memset0n].
         ++ intros ? ? ? [].
         ++ exact HFI3.
         ++ vm_compute. reflexivity.
         ++ vm_compute. reflexivity.
         ++ vm_compute. reflexivity.
         ++ unfold MV_K2. lia.
         ++ vm_compute. reflexivity.
         ++ vm_compute. reflexivity.
         ++ exact G1'.
         ++ unfold call_pre_k. rewrite Hspm3.
            refine (conj HMR3 (conj HWF (conj Hbd (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))));
              [rewrite G1'; vm_compute; reflexivity | rewrite Zminus_mod, Hsp16; reflexivity | lia | lia | | | | ].
            ** intros x Hx. lia.
            ** rewrite (RL3 4%bv (SOff 4 0)) by (vm_compute; reflexivity). rewrite denot_off0, EA3 by lia. unfold E0. rewrite s_ew_r by lia. exact Htp.
            ** intros x Hx. apply Hscr3. unfold scratch_k. right. exact Hx.
            ** intros Hf. congruence.
         ++ intros i v Hn Hi. destruct i as [|[|[|i]]]; cbn [nth_error] in Hn; try (destruct i; discriminate); injection Hn as <-.
            ** replace (Z_to_bv 5 (10 + Z.of_nat 0)) with (10%bv : reg) by (apply bv_eq; reflexivity).
               rewrite (RL3 10%bv (SOff 11 0)) by (vm_compute; reflexivity). rewrite denot_off0, EA3 by lia. exact W11.
            ** replace (Z_to_bv 5 (10 + Z.of_nat 1)) with (11%bv : reg) by (apply bv_eq; reflexivity).
               rewrite (RL3 11%bv (SLit 0)) by (vm_compute; reflexivity). reflexivity.
            ** replace (Z_to_bv 5 (10 + Z.of_nat 2)) with (12%bv : reg) by (apply bv_eq; reflexivity).
               rewrite (RL3 12%bv (SLit 424)) by (vm_compute; reflexivity). reflexivity.
         ++ unfold wcells, ncells. cbn [h_mem h_L h_A].
            split; [lia|]. split; [lia|]. split; [lia|]. split; [intros i Hi; apply HW3; unfold W; lia | exact Ns].
         ++ intros x Hx. unfold scratch_k. rewrite Hspm3. intros [Hs|Hs]; [lia|]. exact (proj2 (NSW x ltac:(lia)) Hs).
         ++ intros x Hx. unfold scratch_k in Hx |- *. rewrite Hspm3 in Hx. change (s_regs s0) with regs. fold sp. lia.
         ++ intros L4 A4 regs4 mem4 md4 h4' HMR4 OL OA Omd Om4 Hrt.
            destruct Hrt as ((SL4 & SA4 & Smd4 & Smem4) & Hz & Wz4). cbn [h_L h_A h_md h_mem] in SL4, SA4, Smd4, Smem4.
            unfold wcells in Wz4. unfold hzero, bytes_zero in Hz.
            assert (NS3 : forall x, 0 <= x < 2 ^ 64 -> ~ (errno_addr B <= x < errno_addr B + 4) -> ~ scratch_k B 0 (ms_regs ms3) x)
              by (intros x Hx He; unfold scratch_k; rewrite Hspm3; lia).
            assert (T3 : forall x, 0 <= x < 2 ^ 64 -> ~ (errno_addr B <= x < errno_addr B + 4) -> ~ (s <= x < s + 424) ->
              mbyte zsegs mem4 x = mbyte zsegs (ms_mem ms3) x /\ (writable_at zsegs (ms_mem ms3) x <-> writable_at zsegs mem4 x)).
            { intros x Hx He Hc. destruct (Om4 x Hx (NS3 x Hx He)) as [O1 O2]. destruct (Smem4 x Hx Hc) as [S3 S4]. split; [congruence|]. rewrite S4. exact O2. }
            exists (fun _ => Z_to_bv 64 0). split; [|split; [|split]].
            ** intros x Hx Hn Hw' Hex. split; [exact Hex|]. apply Smem4; [exact Hx|]. intros Hc. apply Hw'. unfold W. lia.
            ** intros x Hx Hn. assert (Hr : 0 <= x < 2 ^ 64) by (apply Wrange; exact Hx).
               destruct (zdec_f s x (s + 424)) as [Hi|Hi]; [replace x with (s + (x - s)) by lia; apply Wz4; lia|].
               apply (proj1 (proj2 (Smem4 x Hr Hi))). destruct Hx as [Hx|Hx]; [exact (Hscr3 x Hx) | exact (HW3 x Hx)].
            ** assert (CB : combine (map skel (ss_mem (bss Mv2))) mv_cs2 = [((Some 2%nat, -32, 0, -32, 0), ([], []));
                   ((Some 10%nat, 0, 424, 0, 424), ([], [])); ((Some 11%nat, 0, 424, 0, 424), ([(0, 424)], [mkChunk 0 (CZero 424)]))])
                 by (vm_compute; reflexivity).
               assert (CS : forall r dr ad, In (r, (dr, ad)) (combine (ss_mem (bss Mv2)) mv_cs2) ->
                 In ((r_base r, r_lo r, r_hi r, r_wlo r, r_whi r), (dr, ad)) (combine (map skel (ss_mem (bss Mv2))) mv_cs2))
                 by (intros r dr ad H; exact (in_combine_skel_n _ _ r _ H)).
               assert (Bx2 : base_val E3 (Some 2%nat) = sp) by (cbn [base_val]; rewrite EA3 by lia; exact B2).
               assert (Bxd : base_val E3 (Some 10%nat) = d) by (cbn [base_val]; rewrite EA3 by lia; exact B10).
               assert (Bxs : base_val E3 (Some 11%nat) = s) by (cbn [base_val]; rewrite EA3 by lia; exact B11).
               unfold reentry_obl. split; [|split; [|split; [|split; [|split; [|split]]]]].
               --- intros r dr ad Hin o Ho Hd. pose proof (CS r dr ad Hin) as Hq. rewrite CB in Hq. cbn in Hq.
                   destruct Hq as [Hq|[Hq|[Hq|[]]]]; injection Hq as Hb Hlo Hhi _ _ <- <-; rewrite <- Hb in *; rewrite <- Hlo, <- Hhi in Ho;
                     rewrite ?Bx2, ?Bxd, ?Bxs.
                   +++ apply T3; destruct ERRNO_LOW; lia.
                   +++ apply T3; [lia | exact (proj2 (NSW (d + o) ltac:(lia))) | lia].
                   +++ cbn in Hd. assert (Hx : (0 <=? o) && (o <? 424) = true) by (apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
                       rewrite Hx in Hd. discriminate.
               --- intros r dr ad Hin o Ho Hd. pose proof (CS r dr ad Hin) as Hq. rewrite CB in Hq. cbn in Hq.
                   destruct Hq as [Hq|[Hq|[Hq|[]]]]; injection Hq as Hb _ _ Hwl Hwh <- <-; try discriminate Hd.
                   rewrite <- Hb, <- Hwl, <- Hwh in *. rewrite Bxs.
                   apply (proj1 (proj2 (Om4 (s + o) ltac:(lia) (NS3 (s + o) ltac:(lia) (proj2 (NSW (s + o) ltac:(lia))))))). apply Wz4. lia.
               --- intros r dr ad Hin. pose proof (CS r dr ad Hin) as Hq. rewrite CB in Hq. cbn in Hq.
                   destruct Hq as [Hq|[Hq|[Hq|[]]]]; injection Hq as Hb _ _ _ _ <- <-; try exact (Forall_nil _).
                   rewrite <- Hb. rewrite Bxs. constructor; [|constructor]. intros i Hi. cbn in Hi. exists (Z_to_bv 8 0). split; [reflexivity|].
                   cbn [c_off]. rewrite Z.add_0_r. rewrite <- (proj1 (Om4 (s + i) ltac:(lia) (NS3 (s + i) ltac:(lia) (proj2 (NSW (s + i) ltac:(lia)))))).
                   exact (Hz i Hi).
               --- constructor.
               --- exact I.
               --- intros r y _ [].
               --- exact I.
            ** intros ms4 HFI4. subst L4 A4 md4. rewrite SL4, SA4, Smd4 in HFI4. rewrite Smd4.
               set (E4 := env_post E3 MV_K2 regs4 (fun _ => Z_to_bv 64 0)) in *.
               assert (EA4 : forall n, (n < 210)%nat -> ew E4 n = ew E0 n)
                 by (intros n Hn; unfold E4; rewrite (proj1 (env_post_agree E3 MV_K2 regs4 _) n ltac:(unfold MV_K2; lia)); apply EA3; exact Hn).
               assert (ED4 : ed E4 = ed E0) by exact ED3.
               rewrite <- Pv3_eq in HFI4.
               pose proof HFI4 as (_ & _ & HMR4' & _).
               (* ===== segment 3: the defaults and the epilogue ===== *)
               apply (FI_seg API AX ztbl OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl_ok s0 E0 210 512 W Ex Wdec Wrange L A md E4 Pv3 ms4 Mv3 100 [MV_RET] 4 _ HFI4 (mv3_eq zsegs)
                 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; lia) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
               --- intros a Ha. apply WINS. exact (WIN E4 Pv3 a EA4 ltac:(vm_compute; reflexivity) Ha).
               --- intros a Ha. apply (WINO (ms_mem ms4) HMR4'). exact (WIN E4 Pv3 a EA4 ltac:(vm_compute; reflexivity) Ha).
               --- exact Hh0.
               --- exact Hlz.
               --- intros E5 ms5 HFI5 HA5.
                   assert (EA5 : forall n, (n < 210)%nat -> ew E5 n = ew E0 n)
                     by (intros n Hn; rewrite (proj1 HA5 n ltac:(vm_compute; lia)); apply EA4; exact Hn).
                   assert (ED5 : ed E5 = ed E0) by (rewrite (proj2 HA5); exact ED4).
                   apply (FI_ret API ztbl OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl_ok s0 E0 210 512 W Ex L A md E5 Mv3 ms5 _ HFI5 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
                   +++ replace (sr_get (ss_regs (bss Mv3)) 1%bv) with (SOff 1 0) by (vm_compute; reflexivity).
                       rewrite denot_off0, EA5 by lia. unfold E0. rewrite s_ew_r by lia. reflexivity.
                   +++ exact Hret.
                   +++ intros r Hr. unfold callee_saved in Hr.
                       assert (Hn : exists n : nat, r = Z.of_nat n /\ (n < 32)%nat) by (exists (Z.to_nat r); lia).
                       destruct Hn as (n & -> & Hn).
                       assert (Hv : sr_get (ss_regs (bss Mv3)) (Z_to_bv 5 (Z.of_nat n)) = SOff n 0).
                       { assert (Hc : n = 2%nat \/ n = 3%nat \/ n = 4%nat \/ n = 8%nat \/ n = 9%nat \/ (18 <= n <= 27)%nat) by lia.
                         destruct Hc as [->|[->|[->|[->|[->|Hc]]]]]; try (vm_compute; reflexivity).
                         do 18 (destruct n as [|n]; [lia|]). do 10 (destruct n as [|n]; [vm_compute; reflexivity|]). lia. }
                       rewrite Hv, denot_off0, EA5 by lia. unfold E0. apply s_ew_r. exact Hn.
                   +++ exact Hh0.
                   +++ exact Hlz.
                   +++ intros s' SL' SA' Smd' Smem' Sregs' Hstd Hscr' HW' Hout'.
                       pose proof HFI5 as (HS5 & _).
                       pose proof HS5 as ((HF5 & _) & _). pose proof HF5 as (_ & _ & _ & _ & _ & _ & _ & HM5 & _).
                       set (memF := ms_mem ms5) in *.
                       assert (Bd5 : base_val E5 (Some 10%nat) = d) by (cbn [base_val]; rewrite EA5 by lia; exact B10).
                       assert (Bs5 : base_val E5 (Some 11%nat) = s) by (cbn [base_val]; rewrite EA5 by lia; exact B11).
                       set (rd := nth 1 (ss_mem (bss Mv3)) mv_dst). set (rs := nth 2 (ss_mem (bss Mv3)) mv_src).
                       assert (Hrd : In rd (ss_mem (bss Mv3))) by (apply nth_In; vm_compute; lia).
                       assert (Hrs : In rs (ss_mem (bss Mv3))) by (apply nth_In; vm_compute; lia).
                       assert (Prd : r_base rd = Some 10%nat /\ r_chunks rd =
                         [mkChunk 96 (CVal 8 (SOff 10 0)); mkChunk 0 (CData 0 0 96); mkChunk 104 (CData 0 104 320)]) by (vm_compute; split; reflexivity).
                       assert (Prs : r_base rs = Some 11%nat /\ r_chunks rs =
                         [mkChunk 416 (CVal 4 (SLit 0)); mkChunk 408 (CVal 8 (SLit 0)); mkChunk 296 (CVal 4 (SLit 0));
                          mkChunk 288 (CVal 8 (SLit 8589934594)); mkChunk 280 (CVal 8 (SLit 8589934592)); mkChunk 276 (CVal 4 (SLit 0));
                          mkChunk 152 (CVal 8 (SLit 4294967296)); mkChunk 144 (CVal 8 (SLit 9223372036854775808));
                          mkChunk 136 (CVal 8 (SLit 9223372036854775808)); mkChunk 304 (CVal 8 (SLit 9223372036854775808));
                          mkChunk 128 (CVal 4 (SLit 1)); mkChunk 124 (CVal 4 (SLit 0)); mkChunk 116 (CVal 4 (SLit 18446744073709551615));
                          mkChunk 96 (CVal 8 (SOff 11 0)); mkChunk 0 (CZero 96); mkChunk 104 (CZero 12); mkChunk 120 (CZero 4);
                          mkChunk 132 (CZero 4); mkChunk 160 (CZero 116); mkChunk 300 (CZero 4); mkChunk 312 (CZero 96); mkChunk 420 (CZero 4)])
                         by (vm_compute; split; reflexivity).
                       destruct (mem_ok_region zsegs E5 memF _ rd HM5 Hrd) as (_ & _ & _ & Hcd).
                       destruct (mem_ok_region zsegs E5 memF _ rs HM5 Hrs) as (_ & _ & _ & Hcs).
                       destruct Prd as (Pb & Pc). rewrite Pb, Pc, Bd5 in Hcd. destruct Prs as (Pb' & Pc'). rewrite Pb', Pc', Bs5 in Hcs.
                       pose proof (Forall_inv Hcd) as D1. pose proof (Forall_inv (Forall_inv_tail Hcd)) as D2. pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail Hcd))) as D3.
                       set (eA := errno_addr B).
                       set (hF := HS L A (mmerge (sp - 512) sp mem (mmerge eA (eA + 4) mem memF)) md).
                       assert (HPS : forall y, W y -> mmerge (sp - 512) sp mem (mmerge eA (eA + 4) mem memF) (Z_to_bv 64 y) = memF (Z_to_bv 64 y)).
                       { intros y Hy. assert (Hy' : 0 <= y < 2 ^ 64) by (unfold W in Hy; lia).
                         rewrite mmerge_out by (rewrite U64f by exact Hy'; exact (proj1 (NSW y Hy))).
                         apply mmerge_out. rewrite U64f by exact Hy'. exact (proj2 (NSW y Hy)). }
                       assert (HPB : forall y, W y -> mbyte zsegs (h_mem hF) y = mbyte zsegs memF y)
                         by (intros y Hy; unfold mbyte; cbn [h_mem hF]; rewrite HPS by exact Hy; reflexivity).
                       exists s'. left. split; [reflexivity|].
                       split; [exact Hstd|]. split; [exact Hscr'|].
                       exists hF. split.
                       *** split; [rewrite SL'; reflexivity|]. split; [rewrite SA'; reflexivity|]. split; [rewrite Smd'; reflexivity|].
                           intros a Ha Hn. unfold scratch_k in Hn. cbn [s_regs s0 sc_stk S_mvref] in Hn. unfold MV_STK in Hn. fold sp in Hn.
                           assert (Q : mmerge (sp - 512) sp mem (mmerge eA (eA + 4) mem memF) (Z_to_bv 64 a) = memF (Z_to_bv 64 a)).
                           { rewrite mmerge_out by (rewrite U64f by exact Ha; lia). apply mmerge_out. rewrite U64f by exact Ha. unfold eA. lia. }
                           rewrite Smem'. destruct (mb_eq' memF _ a Q) as [Q1 Q2]. cbn [h_mem hF]. split; [exact Q1 | tauto].
                       *** cbn [sc_ret S_mvref]. split; [|split; [|split; [|split; [|split]]]].
                           ---- split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. cbn [h_mem hF hs s0 s_mem].
                                intros a Ha Hn. destruct (zdec_f (sp - 512) a sp) as [Wq|Wq].
                                { apply mb_eq'. apply mmerge_in. rewrite U64f by exact Ha. exact Wq. }
                                destruct (zdec_f eA a (eA + 4)) as [Er|Er].
                                { apply mb_eq'. rewrite mmerge_out by (rewrite U64f by exact Ha; exact Wq). apply mmerge_in. rewrite U64f by exact Ha. exact Er. }
                                assert (Q : mmerge (sp - 512) sp mem (mmerge eA (eA + 4) mem memF) (Z_to_bv 64 a) = memF (Z_to_bv 64 a)).
                                { rewrite mmerge_out by (rewrite U64f by exact Ha; exact Wq). apply mmerge_out. rewrite U64f by exact Ha. exact Er. }
                                destruct (mb_eq' memF _ _ Q) as [Q1 Q2].
                                destruct (Hout' a Ha ltac:(unfold scratch_k; change (s_regs s0) with regs; fold sp; unfold eA in Er; lia) Hn ltac:(unfold Ex; tauto)) as [Q3 Q4].
                                rewrite Smem' in Q3, Q4. cbn [s_mem s0] in Q3, Q4. split; [congruence|]. rewrite Q4. exact Q2.
                           ---- intros i Hi. unfold writable_at, wview. cbn [h_mem hF]. rewrite HPS by (unfold W; lia).
                                pose proof (HW' (d + i) ltac:(unfold W; lia)) as Hw'. rewrite Smem' in Hw'. exact Hw'.
                           ---- intros i Hi. unfold writable_at, wview. cbn [h_mem hF]. rewrite HPS by (unfold W; lia).
                                pose proof (HW' (s + i) ltac:(unfold W; lia)) as Hw'. rewrite Smem' in Hw'. exact Hw'.
                           ---- intros i Hi Hn. rewrite HPB by (unfold W; lia). cbn [h_mem hs s0 s_mem].
                                destruct (Z_lt_ge_dec i 96) as [L1|L1].
                                ++++ exact (BD E5 memF d 0 96 ED5 ltac:(lia) ltac:(lia) D2 i ltac:(lia)).
                                ++++ replace i with (104 + (i - 104)) by lia. exact (BD E5 memF d 104 320 ED5 ltac:(lia) ltac:(lia) D3 (i - 104) ltac:(lia)).
                           ---- pose proof (chunk_fld8 E5 memF d 96 (SOff 10 0) d ltac:(lia) ltac:(rewrite denot_off0, EA5 by lia; exact W10) D1) as F.
                                intros k Hk. unfold h8, fld8 in *. cbn [h_mem]. fold (mbyte zsegs (h_mem hF) (d + 96 + Z.of_nat k)).
                                rewrite HPB by (unfold W; lia). exact (F k Hk).
                           ---- intros E. eapply (chunks_conv E5 E memF (h_mem hF) s); [|exact Hcs].
                                assert (EW11 : ew E5 11 = Z_to_bv 64 s) by (rewrite EA5 by lia; exact W11).
                                unfold mv_def.
                                repeat (constructor; [split; [reflexivity|]; split; [reflexivity|]; split;
                                  [intros i Hi; first [reflexivity | (cbn [cbyte c_val]; rewrite denot_off0, EW11; reflexivity)]
                                  | intros i Hi; cbn in Hi; apply HPB; unfold W; cbn [c_off]; lia] |]).
                                constructor.
Qed.
End c.
End NativeWorldImage.
Print Assumptions mvref_holds.
