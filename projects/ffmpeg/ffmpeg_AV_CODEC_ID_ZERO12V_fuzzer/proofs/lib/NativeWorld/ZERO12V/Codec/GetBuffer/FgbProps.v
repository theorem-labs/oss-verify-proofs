(* SPDX-License-Identifier: MIT *)
(** ff_decode_frame_props(avctx, frame) for the Y216 harness case, as ff_get_buffer calls it (the frame at
    get_frame_defaults except width / height, which ff_get_buffer has just set): [S_frame_props_c], stack 256, by one
    engine run with its callees in the code table (side_data_map twice over the empty coded side data,
    ff_decode_frame_props_from_pkt, fill_frame_props, av_image_check_sar).  Two leaves, on the packet's DISCARD bit.
    The post gives what both the ENOMEM exit and the success path need: return 0; only [fp_cells] of the frame change
    (in particular +104..+112, width / height, do not); the exact values written: format := avctx pix_fmt,
    SAR := avctx's (2^32 = {0, 1}, a class condition), pts / duration := last_pkt_props', flags := pkt flags & DISCARD,
    colour fields and alpha mode := avctx's.
    Class conditions in the precondition: avctx flags (+64) = 0 (the fuzzer never sets them), no coded / decoded side
    data, the last packet without side data, SAR {0, 1}; the four objects lie above the image and apart. *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import FnBaseH.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import MRUser FnInv FnRet CallSiteK CallKit.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbArith Gb2Spec Gb2Eng Gb2SpecN.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import FfgbRo FfgbSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import ImgRo.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FfgbSpec ZdenW.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FgbE FgbEinval GbDflt FgbCsNeg FgbUnref.
Import ListNotations.
Open Scope Z_scope.

(* ---------- literal chunk lists: one covers another ---------- *)
Definition cover_ok (L1 L2 : list chunk) : bool :=
  forallb (fun ch => lit_chunk ch && forallb (fun k => let i := c_off ch + Z.of_nat k in
      match find (fun ch' => covers ch' i) L1 with
      | Some ch' => lit_chunk ch' && Z.eqb (lit_val ch' (i - c_off ch')) (lit_val ch (Z.of_nat k))
      | None => false end) (seq 0 (Z.to_nat (c_len ch)))) L2.

Definition FP0 : Z := FFGB_FRAME_PROPS.
Definition fp_fns : list (Z * nat) :=
  [(FP0, 122%nat); (FP_FROM_PKT, 59%nat); (FP_SD_MAP, 277%nat); (FP0 + 488, 92%nat); (FP_CHECK_SAR, 32%nat);
   (FP_SD_GET, 10%nat); (FP_PKT_SD_GET, 18%nat)].
Definition fptbl : ctable := Eval vm_compute in build_tables fp_fns.
Definition FP_RO : list (Z * Z) := FFGB_RO ++ [(SD_GLOBAL_MAP, 104)].
Definition ro_regs : list YP09.region :=
  map (fun an => YP09.mkRegion None (fst an) (fst an + snd an) (fst an) (fst an) [mkChunk (fst an) (CImg (snd an))]) FP_RO.
Definition pstk : YP09.region := YP09.mkRegion (Some 2%nat) (-256) 0 (-256) 0 [].
Definition pctx_chunks : list chunk :=
  [mkChunk 12 (CVal 4 (SLit 0)); mkChunk 16 (CVal 8 (SLit FFGB_DECODER)); mkChunk 40 (CVal 8 (SOff 200 0));
   mkChunk 776 (CVal 8 (SOff 205 0)); mkChunk 784 (CVal 4 (SLit 0)); mkChunk 64 (CVal 4 (SLit 0));
   mkChunk 128 (CVal 8 (SLit (2 ^ 32))); mkChunk 136 (CVal 4 (SOff 207 0)); mkChunk 144 (CVal 4 (SOff 210 0));
   mkChunk 148 (CVal 4 (SOff 211 0)); mkChunk 152 (CVal 4 (SOff 212 0)); mkChunk 156 (CVal 4 (SOff 213 0));
   mkChunk 160 (CVal 4 (SOff 214 0)); mkChunk 860 (CVal 4 (SOff 215 0)); mkChunk 856 (CVal 4 (SLit 0))].
Definition pctx : YP09.region := YP09.mkRegion (Some 10%nat) 0 880 0 0 pctx_chunks.
Definition pint : YP09.region := YP09.mkRegion (Some 200%nat) 56 64 56 56 [mkChunk 56 (CVal 8 (SOff 201 0))].
Definition ppkt : YP09.region := YP09.mkRegion (Some 201%nat) 0 104 0 0
  [mkChunk 8 (CVal 8 (SOff 202 0)); mkChunk 40 (CVal 4 (SOff 204 0)); mkChunk 56 (CVal 4 (SLit 0)); mkChunk 64 (CVal 8 (SOff 203 0))].
Definition F0lit : list chunk := [mkChunk 0 (CZero 96); mkChunk 112 (CZero 4)].
Definition F0 : YP09.region := YP09.mkRegion (Some 11%nat) 0 116 0 0
  (F0lit ++ [mkChunk 96 (CVal 8 (SOff 11 0)); mkChunk 104 (CVal 4 (SOff 208 0)); mkChunk 108 (CVal 4 (SOff 209 0))]).
Definition F1c : list chunk := [mkChunk 116 (CVal 4 (SLit (2 ^ 32 - 1)))].
Definition F3c : list chunk := [mkChunk 124 (CVal 8 (SLit (2 ^ 32))); mkChunk 132 (CZero 4); mkChunk 136 (CVal 8 (SLit (2 ^ 63)))].
Definition F5c : list chunk := [mkChunk 276 (CZero 8); mkChunk 284 (CVal 4 (SLit 2)); mkChunk 288 (CVal 4 (SLit 2)); mkChunk 292 (CVal 4 (SLit 2)); mkChunk 296 (CZero 4)].
Definition F7c : list chunk := [mkChunk 408 (CZero 12)].
Definition F1 : YP09.region := YP09.mkRegion (Some 11%nat) 116 120 116 120 F1c.
Definition F3 : YP09.region := YP09.mkRegion (Some 11%nat) 124 144 124 144 F3c.
Definition F5 : YP09.region := YP09.mkRegion (Some 11%nat) 276 300 276 300 F5c.
Definition F7 : YP09.region := YP09.mkRegion (Some 11%nat) 408 420 408 420 F7c.
Definition p_atoms : list (nat * afact) :=
  [(10%nat, mkAF 4096 (2^47) 0); (11%nat, mkAF 4096 (2^47) 0); (204%nat, mkAF 0 (2^32-1) 0); (208%nat, mkAF 1 16384 0);
   (209%nat, mkAF 1 16384 0); (207%nat, mkAF 0 (2^31-1) 0); (210%nat, mkAF 0 (2^31-1) 0); (211%nat, mkAF 0 (2^31-1) 0);
   (212%nat, mkAF 0 (2^31-1) 0); (213%nat, mkAF 0 (2^31-1) 0); (214%nat, mkAF 0 (2^31-1) 0); (215%nat, mkAF 0 (2^31-1) 0)].
Definition p_mem : list YP09.region := [pstk; pctx; pint; ppkt; F0; F1; F3; F5; F7] ++ ro_regs.
Definition p_inv : bx := BX (SX (mkSST FP0 fu_rl frs p_mem None (mkFacts p_atoms [] [])) (XS [] [])) [] [] [] 240.
Definition pls : list bx := Eval vm_compute in match exploreB Plain.M.loaded_segments fptbl 3000 [FP_RET] 8 p_inv with Some l => l | None => [] end.
Definition P0 : bx := nth 0 pls p_inv.
Definition P1 : bx := nth 1 pls p_inv.
(* the frame chunks fdef_chunks with width / height cut out: what ff_get_buffer leaves before this call *)
Definition fdef_wh : list chunk := filter (fun ch => negb (Z.eqb (c_off ch) 104)) fdef_chunks ++ [mkChunk 112 (CZero 4)].
Lemma fwh_cover : cover_ok fdef_wh (F0lit ++ F1c ++ F3c ++ F5c ++ F7c) = true. Proof. vm_compute. reflexivity. Qed.
Lemma fdef_wh_lit : forallb lit_chunk fdef_wh = true. Proof. vm_compute. reflexivity. Qed.
Definition lit_fld_ok (L : list chunk) (off n v : Z) : bool :=
  forallb (fun k => match find (fun ch => covers ch (off + Z.of_nat k)) L with
    | Some ch => lit_chunk ch && Z.eqb (lit_val ch (off + Z.of_nat k - c_off ch)) (le_byte v (Z.to_nat n) k)
    | None => false end) (seq 0 (Z.to_nat n)).
Definition pkeep : list nat := [2; 3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%nat.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation ztbl := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Lemma cover_chunks : forall E E' m b L1 L2, cover_ok L1 L2 = true -> Forall (chunk_ok zsegs E m b) L1 ->
  Forall (chunk_ok zsegs E' m b) L2.
Proof.
intros E E' m b L1 L2 C H1. rewrite Forall_forall in H1 |- *. intros ch Hch i Hi.
unfold cover_ok in C. rewrite forallb_forall in C. specialize (C ch Hch). apply andb_prop in C as [Hl C].
rewrite forallb_forall in C. specialize (C (Z.to_nat i) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in C by lia.
destruct (find (fun ch' => covers ch' (c_off ch + i)) L1) as [ch'|] eqn:Hfd; [|discriminate].
apply andb_prop in C as [Hl' Heq]. apply Z.eqb_eq in Heq. destruct (find_some _ _ Hfd) as (Hin' & Hcv).
exists (Z_to_bv 8 (lit_val ch i)). split; [exact (lit_cbyte E' (b + c_off ch) ch i Hl Hi)|].
rewrite <- Z.add_assoc. rewrite (lit_byte E m b ch' (c_off ch + i) Hl' (H1 ch' Hin') Hcv), Heq. reflexivity.
Qed.

Lemma fptbl_in_z : forallb (fun q => match clookup fptbl q, clookup ztbl q with
  | Some a, Some b => Z.eqb a b | None, _ => true | _, _ => false end) (table_keys fp_fns) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fptbl_ok_z : table_ok zsegs fptbl.
Proof.
intros q w H. apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl_ok.
assert (Hq : In q (table_keys fp_fns)).
{ apply (tables_keys fp_fns q w); [unfold fp_fns, FP0, FFGB_FRAME_PROPS, FP_FROM_PKT, FP_SD_MAP, FP_CHECK_SAR, FP_SD_GET, FP_PKT_SD_GET;
    repeat (apply Forall_cons; [cbn [fst]; lia|]); apply Forall_nil|]. change (build_tables fp_fns) with fptbl. exact H. }
pose proof fptbl_in_z as C. rewrite forallb_forall in C. specialize (C q Hq).
rewrite H in C. destruct (clookup ztbl q) as [b|]; [|discriminate]. apply Z.eqb_eq in C. subst. reflexivity.
Qed.
Lemma plE_eq : exploreB zsegs fptbl 3000 [FP_RET] 8 p_inv = Some [P0; P1]. Proof. vm_compute. reflexivity. Qed.
(* every byte of the read-only list is image data *)
Lemma fp_ro_img : forallb (fun an => forallb (fun k => match img_byte zsegs (fst an + Z.of_nat k) with Some _ => true | None => false end)
  (seq 0 (Z.to_nat (snd an)))) FP_RO = true.
Proof. vm_compute. reflexivity. Qed.
Lemma cimg_ok : forall E h a n, In (a, n) FP_RO -> ro_same h a n ->
  chunk_ok zsegs E (h_mem h) 0 (mkChunk a (CImg n)).
Proof.
intros E h a n Hin Hs i Hi. cbn [c_len c_val cv_len c_off] in Hi |- *. cbn [cbyte]. rewrite Z.add_0_l.
pose proof fp_ro_img as C. rewrite forallb_forall in C. specialize (C (a, n) Hin). rewrite forallb_forall in C.
cbn [fst snd] in C. specialize (C (Z.to_nat i) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in C by lia.
destruct (img_byte zsegs (a + i)) as [bb|] eqn:Eb; [|discriminate]. exists bb. split; [reflexivity|].
rewrite (Hs i Hi). exact Eb.
Qed.
Lemma lit_fld : forall E m b L off n v, lit_fld_ok L off n v = true -> Forall (chunk_ok zsegs E m b) L ->
  forall k, (k < Z.to_nat n)%nat -> mbyte zsegs m (b + off + Z.of_nat k) = Some (Z_to_bv 8 (le_byte v (Z.to_nat n) k)).
Proof.
intros E m b L off n v C H k Hk. rewrite Forall_forall in H. unfold lit_fld_ok in C. rewrite forallb_forall in C.
specialize (C k ltac:(apply in_seq; lia)).
destruct (find (fun ch => covers ch (off + Z.of_nat k)) L) as [ch|] eqn:Hfd; [|discriminate].
apply andb_prop in C as [Hl Heq]. apply Z.eqb_eq in Heq. destruct (find_some _ _ Hfd) as (Hin & Hcv).
rewrite <- Z.add_assoc. rewrite (lit_byte E m b ch _ Hl (H ch Hin) Hcv), Heq. reflexivity.
Qed.
Lemma land4_cases : forall x, 0 <= x -> Z.land x 4 = 0 \/ Z.land x 4 = 4.
Proof.
intros x Hx. assert (E : Z.land x 4 = Z.land (x mod 8) 4).
{ change 8 with (2 ^ 3). rewrite <- (Z.land_ones x 3) by lia. rewrite <- Z.land_assoc. reflexivity. }
rewrite E. assert (H : 0 <= x mod 8 < 8) by (apply Z.mod_pos_bound; lia).
destruct (x mod 8) as [|p|p] eqn:Hm; [left; reflexivity| |lia].
assert (C : Z.pos p = 1 \/ Z.pos p = 2 \/ Z.pos p = 3 \/ Z.pos p = 4 \/ Z.pos p = 5 \/ Z.pos p = 6 \/ Z.pos p = 7) by lia.
destruct C as [C|[C|[C|[C|[C|[C|C]]]]]]; rewrite C; vm_compute; tauto.
Qed.

Lemma land_low8 : forall z, 0 <= z -> Z.land (z mod 2 ^ 8) 4 = Z.land z 4.
Proof.
intros z Hz. rewrite <- Z.land_ones by lia. rewrite <- Z.land_assoc. f_equal.
Qed.
Lemma ev_dflag : forall E pfl, u E 204 = pfl -> 0 <= pfl < 2 ^ 32 ->
  zdenw E (SAlu ALU_AND (SExt false 8 (SOff 204 0)) (SLit 4)) = Z.land pfl 4.
Proof.
intros E pfl H Hp. cbn [zdenw]. rewrite Z.add_0_r, H. unfold zalu64, zalu_raw, zext_low, zcanon, M64.
rewrite !(Z.mod_small pfl (2 ^ 64)) by lia. change (2 ^ Z.of_N 8) with (2 ^ 8).
assert (Hm : 0 <= pfl mod 2 ^ 8 < 2 ^ 8) by (apply Z.mod_pos_bound; lia).
rewrite !(Z.mod_small (pfl mod 2 ^ 8) (2 ^ 64)) by lia. change ((4 mod 2 ^ 64) mod 2 ^ 64) with 4.
rewrite land_low8 by lia. destruct (land4_cases pfl ltac:(lia)) as [Q|Q]; rewrite Q; reflexivity.
Qed.

Section c. Context {rc : RunCeil}.
Definition fp_cells (f a : Z) : Prop :=
  f + 116 <= a < f + 120 \/ f + 124 <= a < f + 144 \/ f + 276 <= a < f + 300 \/ f + 408 <= a < f + 420.
Definition fp_vals (h : hstate) (c lpp pf v1 v2 v3 v4 v5 v6 pts dur pfl : Z) : Prop :=
  h4 h (c + 136) pf /\ h4 h (c + 144) v1 /\ h4 h (c + 148) v2 /\ h4 h (c + 152) v3 /\ h4 h (c + 156) v4 /\
  h4 h (c + 160) v5 /\ h4 h (c + 860) v6 /\ h8 h (lpp + 8) pts /\ h8 h (lpp + 64) dur /\ h4 h (lpp + 40) pfl /\
  0 <= pf < 2 ^ 31 /\ 0 <= v1 < 2 ^ 31 /\ 0 <= v2 < 2 ^ 31 /\ 0 <= v3 < 2 ^ 31 /\ 0 <= v4 < 2 ^ 31 /\
  0 <= v5 < 2 ^ 31 /\ 0 <= v6 < 2 ^ 31 /\ 0 <= pts < 2 ^ 64 /\ 0 <= dur < 2 ^ 64 /\ 0 <= pfl < 2 ^ 32.
Definition fp_pre (h : hstate) (a : Z * Z * Z * Z) : Prop :=
  let '(c, f, avci, lpp) := a in
  IMG_RO FP_RO h /\
  AX_page_end <= c /\ c + 880 <= alloc_ceiling /\ AX_page_end <= f /\ f + 424 <= alloc_ceiling /\
  AX_page_end <= avci /\ avci + 64 <= alloc_ceiling /\ AX_page_end <= lpp /\ lpp + 104 <= alloc_ceiling /\
  (c + 880 <= f \/ f + 424 <= c) /\ (c + 880 <= avci + 56 \/ avci + 64 <= c) /\ (c + 880 <= lpp \/ lpp + 104 <= c) /\
  (f + 424 <= avci + 56 \/ avci + 64 <= f) /\ (f + 424 <= lpp \/ lpp + 104 <= f) /\ (avci + 64 <= lpp \/ lpp + 104 <= avci + 56) /\
  h4 h (c + 12) 0 /\ h8 h (c + 16) FFGB_DECODER /\ h8 h (c + 40) avci /\ h4 h (c + 64) 0 /\ h8 h (c + 128) (2 ^ 32) /\
  h4 h (c + 784) 0 /\ h4 h (c + 856) 0 /\ (exists sdp, 0 <= sdp < 2 ^ 64 /\ h8 h (c + 776) sdp) /\
  h8 h (avci + 56) lpp /\ h4 h (lpp + 56) 0 /\
  (exists pf v1 v2 v3 v4 v5 v6 pts dur pfl, fp_vals h c lpp pf v1 v2 v3 v4 v5 v6 pts dur pfl) /\
  (exists w ht, h4 h (f + 104) w /\ h4 h (f + 108) ht /\ 1 <= w <= 16384 /\ 1 <= ht <= 16384) /\
  (forall E, Forall (chunk_ok zsegs E (h_mem h) f) fdef_wh) /\ h8 h (f + 96) f /\
  (exists p n, In (p, n) (user_blocks (h_A h)) /\ ptr_addr (h_L h) p <= f /\ f + 424 <= ptr_addr (h_L h) p + n).
Definition fp_post (h : hstate) (a : Z * Z * Z * Z) (h' : hstate) (r : Z) : Prop :=
  let '(c, f, avci, lpp) := a in
  r = 0 /\ hsame (fp_cells f) h h' /\
  exists pf v1 v2 v3 v4 v5 v6 pts dur pfl, fp_vals h c lpp pf v1 v2 v3 v4 v5 v6 pts dur pfl /\
    h4 h' (f + 116) pf /\ h8 h' (f + 124) (2 ^ 32) /\ h8 h' (f + 136) pts /\ h4 h' (f + 276) (Z.land pfl 4) /\
    h4 h' (f + 280) v4 /\ h4 h' (f + 284) v1 /\ h4 h' (f + 288) v2 /\ h4 h' (f + 292) v3 /\ h4 h' (f + 296) v5 /\
    h8 h' (f + 408) dur /\ h4 h' (f + 416) v6 /\ h4 h' (f + 132) 0.
Definition FP_STK : Z := 256.
Definition S_frame_props_c : scontract (Z * Z * Z * Z) :=
  SC FP_STK (fun a => let '(c, f, _, _) := a in [c; f]) (fun _ _ _ => False) fp_pre fp_post s_noexit.

Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.

Theorem frame_props_holds : s_holds API S_frame_props_c FFGB_FRAME_PROPS.
Proof.
intros [fx L A regs mem md] [[[c f] avci] lpp] ((Hfrm & Harg & Hcp) & Hfp & Hpre).
cbn [s_fx s_L s_A s_regs s_mem s_md hs h_L h_A h_mem h_md sc_stk sc_a sc_fp sc_pre S_frame_props_c fp_pre] in Hfrm, Harg, Hcp, Hfp, Hpre |- *.
destruct Hpre as (Hro & Hc0 & Hc1 & Hf0 & Hf1 & Ha0 & Ha1 & Hl0 & Hl1 & D1 & D2 & D3 & D4 & D5 & D6 &
  H12 & H16 & H40 & H64 & H128 & H784 & H856 & (sdp & Hsdp & H776) & Hi56 & Hp56 &
  (pf & v1 & v2 & v3 & v4 & v5 & v6 & pts & dur & pfl & Hvals) & (w & ht & Hw & Hh & Rw & Rh) & Hfc & H96 & (pF & nF & HinF & HF1 & HF2)).
pose proof Hvals as (Vpf & V1 & V2 & V3 & V4 & V5 & V6 & Vpts & Vdur & Vpfl & Rpf & R1 & R2 & R3 & R4 & R5 & R6 & Rpts & Rdur & Rpfl).
unfold h4, h8 in *. cbn [h_mem h_L h_A] in *.
destruct Hcp as (HMR & HWF & Hbd & Hret & Hsp16 & Hceil & Hsp63 & Hstkw & Htp & Herr & _).
pose proof YM05.alloc_ceiling_val as ACV.
unfold FP_STK in *.
set (sp := spZ regs) in *.
pose proof (bv_unsigned_in_range 64 (getr regs 2)) as Rsp. change (bv_modulus 64) with (2 ^ 64) in Rsp. fold (spZ regs) sp in Rsp.
assert (EIMG : errno_addr B + 4 <= AX_page_end).
{ pose proof (img_rng (errno_addr B) (errno_img (errno_addr B) ltac:(lia))). pose proof (img_rng (errno_addr B + 3) (errno_img (errno_addr B + 3) ltac:(lia))). lia. }
assert (G10 : getr regs (Z_to_bv 5 (10 + Z.of_nat 0)) = Z_to_bv 64 c) by exact (Harg 0%nat c eq_refl ltac:(lia)).
assert (G11 : getr regs (Z_to_bv 5 (10 + Z.of_nat 1)) = Z_to_bv 64 f) by exact (Harg 1%nat f eq_refl ltac:(lia)).
set (xsv := fun n : nat => match n with 0%nat => avci | 1%nat => lpp | 2%nat => pts | 3%nat => dur | 4%nat => pfl | 5%nat => sdp
  | 7%nat => pf | 8%nat => w | 9%nat => ht | 10%nat => v1 | 11%nat => v2 | 12%nat => v3 | 13%nat => v4 | 14%nat => v5 | 15%nat => v6
  | _ => 0 end).
set (E0 := h_env regs fp_regs (fun n => Z_to_bv 64 (xsv n))).
assert (W10 : ew E0 10 = Z_to_bv 64 c) by (unfold E0; rewrite h_ew_r by lia; exact G10).
assert (W11 : ew E0 11 = Z_to_bv 64 f) by (unfold E0; rewrite h_ew_r by lia; exact G11).
assert (XN : forall n : nat, ew E0 (200 + n) = Z_to_bv 64 (xsv n)) by (intros n; unfold E0; exact (h_ew_x regs fp_regs _ n)).
assert (UX : forall n : nat, 0 <= xsv n < 2 ^ 64 -> bv_unsigned (ew E0 (200 + n)) = xsv n) by (intros n Hn; rewrite XN; apply U64e; exact Hn).
assert (B10 : base_val E0 (Some 10%nat) = c) by (cbn [base_val]; rewrite W10; apply U64e; lia).
assert (B11 : base_val E0 (Some 11%nat) = f) by (cbn [base_val]; rewrite W11; apply U64e; lia).
assert (B200 : base_val E0 (Some 200%nat) = avci) by (cbn [base_val]; exact (UX 0%nat ltac:(cbn; lia))).
assert (B201 : base_val E0 (Some 201%nat) = lpp) by (cbn [base_val]; exact (UX 1%nat ltac:(cbn; lia))).
assert (B2 : base_val E0 (Some 2%nat) = sp) by (cbn [base_val]; unfold E0; rewrite h_ew_r by lia; reflexivity).
assert (RO : regs_ok E0 fu_rl regs).
{ intros r. destruct (reg_cases r) as (m & Hlt & ->).
  do 32 (destruct m as [|m]; [
    lazymatch goal with |- getr ?rr ?r = _ =>
      let v := eval vm_compute in (sr_get fu_rl r) in change (getr rr r = sv_denot E0 v) end;
    first [reflexivity | rewrite denot_off0; reflexivity] |]).
  lia. }
(* the frame is in a live block: writable, not owned *)
assert (Hfw : forall i, 0 <= i < 424 -> writable_at zsegs mem (f + i) /\ ~ owned B L A (f + i)).
{ intros i Hi. destruct (mr_blocks B MR LAWS L A mem md pF nF (f - ptr_addr L pF + i) HMR HinF ltac:(lia)) as ([bb Hb] & _ & _ & Hn).
  replace (ptr_addr L pF + (f - ptr_addr L pF + i)) with (f + i) in Hb, Hn by lia.
  split; [unfold writable_at, wview; rewrite Hb; discriminate | exact Hn]. }
set (s0 := FS fx L A regs mem md).
set (W := fp_cells f).
assert (Wdec : forall a, W a \/ ~ W a) by (intros a; unfold W, fp_cells; lia).
assert (Wrange : forall a, scratch_k B 256 (s_regs s0) a \/ W a -> 0 <= a < 2 ^ 64)
  by (intros a [Ha|Ha]; [unfold scratch_k in Ha; change (s_regs s0) with regs in Ha; fold sp in Ha; destruct ERRNO_LOW; lia | unfold W, fp_cells in Ha; lia]).
set (Ex := fun (_ : layout) (_ : astate) (_ : Z) => False).
set (ms0 := @mkst fx regs (Z_to_bv 64 FP0) mem (seg_rom zsegs)).
pose proof (cover_chunks E0 E0 mem f fdef_wh _ fwh_cover (Hfc E0)) as Hcov.
apply Forall_app in Hcov as [Hc0' Hcov]. apply Forall_app in Hcov as [Hc1' Hcov]. apply Forall_app in Hcov as [Hc3' Hcov].
apply Forall_app in Hcov as [Hc5' Hc7'].
assert (PD : pairwise_disjoint E0 p_mem).
{ clear - B2 B10 B11 B200 B201 Hc0 Hc1 Hf0 Hf1 Ha0 Ha1 Hl0 Hl1 D1 D2 D3 D4 D5 D6 ACV Hceil Rsp.
  cbn [p_mem ro_regs FP_RO FFGB_RO app map fst snd pairwise_disjoint all_disjoint]. unfold extent_disjoint.
  cbn [pstk pctx pint ppkt F0 F1 F3 F5 F7 r_base r_lo r_hi]. rewrite ?B2, ?B10, ?B11, ?B200, ?B201. cbn [base_val].
  unfold FFGB_DESC47, FFGB_DECODER, SD_GLOBAL_MAP in *.
  repeat match goal with |- _ /\ _ => split end; try exact I; lia. }
assert (HFI0 : FI API s0 E0 240 256 W Ex L A md E0 p_inv ms0).
{ split; [|split; [apply env_agree_refl|split; [exact HMR|split; [|split; [|split]]]]].
  - split; [split|].
    + unfold st_okF. cbn [p_inv bss bx_e sx_ss ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts resv_denot].
      rewrite frs_h. split; [apply h_fregs_ok|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact Hfrm|]. split; [reflexivity|]. split; [exact RO|]. split.
      * split; [reflexivity|]. split.
        -- unfold p_mem. apply Forall_app. split.
           ++ constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor]]]]]]]]];
                unfold region_ok; cbn [pstk pctx pint ppkt F0 F1 F3 F5 F7 r_base r_lo r_hi r_wlo r_whi r_chunks];
                rewrite ?B2, ?B10, ?B11, ?B200, ?B201.
              ** split; [lia|]. split; [lia|]. split; [intros o Ho; apply Hstkw; lia | constructor].
              ** split; [lia|]. split; [lia|]. split; [intros o Ho; lia|]. unfold pctx_chunks.
                 repeat apply Forall_cons; try apply Forall_nil.
                 { apply chunk4_lit; [lia | exact H12]. }
                 { apply chunk8_lit; [unfold FFGB_DECODER; lia | exact H16]. }
                 { apply (chunk8_ok E0 mem c 40 200 avci); [lia | exact (XN 0%nat) | exact H40]. }
                 { apply (chunk8_ok E0 mem c 776 205 sdp); [lia | exact (XN 5%nat) | exact H776]. }
                 { apply chunk4_lit; [lia | exact H784]. }
                 { apply chunk4_lit; [lia | exact H64]. }
                 { apply chunk8_lit; [lia | exact H128]. }
                 { apply (chunk4_ok E0 mem c 136 207 pf); [lia | exact (XN 7%nat) | exact Vpf]. }
                 { apply (chunk4_ok E0 mem c 144 210 v1); [lia | exact (XN 10%nat) | exact V1]. }
                 { apply (chunk4_ok E0 mem c 148 211 v2); [lia | exact (XN 11%nat) | exact V2]. }
                 { apply (chunk4_ok E0 mem c 152 212 v3); [lia | exact (XN 12%nat) | exact V3]. }
                 { apply (chunk4_ok E0 mem c 156 213 v4); [lia | exact (XN 13%nat) | exact V4]. }
                 { apply (chunk4_ok E0 mem c 160 214 v5); [lia | exact (XN 14%nat) | exact V5]. }
                 { apply (chunk4_ok E0 mem c 860 215 v6); [lia | exact (XN 15%nat) | exact V6]. }
                 { apply chunk4_lit; [lia | exact H856]. }
              ** split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
                 constructor; [|constructor]. apply (chunk8_ok E0 mem avci 56 201 lpp); [lia | exact (XN 1%nat) | exact Hi56].
              ** split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
                 constructor; [apply (chunk8_ok E0 mem lpp 8 202 pts); [lia | exact (XN 2%nat) | exact Vpts]|].
                 constructor; [apply (chunk4_ok E0 mem lpp 40 204 pfl); [lia | exact (XN 4%nat) | exact Vpfl]|].
                 constructor; [apply chunk4_lit; [lia | exact Hp56]|].
                 constructor; [apply (chunk8_ok E0 mem lpp 64 203 dur); [lia | exact (XN 3%nat) | exact Vdur]|]. constructor.
              ** split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
                 apply Forall_app. split; [exact Hc0'|].
                 constructor; [apply (chunk8_ok E0 mem f 96 11 f); [lia | exact W11 | exact H96]|].
                 constructor; [apply (chunk4_ok E0 mem f 104 208 w); [lia | exact (XN 8%nat) | exact Hw]|].
                 constructor; [apply (chunk4_ok E0 mem f 108 209 ht); [lia | exact (XN 9%nat) | exact Hh]|]. constructor.
              ** split; [lia|]. split; [lia|]. split; [intros o Ho; replace (f + o) with (f + o) by lia; exact (proj1 (Hfw o ltac:(lia)))|]. exact Hc1'.
              ** split; [lia|]. split; [lia|]. split; [intros o Ho; exact (proj1 (Hfw o ltac:(lia)))|]. exact Hc3'.
              ** split; [lia|]. split; [lia|]. split; [intros o Ho; exact (proj1 (Hfw o ltac:(lia)))|]. exact Hc5'.
              ** split; [lia|]. split; [lia|]. split; [intros o Ho; exact (proj1 (Hfw o ltac:(lia)))|]. exact Hc7'.
           ++ unfold ro_regs. rewrite Forall_forall. intros r Hr. apply in_map_iff in Hr as ([a n] & <- & Hin).
              unfold region_ok. cbn [r_base r_lo r_hi r_wlo r_whi r_chunks fst snd base_val].
              assert (Ran : 0 <= a /\ a + n <= AX_page_end).
              { assert (C : forallb (fun an => (0 <=? fst an) && (fst an + snd an <=? AX_page_end)) FP_RO = true) by (vm_compute; reflexivity).
                rewrite forallb_forall in C. specialize (C (a, n) Hin). cbn [fst snd] in C. apply andb_prop in C as [C1 C2].
                apply Z.leb_le in C1, C2. lia. }
              split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
              constructor; [|constructor]. exact (cimg_ok E0 (HS L A mem md) a n Hin (img_ro_get FP_RO _ a n Hro Hin)).
        -- exact PD.
      * split; [|split; exact I]. cbn [atoms_ok p_atoms f_atoms]. unfold afact_ok. cbn [af_lo af_hi af_al2].
        change (bv_unsigned (ew E0 10)) with (base_val E0 (Some 10%nat)). change (bv_unsigned (ew E0 11)) with (base_val E0 (Some 11%nat)).
        rewrite B10, B11.
        pose proof (UX 4%nat ltac:(cbn; lia)) as U4. pose proof (UX 7%nat ltac:(cbn; lia)) as U7.
        pose proof (UX 8%nat ltac:(cbn; lia)) as U8. pose proof (UX 9%nat ltac:(cbn; lia)) as U9.
        pose proof (UX 10%nat ltac:(cbn; lia)) as U10. pose proof (UX 11%nat ltac:(cbn; lia)) as U11.
        pose proof (UX 12%nat ltac:(cbn; lia)) as U12. pose proof (UX 13%nat ltac:(cbn; lia)) as U13.
        pose proof (UX 14%nat ltac:(cbn; lia)) as U14. pose proof (UX 15%nat ltac:(cbn; lia)) as U15.
        simpl Nat.add in U4, U7, U8, U9, U10, U11, U12, U13, U14, U15. cbn [xsv] in U4, U7, U8, U9, U10, U11, U12, U13, U14, U15.
        rewrite U4, U7, U8, U9, U10, U11, U12, U13, U14, U15. rewrite !Z.mod_1_r. repeat split; lia.
    + split; [constructor|]. split; [constructor|]. split; [constructor|]. intros i j x y _ Hi. destruct i; discriminate.
    + split; [constructor|]. split; constructor.
  - intros a _ _ _ _. cbn. split; [reflexivity | tauto].
  - intros x Hx. unfold scratch_k in Hx. change (s_regs s0) with regs in Hx. fold sp in Hx. destruct Hx as [Hx|Hx]; [apply Hstkw; exact Hx | apply Herr; exact Hx].
  - intros x Hx. unfold W, fp_cells in Hx. replace x with (f + (x - f)) by lia. exact (proj1 (Hfw (x - f) ltac:(lia))).
  - split; [exact Hfrm | intros r; reflexivity]. }

destruct (mr_model B MR LAWS _ _ _ _ HMR) as (Hh0 & Hlz & _).
change (SR zsegs (mkCfg ms0 md) (fc_out (to_fc API S_frame_props_c) s0 (c, f, avci, lpp))).
(* the windows of every state lie in the scratch area or the write set *)
assert (WINW : forall E (S : bx), (forall n, (n < 240)%nat -> ew E n = ew E0 n) -> skB S = skB p_inv -> forall a, in_win E S a -> scratch_k B 256 (s_regs s0) a \/ W a).
{ intros E S EA SK a (b & lo & hi & wl & wh & Ht & Ha). rewrite SK in Ht. vm_compute in Ht.
  repeat (destruct Ht as [Hq|Ht]; [injection Hq as <- <- <- <- <-; cbn [base_val] in Ha;
    try (rewrite EA in Ha by lia); first [lia |
      (change (bv_unsigned (ew E0 2)) with (base_val E0 (Some 2%nat)) in Ha; rewrite B2 in Ha; left; unfold scratch_k; change (s_regs s0) with regs; fold sp; left; lia)
    | (change (bv_unsigned (ew E0 11)) with (base_val E0 (Some 11%nat)) in Ha; rewrite B11 in Ha; right; unfold W, fp_cells; lia)] |]).
  destruct Ht. }
assert (WINO : forall E (S : bx), (forall n, (n < 240)%nat -> ew E n = ew E0 n) -> skB S = skB p_inv -> forall a, in_win E S a -> in_user L A a \/ ~ owned B L A a).
{ intros E S EA SK a Ha. right. destruct (WINW E S EA SK a Ha) as [Hs|Hwq]; intros Ho.
  - pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR Ho). unfold scratch_k in Hs. change (s_regs s0) with regs in Hs. fold sp in Hs.
    destruct Hs as [Hs|Hs]; [lia|].
    destruct (WINW E S EA SK a Ha) as [_|Hw']; [|unfold W, fp_cells in Hw'; lia].
    destruct Ha as (b & lo & hi & wl & wh & Ht & Ha). rewrite SK in Ht. vm_compute in Ht.
    repeat (destruct Ht as [Hq|Ht]; [injection Hq as <- <- <- <- <-; cbn [base_val] in Ha; try (rewrite EA in Ha by lia);
      first [lia | (change (bv_unsigned (ew E0 2)) with (base_val E0 (Some 2%nat)) in Ha; rewrite B2 in Ha; destruct ERRNO_LOW; lia)
      | (change (bv_unsigned (ew E0 11)) with (base_val E0 (Some 11%nat)) in Ha; rewrite B11 in Ha; lia)] |]).
    destruct Ht.
  - unfold W, fp_cells in Hwq. exact (proj2 (Hfw (a - f) ltac:(lia)) ltac:(replace (f + (a - f)) with a by lia; exact Ho)). }
(* the return of a leaf *)
assert (TAIL : forall S E1 ms1, FI API s0 E0 240 256 W Ex L A md E1 S ms1 -> (forall n, (n < 240)%nat -> ew E1 n = ew E0 n) ->
  clookup fptbl (ss_pc (bss S)) = Some 0x8067 -> ss_resv (bss S) = None ->
  sr_get (ss_regs (bss S)) 1%bv = SOff 1 0 -> sr_get (ss_regs (bss S)) 10%bv = SLit 0 ->
  forallb (fun n => sv_eqb (sr_get (ss_regs (bss S)) (Z_to_bv 5 (Z.of_nat n))) (SOff n 0)) pkeep = true ->
  (forall i, (5 <= i <= 8)%nat -> nth_error (ss_mem (bss S)) i = Some (nth i (ss_mem (bss S)) pstk) /\ r_base (nth i (ss_mem (bss S)) pstk) = Some 11%nat) ->
  In (mkChunk 116 (CVal 4 (SOff 207 0))) (r_chunks (nth 5 (ss_mem (bss S)) pstk)) ->
  lit_fld_ok (r_chunks (nth 6 (ss_mem (bss S)) pstk)) 124 8 (2 ^ 32) = true ->
  lit_fld_ok (r_chunks (nth 6 (ss_mem (bss S)) pstk)) 132 4 0 = true ->
  In (mkChunk 136 (CVal 8 (SOff 202 0))) (r_chunks (nth 6 (ss_mem (bss S)) pstk)) ->
  In (mkChunk 280 (CVal 4 (SOff 213 0))) (r_chunks (nth 7 (ss_mem (bss S)) pstk)) ->
  In (mkChunk 284 (CVal 4 (SOff 210 0))) (r_chunks (nth 7 (ss_mem (bss S)) pstk)) ->
  In (mkChunk 288 (CVal 4 (SOff 211 0))) (r_chunks (nth 7 (ss_mem (bss S)) pstk)) ->
  In (mkChunk 292 (CVal 4 (SOff 212 0))) (r_chunks (nth 7 (ss_mem (bss S)) pstk)) ->
  In (mkChunk 296 (CVal 4 (SOff 214 0))) (r_chunks (nth 7 (ss_mem (bss S)) pstk)) ->
  In (mkChunk 408 (CVal 8 (SOff 203 0))) (r_chunks (nth 8 (ss_mem (bss S)) pstk)) ->
  In (mkChunk 416 (CVal 4 (SOff 215 0))) (r_chunks (nth 8 (ss_mem (bss S)) pstk)) ->
  fld4 (ms_mem ms1) (f + 276) (Z.land pfl 4) ->
  SR zsegs (mkCfg ms1 md) (fc_out (to_fc API S_frame_props_c) s0 (c, f, avci, lpp))).
{ intros S E1 ms1 HFI1 EA1 Hl Hrv Q1r Q10r Qk RG C116 C124 C132 C136 C280 C284 C288 C292 C296 C408 C416 F276.
  pose proof HFI1 as (HS1 & _). pose proof HS1 as ((HFq & _) & _).
  pose proof HFq as (_ & _ & _ & _ & _ & _ & _ & HM1 & _).
  assert (B111 : base_val E1 (Some 11%nat) = f) by (cbn [base_val]; rewrite EA1 by lia; exact B11).
  assert (CH : forall i, (5 <= i <= 8)%nat -> Forall (chunk_ok zsegs E1 (ms_mem ms1) f) (r_chunks (nth i (ss_mem (bss S)) pstk))).
  { intros i Hi. destruct (RG i Hi) as (Hn & Hb). destruct (mem_ok_region zsegs E1 (ms_mem ms1) _ _ HM1 (nth_error_In _ _ Hn)) as (_ & _ & _ & Hc).
    rewrite Hb, B111 in Hc. exact Hc. }
  assert (AT : forall n v, (n < 240)%nat -> ew E0 n = Z_to_bv 64 v -> sv_denot E1 (SOff n 0) = Z_to_bv 64 v)
    by (intros n v Hn Hv; rewrite denot_off0, EA1 by exact Hn; exact Hv).
  assert (F4 : forall i off n v, (5 <= i <= 8)%nat -> (n < 240)%nat -> ew E0 n = Z_to_bv 64 v -> 0 <= v < 2 ^ 32 ->
    In (mkChunk off (CVal 4 (SOff n 0))) (r_chunks (nth i (ss_mem (bss S)) pstk)) -> fld4 (ms_mem ms1) (f + off) v).
  { intros i off n v Hi Hn Hv Hr Hin. pose proof (CH i Hi) as Q. rewrite Forall_forall in Q. exact (chunk_fld4 E1 _ f off _ v Hr (AT n v Hn Hv) (Q _ Hin)). }
  assert (F8 : forall i off n v, (5 <= i <= 8)%nat -> (n < 240)%nat -> ew E0 n = Z_to_bv 64 v -> 0 <= v < 2 ^ 64 ->
    In (mkChunk off (CVal 8 (SOff n 0))) (r_chunks (nth i (ss_mem (bss S)) pstk)) -> fld8 (ms_mem ms1) (f + off) v).
  { intros i off n v Hi Hn Hv Hr Hin. pose proof (CH i Hi) as Q. rewrite Forall_forall in Q. exact (chunk_fld8 E1 _ f off _ v Hr (AT n v Hn Hv) (Q _ Hin)). }
  pose proof (F4 5%nat 116 207%nat pf ltac:(lia) ltac:(lia) (XN 7%nat) ltac:(lia) C116) as O116.
  pose proof (F8 6%nat 136 202%nat pts ltac:(lia) ltac:(lia) (XN 2%nat) ltac:(lia) C136) as O136.
  pose proof (F4 7%nat 280 213%nat v4 ltac:(lia) ltac:(lia) (XN 13%nat) ltac:(lia) C280) as O280.
  pose proof (F4 7%nat 284 210%nat v1 ltac:(lia) ltac:(lia) (XN 10%nat) ltac:(lia) C284) as O284.
  pose proof (F4 7%nat 288 211%nat v2 ltac:(lia) ltac:(lia) (XN 11%nat) ltac:(lia) C288) as O288.
  pose proof (F4 7%nat 292 212%nat v3 ltac:(lia) ltac:(lia) (XN 12%nat) ltac:(lia) C292) as O292.
  pose proof (F4 7%nat 296 214%nat v5 ltac:(lia) ltac:(lia) (XN 14%nat) ltac:(lia) C296) as O296.
  pose proof (F8 8%nat 408 203%nat dur ltac:(lia) ltac:(lia) (XN 3%nat) ltac:(lia) C408) as O408.
  pose proof (F4 8%nat 416 215%nat v6 ltac:(lia) ltac:(lia) (XN 15%nat) ltac:(lia) C416) as O416.
  pose proof (lit_fld E1 (ms_mem ms1) f _ 124 8 (2 ^ 32) C124 (CH 6%nat ltac:(lia))) as O124.
  pose proof (lit_fld E1 (ms_mem ms1) f _ 132 4 0 C132 (CH 6%nat ltac:(lia))) as O132.
  apply (FI_ret API fptbl fptbl_ok_z s0 E0 240 256 W Ex L A md E1 S ms1 _ HFI1 Hl Hrv).
  + rewrite Q1r, denot_off0, EA1 by lia. unfold E0. rewrite h_ew_r by lia. reflexivity.
  + exact Hret.
  + intros r Hr. unfold callee_saved in Hr.
    assert (Hn : exists n : nat, r = Z.of_nat n /\ In n pkeep) by (exists (Z.to_nat r); split; [lia|]; unfold pkeep;
      assert (Cr : r = 2 \/ r = 3 \/ r = 4 \/ r = 8 \/ r = 9 \/ r = 18 \/ r = 19 \/ r = 20 \/ r = 21 \/ r = 22 \/ r = 23 \/ r = 24 \/
                  r = 25 \/ r = 26 \/ r = 27) by lia;
      repeat (destruct Cr as [->|Cr]; [cbn; tauto|]); subst r; cbn; tauto).
    destruct Hn as (n & -> & Hn). rewrite forallb_forall in Qk. pose proof (Qk n Hn) as Hk. apply sv_eqb_eq in Hk.
    assert (Hlt : (n < 32)%nat) by (cbn in Hn; repeat (destruct Hn as [<-|Hn]; [lia|]); destruct Hn).
    rewrite Hk, denot_off0, EA1 by lia. unfold E0. apply h_ew_r. exact Hlt.
  + exact Hh0.
  + exact Hlz.
  + intros s' SL SA Smd Smem Sregs Hstd Hscr HW Hout.
    pose proof (st_okF_regs_ok zsegs E1 _ ms1 HFq) as RR.
    set (memF := ms_mem ms1) in *.
    set (eA := errno_addr B).
    set (h' := HS L A (mmerge (sp - 256) sp mem (mmerge eA (eA + 4) mem memF)) md).
    assert (HPS : forall y, f <= y < f + 424 -> mmerge (sp - 256) sp mem (mmerge eA (eA + 4) mem memF) (Z_to_bv 64 y) = memF (Z_to_bv 64 y)).
    { intros y Hy. assert (Hy' : 0 <= y < 2 ^ 64) by lia.
      rewrite mmerge_out by (rewrite U64e by exact Hy'; lia).
      apply mmerge_out. rewrite U64e by exact Hy'. unfold eA. lia. }
    assert (T4 : forall off v, 0 <= off -> off + 4 <= 424 -> fld4 memF (f + off) v -> fld4 (h_mem h') (f + off) v).
    { intros off v H0 H1 H k Hk. unfold mbyte. cbn [h_mem h']. rewrite HPS by lia. exact (H k Hk). }
    assert (T8 : forall off v, 0 <= off -> off + 8 <= 424 -> fld8 memF (f + off) v -> fld8 (h_mem h') (f + off) v).
    { intros off v H0 H1 H k Hk. unfold mbyte. cbn [h_mem h']. rewrite HPS by lia. exact (H k Hk). }
    exists s'. left. split; [reflexivity|].
    split; [exact Hstd|]. split; [exact Hscr|].
    exists h'. split.
    * split; [rewrite SL; reflexivity|]. split; [rewrite SA; reflexivity|]. split; [rewrite Smd; reflexivity|].
      intros a Ha Hn. unfold scratch_k in Hn. cbn [s_regs s0 sc_stk S_frame_props_c] in Hn. unfold FP_STK in Hn. fold sp in Hn.
      assert (Q : mmerge (sp - 256) sp mem (mmerge eA (eA + 4) mem memF) (Z_to_bv 64 a) = memF (Z_to_bv 64 a)).
      { rewrite mmerge_out by (rewrite U64e by exact Ha; lia). apply mmerge_out. rewrite U64e by exact Ha. unfold eA. lia. }
      rewrite Smem. destruct (mb_eq' memF _ a Q) as [Q1 Q2]. cbn [h_mem h']. split; [exact Q1 | tauto].
    * cbn [sc_ret S_frame_props_c fp_post]. split; [|split].
      -- rewrite Sregs. rewrite (RR 10%bv). change (ss_regs (sx_ss (bx_e S))) with (ss_regs (bss S)). rewrite Q10r. reflexivity.
      -- split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. cbn [h_mem h' hs s0 s_mem].
         intros a Ha Hn. destruct (zdec_e (sp - 256) a sp) as [Wq|Wq].
         { apply mb_eq'. apply mmerge_in. rewrite U64e by exact Ha. exact Wq. }
         destruct (zdec_e eA a (eA + 4)) as [Er|Er].
         { apply mb_eq'. rewrite mmerge_out by (rewrite U64e by exact Ha; exact Wq). apply mmerge_in. rewrite U64e by exact Ha. exact Er. }
         assert (Q : mmerge (sp - 256) sp mem (mmerge eA (eA + 4) mem memF) (Z_to_bv 64 a) = memF (Z_to_bv 64 a)).
         { rewrite mmerge_out by (rewrite U64e by exact Ha; exact Wq). apply mmerge_out. rewrite U64e by exact Ha. exact Er. }
         destruct (mb_eq' memF _ _ Q) as [Q1 Q2].
         destruct (Hout a Ha ltac:(unfold scratch_k; change (s_regs s0) with regs; fold sp; unfold eA in Er; lia) Hn ltac:(unfold Ex; tauto)) as [Q3 Q4].
         rewrite Smem in Q3, Q4. cbn [s_mem s0] in Q3, Q4. split; [congruence|]. rewrite Q4. exact Q2.
      -- exists pf, v1, v2, v3, v4, v5, v6, pts, dur, pfl. split; [exact Hvals|]. unfold h4, h8.
         split; [exact (T4 116 pf ltac:(lia) ltac:(lia) O116)|].
         split; [apply (T8 124 (2 ^ 32)); [lia | lia | intros k Hk; exact (O124 k Hk)]|].
         split; [exact (T8 136 pts ltac:(lia) ltac:(lia) O136)|].
         split; [exact (T4 276 _ ltac:(lia) ltac:(lia) F276)|].
         split; [exact (T4 280 v4 ltac:(lia) ltac:(lia) O280)|].
         split; [exact (T4 284 v1 ltac:(lia) ltac:(lia) O284)|].
         split; [exact (T4 288 v2 ltac:(lia) ltac:(lia) O288)|].
         split; [exact (T4 292 v3 ltac:(lia) ltac:(lia) O292)|].
         split; [exact (T4 296 v5 ltac:(lia) ltac:(lia) O296)|].
         split; [exact (T8 408 dur ltac:(lia) ltac:(lia) O408)|].
         split; [exact (T4 416 v6 ltac:(lia) ltac:(lia) O416)|].
         apply (T4 132 0); [lia | lia | intros k Hk; exact (O132 k Hk)]. }
(* the segment: two leaves on the DISCARD bit *)
assert (SKP : skB p_inv = skB p_inv) by reflexivity.
apply (FI_segN API AX fptbl fptbl_ok_z s0 E0 240 256 W Ex Wrange L A md E0 p_inv ms0 [P0; P1] 3000 [FP_RET] 8 _ HFI0 plE_eq
  ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; lia)).
- repeat constructor; vm_compute; reflexivity.
- vm_compute. reflexivity.
- exact (WINW E0 p_inv (fun _ _ => eq_refl) eq_refl).
- exact (WINO E0 p_inv (fun _ _ => eq_refl) eq_refl).
- exact Hh0.
- exact Hlz.
- intros S' E1 ms1 Hin HFI1 HA1.
  assert (EA1 : forall n, (n < 240)%nat -> ew E1 n = ew E0 n) by exact (proj1 HA1).
  pose proof HFI1 as (HS1 & _). pose proof HS1 as ((HF1q & _) & _).
  pose proof HF1q as (_ & _ & _ & _ & _ & _ & _ & HM1 & (_ & Hcd & _)).
  assert (U204 : u E1 204 = pfl) by (unfold u; rewrite EA1 by lia; exact (UX 4%nat ltac:(cbn; lia))).
  assert (RGs : forall S, forallb (fun i => match nth_error (ss_mem (bss S)) i with Some r => match r_base r with Some 11%nat => true | _ => false end | None => false end) [5; 6; 7; 8]%nat = true ->
     forall i, (5 <= i <= 8)%nat -> nth_error (ss_mem (bss S)) i = Some (nth i (ss_mem (bss S)) pstk) /\ r_base (nth i (ss_mem (bss S)) pstk) = Some 11%nat).
  { intros S H i Hi. rewrite forallb_forall in H.
    assert (Hi' : In i [5; 6; 7; 8]%nat) by (cbn; lia). specialize (H i Hi').
    destruct (nth_error (ss_mem (bss S)) i) as [r|] eqn:Hn; [|discriminate].
    rewrite (nth_error_nth _ _ pstk Hn). split; [reflexivity|]. destruct (r_base r) as [[|[|[|[|[|[|[|[|[|[|[|[|]]]]]]]]]]]]|]; try discriminate. reflexivity. }
  assert (L4 : 0 <= Z.land pfl 4 < 2 ^ 64) by (destruct (land4_cases pfl ltac:(lia)) as [Q|Q]; rewrite Q; lia).
  destruct Hin as [<-|[<-|[]]].
  + (* DISCARD clear: flags stay 0 *)
    replace (f_conds (ss_facts (sx_ss (bx_e P0)))) with [mkAC BC_EQ (SAlu ALU_AND (SExt false 8 (SOff 204 0)) (SLit 4)) (SLit 0)] in Hcd by (vm_compute; reflexivity).
    cbn [conds_ok] in Hcd. unfold acond_ok in Hcd. cbn [ac_c ac_a ac_b branch_taken] in Hcd. destruct Hcd as [Hcd _].
    rewrite !zdenw_ok in Hcd. rewrite (ev_dflag E1 pfl U204 ltac:(lia)) in Hcd. unfold bv_eqb in Hcd.
    apply Z.eqb_eq in Hcd. rewrite U64e in Hcd by exact L4. cbn [zdenw] in Hcd. change (bv_unsigned (Z_to_bv 64 (zcanon 0))) with 0 in Hcd.
    apply (TAIL P0 E1 ms1 HFI1 EA1); [ vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; reflexivity | apply RGs; vm_compute; reflexivity | vm_compute; tauto | vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; tauto | vm_compute; tauto | vm_compute; tauto | vm_compute; tauto | vm_compute; tauto | vm_compute; tauto | vm_compute; tauto | vm_compute; tauto | ].
    rewrite Hcd. intros k Hk.
      pose proof (lit_fld E1 (ms_mem ms1) f (r_chunks (nth 7 (ss_mem (bss P0)) pstk)) 276 4 0 ltac:(vm_compute; reflexivity)) as LF.
      destruct (RGs P0 ltac:(vm_compute; reflexivity) 7%nat ltac:(lia)) as (Hn7 & Hb7).
      destruct (mem_ok_region zsegs E1 (ms_mem ms1) _ _ HM1 (nth_error_In _ _ Hn7)) as (_ & _ & _ & Hc7).
      rewrite Hb7 in Hc7. cbn [base_val] in Hc7. rewrite EA1 in Hc7 by lia.
      change (bv_unsigned (ew E0 11)) with (base_val E0 (Some 11%nat)) in Hc7. rewrite B11 in Hc7.
      exact (LF Hc7 k Hk).
  + (* DISCARD set: flags := 4 *)
    replace (f_conds (ss_facts (sx_ss (bx_e P1)))) with [mkAC BC_NE (SAlu ALU_AND (SExt false 8 (SOff 204 0)) (SLit 4)) (SLit 0)] in Hcd by (vm_compute; reflexivity).
    cbn [conds_ok] in Hcd. unfold acond_ok in Hcd. cbn [ac_c ac_a ac_b branch_taken] in Hcd. destruct Hcd as [Hcd _].
    rewrite !zdenw_ok in Hcd. rewrite (ev_dflag E1 pfl U204 ltac:(lia)) in Hcd. unfold bv_eqb in Hcd.
    apply negb_true_iff, Z.eqb_neq in Hcd. rewrite U64e in Hcd by exact L4. cbn [zdenw] in Hcd. change (bv_unsigned (Z_to_bv 64 (zcanon 0))) with 0 in Hcd.
    assert (Z4 : Z.land pfl 4 = 4) by (destruct (land4_cases pfl ltac:(lia)) as [Q|Q]; [contradiction | exact Q]).
    apply (TAIL P1 E1 ms1 HFI1 EA1); [ vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; reflexivity | apply RGs; vm_compute; reflexivity | vm_compute; tauto | vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; tauto | vm_compute; tauto | vm_compute; tauto | vm_compute; tauto | vm_compute; tauto | vm_compute; tauto | vm_compute; tauto | vm_compute; tauto | ].
    rewrite Z4. intros k Hk.
      pose proof (lit_fld E1 (ms_mem ms1) f (r_chunks (nth 7 (ss_mem (bss P1)) pstk)) 276 4 4 ltac:(vm_compute; reflexivity)) as LF.
      destruct (RGs P1 ltac:(vm_compute; reflexivity) 7%nat ltac:(lia)) as (Hn7 & Hb7).
      destruct (mem_ok_region zsegs E1 (ms_mem ms1) _ _ HM1 (nth_error_In _ _ Hn7)) as (_ & _ & _ & Hc7).
      rewrite Hb7 in Hc7. cbn [base_val] in Hc7. rewrite EA1 in Hc7 by lia.
      change (bv_unsigned (ew E0 11)) with (base_val E0 (Some 11%nat)) in Hc7. rewrite B11 in Hc7.
      exact (LF Hc7 k Hk).
Qed.
End c.
End NativeWorldImage.
Print Assumptions frame_props_holds.
