From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZScalar.
(* SCRATCH, runtime receipt pending; PLAYBOOK rule 9. Buffer call, success PostGB/body/RET and exact heap outcomes; both failure codes. Initial port of V210X VSite, manually adapted to ZERO12V; section premises GB, GB_local and Paux_z. The final packet-only reduction is in ZPacket. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Classical_Prop.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps Hoare.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ExtLin ExtMem ExtBDef ExtBSnd ExtBLoop ExtBFrame.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import EngBase ZdenBase FnBaseH LibEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase CallSite.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AvLogEnt.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Log Require Import AvLog.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.ZERO12VCodecFacts OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnWire OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.PreP OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.OkHelpP OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonWG OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonV.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonWX OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.OkAdP OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.GbFmt OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.Params.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Sites Require Import Zero12vBody.  (* pipe1: code/data sites by name (layer lint) *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require CallKit.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN3h OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import GbSpec3.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbHarness GbFuzz2 GbFuzz3.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FfgbGenP OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FfgbJoinP OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.FfgbEP OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.FfgbP.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbCsNeg OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbUnrefN.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZBr ZEng ZFrame ZInv ZTbl ZImpl1 ZSpec ZGbLift ZGeoFacts ZArithZ ZBoundary ZFirst ZSuccess ZBodyJoin ZSuccessReturn ZLeafFacts ZStack ZRefusal ZGbPost.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZGbView ZAux ZRod ZSiteTools ZRow ZLoop ZCld ZCov ZEpi.
Import ListNotations.
Open Scope Z_scope.


Definition pvZ (x : gbx) (sz w ht d st : Z) (n : nat) : Z :=
 match n with
 | 9%nat => gd0 x | 10%nat => ge0 x | 11%nat => gd1 x | 12%nat => ge1 x | 13%nat => gd2 x | 14%nat => ge2 x
 | 15%nat => d | 16%nat => d+sz | 80%nat => w | 81%nat => ht
 | 82%nat => gd0 x | 83%nat => gd1 x | 84%nat => gd2 x
 | 85%nat => gl0 x | 86%nat => gl1 x | 87%nat => gl2 x | 88%nat => st | 89%nat => sz | _ => 0 end.
Lemma base39 : In 39%nat base_ps. Proof. apply inb_ok. vm_compute. reflexivity. Qed.
Lemma base89 : In 89%nat base_ps. Proof. apply inb_ok. vm_compute. reflexivity. Qed.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section y. Context {rc : RunCeil}.
Local Notation API := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator.tgt_API native_image_ctx rc) (only parsing).
Let MR := aa_MR API. Let LAWS := aa_laws API.
Local Notation AX := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnWire.vnull_AX native_image_ctx rc) (only parsing).
Local Notation ERRNO_LOW := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.ZERO12VCodecFacts.codec_ERRNO_LOW native_image_ctx) (only parsing).
Local Notation SZ := (@S_zero12v native_image_ctx rc) (only parsing).
Local Notation GBpre := (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.FfgbEP.GBpre_jP (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbCsNeg.csn_pre native_image_ctx) av_log_pre OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbUnrefN.fu_pre_n GB_STK) (only parsing).
Local Notation SG := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FfgbGenP.S_ff_get_bufferP native_image_ctx rc rowY_z rowC_z GB_STK GBpre GBfp_e2 GBX_e GBfail_fuzz3 (@GBok_z native_image_ctx rc)) (only parsing).
Hypothesis GB : s_holds API SG FF_GET_BUFFER.
Hypothesis GB_local : forall h1 h2 cf, hlow_eq h1 h2 -> GBpre h1 cf -> GBpre h2 cf.
Lemma STK_Z_val : STK_Z = 8800. Proof. reflexivity. Qed.
Lemma GB_STK_val : GB_STK = 8624. Proof. reflexivity. Qed.
Section site.
Variables (fx : FPState) (L : layout) (A : astate) (regs : bvmap 5 word) (mem : word -> option byte) (md : Model).
Variables c f g p sz w ht d st : Z.
Variables (fx1 : FPState) (regs1 : bvmap 5 word) (mem1 : word -> option byte).
Hypothesis Hpre : fc_pre (to_fc API SZ) (FS fx L A regs mem md) (c,f,g,p,sz,w,ht,d).
Hypothesis Haccept : accepts_z w ht sz.
Hypothesis Hstride : B3 w <= st /\ ht * st <= sz /\ 1 <= st < 2 ^ 31 /\ 0 <= ht * st < 2 ^ 31.
(* OPEN caller entailment: packet data cell must remain in a live allocation. *)
Hypothesis Haux : Paux_z (HS L A mem md) (c,f,g,p,sz,w,ht,d).
Hypothesis F1w : forall x : word, ~ (spZ regs-176 <= bv_unsigned x < spZ regs) -> mem1 x = mem x.
Hypothesis W2stk : forall a, spZ regs-176 <= a < spZ regs -> writable_at zsegs mem1 a.
Hypothesis SW1 : forall j, (j < 13)%nat -> fld8 mem1 (spZ regs-176+72+8*Z.of_nat j) (bv_unsigned (sv13 regs j)).
Hypothesis G1 : getr regs1 1%bv = Z_to_bv 64 GB_RET.
Hypothesis Hsp1 : spZ regs1 = spZ regs-176.
Hypothesis Gcs : forall r, In r [3;4] -> getr regs1 (Z_to_bv 5 r) = getr regs (Z_to_bv 5 r).
Hypothesis G10 : getr regs1 10%bv = Z_to_bv 64 c.
Hypothesis G11 : getr regs1 11%bv = Z_to_bv 64 f.
Hypothesis G12 : getr regs1 12%bv = Z_to_bv 64 0.
Hypothesis G8 : getr regs1 8%bv = Z_to_bv 64 c.
Hypothesis G9 : getr regs1 9%bv = Z_to_bv 64 w.
Hypothesis G18 : getr regs1 18%bv = Z_to_bv 64 p.
Hypothesis G19 : getr regs1 19%bv = Z_to_bv 64 g.
Hypothesis G20 : getr regs1 20%bv = Z_to_bv 64 f.
Hypothesis G23 : getr regs1 23%bv = Z_to_bv 64 d.
Hypothesis G24 : getr regs1 24%bv = Z_to_bv 64 st.
Hypothesis FP1 : forall r, reg_get (@fp_regs fx1) r = reg_get (@fp_regs fx) r.
Hypothesis Hfrm1 : frm_zero (@fp_csr fx1).
Lemma gb_ok : forall fx2 L2 A2 regs2 mem2 md2 h' x,
  MR L A mem1 md ->
  frm_zero (@fp_csr fx2) -> (forall r, reg_get (@fp_regs fx2) r = reg_get (@fp_regs fx1) r) ->
  (forall r, callee_saved r -> getr regs2 (Z_to_bv 5 r) = getr regs1 (Z_to_bv 5 r)) ->
  MR L2 A2 mem2 md2 ->
  (forall y, scratch_k B GB_STK regs1 y -> writable_at zsegs mem2 y) ->
  h_L h' = L2 -> h_A h' = A2 -> h_md h' = md2 ->
  (forall y, 0 <= y < 2 ^ 64 -> ~ scratch_k B GB_STK regs1 y ->
     mbyte zsegs (h_mem h') y = mbyte zsegs mem2 y /\ (writable_at zsegs (h_mem h') y <-> writable_at zsegs mem2 y)) ->
  CallKit.hframe_nl (GBfp_e2 (c, f)) (GBX_e (c, f)) (HS L A mem1 md) h' -> keeps_blocks (HS L A mem1 md) h' ->
  bv_unsigned (getr regs2 10) = 0 -> OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FfgbGenP.gb_okP rowY_z rowC_z c f w ht x h' ->
  (forall y, Y216Spec.planes x y -> fresh_low (HS L A mem1 md) y) -> GBok_z (HS L A mem1 md) (c, f) h' x ->
  SR zsegs (mkCfg (@mkst fx2 regs2 (Z_to_bv 64 GB_RET) mem2 (seg_rom zsegs)) md2)
    (fc_out (to_fc API SZ) (FS fx L A regs mem md) (c, f, g, p, sz, w, ht, d)).
Proof.
intros fx2 L2 A2 regs2 mem2 md2 h' x MR1 Hfrm2 Hfx2 Hpres2 HMR2 Hscr2 OL OA Omd Omem Hfr Hkeep Hr0 Hgb HplX Hok.
pose proof Haux as (Ppacket & DPF & DPF64 & DPD & ROFP).
pose proof Hpre as ((Hfrm & Harg & Hcp) & Hfp0 & HY).
pose proof (proj1 (proj2 Haccept)) as Hht.
pose proof Haccept as (W2 & _ & Hneed).
pose proof Hstride as (HstB & Hstpkt & HstR & Hstprod).
destruct HY as (H3 & Hdinv & Hrod & Hsep).
pose proof (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.PreP.cpreF3_cpreF _ _ _ _ H3) as Hy.
assert (Hfp : forall x, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonWX.canon_fp PAD_z (HS L A mem md) (c,f,g,p,sz,w,ht,d) x -> ~ scratch_k B STK_Z regs x) by (intros a Ha; apply Hfp0; left; exact Ha).
cbn [s_fx s_L s_A s_regs s_mem s_md hs h_L h_A h_mem h_md sc_stk sc_a sc_fp sc_pre S_zero12v] in Hfrm, Harg, Hcp, Hfp, Hy.
cbv beta iota delta [OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonWX.canon_fp] in Hfp.
set (stk := STK_Z) in *. assert (Hstk : stk = 8800) by exact STK_Z_val. pose proof GB_STK_val as HGB. pose proof ERRNO_LOW as ERL.
pose proof Hcp as (HMR & _).
destruct Hcp as (_ & HWF & Hbd & Hret & Hsp16 & Hceil & Hsp63 & Hstkw & Htp & Herr & _).
unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.PreP.cpreF in Hy. unfold PAD_z in Hy, Hfp. rewrite !Z.add_0_r in Hy, Hfp.
destruct Hy as (Hw4 & Hh4 & Hdims & Hd8 & Hs4 & Hsz & Hgot & D1 & D2 & D3 & Hc0 & Hp0 & Hp36 & Hc120 & Hd0 & Hdsz & Hrd & Hgbd
  & Hinit & Hlog & Hgbp & Hg0 & Hg47 & Hblk & Hf0 & Hf76 & HfX & DF1 & DF2 & DF3 & DF4 & DF5 & DF6 & DD1 & DD2 & DD3 & DD4 & DD5).
pose proof Hpre as ((_ & _ & Hcp0) & _).
pose proof Hcp0 as (_ & _ & _ & _ & _ & _ & _ & Hstkw0 & _).
destruct (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.OkHelpP.dims_g_rng w ht Hdims) as [Hw21 Hh21]. pose proof Hdims as (Hw0 & Hh0 & _).
pose proof YM05.alloc_ceiling_val as ACV.
set (sp := spZ regs) in *.
pose proof (bv_unsigned_in_range 64 (getr regs 2)) as Rsp. change (bv_modulus 64) with (2 ^ 64) in Rsp. fold sp in Rsp.
assert (Hm1 : forall y : word, ~ (sp - stk <= bv_unsigned y < sp) -> mem1 y = mem y).
{ intros y Hy. apply F1w. clear - Hy Hstk; lia. }
assert (F1 : forall a, 0 <= a < 2 ^ 64 -> ~ (sp - stk <= a < sp) -> mem1 (Z_to_bv 64 a) = mem (Z_to_bv 64 a)).
{ intros a Ha Hn. apply Hm1. rewrite U64 by exact Ha. exact Hn. }
assert (NSC : forall a, (y216_cells c g p a \/ y216_fcells f a \/ d <= a < d + sz \/ GBfp_e2 (c, f) a) -> ~ scratch_k B stk regs a)
  by exact Hfp.
assert (NS : forall y, (y216_cells c g p y \/ y216_fcells f y \/ d <= y < d + sz \/ GBfp_e2 (c, f) y) -> ~ (sp - stk <= y < sp)).
{ intros y Hx Hs. apply (Hfp y Hx). unfold scratch_k. left. exact Hs. }
assert (F1c : forall a, y216_cells c g p a -> mbyte zsegs mem1 a = mbyte zsegs mem a).
{ intros a Ha. pose proof (NS a ltac:(tauto)) as Hn. unfold y216_cells in Ha.
  assert (Hr : 0 <= a < 2 ^ 64) by scalar_lia.
  exact (proj1 (mbyte_of_eq mem mem1 a (F1 a Hr ltac:(scalar_lia)))). }
assert (D1' : disj g 4 (c + 112) 8) by (unfold disj; clear - D1; lia).
assert (D2' : disj g 4 (p + 24) 12) by (unfold disj; clear - D2; lia).
assert (D3' : disj (c + 112) 8 (p + 24) 12) by (unfold disj; clear - D3; lia).
clear D1 D2 D3.
clear DF3 DF6 DD3. rename DPF into DF3. rename DPF64 into DF6. rename DPD into DD3.
(* ---------- after the call ---------- *)
assert (P2 : forall r, callee_saved r -> getr regs2 (Z_to_bv 5 r) = getr regs1 (Z_to_bv 5 r)) by exact Hpres2.
assert (Hsp2 : spZ regs2 = sp - 176).
{ unfold spZ. pose proof (P2 2 ltac:(unfold callee_saved; scalar_lia)) as H. replace (Z_to_bv 5 2) with (2%bv : reg) in H by (apply bv_eq; reflexivity).
  rewrite H. exact Hsp1. }
pose proof Hfr as (HWF' & Hbd' & Hpa' & Hvm' & C5 & C6). cbn [h_L h_A h_mem h_md] in C5, C6, Hpa'.
assert (KEEP : forall a, alloc_ceiling <= a < 2 ^ 64 -> ~ scratch_k B GB_STK regs1 a -> ~ GBfp_e2 (c, f) a ->
  mbyte zsegs mem2 a = mbyte zsegs mem1 a /\ (writable_at zsegs mem1 a <-> writable_at zsegs mem2 a)).
{ intros a Ha Hn Hnf. destruct (Omem a ltac:(scalar_lia) Hn) as [O1 O2].
  assert (No1 : ~ owned B L A a) by (intros Ho; pose proof (mr_owned_low B MR LAWS _ _ _ _ a MR1 Ho); scalar_lia).
  assert (No2 : ~ owned B (h_L h') (h_A h') a) by (rewrite OL, OA; intros Ho; pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR2 Ho); scalar_lia).
  assert (NX : ~ GBX_e (c, f) a) by (intros HX; apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FfgbJoinP.GBX_e_low in HX; scalar_lia).
  destruct (C5 a (or_introl Ha) No1 No2 NX Hnf) as [S1 S2]. split; [congruence|]. rewrite S2. exact O2. }
assert (SW2 : forall j, (j < 13)%nat -> fld8 mem2 (spZ regs2 + 72 + 8 * Z.of_nat j) (bv_unsigned (sv13 regs j))).
{ intros j Hj k Hk. rewrite Hsp2.
  assert (Ha : alloc_ceiling <= sp - 176 + 72 + 8 * Z.of_nat j + Z.of_nat k < 2 ^ 64) by scalar_lia.
  assert (Hn : ~ scratch_k B GB_STK regs1 (sp - 176 + 72 + 8 * Z.of_nat j + Z.of_nat k)) by (unfold scratch_k; rewrite Hsp1; scalar_lia).
  assert (Hnf : ~ GBfp_e2 (c, f) (sp - 176 + 72 + 8 * Z.of_nat j + Z.of_nat k)).
  { intros Hx. apply (Hfp _ (or_intror (or_intror (or_intror Hx)))). unfold scratch_k. left. change (spZ regs) with sp. scalar_lia. }
  rewrite (proj1 (KEEP _ Ha Hn Hnf)). exact (SW1 j Hj k Hk). }
destruct (mr_model B MR LAWS _ _ _ _ HMR2) as (Hh2 & Hlz2 & _).
(* the registers after the call *)
assert (RG : forall (r : Z) (v : Z), 0 <= r < 32 -> callee_saved r -> getr regs1 (Z_to_bv 5 r) = Z_to_bv 64 v -> 0 <= v < 2 ^ 64 ->
  bv_unsigned (getr regs2 (Z_to_bv 5 r)) = v).
{ intros r v Hr Hc H1 Hv. rewrite (P2 r Hc), H1. apply U64. exact Hv. }
assert (X20 : bv_unsigned (getr regs2 20%bv) = f) by (exact (RG 20 f ltac:(scalar_lia) ltac:(unfold callee_saved; scalar_lia) G20 ltac:(scalar_lia))).
assert (X18 : bv_unsigned (getr regs2 18%bv) = p) by (exact (RG 18 p ltac:(scalar_lia) ltac:(unfold callee_saved; scalar_lia) G18 ltac:(scalar_lia))).
assert (X8 : bv_unsigned (getr regs2 8%bv) = c) by (exact (RG 8 c ltac:(scalar_lia) ltac:(unfold callee_saved; scalar_lia) G8 ltac:(scalar_lia))).
assert (X19 : bv_unsigned (getr regs2 19%bv) = g) by (exact (RG 19 g ltac:(scalar_lia) ltac:(unfold callee_saved; scalar_lia) G19 ltac:(scalar_lia))).
assert (X9 : bv_unsigned (getr regs2 9%bv) = w) by (exact (RG 9 w ltac:(scalar_lia) ltac:(unfold callee_saved; scalar_lia) G9 ltac:(scalar_lia))).
assert (X23 : getr regs2 23%bv = Z_to_bv 64 d).
{ replace (23%bv : reg) with (Z_to_bv 5 23) by (apply bv_eq; reflexivity). rewrite (P2 23) by (unfold callee_saved; scalar_lia). exact G23. }
assert (X24 : bv_unsigned (getr regs2 24%bv) = st) by (exact (RG 24 st ltac:(scalar_lia) ltac:(unfold callee_saved; scalar_lia) G24 ltac:(scalar_lia))).
assert (X10 : getr regs2 10%bv = Z_to_bv 64 0) by (apply bv_eq; rewrite Hr0; rewrite U64 by scalar_lia; reflexivity).
(* the bounds of avctx and the frame from the blocks they lie in *)
assert (Hcb : c + 120 <= alloc_ceiling).
{ destruct (HfX (c + 119) ltac:(right; scalar_lia)) as (bp & n & Hb & Hr). cbn [h_A h_L hs s_A s_L] in Hb, Hr.
  pose proof (mr_blocks_range B MR LAWS _ _ _ _ bp n HMR Hb). scalar_lia. }
assert (Hfb : f + 76 <= alloc_ceiling).
{ destruct (HfX (f + 75) ltac:(left; unfold y216_fcells; scalar_lia)) as (bp & n & Hb & Hr). cbn [h_A h_L hs s_A s_L] in Hb, Hr.
  pose proof (mr_blocks_range B MR LAWS _ _ _ _ bp n HMR Hb). scalar_lia. }
(* ff_get_buffer's success geometry and the linesize facts of GBok_z *)
pose proof Hok as Hok_original. destruct Hok as [Hok7 HLS].
pose proof (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FfgbStrP.GBok_e7_e6 _ _ _ _ _ _ Hok7) as Hok6.
assert (Hw1m : h4 (HS L A mem1 md) (c + 112) w).
{ intros k Hk. cbn [h_mem]. rewrite F1c by (unfold y216_cells; right; left; scalar_lia). exact (Hw4 k Hk). }
assert (Hh1m : h4 (HS L A mem1 md) (c+116) ht) by (intros k Hk; cbn [h_mem]; rewrite F1c by (unfold y216_cells; right; left; scalar_lia); exact (Hh4 k Hk)).
destruct (HLS w ht Hw1m Hh1m ltac:(scalar_lia) ltac:(scalar_lia) Hht) as (LS0 & LS1 & LS2 & LR0 & LR1 & LR2).
pose proof Hgb as Hgb0. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FfgbGenP.gb_okP in Hgb.
rewrite vshift0_z, ceil_rshift0_z in Hgb.
unfold h8, h4, hrange in Hgb.
destruct Hgb as (Gd0 & Gd1 & Gd2 & Gl0 & Gl1 & Gl2 & Rl0 & Rl1 & Rl2 & Rm0 & Ra0 & Ra1 & Ra2 & Ce0 & Ce1 & Ce2 & Gbnd
  & Hr0' & Hr1' & Hr2' & Dj01 & Dj02 & Dj12 & Hw1 & Hh1 & Gw4 & Gh4).
destruct (Gbnd Hh1) as (Bd0 & Bd1 & Bd2). cbv beta in Bd0, Bd1, Bd2.
assert (Dj01' : disj (gd0 x) (ge0 x - gd0 x) (gd1 x) (ge1 x - gd1 x)) by (clear - Dj01; unfold disj; scalar_lia).
assert (Dj02' : disj (gd0 x) (ge0 x - gd0 x) (gd2 x) (ge2 x - gd2 x)) by (clear - Dj02; unfold disj; scalar_lia).
assert (Dj12' : disj (gd1 x) (ge1 x - gd1 x) (gd2 x) (ge2 x - gd2 x)) by (clear - Dj12; unfold disj; scalar_lia).
clear Dj01 Dj02 Dj12.
destruct Hr0' as (_ & _ & Pw0). destruct Hr1' as (_ & _ & Pw1). destruct Hr2' as (_ & _ & Pw2).
assert (NE0 : gd0 x < ge0 x) by (unfold rowY_z in Bd0; clear - Bd0 Hh1 Hw1 Rl0; nia).
assert (NE1 : gd1 x < ge1 x) by (unfold rowC_z in Bd1; assert (1 <= (w+1)/2) by (apply Z.div_le_lower_bound; clear - Hw1; lia); clear - Bd1 Hh1 Hw1 Rl1 H; nia).
assert (NE2 : gd2 x < ge2 x) by (unfold rowC_z in Bd2; assert (1 <= (w+1)/2) by (apply Z.div_le_lower_bound; clear - Hw1; lia); clear - Bd2 Hh1 Hw1 Rl2 H; nia).
assert (Lg0 : gl0 x < 2 ^ 31) by (clear - Rm0 Rl0 Hh1; nia).
(* memory at the GB return *)
assert (OUTG : forall a, 0 <= a < 2 ^ 64 -> ~ scratch_k B stk regs a ->
   mbyte zsegs mem2 a = mbyte zsegs (h_mem h') a /\ (writable_at zsegs (h_mem h') a <-> writable_at zsegs mem2 a)).
{ intros a Ha Hn. unfold scratch_k in Hn. change (spZ regs) with sp in Hn.
  assert (Hn1 : ~ scratch_k B GB_STK regs1 a) by (unfold scratch_k; rewrite Hsp1; scalar_lia).
  destruct (Omem a Ha Hn1) as [O1 O2]. split; [congruence | exact O2]. }
assert (BLK : forall a, in_blk (HS L A mem md) a -> ~ GBfp_e2 (c, f) a -> ~ scratch_k B stk regs a ->
   mbyte zsegs mem2 a = mbyte zsegs mem a).
{ intros a (bp & n & Hb & Hr) Hnf Hn. cbn [h_A h_L] in Hb, Hr.
  pose proof (mr_blocks_range B MR LAWS _ _ _ _ bp n HMR Hb) as Rb.
  assert (Ha : 0 <= a < 2 ^ 64) by scalar_lia.
  pose proof (C6 bp n (a - ptr_addr L bp) Hb (Hkeep _ Hb) ltac:(scalar_lia)) as H6.
  replace (ptr_addr L bp + (a - ptr_addr L bp)) with a in H6 by scalar_lia.
  rewrite (proj1 (OUTG a Ha Hn)), (H6 Hnf).
  unfold scratch_k in Hn. change (spZ regs) with sp in Hn.
  exact (proj1 (mbyte_of_eq mem mem1 a (F1 a Ha ltac:(scalar_lia)))). }
set (dat := map (fun i => match mbyte zsegs mem2 (d + Z.of_nat i) with Some b => b | None => Z_to_bv 8 0 end) (seq 0 (Z.to_nat (sz)))).
assert (Hdat : forall i, 0 <= i < sz -> mbyte zsegs mem2 (d + i) = nth_error dat (Z.to_nat i)).
{ intros i Hi. unfold dat. rewrite nth_error_map, nth_error_seq by scalar_lia. cbn [option_map].
  replace (Z.to_nat i <? Z.to_nat (sz))%nat with true by (symmetry; apply Nat.ltb_lt; scalar_lia). cbn [option_map].
  replace (d + Z.of_nat (0 + Z.to_nat i)) with (d + i) by scalar_lia.
  assert (Hm : mbyte zsegs mem2 (d + i) = mbyte zsegs mem (d + i)).
  { apply BLK; [apply Hblk; right; scalar_lia | exact (proj1 (Hgbd (d + i) ltac:(right; scalar_lia))) |].
    apply NSC. right; right; left; scalar_lia. }
  destruct (Hrd i ltac:(scalar_lia)) as [b Hb]. cbn [hs h_mem s_mem] in Hb. rewrite Hm, Hb. reflexivity. }
assert (T4 : forall a v, (forall k, 0 <= k < 4 -> 0 <= a + k < 2 ^ 64 /\ ~ scratch_k B stk regs (a + k)) ->
   fld4 (h_mem h') a v -> fld4 mem2 a v).
{ intros a v Ha Hv k Hk. destruct (Ha (Z.of_nat k) ltac:(scalar_lia)) as [Hr Hn]. rewrite (proj1 (OUTG _ Hr Hn)). exact (Hv k Hk). }
assert (T8 : forall a v, (forall k, 0 <= k < 8 -> 0 <= a + k < 2 ^ 64 /\ ~ scratch_k B stk regs (a + k)) ->
   fld8 (h_mem h') a v -> fld8 mem2 a v).
{ intros a v Ha Hv k Hk. destruct (Ha (Z.of_nat k) ltac:(scalar_lia)) as [Hr Hn]. rewrite (proj1 (OUTG _ Hr Hn)). exact (Hv k Hk). }
assert (FC : forall k, 0 <= k < 24 -> 0 <= f + k < 2 ^ 64 /\ ~ scratch_k B stk regs (f + k))
  by (intros k Hk; split; [scalar_lia | apply NSC; right; left; unfold y216_fcells; scalar_lia]).
assert (FC2 : forall k, 0 <= k < 12 -> 0 <= f + 64 + k < 2 ^ 64 /\ ~ scratch_k B stk regs (f + 64 + k))
  by (intros k Hk; split; [scalar_lia | apply NSC; right; left; unfold y216_fcells; scalar_lia]).
assert (PLN : forall a, Y216Spec.planes x a -> 0 <= a < alloc_ceiling /\ ~ scratch_k B stk regs a /\
   ~ (errno_addr B <= a < errno_addr B + 4) /\ ~ in_blk (HS L A mem md) a).
{ intros a Ha. destruct (HplX a Ha) as (Lw1 & Lw2 & Lw3).
  unfold Y216Spec.planes in Ha. split; [scalar_lia|]. split; [|split; [exact Lw2 | exact Lw3]]. unfold scratch_k. change (spZ regs) with sp. scalar_lia. }
assert (GNS : forall a, g <= a < g + 4 -> ~ scratch_k B stk regs a) by (intros a Ha; apply NSC; left; unfold y216_cells; scalar_lia).
assert (PW2 : forall a, Y216Spec.planes x a -> writable_at zsegs mem2 a).
{ intros a Ha. destruct (PLN a Ha) as (Hr & Hn & _). apply (proj2 (OUTG a ltac:(scalar_lia) Hn)).
  destruct Ha as [Ha|[Ha|Ha]].
  + replace a with (gd0 x + (a - gd0 x)) by scalar_lia. apply (Pw0 (a - gd0 x)). scalar_lia.
  + replace a with (gd1 x + (a - gd1 x)) by scalar_lia. apply (Pw1 (a - gd1 x)). scalar_lia.
  + replace a with (gd2 x + (a - gd2 x)) by scalar_lia. apply (Pw2 (a - gd2 x)). scalar_lia. }
destruct Hok6 as (Hok5 & POI & Hpix & Hlp).
assert (PP2 : forall a, Y216Spec.planes x a -> mem2 (Z_to_bv 64 a) <> None).
{ intros a Ha. destruct (PLN a Ha) as (Hr & _).
  destruct (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.writable_off_img_present mem2 a ltac:(scalar_lia)
    (fun Hi => POI a Ha (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.in_img1_img a Hi)) (PW2 a Ha)) as [b Hb].
  change (mem2 (Z_to_bv 64 a) <> None). rewrite Hb. discriminate. }
(* ---------- the interval list of pro_lift ---------- *)
assert (SC0 : forall a n, 0 < n -> (forall y, a <= y < a + n -> ~ (sp - stk <= y < sp)) -> disj (sp - 176) 176 a n).
{ intros a n Hn H. apply disj_pts; [scalar_lia | exact Hn |]. intros y Hy1 Hy2. apply (H y Hy2). scalar_lia. }
assert (I1 : disj (sp - 176) 176 (c + 112) 8) by (apply SC0; [scalar_lia|]; intros y Hy; apply NS; left; unfold y216_cells; scalar_lia).
assert (I2 : disj (sp - 176) 176 f 24) by (apply SC0; [scalar_lia|]; intros y Hy; apply NS; right; left; unfold y216_fcells; scalar_lia).
assert (I3 : disj (sp - 176) 176 (f + 64) 12) by (apply SC0; [scalar_lia|]; intros y Hy; apply NS; right; left; unfold y216_fcells; scalar_lia).
assert (I4 : disj (sp - 176) 176 g 4) by (apply SC0; [scalar_lia|]; intros y Hy; apply NS; left; unfold y216_cells; scalar_lia).
assert (I5 : disj (sp - 176) 176 (p + 24) 12) by (apply SC0; [scalar_lia|]; intros y Hy; apply NS; left; unfold y216_cells; scalar_lia).
assert (I6 : disj (sp - 176) 176 d (sz)) by (apply SC0; [scalar_lia|]; intros y Hy; apply NS; right; right; left; scalar_lia).
assert (I7 : disj (sp - 176) 176 (gd0 x) (ge0 x - gd0 x)) by (unfold disj; clear - Ce0 Hceil NE0 Ra0 Hstk; unfold stk in *; scalar_lia).
assert (I8 : disj (sp - 176) 176 (gd1 x) (ge1 x - gd1 x)) by (unfold disj; clear - Ce1 Hceil NE1 Ra1 Hstk; unfold stk in *; scalar_lia).
assert (I9 : disj (sp - 176) 176 (gd2 x) (ge2 x - gd2 x)) by (unfold disj; clear - Ce2 Hceil NE2 Ra2 Hstk; unfold stk in *; scalar_lia).
assert (BP : forall a n, 0 < n -> (forall y, a <= y < a + n -> in_blk (HS L A mem md) y) -> forall lo hi,
   lo < hi -> (forall y, lo <= y < hi -> Y216Spec.planes x y) -> disj a n lo (hi - lo)).
{ intros a n Hn H lo hi Hlh Hp. apply disj_pts; [exact Hn | scalar_lia |]. intros y Hy1 Hy2.
  destruct (PLN y (Hp y ltac:(scalar_lia))) as (_ & _ & _ & NB). apply NB. apply H. exact Hy1. }
assert (PY : forall y, gd0 x <= y < ge0 x -> Y216Spec.planes x y) by (intros y Hy; left; exact Hy).
assert (PU : forall y, gd1 x <= y < ge1 x -> Y216Spec.planes x y) by (intros y Hy; right; left; exact Hy).
assert (PV : forall y, gd2 x <= y < ge2 x -> Y216Spec.planes x y) by (intros y Hy; right; right; exact Hy).
assert (BC : forall y, c + 112 <= y < c + 112 + 8 -> in_blk (HS L A mem md) y) by (intros y Hy; apply HfX; right; scalar_lia).
assert (BF : forall y, f <= y < f + 24 -> in_blk (HS L A mem md) y) by (intros y Hy; apply HfX; left; unfold y216_fcells; scalar_lia).
assert (BF64 : forall y, f + 64 <= y < f + 64 + 12 -> in_blk (HS L A mem md) y) by (intros y Hy; apply HfX; left; unfold y216_fcells; scalar_lia).
assert (BP32 : forall y, p + 24 <= y < p + 24 + 12 -> in_blk (HS L A mem md) y).
{ intros y Hy. destruct (Z_lt_ge_dec y (p+32)); [apply Ppacket; scalar_lia |apply Hblk; left; scalar_lia]. }
assert (BD : forall y, d <= y < d + (sz) -> in_blk (HS L A mem md) y) by (intros y Hy; apply Hblk; right; scalar_lia).
assert (I10 : disj (c + 112) 8 (gd0 x) (ge0 x - gd0 x)) by (apply BP; [scalar_lia | exact BC | exact NE0 | exact PY]).
assert (I11 : disj (c + 112) 8 (gd1 x) (ge1 x - gd1 x)) by (apply BP; [scalar_lia | exact BC | exact NE1 | exact PU]).
assert (I12 : disj (c + 112) 8 (gd2 x) (ge2 x - gd2 x)) by (apply BP; [scalar_lia | exact BC | exact NE2 | exact PV]).
assert (I13 : disj f 24 (gd0 x) (ge0 x - gd0 x)) by (apply BP; [scalar_lia | exact BF | exact NE0 | exact PY]).
assert (I14 : disj f 24 (gd1 x) (ge1 x - gd1 x)) by (apply BP; [scalar_lia | exact BF | exact NE1 | exact PU]).
assert (I15 : disj f 24 (gd2 x) (ge2 x - gd2 x)) by (apply BP; [scalar_lia | exact BF | exact NE2 | exact PV]).
assert (I16 : disj (f + 64) 12 (gd0 x) (ge0 x - gd0 x)) by (apply BP; [scalar_lia | exact BF64 | exact NE0 | exact PY]).
assert (I17 : disj (f + 64) 12 (gd1 x) (ge1 x - gd1 x)) by (apply BP; [scalar_lia | exact BF64 | exact NE1 | exact PU]).
assert (I18 : disj (f + 64) 12 (gd2 x) (ge2 x - gd2 x)) by (apply BP; [scalar_lia | exact BF64 | exact NE2 | exact PV]).
assert (I19 : disj (p + 24) 12 (gd0 x) (ge0 x - gd0 x)) by (apply BP; [scalar_lia | exact BP32 | exact NE0 | exact PY]).
assert (I20 : disj (p + 24) 12 (gd1 x) (ge1 x - gd1 x)) by (apply BP; [scalar_lia | exact BP32 | exact NE1 | exact PU]).
assert (I21 : disj (p + 24) 12 (gd2 x) (ge2 x - gd2 x)) by (apply BP; [scalar_lia | exact BP32 | exact NE2 | exact PV]).
assert (I22 : disj d (sz) (gd0 x) (ge0 x - gd0 x)) by (apply BP; [scalar_lia | exact BD | exact NE0 | exact PY]).
assert (I23 : disj d (sz) (gd1 x) (ge1 x - gd1 x)) by (apply BP; [scalar_lia | exact BD | exact NE1 | exact PU]).
assert (I24 : disj d (sz) (gd2 x) (ge2 x - gd2 x)) by (apply BP; [scalar_lia | exact BD | exact NE2 | exact PV]).
assert (I25 : disj g 4 (gd0 x) (ge0 x - gd0 x)) by (unfold disj; clear - Ce0 Hg0 NE0; lia).
assert (I26 : disj g 4 (gd1 x) (ge1 x - gd1 x)) by (unfold disj; clear - Ce1 Hg0 NE1; lia).
assert (I27 : disj g 4 (gd2 x) (ge2 x - gd2 x)) by (unfold disj; clear - Ce2 Hg0 NE2; lia).
assert (I28 : disj f 24 (f + 64) 12) by (unfold disj; scalar_lia).
Time assert (IVS : ZGbLift.ivs_pw [(sp - 176, 176); (c + 112, 8); (f, 24); (f + 64, 12); (g, 4); (p + 24, 12);
    (pvZ x sz w ht d st 9, pvZ x sz w ht d st 10 - pvZ x sz w ht d st 9); (pvZ x sz w ht d st 11, pvZ x sz w ht d st 12 - pvZ x sz w ht d st 11);
    (pvZ x sz w ht d st 13, pvZ x sz w ht d st 14 - pvZ x sz w ht d st 13); (pvZ x sz w ht d st 15, pvZ x sz w ht d st 16 - pvZ x sz w ht d st 15)]).
{ cbn [ZGbLift.ivs_pw ZGbLift.iv_all pvZ]. replace (d + sz - d) with (sz) by scalar_lia.
  repeat split. all: try exact I.
  all: match goal with H : disj _ _ _ _ |- _ => solve [clear - H; unfold disj in H; scalar_lia] end. }
(* ---------- the lift to pro_inv ---------- *)
set (E2 := ZGbLift.env_pro regs2 (@fp_regs fx2) (sv13 regs) (pvZ x sz w ht d st) dat).
assert (W72 : forall o, 0 <= o < 72 -> writable_at zsegs mem2 (sp-176+o)).
{ intros o Ho.
  assert (NSstk : ~ scratch_k B GB_STK regs1 (sp-176+o)) by (unfold scratch_k; rewrite Hsp1; clear - Ho ERL Hceil Hstk; lia).
  assert (NF : ~ GBfp_e2 (c,f) (sp-176+o)).
  { intro HF. apply (Hfp _ (or_intror (or_intror (or_intror HF)))); unfold scratch_k; left; change (spZ regs) with sp; clear - Ho Hstk; lia. }
  apply (proj2 (KEEP (sp-176+o) ltac:(pose proof alloc_ceiling_val as AC; clear - Ho Hceil Hsp63 Hstk AC; lia) NSstk NF)). apply W2stk. clear - Ho; lia. }
assert (PKD : word_mem zsegs mem2 (p+24) d).
{ intros k Hk. rewrite (BLK (p+24+Z.of_nat k)); [exact (Hd8 k Hk)|apply Ppacket; clear - Hk; lia
 |exact (proj1 (Hgbd (p+24+Z.of_nat k) ltac:(left; unfold y216_cells; clear - Hk; lia)))
 |apply NSC; left; unfold y216_cells; clear - Hk; lia]. }
assert (HS2 : st_okB zsegs E2 pro_inv (@mkst fx2 regs2 (Z_to_bv 64 GB_RET) mem2 (seg_rom zsegs))).
{ apply (@ZGbLift.pro_lift fx2 zsegs regs2 mem2 (sv13 regs) (pvZ x sz w ht d st) dat (sp-176) g c f p).
  - exact Hfrm2.
  - exact X10.
  - exact X23.
  - exact X24.
  - exact W72.
  - exact PKD.
  - cbn [pvZ]; clear - HstR; lia.
  - exact Hsp2.
  - exact X19.
  - exact X8.
  - exact X20.
  - exact X18.
  - exact X9.
  - clear - Hceil Hstk ACV; lia.
  - clear - Hsp63; lia.
  - clear - Hg0 ACV; lia.
  - exact Hg47.
  - exact Hc0.
  - clear - Hcb ACV; lia.
  - exact Hf0.
  - clear - Hfb ACV; lia.
  - clear - Hp0; lia.
  - exact Hp36.
  - intros j Hj. replace (sp-176+(72+8*Z.of_nat j)) with (spZ regs2+72+8*Z.of_nat j) by (rewrite Hsp2; ring). exact (SW2 j Hj).
  - intros i Hi. assert (Hn : ~ GBfp_e2 (c,f) (g+i)) by (apply Hgbd; left; unfold y216_cells; clear - Hi; lia).
    assert (Hs : ~ scratch_k B GB_STK regs1 (g+i)).
    { pose proof (GNS (g+i) ltac:(clear - Hi; lia)) as N. unfold scratch_k in N |- *. rewrite Hsp1. change (spZ regs) with sp in N. clear - N Hstk HGB; lia. }
    apply (proj2 (KEEP (g+i) ltac:(clear - Hg0 Hg47 Hi ACV; lia) Hs Hn)).
    apply (proj2 (mbyte_of_eq mem mem1 _ (F1 (g+i) ltac:(clear - Hg0 Hg47 Hi ACV; lia) ltac:(pose proof (GNS (g+i) ltac:(clear - Hi; lia)) as N; unfold scratch_k in N; change (spZ regs) with sp in N; clear - N; lia)))).
    destruct Hgot as (_ & _ & Hgw). exact (proj1 (Hgw i Hi)).
  - apply T4; [|exact Gw4]. intros k Hk. split; [clear - Hcb Hc0 Hk ACV; lia|apply NSC; left; unfold y216_cells; clear - Hk; lia].
  - apply T4; [|exact Gh4]. intros k Hk. split; [clear - Hcb Hc0 Hk ACV; lia|apply NSC; left; unfold y216_cells; clear - Hk; lia].
  - apply T8; [|exact Gd0]. intros k Hk. apply FC. clear - Hk; lia.
  - apply T8; [|exact Gd1]. intros k Hk. replace (f+8+k) with (f+(8+k)) by ring. apply FC. clear - Hk; lia.
  - apply T8; [|exact Gd2]. intros k Hk. replace (f+16+k) with (f+(16+k)) by ring. apply FC. clear - Hk; lia.
  - apply T4; [|exact Gl0]. intros k Hk. apply FC2. clear - Hk; lia.
  - apply T4; [|exact Gl1]. intros k Hk. replace (f+68+k) with (f+64+(4+k)) by ring. apply FC2. clear - Hk; lia.
  - apply T4; [|exact Gl2]. intros k Hk. replace (f+72+k) with (f+64+(8+k)) by ring. apply FC2. clear - Hk; lia.
  - intros k Hk. cbn [pvZ]. rewrite (BLK (p+32+Z.of_nat k)); [exact (Hs4 k Hk)|apply Hblk; left; clear - Hk; lia
    |exact (proj1 (Hgbd (p+32+Z.of_nat k) ltac:(left; unfold y216_cells; clear - Hk; lia)))|apply NSC; left; unfold y216_cells; clear - Hk; lia].
  - cbn [pvZ]; clear - W2 Hw21; lia.
  - cbn [pvZ]; clear - Hht Hh21; lia.
  - cbn [pvZ]; clear - Ra0 Ce0 NE0 ACV; lia.
  - cbn [pvZ]; clear - Ra1 Ce1 NE1 ACV; lia.
  - cbn [pvZ]; clear - Ra2 Ce2 NE2 ACV; lia.
  - cbn [pvZ]; clear - Rl0 Lg0; lia.
  - cbn [pvZ]; clear - Rl1; lia.
  - cbn [pvZ]; clear - Rl2; lia.
  - cbn [pvZ]; clear - Hsz; lia.
  - intros n Hn. cbn in Hn. repeat (destruct Hn as [<-|Hn]; [cbn [pvZ]; clear - Ra0 Ra1 Ra2 Ce0 Ce1 Ce2 NE0 NE1 NE2 Hd0 Hdsz Hsz ACV; lia|]). destruct Hn.
  - cbn [pvZ]; clear - NE0; lia.
  - cbn [pvZ]; clear - NE1; lia.
  - cbn [pvZ]; clear - NE2; lia.
  - cbn [pvZ]; clear - Hsz; lia.
  - cbn [pvZ]; intros a Ha. exact (PW2 a Ha).
  - cbn [pvZ]. unfold dat. rewrite length_map, length_seq. clear - Hsz; lia.
  - cbn [pvZ]. intros i Hi. apply Hdat. clear - Hi; lia.
  - exact IVS. }
assert (UP : forall n : nat, ((n < 20)%nat \/ (74 <= n < 100)%nat \/ (132 <= n)%nat) -> 0 <= pvZ x sz w ht d st n < 2 ^ 64 -> u E2 n = pvZ x sz w ht d st n)
 by (intros n Hn Hr; exact (ZGbLift.pro_u regs2 _ (sv13 regs) _ dat n Hn Hr)).
assert (Rpv : forall n, In n [9;10;11;12;13;14;15;16;81;82;83;84;85;86;87]%nat -> 0 <= pvZ x sz w ht d st n < 2 ^ 64).
{ intros n Hn. cbn in Hn. repeat (destruct Hn as [<-|Hn]; [cbn [pvZ]; clear - Ra0 Ra1 Ra2 Ce0 Ce1 Ce2 NE0 NE1 NE2 Hd0 Hdsz Hsz Hht Hh21 Rl0 Rl1 Rl2 Lg0 ACV; lia|]). destruct Hn. }
assert (HP : geo E2).
{ apply (ZGeoFacts.pro_geo regs2 (@fp_regs fx2) (sv13 regs) (pvZ x sz w ht d st) dat X9 X24 Rpv).
  unfold pv_geo. cbn [pvZ]. unfold rowY_z, rowC_z in LS0, LS1, LS2, Bd0, Bd1, Bd2.
  change (hw2 w) with (2*((w+1)/2)).
  repeat split; clear - W2 Hw21 Hht Hh21 HstB Hstprod LS0 LS1 LS2 Rl0 Rl1 Rl2 Lg0
    Ra0 Ra1 Ra2 Bd0 Bd1 Bd2 LR0 LR1 LR2 Hd0 Hstpkt Hdsz Ce0 Ce1 Ce2 ACV; scalar_lia. }
assert (HP2 : geo2 E2).
{ apply (pro_geo2 regs2 (@fp_regs fx2) (sv13 regs) (pvZ x sz w ht d st) dat); cbn [pvZ].
  - intros n Hn. apply Rpv. cbn in Hn. destruct Hn as [<-|[<-|[<-|[<-|[]]]]]; repeat first [left; reflexivity |right].
  - exact LR0.
  - exact LR1.
  - exact LR2. }
assert (STKP : stk_pres E2 (@mkst fx2 regs2 (Z_to_bv 64 GB_RET) mem2 (seg_rom zsegs))).
{ intros i Hi. assert (S2 : u E2 (rA 2) = sp-176) by (unfold u,E2; rewrite pro_ew by scalar_lia; exact Hsp2).
  rewrite S2. change (mem2 (Z_to_bv 64 (sp-176+i)) <> None). destruct (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.writable_off_img_present mem2 (sp-176+i)
    ltac:(clear - Hceil Hsp63 Hstk Hi ACV; lia)
    ltac:(intros Himg; apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.in_img1_img in Himg; pose proof (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.ZERO12VCodecFacts.codec_IMG_LOW _ Himg); clear - H Hceil Hstk Hi; lia)
    (W72 i ltac:(clear - Hi; lia))) as [bval Hby]. rewrite Hby. discriminate. }
assert (ROD : rod_m zsegs (@mkst fx2 regs2 (Z_to_bv 64 GB_RET) mem2 (seg_rom zsegs))).
{ intros i Hi. change (mbyte zsegs mem2 (ZCld.RO_Z+i) = seg_rom zsegs (Z_to_bv 64 (ZCld.RO_Z+i))).
  pose proof (rod_image i Hi) as RI.
  assert (NF : ~ GBfp_e2 (c,f) (ZCld.RO_Z+i)) by (apply ROFP; exact Hi).
  assert (N1 : ~ owned B L A (ZCld.RO_Z+i)) by (eapply rod_not_owned; eauto).
  assert (N2 : ~ owned B (h_L h') (h_A h') (ZCld.RO_Z+i)) by (rewrite OL, OA; eapply rod_not_owned; eauto).
  destruct (C5 _ (or_intror RI) N1 N2 ltac:(intros []) NF) as [C _].
  assert (ELO : ZCld.RO_Z+8 <= errno_addr B) by (change (CA_z12_kconst_end <= CA_z12_errno); scalar_lia).
  assert (NS1 : ~ scratch_k B GB_STK regs1 (ZCld.RO_Z+i)) by (unfold scratch_k; rewrite Hsp1; clear - Hi Hceil Hstk HGB ELO ACV; unfold ZCld.RO_Z in *; scalar_lia).
  rewrite <- (proj1 (Omem (ZCld.RO_Z+i) ltac:(unfold ZCld.RO_Z; clear - Hi; lia) NS1)), C.
  cbn [h_mem]. rewrite (proj1 (mbyte_of_eq mem mem1 _ (F1 (ZCld.RO_Z+i) ltac:(unfold ZCld.RO_Z; clear - Hi; lia) ltac:(unfold ZCld.RO_Z; clear - Hi Hceil Hstk ACV; lia)))). exact (Hrod i Hi). }
assert (RB : ro_below E2).
{ assert (D0 : ge0 x <= ZCld.RO_Z \/ ZCld.RO_Z+8 <= gd0 x).
  { apply (plane_rod_disj x (gd0 x) (ge0 x) NE0); [intros a Ha; left; exact Ha|exact POI]. }
  assert (D1 : ge1 x <= ZCld.RO_Z \/ ZCld.RO_Z+8 <= gd1 x).
  { apply (plane_rod_disj x (gd1 x) (ge1 x) NE1); [intros a Ha; right; left; exact Ha|exact POI]. }
  assert (D2 : ge2 x <= ZCld.RO_Z \/ ZCld.RO_Z+8 <= gd2 x).
  { apply (plane_rod_disj x (gd2 x) (ge2 x) NE2); [intros a Ha; right; right; exact Ha|exact POI]. }
  unfold ro_below. split.
  - cbv [AY YEND]. rewrite (UP 9%nat), (UP 10%nat) by (first [scalar_lia|cbn [pvZ]; clear - Ra0 Ce0 NE0 ACV; lia]). exact D0.
  - split.
    + cbv [AU UEND]. rewrite (UP 11%nat), (UP 12%nat) by (first [scalar_lia|cbn [pvZ]; clear - Ra1 Ce1 NE1 ACV; lia]). exact D1.
    + split.
      * cbv [AV VEND]. rewrite (UP 13%nat), (UP 14%nat) by (first [scalar_lia|cbn [pvZ]; clear - Ra2 Ce2 NE2 ACV; lia]). exact D2.
      * unfold u,E2. rewrite !pro_ew by scalar_lia. replace (Z_to_bv 5 (Z.of_nat 19)) with (19%bv : reg) by (apply bv_eq; reflexivity).
        replace (Z_to_bv 5 (Z.of_nat 2)) with (2%bv : reg) by (apply bv_eq; reflexivity). rewrite X19. fold (spZ regs2). rewrite Hsp2.
        unfold ZCld.RO_Z. clear - Hg0 Hceil Hstk ACV; lia. }
assert (PG : ZBoundary.PostGB zsegs E2 (@mkst fx2 regs2 (Z_to_bv 64 GB_RET) mem2 (seg_rom zsegs))) by exact (conj HS2 (conj HP (conj HP2 (conj STKP (conj ROD RB))))).
(* ---------- pro_inv -> QE (loop nest and epilogue), then the ret ---------- *)
destruct (ZSuccess.success_tail zsegs ZTbl.dtbl_ok_z ZBodyJoin.body_provider E2 _ PG) as (ms3 & E3 & Hm3 & HS3 & A3 & F3).
cbn [ms_mem] in F3.
pose proof success_shape as (Fepi & Frv & Fpc & Ffr & F1r & F10).
assert (Fret : ZTbl.is_ret (ss_pc (bss QE)) = true) by (rewrite Fpc; vm_compute; reflexivity).
assert (Hgin : In got_region (ss_mem (bss QE))) by (apply (nth_error_In _ 4); exact got_in_QE).
apply (SR_msteps zsegs _ ms3 md2 _ Hh2 Hlz2 Hm3).
pose proof HS3 as ((HF3 & _) & _).
pose proof (st_okF_regs_ok zsegs E3 _ ms3 HF3) as RR3.
pose proof HF3 as (Hfr3 & _ & _ & _ & Hfrm3 & _ & _ & HM3 & _).
set (regs3 := ms_regs ms3) in *. set (mem3 := ms_mem ms3) in *.
assert (EV3 : forall n, In n epi_atoms13 -> ew E3 n = ew (env_rs13 regs2 (@fp_regs fx2) (sv13 regs)) n).
{ intros n Hn. rewrite (A3 n (epi_in_base n Hn)). unfold E2. exact (pro_rs13 _ _ _ _ _ n Hn). }
assert (G1R : forall r, In r [3;4] -> getr regs2 (Z_to_bv 5 r) = getr regs (Z_to_bv 5 r)).
{ intros r0 Hrr. rewrite (P2 r0) by (cbn in Hrr; unfold callee_saved; scalar_lia). exact (Gcs r0 Hrr). }
assert (RL3 : forall (r : reg) v, sr_get (ss_regs (bss QE)) r = v -> getr regs3 r = sv_denot E3 v).
{ intros r v Hv. rewrite (RR3 r). f_equal. exact Hv. }
assert (G31 : getr regs3 1%bv = getr regs 1%bv).
{ rewrite (RL3 1%bv _ F1r), denot_off0. rewrite (EV3 73%nat) by (cbn; tauto). reflexivity. }
assert (Hret3 : ret_ok (getr regs3 1%bv)) by (rewrite G31; exact Hret).
pose proof (ZTbl.ret_step E3 (bss QE) ms3 HF3 Frv Fret Hret3) as Hm4.
apply (SR_msteps zsegs _ _ md2 _ Hh2 Hlz2 Hm4). apply SR_ret.
exists (FS (fp_of ms3) L2 A2 regs3 mem3 md2). left.
split; [unfold f_at; cbn [s_fx s_regs s_mem s_md]; change (getr (ms_regs ms3) 1%bv) with (getr regs3 1%bv); rewrite G31; reflexivity|].
assert (U89 : u E3 89 = sz).
{ unfold u. rewrite (A3 89%nat base89). fold (u E2 89). rewrite UP; [cbn [pvZ]; reflexivity | right; left; scalar_lia | cbn [pvZ]; scalar_lia]. }
assert (G310 : bv_unsigned (getr regs3 10%bv) = sz) by (rewrite <- U89; exact (size_at_leaf E3 ms3 HS3 ltac:(change (u E3 89 < 2 ^ 31); rewrite U89; clear - Hsz; lia))).
(* the frame of the run from GB_RET to RET: only the planes and the got word change *)
assert (UG : u E2 (rA 19) = g).
{ unfold u, E2. rewrite (ZGbLift.pro_ew regs2 (@fp_regs fx2) (sv13 regs) (pvZ x sz w ht d st) dat 19%nat) by scalar_lia. exact X19. }
assert (OUTB : forall a, 0 <= a < 2 ^ 64 -> ~ (g <= a < g + 4) -> ~ Y216Spec.planes x a -> ~ (sp-176 <= a < sp-104) -> mem3 (Z_to_bv 64 a) = mem2 (Z_to_bv 64 a)).
{ intros a Ha Hg Hp Hstack. unfold Y216Spec.planes in Hp. apply F3; [exact Ha | | | | rewrite UG; exact Hg | unfold u,E2; rewrite pro_ew by scalar_lia; replace (Z_to_bv 5 (Z.of_nat 2)) with (2%bv : reg) by (apply bv_eq; reflexivity); fold (spZ regs2); rewrite Hsp2; unfold scratch_k; clear - Hstack; lia];
    cbv [AY YEND AU UEND AV VEND]; rewrite !UP by (first [scalar_lia | cbn [pvZ]; scalar_lia]); cbn [pvZ]; scalar_lia. }
(* the planes are writable in the final memory (present at GB_RET; memory only grows along the run) *)
assert (PW3 : forall a, Y216Spec.planes x a -> writable_at zsegs mem3 a).
{ intros a Ha. apply pw_of.
  exact (present_msteps (@mkst fx2 regs2 (Z_to_bv 64 GB_RET) mem2 (seg_rom zsegs)) ms3 a (PP2 a Ha) Hm3). }
assert (B39 : base_val E3 (Some 39%nat) = g).
{ cbn [base_val]. rewrite (A3 39%nat base39). fold (u E2 39). exact UG. }
assert (STACKW : forall a, sp-176 <= a < sp-104 -> writable_at zsegs mem3 a).
{ intros a Ha. apply pw_of.
  apply (present_msteps (@mkst fx2 regs2 (Z_to_bv 64 GB_RET) mem2 (seg_rom zsegs)) ms3 a); [|exact Hm3].
  destruct (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.writable_off_img_present mem2 a
    ltac:(clear - Ha Hceil Hstk Hsp63 ACV; lia)
    ltac:(intro Hi; apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.in_img1_img in Hi; pose proof (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.ZERO12VCodecFacts.codec_IMG_LOW _ Hi); clear - H Ha Hceil Hstk; lia)
    ltac:(replace a with (sp-176+(a-(sp-176))) by ring; apply W72; clear - Ha; lia)) as [b Hb].
  change (mem2 (Z_to_bv 64 a) <> None). rewrite Hb. discriminate. }
split; [|split].
- (* ret_std *)
  split; [split|split].
  + exact Hfrm3.
  + intros r. exact (epi_fp13 E3 QE (@fp_regs fx) (@fp_regs fx2) (ms_fregs ms3) regs2 (sv13 regs) Hfr3 Ffr EV3
      (fun r => eq_trans (Hfx2 r) (FP1 r)) r).
  + apply (epi_regs13 E3 QE regs regs1 regs2 regs3 (@fp_regs fx2) Fepi RR3 EV3 G1R). change (spZ regs) with sp. scalar_lia.
  + apply (ZTbl.MR_after API AX L2 A2 mem2 mem3 md2 (fun a => g <= a < g + 4 \/ Y216Spec.planes x a \/ sp-176 <= a < sp-104) HMR2).
    * intros a. unfold Y216Spec.planes. scalar_lia.
    * intros y Hy. rewrite <- (Z_to_bv_bv_unsigned 64 y). apply OUTB; [apply bv_unsigned_in_range | tauto | tauto | tauto].
    * intros a [Ha|[Ha|Ha]] Ho.
      -- pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR2 Ho). scalar_lia.
      -- unfold Y216Spec.planes in Ha. rewrite <- OL, <- OA in Ho. destruct Ha as [Ha|[Ha|Ha]];
           [ destruct (Pw0 (a - gd0 x) ltac:(scalar_lia)) as [_ N] | destruct (Pw1 (a - gd1 x) ltac:(scalar_lia)) as [_ N]
           | destruct (Pw2 (a - gd2 x) ltac:(scalar_lia)) as [_ N] ]; apply N; replace (_ + (a - _)) with a by scalar_lia; exact Ho.
      -- pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR2 Ho). clear - H Ha Hceil Hstk; lia.
    * intros a [Ha|[Ha|Ha]] Hl; [clear - Hl Ha Hg0; lia |exact (PW3 a Ha)|clear - Hl Ha Hceil Hstk; lia].
- (* the scratch area is writable *)
  intros y Hx.
  destruct (Classical_Prop.classic (sp-176 <= y < sp-104)) as [Hst|Hnst]; [exact (STACKW y Hst)|].
  assert (Hy3 : mem3 (Z_to_bv 64 y) = mem2 (Z_to_bv 64 y)).
  { unfold scratch_k in Hx. cbn [s_regs sc_stk S_zero12v] in Hx. change (spZ regs) with sp in Hx.
    apply OUTB; [scalar_lia | intros Hg'; apply (GNS y Hg'); unfold scratch_k; change (spZ regs) with sp; fold stk in Hx; scalar_lia | |exact Hnst].
    intros Hp. destruct (PLN y Hp) as (_ & Hn & _). apply Hn. unfold scratch_k. change (spZ regs) with sp. fold stk in Hx. scalar_lia. }
  destruct (mbyte_of_eq mem2 mem3 y Hy3) as [_ Q6]. apply Q6.
  destruct (sk_dec GB_STK regs1 y) as [Hc|Hc]; [exact (Hscr2 y Hc)|].
  unfold scratch_k in Hx, Hc. rewrite Hsp1 in Hc. cbn [s_regs sc_stk S_zero12v] in Hx. change (spZ regs) with sp in Hx. fold stk in Hx.
  destruct Hx as [Hx|Hx]; [|exfalso; apply Hc; right; exact Hx].
  assert (Hnf : ~ GBfp_e2 (c, f) y).
  { intros Hq. apply (Hfp _ (or_intror (or_intror (or_intror Hq)))). unfold scratch_k. left. change (spZ regs) with sp. scalar_lia. }
  destruct (KEEP y ltac:(scalar_lia) ltac:(unfold scratch_k; rewrite Hsp1; exact Hc) Hnf) as [_ Q4]. apply Q4.
  apply W2stk. scalar_lia.
- (* the heap views *)
  set (eA := errno_addr B).
  set (hg := HS (h_L h') (h_A h') (mmerge (sp - stk) sp mem (h_mem h')) (h_md h')).
  set (hf := HS (h_L h') (h_A h') (mmerge (sp - stk) sp mem (mmerge eA (eA + 4) (h_mem h') mem3)) (h_md h')).
  assert (GQ : forall i, 0 <= i < 4 -> forall y : word, bv_unsigned y = g + i ->
    mmerge (sp - stk) sp mem (mmerge eA (eA + 4) (h_mem h') mem3) y = mem3 y).
  { intros i Hi y Hy. assert (~ (sp - stk <= g + i < sp)) by (intros Hs; apply (GNS (g + i)); [scalar_lia | unfold scratch_k; left; change (spZ regs) with sp; scalar_lia]).
    rewrite mmerge_out by scalar_lia. apply mmerge_out. unfold eA. scalar_lia. }
  pose proof (got_at_leaf E3 ms3 L2 A2 md2 HS3) as [GOT4 Wgot].
  assert (UG3 : u E3 (rA 19) = g).
  { exact B39. }
  change (h4 (HS L2 A2 mem3 md2) (u E3 (rA 19)) 1) in GOT4.
  change (forall i, 0 <= i < 4 -> writable_at zsegs mem3 (u E3 (rA 19)+i)) in Wgot.
  rewrite UG3 in GOT4, Wgot.
  exists hf. split.
  + split; [exact OL|]. split; [exact OA|]. split; [exact Omd|]. cbn [h_mem hf s_mem s_regs].
    intros a Ha Hn. unfold scratch_k in Hn. cbn [s_regs sc_stk S_zero12v] in Hn. change (spZ regs) with sp in Hn.
    assert (Q : forall y : word, bv_unsigned y = a -> mmerge (sp - stk) sp mem (mmerge eA (eA + 4) (h_mem h') mem3) y = mem3 y)
      by (intros y Hy; rewrite mmerge_out by scalar_lia; apply mmerge_out; unfold eA; scalar_lia).
    destruct (raw_eq mem3 _ a Ha Q) as [Rq1 Rq2]. split; [exact Rq1 | tauto].
  + cbn [sc_ret S_zero12v s_regs R_zero12v]. change (ms_regs ms3) with regs3. rewrite G310.
    right. split; [exact Haccept|]. right. right.
    assert (OKC : OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonV.c_okc dc_z (HS L A mem md) (c, f, g, p, sz, w, ht, d) hf sz).
    { unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonV.c_okc. cbn [dc_z OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonV.dc_ok1 OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonV.dc_ok2
        OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonV.dc_GBfp OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonV.dc_GBX OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonV.dc_geo
        OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonV.dc_GBok].
      split; [exact Hw1|]. split; [exact Hh1|]. split; [exact Haccept|]. split; [exact I|]. split; [reflexivity|].
      exists hg, x. split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]].
      * eapply (hframe_entry' _ _ (HS L A mem md) (HS L A mem1 md) h' hg (sp - stk) sp Hfr); cbn [h_L h_A h_md h_mem hg];
          try reflexivity.
        -- intros y Hy. apply Hm1. exact Hy.
        -- intros y Hy. apply mmerge_in. exact Hy.
        -- intros y Hy. apply mmerge_out. exact Hy.
        -- scalar_lia.
        -- exact OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.ZERO12VCodecFacts.codec_IMG_LOW.
        -- intros q n Hq. exact (mr_blocks_range B MR LAWS _ _ _ _ q n HMR Hq).
      * exact Hkeep.
      * apply (geo_of_gbok_z c f w ht x hg); [| exact LS0 | exact LS1 | exact LS2].
        apply (gbP_move _ _ c f w ht x h' hg (sp - stk) sp); [reflexivity | reflexivity | intros y Hy; apply mmerge_out; exact Hy | | exact Hgb0].
        intros a Ha. destruct Ha as [Ha|[Ha|[Ha|Ha]]].
        -- split; [scalar_lia|]. intros Hs. apply (NSC a); [right; left; unfold y216_fcells; scalar_lia | unfold scratch_k; left; change (spZ regs) with sp; scalar_lia].
        -- split; [scalar_lia|]. intros Hs. apply (NSC a); [right; left; unfold y216_fcells; scalar_lia | unfold scratch_k; left; change (spZ regs) with sp; scalar_lia].
        -- split; [scalar_lia|]. intros Hs. apply (NSC a); [left; unfold y216_cells; scalar_lia | unfold scratch_k; left; change (spZ regs) with sp; scalar_lia].
        -- destruct (PLN a Ha) as (Hr & Hn & _). split; [scalar_lia|]. intros Hs. apply Hn. unfold scratch_k. left. change (spZ regs) with sp. scalar_lia.
      * intros y Hy. exact (HplX y Hy).
      * apply (gbok_z_move (HS L A mem1 md) (HS L A mem md) h' hg c f x); [| |exact Hc0|exact Hcb|exact Hok_original].
        -- split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros a Ha. cbn [h_mem].
           exact (proj1 (mbyte_of_eq mem mem1 a (F1 a ltac:(clear - Ha ACV; lia) ltac:(clear - Ha Hceil Hstk; lia)))).
        -- split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros a Ha. cbn [h_mem hg].
           assert (Q : forall y : word, bv_unsigned y = a -> mmerge (sp-stk) sp mem (h_mem h') y = h_mem h' y).
           { intros y Hy. apply mmerge_out. clear - Ha Hy Hceil Hstk; lia. }
           exact (eq_sym (proj1 (raw_eq (h_mem h') _ a ltac:(clear - Ha ACV; lia) Q))).
      * split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. cbn [h_mem hg hf].
        intros a Ha Hn. destruct (zdec (sp - stk) a sp) as [W|W].
        -- assert (Q : forall y : word, bv_unsigned y = a -> mmerge (sp - stk) sp mem (mmerge eA (eA + 4) (h_mem h') mem3) y =
                          mmerge (sp - stk) sp mem (h_mem h') y)
             by (intros y Hy; rewrite !mmerge_in by scalar_lia; reflexivity).
           exact (raw_eq _ _ a Ha Q).
        -- destruct (zdec eA a (eA + 4)) as [Er|Er].
           ++ assert (Q : forall y : word, bv_unsigned y = a -> mmerge (sp - stk) sp mem (mmerge eA (eA + 4) (h_mem h') mem3) y =
                            mmerge (sp - stk) sp mem (h_mem h') y)
                by (intros y Hy; rewrite (mmerge_out (sp - stk) sp mem (mmerge eA (eA + 4) (h_mem h') mem3)) by scalar_lia;
                    rewrite (mmerge_out (sp - stk) sp mem (h_mem h')) by scalar_lia; apply mmerge_in; scalar_lia).
              exact (raw_eq _ _ a Ha Q).
           ++ assert (Q1 : forall y : word, bv_unsigned y = a -> mmerge (sp - stk) sp mem (h_mem h') y = h_mem h' y)
                by (intros y Hy; apply mmerge_out; scalar_lia).
              assert (Q2 : forall y : word, bv_unsigned y = a -> mmerge (sp - stk) sp mem (mmerge eA (eA + 4) (h_mem h') mem3) y = mem3 y)
                by (intros y Hy; rewrite mmerge_out by scalar_lia; apply mmerge_out; scalar_lia).
              destruct (raw_eq _ _ a Ha Q1) as [A1' A2']. destruct (raw_eq _ _ a Ha Q2) as [B1 B2'].
              assert (Hn1 : ~ scratch_k B GB_STK regs1 a) by (unfold scratch_k; rewrite Hsp1; unfold eA in Er; scalar_lia).
              destruct (Omem a Ha Hn1) as [O1 O2].
              assert (M3 : mem3 (Z_to_bv 64 a) = mem2 (Z_to_bv 64 a)) by (apply OUTB; [exact Ha | tauto | tauto | clear - W Hstk; lia]).
              destruct (mbyte_of_eq mem2 mem3 a M3) as [M3a M3b].
              rewrite A1', B1, M3a. split; [congruence|]. rewrite <- A2', <- B2', <- M3b. tauto.
      * (* *got_frame = 1 *)
        intros k Hk. cbn [h_mem hf].
        assert (Hga : 0 <= g + Z.of_nat k < 2 ^ 64) by scalar_lia.
        rewrite (proj1 (raw_eq mem3 _ _ Hga (GQ (Z.of_nat k) ltac:(scalar_lia)))).
        exact (GOT4 k Hk).
      * (* the got_frame bytes stay writable *)
        intros i Hi. cbn [h_mem hf].
        apply (proj2 (raw_eq mem3 _ (g + i) ltac:(scalar_lia) (GQ i Hi))). exact (Wgot i Hi).
      * (* the planes stay writable user memory *)
        assert (PH : forall a, Y216Spec.planes x a -> writable_at zsegs (h_mem hf) a).
        { intros a Ha. destruct (PLN a Ha) as (Hr & Hn & Ne & _). cbn [h_mem hf].
          assert (Q : forall y : word, bv_unsigned y = a -> mmerge (sp - stk) sp mem (mmerge eA (eA + 4) (h_mem h') mem3) y = mem3 y).
          { intros y Hy. rewrite mmerge_out by (unfold scratch_k in Hn; change (spZ regs) with sp in Hn; scalar_lia).
            apply mmerge_out. unfold eA. scalar_lia. }
          apply (proj2 (raw_eq mem3 _ a ltac:(scalar_lia) Q)). exact (PW3 a Ha). }
        cbn [h_L h_A hf]. unfold hrange.
        split; [|split]; (split; [scalar_lia|]; split; [scalar_lia|]); intros i Hi;
          (split; [apply PH; unfold Y216Spec.planes; scalar_lia|]).
        -- exact (proj2 (Pw0 i Hi)).
        -- exact (proj2 (Pw1 i Hi)).
        -- exact (proj2 (Pw2 i Hi)). }
    (* both discard bits *)
    destruct (Classical_Prop.classic (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonV.pkt_disc (HS L A mem md) (c, f, g, p, sz, w, ht, d))) as [Hd|Hd].
    * right. split; [exact OKC | exact Hd].
    * left. split; [exact OKC | exact Hd].
Time Qed.

(* the call itself (the buffer contract through CallSite.call_site), the failure arm (rf_ro to the ret, case_fail) and
   the success arm (gb_ok) *)
Theorem gb_site : SR zsegs (mkCfg (@mkst fx1 regs1 (Z_to_bv 64 FF_GET_BUFFER) mem1 (seg_rom zsegs)) md)
    (fc_out (to_fc API SZ) (FS fx L A regs mem md) (c, f, g, p, sz, w, ht, d)).
Proof.
pose proof Haux as (Ppacket & DPF & DPF64 & DPD & ROFP).
pose proof Hpre as ((Hfrm & Harg & Hcp) & Hfp0 & HY).
pose proof (proj1 (proj2 Haccept)) as Hht.
pose proof Haccept as (W2 & _ & Hneed).
pose proof Hstride as (HstB & Hstpkt & HstR & Hstprod).
destruct HY as (H3 & Hdinv & Hrod & Hsep).
pose proof (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.PreP.cpreF3_cpreF _ _ _ _ H3) as Hy.
assert (Hfp : forall x, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonWX.canon_fp PAD_z (HS L A mem md) (c,f,g,p,sz,w,ht,d) x -> ~ scratch_k B STK_Z regs x) by (intros a Ha; apply Hfp0; left; exact Ha).
cbn [s_fx s_L s_A s_regs s_mem s_md hs h_L h_A h_mem h_md sc_stk sc_a sc_fp sc_pre S_zero12v] in Hfrm, Harg, Hcp, Hfp, Hy.
cbv beta iota delta [OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonWX.canon_fp] in Hfp.
set (stk := STK_Z) in *. assert (Hstk : stk = 8800) by exact STK_Z_val. pose proof GB_STK_val as HGB. pose proof ERRNO_LOW as ERL.
pose proof Hcp as (HMR & _).
destruct Hcp as (_ & HWF & Hbd & Hret & Hsp16 & Hceil & Hsp63 & Hstkw & Htp & Herr & _).
unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.PreP.cpreF in Hy. unfold PAD_z in Hy, Hfp. rewrite !Z.add_0_r in Hy, Hfp.
destruct Hy as (Hw4 & Hh4 & Hdims & Hd8 & Hs4 & Hsz & Hgot & D1 & D2 & D3 & Hc0 & Hp0 & Hp36 & Hc120 & Hd0 & Hdsz & Hrd & Hgbd
  & Hinit & Hlog & Hgbp & Hg0 & Hg47 & _).
pose proof Hpre as ((_ & _ & Hcp0) & _).
pose proof Hcp0 as (_ & _ & _ & _ & _ & _ & _ & Hstkw0 & _).
destruct (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.OkHelpP.dims_g_rng w ht Hdims) as [Hw21 Hh21]. pose proof Hdims as (Hw0 & Hh0 & _).
pose proof YM05.alloc_ceiling_val as ACV.
set (sp := spZ regs) in *.
pose proof (bv_unsigned_in_range 64 (getr regs 2)) as Rsp. change (bv_modulus 64) with (2 ^ 64) in Rsp. fold sp in Rsp.
assert (Hm1 : forall y : word, ~ (sp - stk <= bv_unsigned y < sp) -> mem1 y = mem y).
{ intros y Hy. apply F1w. clear - Hy Hstk; lia. }
assert (F1 : forall a, 0 <= a < 2 ^ 64 -> ~ (sp - stk <= a < sp) -> mem1 (Z_to_bv 64 a) = mem (Z_to_bv 64 a)).
{ intros a Ha Hn. apply Hm1. rewrite U64 by exact Ha. exact Hn. }
assert (NS : forall x, (y216_cells c g p x \/ y216_fcells f x \/ d <= x < d + sz \/ GBfp_e2 (c, f) x) -> ~ (sp - stk <= x < sp)).
{ intros x Hx Hs. apply (Hfp x Hx). unfold scratch_k. left. exact Hs. }
assert (F1c : forall a, y216_cells c g p a -> mbyte zsegs mem1 a = mbyte zsegs mem a).
{ intros a Ha. pose proof (NS a ltac:(tauto)) as Hn. unfold y216_cells in Ha.
  assert (Hr : 0 <= a < 2 ^ 64) by scalar_lia.
  exact (proj1 (mbyte_of_eq mem mem1 a (F1 a Hr ltac:(scalar_lia)))). }
(* ---------- the call of ff_get_buffer, by its contract ---------- *)
apply (call_site API AX ERRNO_LOW SG FF_GET_BUFFER (c, f, w, ht) _ fx1 L A md regs regs1 mem mem1 stk 176 GB Hcp0);
  cbn [sc_stk sc_a sc_pre sc_fp sc_ret sc_exit OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FfgbGenP.S_ff_get_bufferP];
  [scalar_lia | reflexivity | scalar_lia | scalar_lia | exact Hsp1 | exact F1w | exact W2stk | rewrite G1; vm_compute; reflexivity
  | exact (Gcs 4 ltac:(cbn; tauto)) | exact Hfrm1 | | cbn in Hinit; exact Hinit | intros ? ? ? [] | | |].
{ intros i v Hn Hi. destruct i as [|[|[|i]]]; cbn [nth_error] in Hn; try (destruct i; discriminate); injection Hn as <-.
  + replace (Z_to_bv 5 (10 + Z.of_nat 0)) with (10%bv : reg) by (apply bv_eq; reflexivity). exact G10.
  + replace (Z_to_bv 5 (10 + Z.of_nat 1)) with (11%bv : reg) by (apply bv_eq; reflexivity). exact G11.
  + replace (Z_to_bv 5 (10 + Z.of_nat 2)) with (12%bv : reg) by (apply bv_eq; reflexivity). exact G12. }
{ split; [|split; [|split; [|split; [scalar_lia | scalar_lia]]]].
  + apply (GB_local (HS L A mem md) (HS L A mem1 md) (c, f)); [|exact Hgbp].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros a Ha. cbn [h_mem].
    assert (Hm : mem1 (Z_to_bv 64 a) = mem (Z_to_bv 64 a)) by (apply F1; scalar_lia).
    exact (eq_sym (proj1 (mbyte_of_eq mem mem1 a Hm))).
  + intros k Hk. cbn [h_mem]. rewrite F1c by (unfold y216_cells; right; left; scalar_lia). exact (Hw4 k Hk).
  + intros k Hk. cbn [h_mem]. rewrite F1c by (unfold y216_cells; right; left; scalar_lia). exact (Hh4 k Hk). }
{ intros x Hx. pose proof (Hfp x (or_intror (or_intror (or_intror Hx)))) as Hn.
  unfold scratch_k in Hn |- *. rewrite Hsp1. change (spZ regs) with sp in Hn. scalar_lia. }
intros MR1 fx2 L2 A2 regs2 mem2 md2 h' Hfrm2 Hfx2 Hpres2 HMR2 Hscr2 OL OA Omd Omem Hret2.
rewrite G1.
destruct Hret2 as (Hfr & Hkeep & Hout2).
destruct Hout2 as [(Hneg & Hfail) | (Hr0 & x & Hgb & HplX & Hok)]; cycle 1.
{ (* ff_get_buffer succeeded *)
  exact (gb_ok fx2 L2 A2 regs2 mem2 md2 h' x MR1 Hfrm2 Hfx2 Hpres2 HMR2 Hscr2 OL OA Omd Omem Hfr Hkeep Hr0 Hgb HplX Hok). }
(* ---------- ff_get_buffer failed: rf_ro to the ret ---------- *)
assert (P2 : forall r, callee_saved r -> getr regs2 (Z_to_bv 5 r) = getr regs1 (Z_to_bv 5 r)) by exact Hpres2.
assert (Hsp2 : spZ regs2 = sp - 176).
{ unfold spZ. pose proof (P2 2 ltac:(unfold callee_saved; scalar_lia)) as H. replace (Z_to_bv 5 2) with (2%bv : reg) in H by (apply bv_eq; reflexivity).
  rewrite H. exact Hsp1. }
pose proof Hfr as (HWF' & Hbd' & Hpa' & Hvm' & C5 & C6). cbn [h_L h_A h_mem h_md] in C5, C6, Hpa'.
assert (KEEP : forall a, alloc_ceiling <= a < 2 ^ 64 -> ~ scratch_k B GB_STK regs1 a -> ~ GBfp_e2 (c, f) a ->
  mbyte zsegs mem2 a = mbyte zsegs mem1 a /\ (writable_at zsegs mem1 a <-> writable_at zsegs mem2 a)).
{ intros a Ha Hn Hnf. destruct (Omem a ltac:(scalar_lia) Hn) as [O1 O2].
  assert (No1 : ~ owned B L A a) by (intros Ho; pose proof (mr_owned_low B MR LAWS _ _ _ _ a MR1 Ho); scalar_lia).
  assert (No2 : ~ owned B (h_L h') (h_A h') a) by (rewrite OL, OA; intros Ho; pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR2 Ho); scalar_lia).
  assert (NX : ~ GBX_e (c, f) a) by (intros HX; apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FfgbJoinP.GBX_e_low in HX; scalar_lia).
  destruct (C5 a (or_introl Ha) No1 No2 NX Hnf) as [S1 S2]. split; [congruence|]. rewrite S2. exact O2. }
assert (SW2 : forall j, (j < 13)%nat -> fld8 mem2 (spZ regs2 + 72 + 8 * Z.of_nat j) (bv_unsigned (sv13 regs j))).
{ intros j Hj k Hk. rewrite Hsp2.
  assert (Ha : alloc_ceiling <= sp - 176 + 72 + 8 * Z.of_nat j + Z.of_nat k < 2 ^ 64) by scalar_lia.
  assert (Hn : ~ scratch_k B GB_STK regs1 (sp - 176 + 72 + 8 * Z.of_nat j + Z.of_nat k)) by (unfold scratch_k; rewrite Hsp1; scalar_lia).
  assert (Hnf : ~ GBfp_e2 (c, f) (sp - 176 + 72 + 8 * Z.of_nat j + Z.of_nat k)).
  { intros Hx. apply (Hfp _ (or_intror (or_intror (or_intror Hx)))). unfold scratch_k. left. change (spZ regs) with sp. scalar_lia. }
  rewrite (proj1 (KEEP _ Ha Hn Hnf)). exact (SW1 j Hj k Hk). }
destruct (mr_model B MR LAWS _ _ _ _ HMR2) as (Hh2 & Hlz2 & _).
set (E2 := env_rs13 regs2 (@fp_regs fx2) (sv13 regs)).
assert (HS2 : st_okB zsegs E2 rf_ro (@mkst fx2 regs2 (Z_to_bv 64 GB_RET) mem2 (seg_rom zsegs))).
{ apply (rs_lift_ro regs2 mem2 (sv13 regs) GB_RET (mkFacts [] [mkAC BC_LT (SOff (rA 10) 0) (SLit 0)] [])); [exact Hfrm2 | scalar_lia | scalar_lia | exact SW2 |].
  split; [exact I|]. split; [|exact I]. split; [|exact I]. unfold acond_ok. cbn [ac_c ac_a ac_b branch_taken].
  unfold bv_lts. apply Z.ltb_lt. rewrite denot_off0. unfold E2, env_rs13. cbn [ew sv_denot].
  cbv [rA andb Nat.leb Nat.ltb Nat.sub Nat.add]. replace (Z_to_bv 5 (Z.of_nat 10)) with (10%bv : reg) by (apply bv_eq; reflexivity).
  rewrite <- (bv_swrap_bv_signed_eq (getr regs2 10%bv)) || idtac. exact Hneg. }
destruct (exploreB_frame zsegs dtbl ZTbl.dtbl_ok_z _ _ _ rf_ro _ E2 _ (rf_ro_eq zsegs) HS2 ltac:(vm_compute; reflexivity))
  as (Lf3 & ms3 & E3 & HL3 & Hm3 & HS3 & HA3 & _ & _ & _ & Hf3).
rewrite rf_one in HL3. destruct HL3 as [<-|[]].
apply (SR_msteps zsegs _ ms3 md2 _ Hh2 Hlz2 Hm3).
pose proof HS3 as ((HF3 & _) & _).
pose proof (st_okF_regs_ok zsegs E3 _ ms3 HF3) as RR3.
set (regs3 := ms_regs ms3) in *. set (mem3 := ms_mem ms3) in *.
assert (EA3 : forall n, (n < 200)%nat -> ew E3 n = ew E2 n) by exact (proj1 HA3).
assert (M32 : forall x : word, mem3 x = mem2 x).
{ intros x. rewrite <- (Z_to_bv_bv_unsigned 64 x). apply Hf3; [apply bv_unsigned_in_range|]. split.
  - intros t Ht. cbn in Ht. destruct Ht as [<-|[]]. cbn. scalar_lia.
  - intros q []. }
assert (RL3 : forall (r : reg) v, sr_get (ss_regs (bss Lrf)) r = v -> getr regs3 r = sv_denot E3 v).
{ intros r v Hv. rewrite (RR3 r). f_equal. exact Hv. }
assert (G31 : getr regs3 1%bv = getr regs 1%bv).
{ rewrite (RL3 1%bv (SOff 73 0)) by (vm_compute; reflexivity). rewrite denot_off0, EA3 by scalar_lia. reflexivity. }
assert (Hret3 : ret_ok (getr regs3 1%bv)) by (rewrite G31; exact Hret).
pose proof (ZTbl.ret_step E3 (bss Lrf) ms3 HF3 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) Hret3) as Hm4.
apply (SR_msteps zsegs _ _ md2 _ Hh2 Hlz2 Hm4). apply SR_ret.
exists (FS (fp_of ms3) L2 A2 regs3 mem3 md2). left.
split; [unfold f_at; cbn [s_fx s_regs s_mem s_md]; change (getr (ms_regs ms3) 1%bv) with (getr regs3 1%bv); rewrite G31; reflexivity|].
pose proof HF3 as (Hfr3 & _ & _ & _ & Hfrm3 & _).
assert (G310 : bv_unsigned (getr regs3 10%bv) = bv_unsigned (getr regs2 10%bv)).
{ rewrite (RL3 10%bv (SOff 30 0)) by (vm_compute; reflexivity). rewrite denot_off0, EA3 by scalar_lia. reflexivity. }
split; [|split].
- split; [split|split].
  + exact Hfrm3.
  + intros r. exact (epi_fp13 E3 Lrf (@fp_regs fx) (@fp_regs fx2) (ms_fregs ms3) regs2 (sv13 regs) Hfr3
      ltac:(vm_compute; reflexivity) (fun n Hn => EA3 n (epi_lt200 n Hn)) (fun r => eq_trans (Hfx2 r) (FP1 r)) r).
  + apply (epi_regs13 E3 Lrf regs regs1 regs2 regs3 (@fp_regs fx2) epi_Lrf RR3 (fun n Hn => EA3 n (epi_lt200 n Hn))).
    * intros r0 Hrr. rewrite (P2 r0) by (cbn in Hrr; unfold callee_saved; scalar_lia). exact (Gcs r0 Hrr).
    * change (spZ regs) with sp. scalar_lia.
  + apply (ZTbl.MR_after API AX L2 A2 mem2 mem3 md2 (fun _ => False) HMR2); [tauto | intros x _; apply M32 | tauto | tauto].
- intros x Hx. destruct (mbyte_of_eq mem2 mem3 x (M32 _)) as [_ Q6]. apply Q6.
  destruct (sk_dec GB_STK regs1 x) as [Hc|Hc]; [exact (Hscr2 x Hc)|].
  unfold scratch_k in Hx, Hc. rewrite Hsp1 in Hc. cbn [s_regs sc_stk S_zero12v] in Hx. change (spZ regs) with sp in Hx. fold stk in Hx.
  destruct Hx as [Hx|Hx]; [|exfalso; apply Hc; right; exact Hx].
  assert (Hnf : ~ GBfp_e2 (c, f) x).
  { intros Hq. apply (Hfp _ (or_intror (or_intror (or_intror Hq)))). unfold scratch_k. left. change (spZ regs) with sp. scalar_lia. }
  destruct (KEEP x ltac:(scalar_lia) ltac:(unfold scratch_k; rewrite Hsp1; exact Hc) Hnf) as [_ Q4]. apply Q4.
  apply W2stk. scalar_lia.
- set (h'' := HS (h_L h') (h_A h') (mmerge (sp - stk) sp mem (h_mem h')) (h_md h')).
  exists h''. split.
  + split; [exact OL|]. split; [exact OA|]. split; [exact Omd|]. cbn [h_mem h'' s_mem s_regs].
    intros a Ha Hn. unfold scratch_k in Hn. cbn [s_regs sc_stk S_zero12v] in Hn. change (spZ regs) with sp in Hn.
    assert (Q : forall x : word, bv_unsigned x = a -> mmerge (sp - stk) sp mem (h_mem h') x = h_mem h' x)
      by (intros y Hy; apply mmerge_out; scalar_lia).
    destruct (raw_eq (h_mem h') _ a Ha Q) as [Rq1 Rq2].
    assert (Hn1 : ~ scratch_k B GB_STK regs1 a) by (unfold scratch_k; rewrite Hsp1; scalar_lia).
    destruct (Omem a Ha Hn1) as [O1 O2]. destruct (mbyte_of_eq mem2 mem3 a (M32 _)) as [Q5 Q6].
    split; [congruence|]. rewrite <- Rq2, O2. exact Q6.
  + cbn [sc_ret S_zero12v s_regs R_zero12v]. change (ms_regs ms3) with regs3. rewrite G310.
    right. split; [exact Haccept|].
    assert (FM : GBfail_fuzz3 (HS L A mem md) (c, f) h'' (bv_unsigned (getr regs2 10%bv))).
    { eapply (GBfail_fuzz3_move (HS L A mem md) (HS L A mem1 md) h' h'' (c, f) _ (sp - stk) sp); cbn [h_L h_A h_md h_mem h''];
        try reflexivity.
      -- intros y Hy. apply Hm1. exact Hy.
      -- intros y Hy. apply mmerge_in. exact Hy.
      -- intros y Hy. apply mmerge_out. exact Hy.
      -- scalar_lia.
      -- scalar_lia.
      -- scalar_lia.
      -- exact Hfail. }
    unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonWG.case_fail. cbn [OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonV.cfc].
    destruct (tfail3_of_fuzz3 _ _ _ _ _ FM) as [T|T]; [left | right; left]; exact T.
Qed.

End site.
End y.
End NativeWorldImage.
