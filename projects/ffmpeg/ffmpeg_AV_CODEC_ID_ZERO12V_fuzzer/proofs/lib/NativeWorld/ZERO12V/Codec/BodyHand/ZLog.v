From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZScalar.
(* SCRATCH (runs/v210x-body-hand link 3; rule 9).  The entry of ZERO12V decode_frame and the end theorem.
   The entry run VEng.entE has three leaves (VPk4):
     Lg  FF_GET_BUFFER   T >= sz and sz >= T (exact size)          -> VSite.gb_site with base memory m0 = mem
     Lq  RQ (avpriv_request_sample)   T < sz and sz >= T (padded)  -> hypothesis RQ, rs_lift7, rqE, VSite.gb_site
                                                                       with base memory m0 = memory after the call
     La  AV_LOG          sz < T (short)                            -> av_log's contract, rsE, the ret (case_inval)
   where T = thr_sv, the compiler's reciprocal division, = need_v w ht = floor (8 w ht / 3) (thr_val).
   log_tail is AURA2's A2Impl2.log_tail ported (7 saved words, 64-byte frame).
   NAMED HYPOTHESES: GB, GB_local (VSite) and RQ (RQ_frame below).  RQ_local is not needed: the precondition of RQ is
   av_log_pre, whose locality is the installed lemma AvLog.av_log_pre_local. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From Stdlib Require Import ZArith NArith List Lia Bool.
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
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonWX OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Sites Require Import Zero12vBody.  (* pipe1: code/data sites by name (layer lint) *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbHarness GbFuzz2 GbFuzz3.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FfgbGenP OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.FfgbEP.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbCsNeg OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbUnrefN.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZBr ZEng ZTbl ZImpl1 ZSpec ZSiteTools ZEntry ZEntryLeaves ZRefusal.
Import ListNotations. Open Scope Z_scope.
Section defs. Context {fx : FPState}.
Definition log_shape (L : bx) (fmt : Z) : Prop := stk_shape L /\ ss_pc (bss L) = AV_LOG /\
 sr_get (ss_regs (bss L)) 1%bv = SLit LOG_RET /\
 sr_get (ss_regs (bss L)) 2%bv = SOff 2 (-176) /\
 sr_get (ss_regs (bss L)) 10%bv = SOff 10 0 /\
 sr_get (ss_regs (bss L)) 11%bv = SLit 16 /\
 sr_get (ss_regs (bss L)) 12%bv = SLit fmt /\
 (forall n, In n [3;4]%nat -> sr_get (ss_regs (bss L)) (Z_to_bv 5 (Z.of_nat n)) = SOff n 0).
Lemma log_shapes : forall L, In L entLeaves -> ss_pc (bss L) = AV_LOG -> exists fmt, log_shape L fmt.
Proof.
intros L HL PC. pose proof (stk_ent L HL) as ST.
rewrite ent_ten in HL. apply in_map_iff in HL as (i & <- & Hi). apply in_seq in Hi.
do 10 (destruct i as [|i]; [first [
  exists CA_y216_log_fmt; unfold log_shape; split; [exact ST|]; vm_compute; repeat split; intros n [<-|[<-|[]]]; reflexivity
 |exists CA_z12_logfmt_b; unfold log_shape; split; [exact ST|]; vm_compute; repeat split; intros n [<-|[<-|[]]]; reflexivity
 |vm_compute in PC; discriminate]|]). clear - Hi; lia.
Qed.
End defs.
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
Local Notation SL := (@S_av_log native_image_ctx AL_STK av_log_pre) (only parsing).
Local Notation LOG := (@av_log_holds native_image_ctx rc API AX ERRNO_LOW) (only parsing).
Lemma STK_Z_val : STK_Z = 8800. Proof. reflexivity. Qed.
Lemma log_tail : forall (fx : FPState) L A regs mem md c f g p sz w ht d t E1 ms1 Lf fmt,
  fc_pre (to_fc API SZ) (FS fx L A regs mem md) (c, f, g, p, sz, w, ht, d) ->
  ~ accepts_z w ht sz ->
  log_shape Lf fmt ->
  st_okB zsegs E1 Lf ms1 -> env_agree 210 (h_env regs fp_regs (xs5 w ht d sz t)) E1 ->
  frameS (h_env regs fp_regs (xs5 w ht d sz t)) (skB ent_inv) (xbB ent_inv) mem (ms_mem ms1) ->
  SR zsegs (mkCfg ms1 md) (fc_out (to_fc API SZ) (FS fx L A regs mem md) (c, f, g, p, sz, w, ht, d)).
Proof.
intros fx L A regs mem md c f g p sz w ht d t E1 ms1 Lf fmt Hpre Hcase LS HS1 HA1 Hf1.
pose proof Hpre as ((Hfrm & Harg & Hcp) & Hfp & Hy).
cbn [s_fx s_L s_A s_regs s_mem s_md hs h_L h_A h_mem h_md sc_stk sc_a sc_fp sc_pre S_zero12v] in Hfrm, Harg, Hcp, Hfp, Hy.
set (stk := STK_Z) in *. assert (Hstk : stk = 8800) by exact STK_Z_val. assert (HAL : AL_STK = 6320) by reflexivity. pose proof ERRNO_LOW as ERL.
set (E0 := h_env regs fp_regs (xs5 w ht d sz t)) in *.
pose proof Hcp as Hcp0.
destruct (mr_model B MR LAWS _ _ _ _ (proj1 Hcp)) as (Hh0 & Hlz & Hmat).
destruct Hcp as (_ & HWF & Hbd & Hret & Hsp16 & Hceil & Hsp63 & Hstkw & Htp & Herr & _).
destruct Hy as (H3 & HD & HR & DP).
pose proof (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.PreP.cpreF3_cpreF _ _ _ _ H3) as Hy.
unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.PreP.cpreF in Hy.
destruct Hy as (Hw4 & Hh4 & Hdims & Hd8 & Hs4 & Hsz & Hgot & D1 & D2 & D3 & Hc0 & Hp0 & Hp36 & Hc120 & Hd0 & Hdsz & Hrd & Hgbd & Hinit & Hlog & _).
pose proof YM05.alloc_ceiling_val as ACV.
set (sp := spZ regs) in *.
pose proof (bv_unsigned_in_range 64 (getr regs 2)) as Rsp. change (bv_modulus 64) with (2 ^ 64) in Rsp. fold sp in Rsp.
destruct LS as (ST & PC & RA & SP & R10 & R11 & R12 & CS).
destruct (ent_leaf Lf regs mem (xs5 w ht d sz t) E1 ms1 ST HS1 HA1 Hf1) as (F1 & W2stk & SW1).
pose proof ST as (_ & _ & _ & _ & _ & Hrv & Hfs).
pose proof HS1 as ((HF1 & HX1) & _).
pose proof HF1 as (Hfr1 & Hpc1 & Hsv1 & Hrs1 & Hfrm1 & Hrom1 & _ & HM1 & HG1).
assert (EA : forall n, (n < 210)%nat -> ew E1 n = ew E0 n) by exact (proj1 HA1).
assert (FP1 : forall r, reg_get (@fp_regs (fp_of ms1)) r = reg_get (@fp_regs fx) r).
{ intros r. change (@fp_regs (fp_of ms1)) with (ms_fregs ms1). change (ss_fregs (bss Lf)) with (ss_fregs (sx_ss (bx_e Lf))) in Hfs. rewrite (Hfr1 r), Hfs, frs_get, denot_off0, EA by (pose proof (ridx_lt32 r); scalar_lia).
  unfold E0. rewrite h_ew_fp by apply ridx_lt32. rewrite ridx_bv. reflexivity. }
set (regs1 := ms_regs ms1) in *. set (mem1 := ms_mem ms1) in *.
assert (G1 : getr regs1 1%bv = Z_to_bv 64 LOG_RET) by exact (leaf_l Lf E1 ms1 1 LOG_RET HS1 RA ltac:(scalar_lia)).
assert (G2 : getr regs1 2%bv = Z_to_bv 64 (sp - 176)).
{ pose proof HS1 as ((HF1' & _) & _). pose proof (st_okF_regs_ok zsegs E1 _ ms1 HF1') as RR1. rewrite (RR1 2%bv).
  replace (sr_get (ss_regs (bss Lf)) 2%bv) with (SOff 2 (-176)) by (symmetry; exact SP). cbn [sv_denot].
  rewrite (EA 2%nat) by scalar_lia. unfold E0. rewrite h_ew_r by scalar_lia. reflexivity. }
assert (Gk : forall (n : nat), (n < 32)%nat -> sr_get (ss_regs (bss Lf)) (Z_to_bv 5 (Z.of_nat n)) = SOff n 0 ->
  getr regs1 (Z_to_bv 5 (Z.of_nat n)) = getr regs (Z_to_bv 5 (Z.of_nat n))).
{ intros n Hn Hv. exact (leaf_r Lf regs (xs5 w ht d sz t) E1 ms1 n n HS1 HA1 Hv Hn Hn). }
assert (G10 : getr regs1 10%bv = Z_to_bv 64 c).
{ transitivity (getr regs (Z_to_bv 5 (Z.of_nat 10))); [exact (Gk 10%nat ltac:(scalar_lia) R10) | exact (Harg 0%nat c eq_refl ltac:(scalar_lia))]. }
assert (G11 : getr regs1 11%bv = Z_to_bv 64 16) by exact (leaf_l Lf E1 ms1 11 16 HS1 R11 ltac:(scalar_lia)).
assert (G12 : getr regs1 12%bv = Z_to_bv 64 fmt) by exact (leaf_l Lf E1 ms1 12 fmt HS1 R12 ltac:(scalar_lia)).
assert (G4 : getr regs1 4%bv = getr regs 4%bv) by exact (Gk 4%nat ltac:(scalar_lia) (CS 4%nat (or_intror (or_introl eq_refl)))).
assert (Hsp1 : spZ regs1 = sp - 176) by (unfold spZ; rewrite G2; apply U64; scalar_lia).
assert (F1w : forall x : word, ~ (sp - 176 <= bv_unsigned x < sp) -> mem1 x = mem x).
{ intros x Hx. rewrite <- (Z_to_bv_bv_unsigned 64 x). apply F1; [apply bv_unsigned_in_range | exact Hx]. }
(* ---------- the call of av_log, by its contract ---------- *)
rewrite (st_okF_mkst zsegs E1 _ ms1 HF1 Hrv). unfold bss in PC. rewrite PC.
apply (call_site API AX ERRNO_LOW SL AV_LOG (c, 16, fmt) _ (fp_of ms1) L A md regs regs1 mem mem1 stk 176 LOG Hcp0);
  cbn [sc_stk sc_a sc_pre sc_fp sc_ret sc_exit S_av_log];
  [scalar_lia | reflexivity | scalar_lia | scalar_lia | exact Hsp1 | exact F1w | exact W2stk | rewrite G1; vm_compute; reflexivity
  | exact G4 | exact Hfrm1 | | cbn in Hinit; exact Hinit | intros ? ? ? [] | | intros x [] |].
{ intros i v Hn Hi. destruct i as [|[|[|i]]]; cbn [nth_error] in Hn; try (destruct i; discriminate); injection Hn as <-.
  + replace (Z_to_bv 5 (10 + Z.of_nat 0)) with (10%bv : reg) by (apply bv_eq; reflexivity). exact G10.
  + replace (Z_to_bv 5 (10 + Z.of_nat 1)) with (11%bv : reg) by (apply bv_eq; reflexivity). exact G11.
  + replace (Z_to_bv 5 (10 + Z.of_nat 2)) with (12%bv : reg) by (apply bv_eq; reflexivity). exact G12. }
{ split; [|reflexivity].
  apply (av_log_pre_local (HS L A mem md) (HS L A mem1 md) c Hlog eq_refl eq_refl eq_refl).
  intros a Ha. cbn [h_mem]. assert (Hm : mem1 (Z_to_bv 64 a) = mem (Z_to_bv 64 a)) by (apply F1; scalar_lia).
  exact (proj1 (mbyte_of_eq mem mem1 a Hm)). }
intros MR1 fx2 L2 A2 regs2 mem2 md2 h' Hfrm2 Hfx2 Hpres2 HMR2 Hscr2 OL OA Omd Omem Hsame2.
destruct Hsame2 as (SL2 & SA2 & Smd2 & Smem2). cbn [h_L h_A h_md h_mem] in SL2, SA2, Smd2, Smem2.
assert (EL : L2 = L) by congruence. assert (EA2 : A2 = A) by congruence. assert (Emd : md2 = md) by congruence.
rewrite EL, EA2, Emd in *. clear EL EA2 Emd L2 A2 md2.
assert (P2 : forall r, callee_saved r -> getr regs2 (Z_to_bv 5 r) = getr regs1 (Z_to_bv 5 r)) by exact Hpres2.
assert (Hsp2 : spZ regs2 = sp - 176).
{ unfold spZ. pose proof (P2 2 ltac:(unfold callee_saved; scalar_lia)) as H. replace (Z_to_bv 5 2) with (2%bv : reg) in H by (apply bv_eq; reflexivity).
  rewrite H. exact Hsp1. }
assert (M21 : forall a, 0 <= a < 2 ^ 64 -> ~ scratch_k B AL_STK regs1 a ->
  mbyte zsegs mem2 a = mbyte zsegs mem1 a /\ (writable_at zsegs mem1 a <-> writable_at zsegs mem2 a)).
{ intros a Ha Hn. destruct (Omem a Ha Hn) as [O1 O2]. destruct (Smem2 a Ha (fun x => x)) as [S1 S2].
  split; [congruence|]. rewrite <- O2. exact S2. }
assert (SW2 : forall j, (j < 13)%nat -> fld8 mem2 (spZ regs2 + 72 + 8 * Z.of_nat j) (bv_unsigned (sv13 regs j))).
{ intros j Hj k Hk. rewrite Hsp2.
  assert (Ha : 0 <= sp - 176 + 72 + 8 * Z.of_nat j + Z.of_nat k < 2 ^ 64) by scalar_lia.
  assert (Hn : ~ scratch_k B AL_STK regs1 (sp - 176 + 72 + 8 * Z.of_nat j + Z.of_nat k)) by (unfold scratch_k; rewrite Hsp1; scalar_lia).
  rewrite (proj1 (M21 _ Ha Hn)). exact (SW1 j Hj k Hk). }
set (E2 := env_rs13 regs2 (@fp_regs fx2) (sv13 regs)).
assert (HS2 : st_okB zsegs E2 rs_ro (@mkst fx2 regs2 (Z_to_bv 64 LOG_RET) mem2 (seg_rom zsegs))).
{ apply (rs_lift_ro regs2 mem2 (sv13 regs) LOG_RET (mkFacts [] [] [])); [exact Hfrm2 | scalar_lia | scalar_lia | exact SW2 | split; [exact I | split; exact I]]. }
destruct (mr_model B MR LAWS _ _ _ _ HMR2) as (Hh2 & Hlz2 & _).
destruct (exploreB_frame zsegs dtbl ZTbl.dtbl_ok_z _ _ _ rs_ro _ E2 _ (rs_ro_eq zsegs) HS2 ltac:(vm_compute; reflexivity))
  as (Lf3 & ms3 & E3 & HL3 & Hm3 & HS3 & HA3 & _ & _ & _ & Hf3).
rewrite rs_one in HL3. destruct HL3 as [<-|[]].
rewrite G1.
apply (SR_msteps zsegs _ ms3 md _ Hh2 Hlz2 Hm3).
pose proof HS3 as ((HF3 & _) & _).
pose proof (st_okF_regs_ok zsegs E3 _ ms3 HF3) as RR3.
set (regs3 := ms_regs ms3) in *. set (mem3 := ms_mem ms3) in *.
assert (EA3 : forall n, (n < 200)%nat -> ew E3 n = ew E2 n) by exact (proj1 HA3).
assert (M32 : forall x : word, mem3 x = mem2 x).
{ intros x. rewrite <- (Z_to_bv_bv_unsigned 64 x). apply Hf3; [apply bv_unsigned_in_range|]. split.
  - intros q0 Ht. cbn in Ht. destruct Ht as [<-|[]]. cbn. scalar_lia.
  - intros q []. }
assert (RL3 : forall (r : reg) v, sr_get (ss_regs (bss Lrs)) r = v -> getr regs3 r = sv_denot E3 v).
{ intros r v Hv. rewrite (RR3 r). f_equal. exact Hv. }
assert (G31 : getr regs3 1%bv = getr regs 1%bv).
{ rewrite (RL3 1%bv (SOff 73 0)) by (vm_compute; reflexivity). rewrite denot_off0, EA3 by scalar_lia. reflexivity. }
assert (Hret3 : ret_ok (getr regs3 1%bv)) by (rewrite G31; exact Hret).
pose proof (ZTbl.ret_step E3 (bss Lrs) ms3 HF3 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) Hret3) as Hm4.
apply (SR_msteps zsegs _ _ md _ Hh2 Hlz2 Hm4). apply SR_ret.
exists (FS (fp_of ms3) L A regs3 mem3 md). left.
split; [unfold f_at; cbn [s_fx s_regs s_mem s_md]; change (getr (ms_regs ms3) 1%bv) with (getr regs3 1%bv); rewrite G31; reflexivity|].
pose proof HF3 as (Hfr3 & _ & _ & _ & Hfrm3 & _).
assert (OUT : forall a, 0 <= a < 2 ^ 64 -> ~ scratch_k B stk regs a ->
  mbyte zsegs mem a = mbyte zsegs mem3 a /\ (writable_at zsegs mem a <-> writable_at zsegs mem3 a)).
{ intros a Ha Hn. unfold scratch_k in Hn. change (spZ regs) with sp in Hn.
  assert (Hq1 : mem1 (Z_to_bv 64 a) = mem (Z_to_bv 64 a)) by (apply F1; scalar_lia).
  destruct (mbyte_of_eq mem mem1 a Hq1) as [Q1 Q2].
  assert (Hn1 : ~ scratch_k B AL_STK regs1 a) by (unfold scratch_k; rewrite Hsp1; scalar_lia).
  destruct (M21 a Ha Hn1) as [Q3 Q4].
  destruct (mbyte_of_eq mem2 mem3 a (M32 _)) as [Q5 Q6].
  split; [congruence|]. rewrite Q2, Q4, Q6. tauto. }
split; [|split].
- split; [split|split].
  + exact Hfrm3.
  + intros r. exact (epi_fp13 E3 Lrs (@fp_regs fx) (@fp_regs fx2) (ms_fregs ms3) regs2 (sv13 regs) Hfr3
      ltac:(vm_compute; reflexivity) (fun n Hn => EA3 n (epi_lt200 n Hn)) (fun r => eq_trans (Hfx2 r) (FP1 r)) r).
  + apply (epi_regs13 E3 Lrs regs regs1 regs2 regs3 (@fp_regs fx2) epi_Lrs RR3 (fun n Hn => EA3 n (epi_lt200 n Hn))).
    * intros r0 Hrr.
      rewrite (P2 r0) by (destruct Hrr as [<-|[<-|[]]]; unfold callee_saved; scalar_lia).
      destruct Hrr as [<-|[<-|[]]];
       [exact (Gk 3%nat ltac:(scalar_lia) (CS 3%nat (or_introl eq_refl)))
       |exact (Gk 4%nat ltac:(scalar_lia) (CS 4%nat (or_intror (or_introl eq_refl))))].
    * change (spZ regs) with sp. scalar_lia.
  + apply (ZTbl.MR_after API AX L A mem2 mem3 md (fun _ => False) HMR2); [tauto | intros x _; apply M32 | tauto | tauto].
- intros x Hx. destruct (mbyte_of_eq mem2 mem3 x (M32 _)) as [_ Q6]. apply Q6.
  destruct (sk_dec AL_STK regs1 x) as [Hc|Hc]; [exact (Hscr2 x Hc)|].
  unfold scratch_k in Hx, Hc. rewrite Hsp1 in Hc. cbn [s_regs sc_stk S_zero12v] in Hx. change (spZ regs) with sp in Hx. fold stk in Hx.
  destruct Hx as [Hx|Hx]; [|exfalso; apply Hc; right; exact Hx].
  assert (Hxr : 0 <= x < 2 ^ 64) by scalar_lia.
  destruct (M21 x Hxr ltac:(unfold scratch_k; rewrite Hsp1; exact Hc)) as [_ Q4]. apply Q4.
  destruct (Z_le_gt_dec (sp - 176) x) as [Hle|Hgt]; [apply W2stk; scalar_lia|].
  assert (Hq1 : mem1 (Z_to_bv 64 x) = mem (Z_to_bv 64 x)) by (apply F1; scalar_lia).
  destruct (mbyte_of_eq mem mem1 x Hq1) as [_ Q2]. apply Q2. apply Hstkw. scalar_lia.
- exists (HS L A mem md). split.
  + split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. cbn [h_mem s_mem s_regs].
    intros a Ha Hn. exact (OUT a Ha Hn).
  + assert (R10' : getr regs3 10%bv = Z_to_bv 64 18446744072614556087)
      by (rewrite (RL3 10%bv (SLit 18446744072614556087)) by (vm_compute; reflexivity); reflexivity).
    cbn [sc_ret S_zero12v s_regs R_zero12v]. rewrite R10', U64 by scalar_lia.
    assert (HE : hsame (fun _ => False) (HS L A mem md) (HS L A mem md)).
    { split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros a _ _. split; [reflexivity | tauto]. }
    left. split; [exact Hcase|]. split; [apply bv_eq; reflexivity | exact HE].
Qed.

End y.
End NativeWorldImage.
