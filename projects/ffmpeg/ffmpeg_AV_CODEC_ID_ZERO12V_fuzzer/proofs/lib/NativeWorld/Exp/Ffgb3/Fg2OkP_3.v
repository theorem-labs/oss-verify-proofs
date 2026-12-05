(* SPDX-License-Identifier: MIT *)
(* Fg2OkP_3: PROVED: fg2_calls.
   Content: the three allocation calls, with the pairwise distinct plane blocks.
   Template of the three-plane buffer-path set ffgb3 (ProofKit, FFmpeg/Composition/Ffgb3), rendered into a decoder
   root by stage_canon.py --set ffgb3 as theories/Harness/NativeExecution/Ffgb3/Fg2OkP_3.v (logical
   NativeWorld.Exp.Ffgb3.Fg2OkP_3); substitutions ZERO12V_fuzzer / ZERO12V only.  Requires the decode-rule set canon rendered
   in the same root (GbFmt, Fg2SpecP, FfgbP, FfgbEP) and the decoder-local NativeWorld.Exp.Canon.Params.
   Descends from CLJR (in-progress-proofs/ffmpeg-cljr-main) theories/Codec/Gb411/Fg2Ok411_3.v;
   generator chain: runs/x3-generic-chain/togen.py (CLJR Gb411 text renamed onto the R210 image by runs/r210-getbuffer), runs/x3b-wider-record (vertical chroma shift, hand edits listed in its PROGRESS.md), runs/ffgb-generic2/scripts/gen_x3c.py (planes_differ01/02 widening) (fg2_calls passes the two new pair inequalities).
   Template made by runs/ffgb-template/scripts/mk_templates.py.  Comments below that name format 7 / codec 36 / 411
   are inherited from the CLJR text and describe its format-7 instance.
   Checked: Dune build at format 7 (CLJR) in a private root copy; scratch compiles at formats 75 and 0 on the R210
   image.  No Admitted / Axiom; end theorems assume only the Rocq primitives and Classical_Prop.classic. *)
(* Revision 3 (runs/sets-rev3, B068): runs over fgb2_pre_fullP3.  Source runs/sets-rev3/ffgb3/src/ from the recorded edits
   runs/sets-rev3/ffgb3/scripts/edit_src.py over revision 2's source. *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBLoop ExtBFrame.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import FnBaseH.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Impl0.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import CallSiteK.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import MRUser FnInv.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbArith Gb2Spec Gb2SpecN AbSpec Gb2Eng.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.Gb2Chainr2.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.CallKit OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbSegUn.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.AllocFacts OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Ba2 OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Bz2.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.BaRun2.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Y216NestArith.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import Fg2EngP Fg2EngHP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import Fg2ArP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import Fg2SpecP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import Fg2CbSpecP Fg2KitP Fg2OkP_1 Fg2OkP_2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import ZdenW.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.DescFactsP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require YH03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require GbFmt.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import Params.
Import ListNotations.
Open Scope Z_scope.

Module G := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.Gb2Chainr2.
Module CK := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.CallKit.
Module BZ2 := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Bz2.
Module BA2 := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Ba2.
Module MC := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.
Module AF := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.AllocFacts.
Module DF := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.DescFactsP.


Definition obeq (b c : option nat) : bool := match b, c with Some x, Some y => Nat.eqb x y | None, None => true | _, _ => false end.
Lemma obeq_eq : forall b c, obeq b c = true -> b = c.
Proof. intros [x|] [y|] H; cbn in H; try discriminate; [apply Nat.eqb_eq in H; subst; reflexivity | reflexivity]. Qed.
(* a window of the engine state is empty or one of the four writable ranges *)
Definition wok (t : option nat * Z * Z * Z * Z) : bool :=
  let '(b, lo, hi, wl, wh) := t in
  (wh <=? wl) || (obeq b (Some 2%nat) && (wl =? -240) && (wh =? 0)) || (obeq b (Some 11%nat) && (wl =? 0) && (wh =? 104)) ||
  (obeq b (Some 11%nat) && (wl =? 184) && (wh =? 208)) || (obeq b None && (wl =? CA_alloc_pixels) && (wh =? CA_alloc_pixels + 8)).
Definition skc (S : bx) (cs : list (list (Z * Z) * list YP09.chunk)) :=
  map (fun p => ((r_base (fst p), r_lo (fst p), r_hi (fst p), r_wlo (fst p), r_whi (fst p)), snd p)) (combine (ss_mem (bss S)) cs).
Lemma skc_in : forall S cs r dr ad, In (r, (dr, ad)) (combine (ss_mem (bss S)) cs) ->
  In ((r_base r, r_lo r, r_hi r, r_wlo r, r_whi r), (dr, ad)) (skc S cs).
Proof. intros S cs r dr ad H. unfold skc. exact (in_map (fun p => ((r_base (fst p), r_lo (fst p), r_hi (fst p), r_wlo (fst p), r_whi (fst p)), snd p)) _ _ H). Qed.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation ztbl := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Lemma win_of : forall E S a, forallb wok (skB S) = true -> in_win E S a ->
  (base_val E (Some 2%nat) - 240 <= a < base_val E (Some 2%nat)) \/ (base_val E (Some 11%nat) <= a < base_val E (Some 11%nat) + 104) \/
  (base_val E (Some 11%nat) + 184 <= a < base_val E (Some 11%nat) + 208) \/ (CA_alloc_pixels <= a < CA_alloc_pixels + 8).
Proof.
intros E S a Hf (b & lo & hi & wl & wh & Ht & Ha). rewrite forallb_forall in Hf. specialize (Hf _ Ht). unfold wok in Hf.
repeat (rewrite orb_true_iff in Hf || rewrite andb_true_iff in Hf).
destruct Hf as [[[[Hf|Hf]|Hf]|Hf]|Hf]; [apply Z.leb_le in Hf; lia|..];
  destruct Hf as [[Hb Hl] Hh]; apply obeq_eq in Hb; apply Z.eqb_eq in Hl; apply Z.eqb_eq in Hh; subst; cbn [base_val] in *; lia.
Qed.

(* the jump-table entry and alloc_pixels as plain image data *)
Lemma jt_ctx : forall i, 0 <= i < 4 -> ~ (ms_ctx B <= AL_JT + i < ms_ctx B + CTX_SIZE).
Proof.
intros i Hi. assert (H : (AL_JT + 4 <=? ms_ctx B) || (ms_ctx B + CTX_SIZE <=? AL_JT) = true) by (vm_compute; reflexivity).
apply orb_prop in H as [H|H]; apply Z.leb_le in H; lia.
Qed.
Lemma jt_errno : forall i, 0 <= i < 4 -> ~ (errno_addr B <= AL_JT + i < errno_addr B + 4).
Proof.
intros i Hi. assert (H : (AL_JT + 4 <=? errno_addr B) || (errno_addr B + 4 <=? AL_JT) = true) by (vm_compute; reflexivity).
apply orb_prop in H as [H|H]; apply Z.leb_le in H; lia.
Qed.
Lemma ap_errno : forall i, 0 <= i < 16 -> ~ (errno_addr B <= CA_alloc_pixels + i < errno_addr B + 4).
Proof.
intros i Hi. assert (H : (CA_alloc_pixels + 16 <=? errno_addr B) || (errno_addr B + 4 <=? CA_alloc_pixels) = true) by (vm_compute; reflexivity).
apply orb_prop in H as [H|H]; apply Z.leb_le in H; lia.
Qed.
Lemma img_desc : forall a, PIXDESC <= a < PIXDESC + 112 -> in_img B a /\ ~ static_owned B a /\ ~ CK.ctxX a.
Proof.
intros a Ha. pose proof lits as (_ & _ & _ & L4 & _). assert (Hi : 0 <= a - PIXDESC < 112) by (try rewrite L4; lia).
replace a with (PIXDESC + (a - PIXDESC)) by lia. split; [exact (DF.desc_img _ Hi)|]. split; [exact (DF.desc_static _ Hi) | exact (DF.desc_ctx _ Hi)].
Qed.
Lemma err_desc : forall a, PIXDESC <= a < PIXDESC + 112 -> ~ (errno_addr B <= a < errno_addr B + 4).
Proof.
intros a Ha. pose proof lits as (_ & _ & _ & L4 & _). assert (Hi : 0 <= a - PIXDESC < 112) by (try rewrite L4; lia).
replace a with (PIXDESC + (a - PIXDESC)) by lia. exact (DF.desc_errno _ Hi).
Qed.
Lemma err_jt : forall a, AL_JT <= a < AL_JT + 4 -> ~ (errno_addr B <= a < errno_addr B + 4).
Proof.
intros a Ha. pose proof lits as (_ & _ & _ & _ & L5 & _). assert (Hi : 0 <= a - AL_JT < 4) by (try rewrite L5; lia).
replace a with (AL_JT + (a - AL_JT)) by lia. exact (jt_errno _ Hi).
Qed.
Lemma err_ap : forall a, CA_alloc_pixels <= a < CA_alloc_pixels + 16 -> ~ (errno_addr B <= a < errno_addr B + 4).
Proof. intros a Ha. replace a with (CA_alloc_pixels + (a - CA_alloc_pixels)) by lia. apply ap_errno. lia. Qed.

(* the class of a region, from its skeleton *)
Lemma rc_stk : forall L A E r, r_base r = Some 2%nat -> r_lo r = -240 -> r_hi r = 0 -> rcls L A E r [(-240, -176)].
Proof. intros L A E r H1 H2 H3. left. repeat split; assumption. Qed.
Lemma rc_blk : forall L A E r dr p m, r_lo r < r_hi r -> (forall o, r_wlo r <= o < r_whi r -> indrop dr o = false) ->
  In (p, m) (user_blocks A) -> ptr_addr L p <= base_val E (r_base r) + r_lo r -> base_val E (r_base r) + r_hi r <= ptr_addr L p + m ->
  rcls L A E r dr.
Proof. intros L A E r dr p m H1 H2 H3 H4 H5. right. split; [exact H1|]. split; [exact H2|]. left. exists p, m. repeat split; assumption. Qed.
Lemma rc_img : forall L A E r dr, r_base r = None -> r_lo r < r_hi r -> (forall o, r_wlo r <= o < r_whi r -> indrop dr o = false) ->
  (forall a, r_lo r <= a < r_hi r -> in_img B a) ->
  (forall o, r_lo r <= o < r_hi r -> indrop dr o = false -> ~ static_owned B o /\ ~ CK.ctxX o /\ ~ (errno_addr B <= o < errno_addr B + 4)) ->
  rcls L A E r dr.
Proof.
intros L A E r dr Hb H1 H2 H3 H4. right. split; [exact H1|]. split; [exact H2|]. right. rewrite Hb. cbn [base_val].
split; intros; [apply H3; lia | rewrite !Z.add_0_l; apply H4; assumption].
Qed.

Lemma sz_g : forall w ht, 1 <= w <= 2 ^ 24 -> 1 <= ht <= 2 ^ 24 -> w * ht <= 2 ^ 24 ->
  1 <= sz0_P w ht <= OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll.MAXV /\ 1 <= sz12_P w ht <= OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll.MAXV.
Proof.
intros w ht Hw Hh Hwh. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll.MAXV, sz0_P, sz12_P.
destruct (GbFmt.awf_facts _ pf_ok w ltac:(lia)) as (A1 & _ & A3).
destruct (GbFmt.ahf_facts _ pf_ok ht ltac:(lia)) as (H1 & H2).
destruct Fg2ArP.fmt_num as ((C0 & C1) & (K0 & K1) & (T0 & T1) & _ & _ & _ & PW & PH & B0 & B1 & B2).
rewrite PW in A1, A3. rewrite PH in H1, H2. pose proof Fg2ArP.P8 as W8.
assert (PC : 1 <= 2 ^ CS) by (assert (0 < 2 ^ CS) by (apply Z.pow_pos_nonneg; lia); lia).
unfold GbFmt.sz0f, GbFmt.sz12f. rewrite (GbFmt.ls0f_eq _ pf_ok w ltac:(lia)), (GbFmt.ls12f_eq _ pf_ok w ltac:(lia)). rewrite B0, B1, B2.
destruct (GbFmt.chf_eq _ pf_ok ht ltac:(lia)) as (CE & CC1 & CC2). rewrite CE.
assert (Q : 1 <= GbFmt.awf pf w / 2 ^ CS <= GbFmt.awf pf w) by (split; [apply Z.div_le_lower_bound | apply Z.div_le_upper_bound]; nia).
assert (P : GbFmt.awf pf w * GbFmt.ahf pf ht <= (w + 31) * (ht + 31)) by (apply Z.mul_le_mono_nonneg; lia).
assert (S : w + ht <= 2 ^ 24 + 1) by nia.
assert (P2 : (w + 31) * (ht + 31) <= 2 ^ 29 + 1024) by nia.
assert (Y0 : 1 <= GbFmt.awf pf w * GbFmt.ahf pf ht <= 2 ^ 29 + 1024) by nia.
assert (YC : 1 <= (GbFmt.awf pf w / 2 ^ CS) * GbFmt.ahf pf ht <= 2 ^ 29 + 1024) by nia.
assert (X0 : 1 <= STEP * GbFmt.awf pf w * GbFmt.ahf pf ht <= 2 * (2 ^ 29 + 1024)) by nia.
assert (XC : 1 <= STEP * (GbFmt.awf pf w / 2 ^ CS) * GbFmt.ahf pf ht <= 2 * (2 ^ 29 + 1024)) by nia.
assert (YC2 : 1 <= (GbFmt.awf pf w / 2 ^ CS) * (GbFmt.ahf pf ht / 2 ^ GbFmt.pf_vshift pf) <= 2 ^ 29 + 1024) by nia.
assert (XC2 : 1 <= STEP * (GbFmt.awf pf w / 2 ^ CS) * (GbFmt.ahf pf ht / 2 ^ GbFmt.pf_vshift pf) <= 2 * (2 ^ 29 + 1024)) by nia.
split; lia.
Qed.

Section c. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.
Hypothesis ALLOC_img : forall i, 0 <= i < 16 -> in_img B (ALLOC_PIXELS_G + i).
Hypothesis ALLOC_ctx : forall i, 0 <= i < 16 -> ~ (ms_ctx B <= ALLOC_PIXELS_G + i < ms_ctx B + CTX_SIZE).
Hypothesis ALLOC_static : forall i, 0 <= i < 16 -> ~ static_owned B (ALLOC_PIXELS_G + i).
Hypothesis ERRNO_blk : forall L A m md p n i, aa_MR API L A m md -> In (p, n) (user_blocks A) -> 0 <= i < n ->
  ~ (errno_addr B <= ptr_addr L p + i < errno_addr B + 4).
Hypothesis BZ : s_holds API BZ2.S_buffer_allocz3 CA_av_buffer_allocz.
Variable b0 : rbound.
Variables (s0 : fstate) (ctx frame cod cid w ht alloc maxp : Z).
Hypothesis Habi : abi_pre API s0 FSTK [ctx; frame].
Hypothesis Hpre : fgb2_pre_fullP3 (AL_PREP PIXDESC AL_JT) b0 CA_av_buffer_default_free (hs s0) (ctx, frame, cod, cid, w, ht, alloc, maxp).

Local Notation E0 := (E0 s0 cod w ht alloc maxp).
Local Notation Wg := (Wg frame).
Local Notation Exg := (Exg s0).
Local Notation FIx := (FI API s0 E0 210 FSTK Wg Exg).
Local Notation sp := (spZ (s_regs s0)).

Lemma img_ap : forall a, CA_alloc_pixels <= a < CA_alloc_pixels + 16 -> in_img B a /\ ~ static_owned B a /\ ~ CK.ctxX a.
Proof.
intros a Ha. pose proof lits as (L1 & _). assert (Hi : 0 <= a - ALLOC_PIXELS_G < 16) by (rewrite L1; lia).
pose proof (ALLOC_img _ Hi). pose proof (ALLOC_static _ Hi). pose proof (ALLOC_ctx _ Hi).
replace (ALLOC_PIXELS_G + (a - ALLOC_PIXELS_G)) with a in * by lia. split; [assumption | split; assumption].
Qed.

Let AZ := az_step API AX ERRNO_LOW ALLOC_img ALLOC_ctx ALLOC_static ERRNO_blk BZ b0 s0 ctx frame cod cid w ht alloc maxp Habi Hpre.
Let WR := Wrange API ERRNO_LOW b0 s0 ctx frame cod cid w ht alloc maxp Habi Hpre.

Lemma eagree_le : forall k k' E1 E2, (k' <= k)%nat -> env_agree k E1 E2 -> env_agree k' E1 E2.
Proof. intros k k' E1 E2 Hk [A D]. split; [intros n Hn; apply A; lia | exact D]. Qed.
Lemma eagree_tr : forall k E1 E2 E3, env_agree k E1 E2 -> env_agree k E2 E3 -> env_agree k E1 E3.
Proof. intros k E1 E2 E3 [A1 D1] [A2 D2]. split; [intros n Hn; rewrite A2, A1 by exact Hn; reflexivity | congruence]. Qed.

Lemma ag : forall k n E E', env_agree k E E' -> (n < k)%nat -> ew E' n = ew E n.
Proof. intros k n E E' [A _] Hn. exact (A n Hn). Qed.

Lemma lh1_ex : exploreB zsegs ztbl 2000 SB_STOPS 8 HPB1 = Some [HB2]. Proof. vm_compute. reflexivity. Qed.
Lemma lh2_ex : exploreB zsegs ztbl 2000 SB_STOPS 8 HPB2 = Some [HB3]. Proof. vm_compute. reflexivity. Qed.
Lemma lhc_ex : exploreB zsegs ztbl 2000 SB_STOPS 8 HPB3 = Some [HC]. Proof. vm_compute. reflexivity. Qed.

(* the windows of a post-call state: stack, frame windows, alloc_pixels *)
Lemma win_goals : forall L A m md E S, MR L A m md -> ent_ok s0 L A -> env_agree 210 E0 E -> forallb wok (skB S) = true ->
  (forall a, in_win E S a -> scratch_k B FSTK (s_regs s0) a \/ Wg a) /\ (forall a, in_win E S a -> in_user L A a \/ ~ owned B L A a).
Proof.
intros L A m md E S HMR Hent HA Hw.
pose proof (B2_of API b0 s0 ctx frame cod cid w ht alloc maxp Habi Hpre E HA) as B2. pose proof (B11_of API b0 s0 ctx frame cod cid w ht alloc maxp Habi Hpre E HA) as B11.
pose proof lits as (L1 & _). pose proof YM05.alloc_ceiling_val as ACV. pose proof (sp_facts API s0 ctx frame Habi) as SPF.
destruct (frame_blk b0 s0 ctx frame cod cid w ht alloc maxp Hpre) as (pf & nf & Hpf & Hpf1 & Hpf2). destruct (Hent pf nf Hpf) as [IpfA HpfL].
split; intros a Ha; destruct (win_of E S a Hw Ha) as [Q'|[Q'|[Q'|Q']]]; rewrite ?B2, ?B11 in Q'.
- left. unfold scratch_k, FSTK. left. lia.
- right. unfold Fg2OkP_1.Wg. lia.
- right. unfold Fg2OkP_1.Wg. lia.
- right. unfold Fg2OkP_1.Wg. rewrite L1. lia.
- right. intros Ho. pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR Ho). lia.
- left. exists pf, nf. split; [exact IpfA | rewrite HpfL; lia].
- left. exists pf, nf. split; [exact IpfA | rewrite HpfL; lia].
- right. replace a with (ALLOC_PIXELS_G + (a - ALLOC_PIXELS_G)) by lia.
  exact (glob_not_owned API AX ALLOC_img ALLOC_ctx ALLOC_static L A m md (a - ALLOC_PIXELS_G) HMR ltac:(rewrite L1; lia)).
Qed.

Lemma U2_of : forall E, env_agree 210 E0 E -> u E 202 = w.
Proof. intros E HA. rewrite (u_of s0 cod w ht alloc maxp E 202 HA ltac:(lia)).
destruct (env0 API b0 s0 ctx frame cod cid w ht alloc maxp Habi Hpre) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Q2 & Q3 & _). exact Q2. Qed.
Lemma U3_of : forall E, env_agree 210 E0 E -> u E 203 = ht.
Proof. intros E HA. rewrite (u_of s0 cod w ht alloc maxp E 203 HA ltac:(lia)).
destruct (env0 API b0 s0 ctx frame cod cid w ht alloc maxp Habi Hpre) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Q2 & Q3 & _). exact Q3. Qed.

Ltac blk_close p m Ip Bv Hb Hl Hh Hwl Hwh := apply (rc_blk _ _ _ _ _ p m);
  [ rewrite <- Hl, <- Hh; lia | rewrite <- Hwl, <- Hwh; intros o Ho; first [reflexivity | exfalso; lia] | exact Ip
  | rewrite <- Hb, <- Hl; rewrite Bv; lia | rewrite <- Hb, <- Hh; rewrite Bv; lia ].
Ltac img_close I Er Hb Hl Hh Hwl Hwh := apply rc_img;
  [ congruence | rewrite <- Hl, <- Hh; lia | rewrite <- Hwl, <- Hwh; intros o Ho; first [reflexivity | exfalso; lia]
  | rewrite <- Hl, <- Hh; intros a Ha; apply I; lia
  | rewrite <- Hl, <- Hh; intros o Ho Hdr; first [exfalso; apply indrop1_f in Hdr; lia | split; [apply I; lia | split; [apply I; lia | apply Er; lia]]] ].
Ltac drop_close Hb Hl Hh Hwl Hwh := apply rc_img;
  [ congruence | rewrite <- Hl, <- Hh; lia | rewrite <- Hwl, <- Hwh; intros o Ho; exfalso; lia
  | rewrite <- Hl, <- Hh; intros a Ha; apply img_in; pose proof img_lits; lia
  | rewrite <- Hl, <- Hh; intros o Ho Hdr; exfalso; apply indrop1_f in Hdr; lia ].

(** THE THREE CALLS *)
Theorem fg2_calls : forall Q,
  (forall L3 A3 md3 E ms pr1 pb1 pd1 pr2 pb2 pd2 pr3 pb3 pd3,
     FIx L3 A3 md3 E HC ms -> env_agree 210 E0 E ->
     res_ok A3 (AF.rb3 (AF.rb3 (AF.rb3 b0 (sz0_P w ht)) (sz12_P w ht)) (sz12_P w ht)) ->
     ent_ok s0 L3 A3 ->
     (exists l, MC.mchain (s_A s0) l A3 /\ map snd l = [sz0_P w ht; 48; 24; sz12_P w ht; 48; 24; sz12_P w ht; 48; 24]) ->
     In (pr1, 24) (user_blocks A3) -> ~ In (pr1, 24) (user_blocks (s_A s0)) ->
     In (pb1, 48) (user_blocks A3) -> ~ In (pb1, 48) (user_blocks (s_A s0)) ->
     In (pd1, sz0_P w ht) (user_blocks A3) -> ~ In (pd1, sz0_P w ht) (user_blocks (s_A s0)) ->
     In (pr2, 24) (user_blocks A3) -> ~ In (pr2, 24) (user_blocks (s_A s0)) ->
     In (pb2, 48) (user_blocks A3) -> ~ In (pb2, 48) (user_blocks (s_A s0)) ->
     In (pd2, sz12_P w ht) (user_blocks A3) -> ~ In (pd2, sz12_P w ht) (user_blocks (s_A s0)) ->
     In (pr3, 24) (user_blocks A3) -> ~ In (pr3, 24) (user_blocks (s_A s0)) ->
     In (pb3, 48) (user_blocks A3) -> ~ In (pb3, 48) (user_blocks (s_A s0)) ->
     In (pd3, sz12_P w ht) (user_blocks A3) -> ~ In (pd3, sz12_P w ht) (user_blocks (s_A s0)) ->
     (pd1, sz0_P w ht) <> (pd2, sz12_P w ht) -> (pd1, sz0_P w ht) <> (pd3, sz12_P w ht) ->
     pd2 <> pd3 ->
     bv_unsigned (ew E 266) = ptr_addr L3 pr1 -> bv_unsigned (ew E 288) = ptr_addr L3 pb1 -> bv_unsigned (ew E 289) = ptr_addr L3 pd1 ->
     bv_unsigned (ew E 330) = ptr_addr L3 pr2 -> bv_unsigned (ew E 352) = ptr_addr L3 pb2 -> bv_unsigned (ew E 353) = ptr_addr L3 pd2 ->
     bv_unsigned (ew E 394) = ptr_addr L3 pr3 -> bv_unsigned (ew E 416) = ptr_addr L3 pb3 -> bv_unsigned (ew E 417) = ptr_addr L3 pd3 ->
     (exists vm', md3 = with_vmmaps vm' (s_md s0)) ->
     SR zsegs (mkCfg ms md3) Q) ->
  forall E ms, FIx (s_L s0) (s_A s0) (s_md s0) E HB1 ms -> env_agree 210 E0 E -> SR zsegs (mkCfg ms (s_md s0)) Q.
Proof.
intros Q K E ms HFI HA.
pose proof Habi as (_ & _ & Hcp). destruct Hcp as (HMR0 & HWF0 & Hbd0 & _).
pose proof (pre_facts API b0 s0 ctx frame cod cid w ht alloc maxp Habi Hpre) as P.
destruct P as (_ & _ & _ & _ & _ & _ & _ & _ & Hw & Hht & _ & _ & _ & _ & Hinit & _).
assert (Hwh : w * ht <= 2 ^ 24) by (pose proof Hpre as HP; destruct HP as (_ & Hf); exact (proj1 Hf)).
assert (ROOM : res_ok (s_A s0) b0 /\ G.room3 b0 (sz0_P w ht) /\ G.room3 (AF.rb3 b0 (sz0_P w ht)) (sz12_P w ht) /\
   G.room3 (AF.rb3 (AF.rb3 b0 (sz0_P w ht)) (sz12_P w ht)) (sz12_P w ht))
  by (pose proof Hpre as HP; destruct HP as (_ & _ & _ & _ & _ & _ & _ & R & _); exact R).
destruct ROOM as (HRb0 & (Ra1 & Ra2 & Ra3) & (Rb1 & Rb2 & Rb3) & (Rc1 & Rc2 & Rc3)).
destruct (sz_g w ht Hw Hht Hwh) as (SZ0 & SZ12).
destruct (ctx_blk b0 s0 ctx frame cod cid w ht alloc maxp Hpre) as (pc & nc & Hpc & Hpc1 & Hpc2).
destruct (frame_blk b0 s0 ctx frame cod cid w ht alloc maxp Hpre) as (pf & nf & Hpf & Hpf1 & Hpf2).
assert (ENT0 : ent_ok s0 (s_L s0) (s_A s0)) by (intros p m Hp; split; [exact Hp | reflexivity]).
assert (BX : forall E', env_agree 210 E0 E' -> base_val E' (Some 10%nat) = ctx /\ base_val E' (Some 11%nat) = frame)
  by (intros E' HA'; split; [exact (B10_of API b0 s0 ctx frame cod cid w ht alloc maxp Habi Hpre E' HA') | exact (B11_of API b0 s0 ctx frame cod cid w ht alloc maxp Habi Hpre E' HA')]).
assert (V0 : sv_denot E (areg HB1) = Z_to_bv 64 (sz0_P w ht)).
{ replace (areg HB1) with size0_t by (vm_compute; reflexivity). rewrite zdenw_ok. f_equal. exact (size0_val E w ht (U2_of E HA) (U3_of E HA) Hw Hht). }
(* ---------- call 1 ---------- *)
apply (AZ HB1 K1 hcs_first (sz0_P w ht) (s_L s0) (s_A s0) (s_md s0) E ms b0 Q HFI HA HWF0 Hbd0 Hinit ENT0 HRb0 Ra1 Ra2 Ra3
  ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(unfold K1; lia)
  ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
  ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) V0 SZ0 ltac:(vm_compute; reflexivity)).
{ intros r dr ad Hin. pose proof (skc_in HB1 hcs_first r dr ad Hin) as Hq.
  destruct (BX E HA) as [B10 B11].
  replace (skc HB1 hcs_first) with
    ([((Some 2%nat, -240, 0, -240, 0), ([(-240, -176)], [])); ((Some 10%nat, 24, 140, 24, 24), ([(28, 140)], []));
     ((Some 11%nat, 0, 104, 0, 104), ([], [])); ((Some 11%nat, 184, 208, 184, 208), ([], []));
     ((None, CA_alloc_pixels, CA_av_cpu_count_printed, CA_alloc_pixels, CA_max_alloc_pixels), ([], []));
     ((None, PIXDESC, (PIXDESC + 112), PIXDESC, PIXDESC), ([(PIXDESC, (PIXDESC + 112))], []));
     ((None, AL_JT, (AL_JT + 4), AL_JT, AL_JT), ([(AL_JT, (AL_JT + 4))], []))] : list (option nat * Z * Z * Z * Z * (list (Z * Z) * list YP09.chunk))) in Hq by (vm_compute; reflexivity).
  cbn [In] in Hq. destruct Hq as [Hq|[Hq|[Hq|[Hq|[Hq|[Hq|[Hq|[]]]]]]]];
    injection Hq as Qb Ql Qh Qwl Qwh Qd Qa; subst dr ad; split; try reflexivity.
  - apply rc_stk; congruence.
  - blk_close pc nc Hpc B10 Qb Ql Qh Qwl Qwh.
  - blk_close pf nf Hpf B11 Qb Ql Qh Qwl Qwh.
  - blk_close pf nf Hpf B11 Qb Ql Qh Qwl Qwh.
  - img_close img_ap err_ap Qb Ql Qh Qwl Qwh.
  - img_close img_desc err_desc Qb Ql Qh Qwl Qwh.
  - drop_close Qb Ql Qh Qwl Qwh. }
intros L1 A1 md1 E1 ms1 pr1 pb1 pd1 HFI1 EA1 HWF1 Hbd1 Hini1 Hent1 HRb1 Hold1 Mc1 Ipr1 Npr1 Ipb1 Npb1 Ipd1 Npd1 A266 A288 A289 Vm1.
change (K1 + 10)%nat with 266%nat in A266. change (K1 + 32)%nat with 288%nat in A288. change (K1 + 33)%nat with 289%nat in A289.
assert (HA1 : env_agree 210 E0 E1) by exact (eagree_tr _ _ _ _ HA (eagree_le K1 210 _ _ ltac:(unfold K1; lia) EA1)).
pose proof HFI1 as (_ & _ & HMR1 & _). destruct (mr_model B MR LAWS _ _ _ _ HMR1) as (Hh1 & Hlz1 & _).
destruct (win_goals L1 A1 _ md1 E1 HPB1 HMR1 Hent1 HA1 ltac:(vm_compute; reflexivity)) as [W1 O1].
apply (FI_segL API AX ztbl OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl_ok s0 E0 210 FSTK Wg Exg WR L1 A1 md1 E1 HPB1 ms1 [HB2] 2000 SB_STOPS 8 Q HFI1 lh1_ex
  ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; lia) ltac:(intros S' [<-|[]]; vm_compute; reflexivity)
  ltac:(vm_compute; reflexivity) W1 O1 Hh1 Hlz1).
intros S' E2 ms2 [<-|[]] HFI2 EA2 _.
replace (bx_fl HPB1) with 320%nat in EA2 by (vm_compute; reflexivity).
assert (HA2 : env_agree 210 E0 E2) by exact (eagree_tr _ _ _ _ HA1 (eagree_le 320 210 _ _ ltac:(lia) EA2)).
assert (B266 : base_val E2 (Some 266%nat) = ptr_addr L1 pr1) by (cbn [base_val]; rewrite (ag _ 266 _ _ EA2 ltac:(lia)); exact A266).
assert (B288 : base_val E2 (Some 288%nat) = ptr_addr L1 pb1) by (cbn [base_val]; rewrite (ag _ 288 _ _ EA2 ltac:(lia)); exact A288).
assert (V1 : sv_denot E2 (areg HB2) = Z_to_bv 64 (sz12_P w ht)).
{ replace (areg HB2) with size1_t by (vm_compute; reflexivity). rewrite zdenw_ok. f_equal. exact (size1_val E2 w ht (U2_of E2 HA2) (U3_of E2 HA2) Hw Hht). }
destruct (Hent1 pc nc Hpc) as [Ipc1 Lpc1]. destruct (Hent1 pf nf Hpf) as [Ipf1 Lpf1].
(* ---------- call 2 ---------- *)
apply (AZ HB2 K2 (hcs_n 2) (sz12_P w ht) L1 A1 md1 E2 ms2 (AF.rb3 b0 (sz0_P w ht)) Q HFI2 HA2 HWF1 Hbd1 Hini1 Hent1 HRb1 Rb1 Rb2 Rb3
  ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(unfold K2; lia)
  ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
  ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) V1 SZ12 ltac:(vm_compute; reflexivity)).
{ intros r dr ad Hin. pose proof (skc_in HB2 (hcs_n 2) r dr ad Hin) as Hq.
  destruct (BX E2 HA2) as [B10 B11].
  replace (skc HB2 (hcs_n 2)) with ([((Some 2%nat, -240, 0, -240, 0), ([(-240, -176)], [])); ((Some 10%nat, 24, 140, 24, 24), ([], []));
     ((Some 11%nat, 0, 104, 0, 104), ([], [])); ((Some 11%nat, 184, 208, 184, 208), ([], []));
     ((None, CA_alloc_pixels, CA_av_cpu_count_printed, CA_alloc_pixels, CA_max_alloc_pixels), ([], []));
     ((None, PIXDESC, (PIXDESC + 112), PIXDESC, PIXDESC), ([], []));
     ((None, AL_JT, (AL_JT + 4), AL_JT, AL_JT), ([(AL_JT, (AL_JT + 4))], []));
     ((Some 266%nat, 0, 24, 0, 0), ([], [])); ((Some 288%nat, 0, 48, 0, 0), ([], []))] : list (option nat * Z * Z * Z * Z * (list (Z * Z) * list YP09.chunk))) in Hq by (vm_compute; reflexivity).
  cbn [In] in Hq. destruct Hq as [Hq|[Hq|[Hq|[Hq|[Hq|[Hq|[Hq|[Hq|[Hq|[]]]]]]]]]];
    injection Hq as Qb Ql Qh Qwl Qwh Qd Qa; subst dr ad; split; try reflexivity.
  - apply rc_stk; congruence.
  - blk_close pc nc Ipc1 B10 Qb Ql Qh Qwl Qwh.
  - blk_close pf nf Ipf1 B11 Qb Ql Qh Qwl Qwh.
  - blk_close pf nf Ipf1 B11 Qb Ql Qh Qwl Qwh.
  - img_close img_ap err_ap Qb Ql Qh Qwl Qwh.
  - img_close img_desc err_desc Qb Ql Qh Qwl Qwh.
  - drop_close Qb Ql Qh Qwl Qwh.
  - blk_close pr1 24 Ipr1 B266 Qb Ql Qh Qwl Qwh.
  - blk_close pb1 48 Ipb1 B288 Qb Ql Qh Qwl Qwh. }
intros L2 A2 md2 E3 ms3 pr2 pb2 pd2 HFI3 EA3 HWF2 Hbd2 Hini2 Hent2 HRb2 Hold2 Mc2 Ipr2 Npr2 Ipb2 Npb2 Ipd2 Npd2 A330 A352 A353 Vm2.
change (K2 + 10)%nat with 330%nat in A330. change (K2 + 32)%nat with 352%nat in A352. change (K2 + 33)%nat with 353%nat in A353.
assert (HA3 : env_agree 210 E0 E3) by exact (eagree_tr _ _ _ _ HA2 (eagree_le K2 210 _ _ ltac:(unfold K2; lia) EA3)).
pose proof HFI3 as (_ & _ & HMR3 & _). destruct (mr_model B MR LAWS _ _ _ _ HMR3) as (Hh3 & Hlz3 & _).
destruct (win_goals L2 A2 _ md2 E3 HPB2 HMR3 Hent2 HA3 ltac:(vm_compute; reflexivity)) as [W3 O3].
apply (FI_segL API AX ztbl OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl_ok s0 E0 210 FSTK Wg Exg WR L2 A2 md2 E3 HPB2 ms3 [HB3] 2000 SB_STOPS 8 Q HFI3 lh2_ex
  ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; lia) ltac:(intros S' [<-|[]]; vm_compute; reflexivity)
  ltac:(vm_compute; reflexivity) W3 O3 Hh3 Hlz3).
intros S' E4 ms4 [<-|[]] HFI4 EA4 _.
replace (bx_fl HPB2) with 384%nat in EA4 by (vm_compute; reflexivity).
assert (HA4 : env_agree 210 E0 E4) by exact (eagree_tr _ _ _ _ HA3 (eagree_le 384 210 _ _ ltac:(lia) EA4)).
destruct (Hold2 pr1 24 Ipr1) as [Ipr1' Lpr1]. destruct (Hold2 pb1 48 Ipb1) as [Ipb1' Lpb1]. destruct (Hold2 pd1 _ Ipd1) as [Ipd1' Lpd1].
assert (C266 : base_val E4 (Some 266%nat) = ptr_addr L2 pr1)
  by (cbn [base_val]; rewrite (ag _ 266 _ _ EA4 ltac:(lia)), (ag _ 266 _ _ EA3 ltac:(unfold K2; lia)), Lpr1; exact B266).
assert (C288 : base_val E4 (Some 288%nat) = ptr_addr L2 pb1)
  by (cbn [base_val]; rewrite (ag _ 288 _ _ EA4 ltac:(lia)), (ag _ 288 _ _ EA3 ltac:(unfold K2; lia)), Lpb1; exact B288).
assert (C330 : base_val E4 (Some 330%nat) = ptr_addr L2 pr2) by (cbn [base_val]; rewrite (ag _ 330 _ _ EA4 ltac:(lia)); exact A330).
assert (C352 : base_val E4 (Some 352%nat) = ptr_addr L2 pb2) by (cbn [base_val]; rewrite (ag _ 352 _ _ EA4 ltac:(lia)); exact A352).
assert (V2 : sv_denot E4 (areg HB3) = Z_to_bv 64 (sz12_P w ht)).
{ replace (areg HB3) with size1_t by (vm_compute; reflexivity). rewrite zdenw_ok. f_equal. exact (size1_val E4 w ht (U2_of E4 HA4) (U3_of E4 HA4) Hw Hht). }
destruct (Hent2 pc nc Hpc) as [Ipc2 Lpc2]. destruct (Hent2 pf nf Hpf) as [Ipf2 Lpf2].
(* ---------- call 3 ---------- *)
apply (AZ HB3 K3 (hcs_n 4) (sz12_P w ht) L2 A2 md2 E4 ms4 (AF.rb3 (AF.rb3 b0 (sz0_P w ht)) (sz12_P w ht)) Q HFI4 HA4 HWF2 Hbd2 Hini2 Hent2 HRb2 Rc1 Rc2 Rc3
  ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(unfold K3; lia)
  ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
  ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) V2 SZ12 ltac:(vm_compute; reflexivity)).
{ intros r dr ad Hin. pose proof (skc_in HB3 (hcs_n 4) r dr ad Hin) as Hq.
  destruct (BX E4 HA4) as [B10 B11].
  replace (skc HB3 (hcs_n 4)) with ([((Some 2%nat, -240, 0, -240, 0), ([(-240, -176)], [])); ((Some 10%nat, 24, 140, 24, 24), ([], []));
     ((Some 11%nat, 0, 104, 0, 104), ([], [])); ((Some 11%nat, 184, 208, 184, 208), ([], []));
     ((None, CA_alloc_pixels, CA_av_cpu_count_printed, CA_alloc_pixels, CA_max_alloc_pixels), ([], []));
     ((None, PIXDESC, (PIXDESC + 112), PIXDESC, PIXDESC), ([], []));
     ((None, AL_JT, (AL_JT + 4), AL_JT, AL_JT), ([(AL_JT, (AL_JT + 4))], []));
     ((Some 266%nat, 0, 24, 0, 0), ([], [])); ((Some 288%nat, 0, 48, 0, 0), ([], []));
     ((Some 330%nat, 0, 24, 0, 0), ([], [])); ((Some 352%nat, 0, 48, 0, 0), ([], []))] : list (option nat * Z * Z * Z * Z * (list (Z * Z) * list YP09.chunk))) in Hq by (vm_compute; reflexivity).
  cbn [In] in Hq. destruct Hq as [Hq|[Hq|[Hq|[Hq|[Hq|[Hq|[Hq|[Hq|[Hq|[Hq|[Hq|[]]]]]]]]]]]];
    injection Hq as Qb Ql Qh Qwl Qwh Qd Qa; subst dr ad; split; try reflexivity.
  - apply rc_stk; congruence.
  - blk_close pc nc Ipc2 B10 Qb Ql Qh Qwl Qwh.
  - blk_close pf nf Ipf2 B11 Qb Ql Qh Qwl Qwh.
  - blk_close pf nf Ipf2 B11 Qb Ql Qh Qwl Qwh.
  - img_close img_ap err_ap Qb Ql Qh Qwl Qwh.
  - img_close img_desc err_desc Qb Ql Qh Qwl Qwh.
  - drop_close Qb Ql Qh Qwl Qwh.
  - blk_close pr1 24 Ipr1' C266 Qb Ql Qh Qwl Qwh.
  - blk_close pb1 48 Ipb1' C288 Qb Ql Qh Qwl Qwh.
  - blk_close pr2 24 Ipr2 C330 Qb Ql Qh Qwl Qwh.
  - blk_close pb2 48 Ipb2 C352 Qb Ql Qh Qwl Qwh. }
intros L3 A3 md3 E5 ms5 pr3 pb3 pd3 HFI5 EA5 HWF3 Hbd3 Hini3 Hent3 HRb3 Hold3 Mc3 Ipr3 Npr3 Ipb3 Npb3 Ipd3 Npd3 A394 A416 A417 Vm3.
change (K3 + 10)%nat with 394%nat in A394. change (K3 + 32)%nat with 416%nat in A416. change (K3 + 33)%nat with 417%nat in A417.
assert (HA5 : env_agree 210 E0 E5) by exact (eagree_tr _ _ _ _ HA4 (eagree_le K3 210 _ _ ltac:(unfold K3; lia) EA5)).
pose proof HFI5 as (_ & _ & HMR5 & _). destruct (mr_model B MR LAWS _ _ _ _ HMR5) as (Hh5 & Hlz5 & _).
destruct (win_goals L3 A3 _ md3 E5 HPB3 HMR5 Hent3 HA5 ltac:(vm_compute; reflexivity)) as [W5 O5].
apply (FI_segL API AX ztbl OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl_ok s0 E0 210 FSTK Wg Exg WR L3 A3 md3 E5 HPB3 ms5 [HC] 2000 SB_STOPS 8 Q HFI5 lhc_ex
  ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; lia) ltac:(intros S' [<-|[]]; vm_compute; reflexivity)
  ltac:(vm_compute; reflexivity) W5 O5 Hh5 Hlz5).
intros S' E6 ms6 [<-|[]] HFI6 EA6 _.
replace (bx_fl HPB3) with 448%nat in EA6 by (vm_compute; reflexivity).
assert (HA6 : env_agree 210 E0 E6) by exact (eagree_tr _ _ _ _ HA5 (eagree_le 448 210 _ _ ltac:(lia) EA6)).
destruct (Hold3 pr1 24 Ipr1') as [Ipr1'' Lpr1']. destruct (Hold3 pb1 48 Ipb1') as [Ipb1'' Lpb1']. destruct (Hold3 pd1 _ Ipd1') as [Ipd1'' Lpd1'].
destruct (Hold3 pr2 24 Ipr2) as [Ipr2' Lpr2]. destruct (Hold3 pb2 48 Ipb2) as [Ipb2' Lpb2]. destruct (Hold3 pd2 _ Ipd2) as [Ipd2' Lpd2].
assert (E65 : forall n, (n < 384)%nat -> ew E6 n = ew E4 n)
  by (intros n Hn; rewrite (ag _ n _ _ EA6 ltac:(lia)), (ag _ n _ _ EA5 ltac:(unfold K3; lia)); reflexivity).
apply (K L3 A3 md3 E6 ms6 pr1 pb1 pd1 pr2 pb2 pd2 pr3 pb3 pd3 HFI6 HA6 HRb3 Hent3).
- exists ([(pd1, sz0_P w ht); (pb1, 48); (pr1, 24)] ++ [(pd2, sz12_P w ht); (pb2, 48); (pr2, 24)] ++ [(pd3, sz12_P w ht); (pb3, 48); (pr3, 24)]).
  split; [exact (MC.mchain_app _ _ _ _ _ Mc1 (MC.mchain_app _ _ _ _ _ Mc2 Mc3)) | reflexivity].
- exact Ipr1''.
- exact Npr1.
- exact Ipb1''.
- exact Npb1.
- exact Ipd1''.
- exact Npd1.
- exact Ipr2'.
- intros Hq. apply Npr2. exact (proj1 (Hent1 _ _ Hq)).
- exact Ipb2'.
- intros Hq. apply Npb2. exact (proj1 (Hent1 _ _ Hq)).
- exact Ipd2'.
- intros Hq. apply Npd2. exact (proj1 (Hent1 _ _ Hq)).
- exact Ipr3.
- intros Hq. apply Npr3. exact (proj1 (Hent2 _ _ Hq)).
- exact Ipb3.
- intros Hq. apply Npb3. exact (proj1 (Hent2 _ _ Hq)).
- exact Ipd3.
- intros Hq. apply Npd3. exact (proj1 (Hent2 _ _ Hq)).
- intros Heq. apply Npd2. rewrite <- Heq. exact Ipd1.
- intros Heq. apply Npd3. rewrite <- Heq. exact Ipd1'.
- intros Heq. subst pd3. exact (Npd3 Ipd2).
- rewrite E65 by lia. rewrite Lpr1'. exact C266.
- rewrite E65 by lia. rewrite Lpb1'. exact C288.
- rewrite E65 by lia. rewrite (ag _ 289 _ _ EA4 ltac:(lia)), (ag _ 289 _ _ EA3 ltac:(unfold K2; lia)), (ag _ 289 _ _ EA2 ltac:(lia)), Lpd1', Lpd1. exact A289.
- rewrite E65 by lia. rewrite Lpr2. exact C330.
- rewrite E65 by lia. rewrite Lpb2. exact C352.
- rewrite E65 by lia. rewrite (ag _ 353 _ _ EA4 ltac:(lia)), Lpd2. exact A353.
- rewrite (ag _ 394 _ _ EA6 ltac:(lia)). exact A394.
- rewrite (ag _ 416 _ _ EA6 ltac:(lia)). exact A416.
- rewrite (ag _ 417 _ _ EA6 ltac:(lia)). exact A417.
- destruct Vm1 as [v1 Q1]. destruct Vm2 as [v2 Q2]. destruct Vm3 as [v3 Q3]. exists v3. rewrite Q3, Q2, Q1. reflexivity.
Qed.

End c.
End NativeWorldImage.
