(* SPDX-License-Identifier: MIT *)
(* Fg2OkP_2: PROVED: az_step.
   Content: one av_buffer_allocz call step of fuzz_get_buffer2.
   Template of the three-plane buffer-path set ffgb3 (ProofKit, FFmpeg/Composition/Ffgb3), rendered into a decoder
   root by stage_canon.py --set ffgb3 as theories/Harness/NativeExecution/Ffgb3/Fg2OkP_2.v (logical
   NativeWorld.Exp.Ffgb3.Fg2OkP_2); substitutions ZERO12V_fuzzer / ZERO12V only.  Requires the decode-rule set canon rendered
   in the same root (GbFmt, Fg2SpecP, FfgbP, FfgbEP) and the decoder-local NativeWorld.Exp.Canon.Params.
   Descends from CLJR (in-progress-proofs/ffmpeg-cljr-main) theories/Codec/Gb411/Fg2Ok411_2.v;
   generator chain: runs/x3-generic-chain/togen.py (CLJR Gb411 text renamed onto the R210 image by runs/r210-getbuffer), runs/x3b-wider-record (vertical chroma shift, hand edits listed in its PROGRESS.md), byte-identical through runs/ffgb-generic2/scripts/gen_x3c.py (planes_differ01/02 widening).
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import Fg2CbSpecP Fg2KitP Fg2OkP_1.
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

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation ztbl := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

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

Definition ent_ok (L : layout) (A : astate) : Prop :=
  forall p n, In (p, n) (user_blocks (s_A s0)) -> In (p, n) (user_blocks A) /\ ptr_addr L p = ptr_addr (s_L s0) p.

(* the class of an engine region at an allocator call: stack (callee part dropped), inside a live block, or image *)
Definition rcls (L : layout) (A : astate) (E : env) (r : YP09.region) (dr : list (Z * Z)) : Prop :=
  (r_base r = Some 2%nat /\ r_lo r = -240 /\ r_hi r = 0 /\ dr = [(-240, -176)]) \/
  (r_lo r < r_hi r /\ (forall o, r_wlo r <= o < r_whi r -> indrop dr o = false) /\
   ((exists p m, In (p, m) (user_blocks A) /\ ptr_addr L p <= base_val E (r_base r) + r_lo r /\ base_val E (r_base r) + r_hi r <= ptr_addr L p + m) \/
    ((forall a, base_val E (r_base r) + r_lo r <= a < base_val E (r_base r) + r_hi r -> in_img B a) /\
     (forall o, r_lo r <= o < r_hi r -> indrop dr o = false -> ~ static_owned B (base_val E (r_base r) + o) /\
        ~ CK.ctxX (base_val E (r_base r) + o) /\ ~ (errno_addr B <= base_val E (r_base r) + o < errno_addr B + 4))))).

Lemma in_img_dec : forall a, in_img B a \/ ~ in_img B a.
Proof.
intros a. unfold in_img. destruct (ms_segs B) as [|s1 l] eqn:Es; [right; intros [H _]; exact (H eq_refl)|].
destruct (existsb (fun s => (bv_unsigned (fst s) <=? a) && (a <? bv_unsigned (fst s) + bv_unsigned (snd s))) (segments_reserved (s1 :: l))) eqn:X.
- left. split; [discriminate|]. apply existsb_exists in X as (sg & Hin & Hc). apply andb_prop in Hc as [C1 C2].
  apply Z.leb_le in C1. apply Z.ltb_lt in C2. exists sg. split; [exact Hin | lia].
- right. intros [_ (sg & Hin & Hc)]. assert (Hx : existsb (fun s => (bv_unsigned (fst s) <=? a) && (a <? bv_unsigned (fst s) + bv_unsigned (snd s))) (segments_reserved (s1 :: l)) = true).
  { apply existsb_exists. exists sg. split; [exact Hin|]. apply andb_true_intro. split; [apply Z.leb_le | apply Z.ltb_lt]; lia. }
  congruence.
Qed.
Lemma in_entry_dec : forall a, in_entry_blk s0 a \/ ~ in_entry_blk s0 a.
Proof.
intros a. unfold in_entry_blk, in_rng.
destruct (existsb (fun b => (ptr_addr (s_L s0) (fst b) <=? a) && (a <? ptr_addr (s_L s0) (fst b) + snd b)) (user_blocks (s_A s0))) eqn:X.
- left. apply existsb_exists in X as ([p n] & Hin & Hc). apply andb_prop in Hc as [C1 C2]. apply Z.leb_le in C1. apply Z.ltb_lt in C2.
  exists p, n. split; [exact Hin | cbv [fst snd] in *; lia].
- right. intros (p & n & Hin & Ha). assert (Hx : existsb (fun b => (ptr_addr (s_L s0) (fst b) <=? a) && (a <? ptr_addr (s_L s0) (fst b) + snd b)) (user_blocks (s_A s0)) = true).
  { apply existsb_exists. exists (p, n). split; [exact Hin|]. apply andb_true_intro. cbv [fst snd]. split; [apply Z.leb_le | apply Z.ltb_lt]; lia. }
  congruence.
Qed.
Lemma owned_Exg : forall L A m md a, aa_MR API L A m md -> ent_ok L A -> owned B L A a -> Exg L A a.
Proof.
intros L A m md a HMR Hent [Ha|Hs]; [|right; left; exact Hs].
destruct (in_img_dec a) as [Hi|Hi].
- right; right. exact (ax_img AX L A m md a HMR Hi Ha).
- left. pose proof (mr_owned_low B _ (aa_laws API) _ _ _ _ a HMR (or_introl Ha)) as Hl. split; [exact Hl|]. split; [exact Hi|].
  intros (p & n & Hp & Hq). destruct Ha as [_ Hnu]. apply Hnu. destruct (Hent p n Hp) as [Hp' HpL].
  exists (p, n). split; [exact Hp'|]. cbn [fst snd]. unfold in_rng in Hq. unfold ptr_addr in HpL. rewrite HpL. unfold ptr_addr in Hq. exact Hq.
Qed.
Lemma ctx_hi : forall x, alloc_ceiling <= x -> ~ CK.ctxX x.
Proof. intros x Hx Hc. pose proof (BZ2.ctx_low x Hc). pose proof YM05.alloc_ceiling_val. lia. Qed.
Lemma glob_not_owned : forall L A m md i, MR L A m md -> 0 <= i < 16 -> ~ owned B L A (ALLOC_PIXELS_G + i).
Proof.
intros L A m md i HMR Hi [Ha|Hs].
- exact (ALLOC_ctx i Hi (ax_img AX L A m md _ HMR (ALLOC_img i Hi) Ha)).
- exact (ALLOC_static i Hi Hs).
Qed.

(* the allocation constants are unchanged at every FI state *)
Lemma consts_at : forall L A md E S ms, FIx L A md E S ms -> BA2.consts (ms_mem ms) CA_av_buffer_default_free.
Proof.
intros L A md E S ms HFI. destruct HFI as (_ & _ & _ & Hout & _).
destruct Hpre as (_ & (_ & _ & _ & _ & _ & _ & _ & (_ & C0) & _)). destruct C0 as (C1 & C2 & C3).
pose proof Habi as (_ & _ & Hcp). destruct Hcp as (HMRs & _ & _ & _ & _ & Hceil & _).
pose proof (frame_blk b0 s0 ctx frame cod cid w ht alloc maxp Hpre) as (pf & nf & Hpf0 & Hpf1 & Hpf2). pose proof YM05.alloc_ceiling_val as ACV.
assert (K : forall x, BA2.acells x -> mbyte zsegs (ms_mem ms) x = mbyte zsegs (s_mem s0) x).
{ intros x Hx. destruct (BA2.plain_cells x Hx) as (Hi & Hc & Hs & He). pose proof (CK.img_rng x Hi) as Rx.
  pose proof (img_low x Hi) as Rl. pose proof img_lits as IL. unfold FSTK in Hceil.
  apply Hout; [lia | intros [Q|Q]; [unfold FSTK in Q; lia | exact (He Q)] | | intros [Q|[Q|Q]]; [exact (proj1 (proj2 Q) Hi) | exact (Hs Q) | exact (Hc Q)]].
  intros Hw. assert (Hb : ptr_addr (s_L s0) pf <= x < ptr_addr (s_L s0) pf + nf \/ ALLOC_PIXELS_G <= x < ALLOC_PIXELS_G + 8) by (unfold Fg2OkP_1.Wg in Hw; lia).
  destruct Hb as [Hb|Hb].
  - apply (ax_blocks_img AX (s_L s0) (s_A s0) _ _ pf nf (x - ptr_addr (s_L s0) pf) HMRs Hpf0 ltac:(lia)).
    replace (ptr_addr (s_L s0) pf + (x - ptr_addr (s_L s0) pf)) with x by lia. exact Hi.
  - unfold BA2.acells, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll.MAXA, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.REPL, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.BaRun2.FREEP, ALLOC_PIXELS_G in *. lia. }
split; [|split].
- intros k Hk. rewrite K by (unfold BA2.acells; lia). exact (C1 k Hk).
- intros i Hi. rewrite K by (unfold BA2.acells; lia). exact (C2 i Hi).
- intros k Hk. rewrite K by (unfold BA2.acells; lia). exact (C3 k Hk).
Qed.

(* a fresh block is disjoint from a range covered by old blocks, and from an image range *)
Lemma DB : forall L A L2 A2 m2 md2 q k lo hi, aa_MR API L2 A2 m2 md2 -> 0 < k -> lo < hi -> In (q, k) (user_blocks A2) -> ~ In (q, k) (user_blocks A) ->
  (forall p n, In (p, n) (user_blocks A) -> In (p, n) (user_blocks A2) /\ ptr_addr L2 p = ptr_addr L p) ->
  (exists p n, In (p, n) (user_blocks A) /\ ptr_addr L p <= lo /\ hi <= ptr_addr L p + n) ->
  hi <= ptr_addr L2 q \/ ptr_addr L2 q + k <= lo.
Proof.
intros L A L2 A2 m2 md2 q k lo hi HMR2 Hk Lh Hq1 Hq2 Hent0 (p & n & Hp & H1 & H2).
destruct (Hent0 p n Hp) as [Hp2 HpL].
assert (Hne : (q, k) <> (p, n)) by (intros E'; apply Hq2; rewrite E'; exact Hp).
destruct (blk_disj API L2 A2 _ _ q k p n HMR2 Hq1 Hp2 Hne); lia.
Qed.
Lemma DI : forall L2 A2 m2 md2 q k lo hi, aa_MR API L2 A2 m2 md2 -> 0 < k -> lo < hi -> In (q, k) (user_blocks A2) -> (forall a, lo <= a < hi -> in_img B a) ->
  hi <= ptr_addr L2 q \/ ptr_addr L2 q + k <= lo.
Proof.
intros L2 A2 m2 md2 q k lo hi HMR2 Hk Lh Hq1 Hc. destruct (Z_le_gt_dec hi (ptr_addr L2 q)) as [|G1']; [left; lia|].
destruct (Z_le_gt_dec (ptr_addr L2 q + k) lo) as [|G2']; [right; lia|]. exfalso.
set (mm := Z.max lo (ptr_addr L2 q)).
assert (Hm : lo <= mm < hi /\ ptr_addr L2 q <= mm < ptr_addr L2 q + k) by (unfold mm; lia).
apply (ax_blocks_img AX L2 A2 _ _ q k (mm - ptr_addr L2 q) HMR2 Hq1 ltac:(lia)).
replace (ptr_addr L2 q + (mm - ptr_addr L2 q)) with mm by lia. apply Hc. exact (proj1 Hm).
Qed.

Lemma st_okB_F {fx : FPState} : forall E S ms, st_okB zsegs E S ms -> st_okF zsegs E (bss S) ms.
Proof. intros E S ms ((HF & _) & _). exact HF. Qed.

Lemma indrop1_f : forall a b o, indrop [(a, b)] o = false -> ~ (a <= o < b).
Proof. intros a b o H. unfold indrop in H. cbn [existsb fst snd] in H. destruct (Z.leb_spec a o), (Z.ltb_spec o b); cbn in H; try discriminate; lia. Qed.
Lemma indrop1_t : forall a b o, indrop [(a, b)] o = true -> a <= o < b.
Proof. intros a b o H. unfold indrop in H. cbn [existsb fst snd] in H. destruct (Z.leb_spec a o), (Z.ltb_spec o b); cbn in H; try discriminate; lia. Qed.
Lemma in_combine_ex {T U : Type} : forall (l1 : list T) (l2 : list U) x, length l1 = length l2 -> In x l1 -> exists y, In (x, y) (combine l1 l2).
Proof.
induction l1 as [|a l1 IH]; intros l2 x Hl Hx; [destruct Hx|]. destruct l2 as [|b l2]; [discriminate|].
destruct Hx as [<-|Hx]; [exists b; left; reflexivity|]. injection Hl as Hl. destruct (IH l2 x Hl Hx) as (y & Hy). exists y. right. exact Hy.
Qed.

(** THE CALL STEP *)
Theorem az_step : forall (S : bx) (K : nat) (cs : list (list (Z * Z) * list YP09.chunk)) (n : Z) L A md E ms rb Q,
  FIx L A md E S ms -> env_agree 210 E0 E ->
  WF A -> bounded A -> st_init_done A = true -> ent_ok L A ->
  res_ok A rb -> room rb n -> room (rb_malloc rb n) 48 -> room (rb_malloc (rb_malloc rb n) 48) 24 ->
  ss_pc (bss S) = CA_av_buffer_allocz -> ss_resv (bss S) = None -> ss_atoms_ltF K (bss S) = true -> (210 <= K)%nat ->
  length cs = length (ss_mem (bss S)) ->
  regions_wf (post_mem (ss_mem (bss S)) cs ++ buf_regs_t (K + 10) (K + 32) (K + 33) (areg S)) = true ->
  sr_get (ss_regs (bss S)) 1%bv = SLit CA_fgb2_p194 -> sr_get (ss_regs (bss S)) 2%bv = SOff 2 (-176) -> sr_get (ss_regs (bss S)) 4%bv = SOff 4 0 ->
  sv_atoms_lt K (areg S) = true -> sv_denot E (areg S) = Z_to_bv 64 n -> 1 <= n <= OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll.MAXV ->
  forallb (fun r => obase_lt K (r_base r)) (ss_mem (bss S)) = true ->
  (forall r dr ad, In (r, (dr, ad)) (combine (ss_mem (bss S)) cs) -> ad = [] /\ rcls L A E r dr) ->
  (forall L2 A2 md2 E' ms' (pr pb pd : sptr),
     FIx L2 A2 md2 E' (post_bx S CA_fgb2_p194 K cs (buf_regs_t (K + 10) (K + 32) (K + 33) (areg S)) (nfa K)) ms' ->
     env_agree K E E' ->
     WF A2 -> bounded A2 -> st_init_done A2 = true -> ent_ok L2 A2 -> res_ok A2 (AF.rb3 rb n) ->
     (forall p m, In (p, m) (user_blocks A) -> In (p, m) (user_blocks A2) /\ ptr_addr L2 p = ptr_addr L p) ->
     MC.mchain A [(pd, n); (pb, 48); (pr, 24)] A2 ->
     In (pr, 24) (user_blocks A2) -> ~ In (pr, 24) (user_blocks A) -> In (pb, 48) (user_blocks A2) -> ~ In (pb, 48) (user_blocks A) ->
     In (pd, n) (user_blocks A2) -> ~ In (pd, n) (user_blocks A) ->
     bv_unsigned (ew E' (K + 10)) = ptr_addr L2 pr -> bv_unsigned (ew E' (K + 32)) = ptr_addr L2 pb -> bv_unsigned (ew E' (K + 33)) = ptr_addr L2 pd ->
     (exists vm', md2 = with_vmmaps vm' md) ->
     SR zsegs (mkCfg ms' md2) Q) ->
  SR zsegs (mkCfg ms md) Q.
Proof.
intros S K cs n L A md E ms rb Q HFI HA0 HWF Hbd Hini Hent HRb Hrm1 Hrm2 Hrm3 Hpc Hrv Hat HK Hlen Hwf R1 R2 R4 Hna HN Hn Hob Hcls Kc.
pose proof Habi as (Hfrm0 & Harg0 & Hcp). destruct Hcp as (HMR0 & HWF0 & Hbd0 & Hret & Hsp16 & Hceil & Hsp63 & Hstkw & Htp & Herr & _).
pose proof (frame_blk b0 s0 ctx frame cod cid w ht alloc maxp Hpre) as (pf & nf & Hpf0 & Hpf1 & Hpf2).
pose proof YM05.alloc_ceiling_val as ACV. pose proof YM05.alloc_ceiling_lt as ACL. unfold FSTK in Hceil.
pose proof HFI as (HS & Hag & HMR & Hout & Hscr & HW & Hfrm & Hfr).
pose proof (@st_okB_F (fp_of ms) E S ms HS) as HF. pose proof (st_okF_regs_ok zsegs E _ ms HF) as R.
assert (RL : forall (r : reg) v, sr_get (ss_regs (bss S)) r = v -> getr (ms_regs ms) r = sv_denot E v) by (intros r v Hv; rewrite (R r); f_equal; exact Hv).
pose proof (bv_unsigned_in_range 64 (getr (s_regs s0) 2)) as Rsp. change (bv_modulus 64) with (2 ^ 64) in Rsp. fold (spZ (s_regs s0)) in Rsp.
assert (B2 : bv_unsigned (ew E 2) = sp) by (destruct HA0 as [HA _]; rewrite HA by lia; exact (proj1 (env0 API b0 s0 ctx frame cod cid w ht alloc maxp Habi Hpre))).
assert (G1 : getr (ms_regs ms) 1%bv = Z_to_bv 64 CA_fgb2_p194) by (rewrite (RL 1%bv _ R1); reflexivity).
assert (G2 : getr (ms_regs ms) 2%bv = Z_to_bv 64 (sp - 176)) by (rewrite (RL 2%bv _ R2); cbn [sv_denot]; rewrite B2; reflexivity).
assert (Hspm : spZ (ms_regs ms) = sp - 176) by (unfold spZ at 1; rewrite G2; apply U64r; lia).
assert (G10 : getr (ms_regs ms) 10%bv = Z_to_bv 64 n) by (rewrite (R 10%bv); exact HN).
destruct ERRNO_LOW as [EL1 EL2].
assert (Hsub0 : forall p m, In (p, m) (user_blocks (s_A s0)) -> In (p, m) (user_blocks A)) by (intros p m Hp; exact (proj1 (Hent p m Hp))).
apply (FgbSegUn.FI_call_mem API s0 E0 210 FSTK Wg Exg (Wrange API ERRNO_LOW b0 s0 ctx frame cod cid w ht alloc maxp Habi Hpre) BZ2.S_buffer_allocz3 CA_av_buffer_allocz (n, rb)
  L A md E S ms CA_fgb2_p194 K cs (buf_regs_t (K + 10) (K + 32) (K + 33) (areg S)) (nfa K) Q BZ);
  cbn [sc_stk sc_a sc_pre sc_fp sc_ret sc_exit BZ2.S_buffer_allocz3].
- intros ? ? ? [].
- exact HFI.
- exact Hpc.
- exact Hrv.
- exact Hat.
- exact HK.
- exact Hlen.
- exact Hwf.
- exact G1.
- unfold call_pre_k. rewrite Hspm.
  assert (BZS : BZ2.BZ_STACK = 8368) by reflexivity. rewrite BZS.
  refine (conj HMR (conj HWF (conj Hbd (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))));
    [rewrite G1; vm_compute; reflexivity | rewrite Zminus_mod, Hsp16; reflexivity | lia | lia | | | | ].
  + intros x Hx. apply Hscr. unfold scratch_k, FSTK. left. lia.
  + rewrite (RL 4%bv _ R4). rewrite denot_off0. destruct HA0 as [HA _]. rewrite HA by lia.
    unfold Fg2OkP_1.E0. rewrite h_ew_r by lia. exact Htp.
  + intros x Hx. apply Hscr. unfold scratch_k. right. exact Hx.
  + intros Hf. congruence.
- intros i v Hn' Hi. destruct i as [|i]; cbn [nth_error] in Hn'; [|destruct i; discriminate]. injection Hn' as <-.
  replace (Z_to_bv 5 (10 + Z.of_nat 0)) with (10%bv : reg) by (apply bv_eq; reflexivity). exact G10.
- unfold BA2.buf_pre. cbn [h_mem h_A]. split; [exact Hn|]. split; [exists CA_av_buffer_default_free; split; [lia | exact (consts_at L A md E S ms HFI)]|].
  split; [exact HRb|]. split; [exact Hrm1|]. split; [exact Hrm2 | exact Hrm3].
- intros x [].
- intros x Hx. unfold scratch_k in Hx |- *. rewrite Hspm in Hx. unfold FSTK. assert (BZS : BZ2.BZ_STACK = 8368) by reflexivity. rewrite BZS in Hx. lia.
- intros L2 A2 regs2 mem2 md2 h' HMR2 OL OA Omd Om Hrt Hscr2.
  destruct Hrt as (pr & pb & pd & Hkeep & Hhf & Hini2 & HRb2 & Hlen2 & Hnew & Ipr & Npr & Ipb & Npb & Ipd & Npd & Dpr & Dpb & Hr & Hrb & Hrd & Hrn & Hbd' & Hbn & Hz & Hmc & Hhd).
  unfold BA2.buf_hdr in Hhd. cbn [h_L h_A h_md h_mem] in *. subst L2 A2 md2.
  destruct Hhd as (X16 & X24 & X32 & X40 & X44 & X20).
  pose proof (X24 CA_av_buffer_default_free (proj2 (proj2 (consts_at L A md E S ms HFI)))) as X24f.
  destruct Hhf as (HWF2 & Hbd2 & Hadr & Hvm & Hf5 & Hf6). cbn [h_L h_A h_md h_mem] in *.
  set (L2 := h_L h') in *. set (A2 := h_A h') in *.
  assert (BZS : BZ2.BZ_STACK = 8368) by reflexivity.
  assert (Hent2 : ent_ok L2 A2).
  { intros p m Hp. destruct (Hent p m Hp) as [H1 H2]. split; [exact (Hkeep _ H1)|]. rewrite (Hadr p m H1 (Hkeep _ H1)). exact H2. }
  assert (Hent0 : forall p m, In (p, m) (user_blocks A) -> In (p, m) (user_blocks A2) /\ ptr_addr L2 p = ptr_addr L p)
    by (intros p m Hp; split; [exact (Hkeep _ Hp) | exact (Hadr p m Hp (Hkeep _ Hp))]).
  assert (NC2 : forall x, sp - 176 <= x -> ~ scratch_k B BZ2.BZ_STACK (ms_regs ms) x) by (intros x Hx Hc; unfold scratch_k in Hc; rewrite Hspm, BZS in Hc; lia).
  assert (HI : forall x, 0 <= x < 2 ^ 64 -> ~ scratch_k B BZ2.BZ_STACK (ms_regs ms) x -> (alloc_ceiling <= x \/ in_img B x) ->
      ~ owned B L A x -> ~ owned B L2 A2 x -> ~ CK.ctxX x ->
      mbyte zsegs mem2 x = mbyte zsegs (ms_mem ms) x /\ (writable_at zsegs (ms_mem ms) x <-> writable_at zsegs mem2 x)).
  { intros x Hx Hc Hk N1 N2 Nc. destruct (Om x Hx Hc) as [O1 O2]. destruct (Hf5 x ltac:(destruct Hk; [left; lia | right; assumption]) N1 N2 Nc (fun Q => Q)) as [F1 F2].
    split; [congruence|]. rewrite F2. exact O2. }
  assert (NCA : forall p m i, In (p, m) (user_blocks A) -> 0 <= i < m -> ~ scratch_k B BZ2.BZ_STACK (ms_regs ms) (ptr_addr L p + i)).
  { intros p m i Hp Hi Hc. pose proof (user_range API L A _ _ p m HMR Hp). unfold scratch_k in Hc. rewrite Hspm, BZS in Hc.
    destruct Hc as [Hc|Hc]; [lia | exact (ERRNO_blk L A _ _ p m i HMR Hp Hi Hc)]. }
  assert (HB0 : forall p m i, In (p, m) (user_blocks A) -> 0 <= i < m ->
      mbyte zsegs mem2 (ptr_addr L p + i) = mbyte zsegs (ms_mem ms) (ptr_addr L p + i) /\
      (writable_at zsegs (ms_mem ms) (ptr_addr L p + i) <-> writable_at zsegs mem2 (ptr_addr L p + i))).
  { intros p m i Hp Hi. pose proof (user_range API L A _ md p m HMR Hp) as Ur.
    destruct (Om (ptr_addr L p + i) ltac:(lia) (NCA p m i Hp Hi)) as [O1 O2].
    rewrite <- (Hf6 p m i Hp (Hkeep _ Hp) Hi (fun Q => Q)). split; [symmetry; exact O1|].
    split; intros _; [| exact (user_writable API L A _ md p m i HMR Hp Hi)].
    rewrite <- (Hadr p m Hp (Hkeep _ Hp)). exact (user_writable API L2 A2 _ _ p m i HMR2 (Hkeep _ Hp) Hi). }
  assert (HB : forall p m x, In (p, m) (user_blocks A) -> ptr_addr L p <= x < ptr_addr L p + m ->
      mbyte zsegs mem2 x = mbyte zsegs (ms_mem ms) x /\ (writable_at zsegs (ms_mem ms) x <-> writable_at zsegs mem2 x)).
  { intros p m x Hp Hx. replace x with (ptr_addr L p + (x - ptr_addr L p)) by lia. apply (HB0 p m); [exact Hp | lia]. }
  rewrite Hr in Hrb, Hrd, Hrn.
  pose proof (user_range API L2 A2 _ _ pr 24 HMR2 Ipr) as Ur. pose proof (user_range API L2 A2 _ _ pb 48 HMR2 Ipb) as Ub.
  pose proof (user_range API L2 A2 _ _ pd n HMR2 Ipd) as Ud.
  assert (NCB : forall p m i, In (p, m) (user_blocks A2) -> 0 <= i < m -> ~ scratch_k B BZ2.BZ_STACK (ms_regs ms) (ptr_addr L2 p + i)).
  { intros p m i Hp Hi Hc. pose proof (user_range API L2 A2 _ _ p m HMR2 Hp). unfold scratch_k in Hc. rewrite Hspm, BZS in Hc.
    destruct Hc as [Hc|Hc]; [lia | exact (ERRNO_blk L2 A2 _ _ p m i HMR2 Hp Hi Hc)]. }
  assert (OB : forall p m a v, In (p, m) (user_blocks A2) -> ptr_addr L2 p <= a -> a + 8 <= ptr_addr L2 p + m -> h8 h' a v -> fld8 mem2 a v).
  { intros p m a v Hp H1 H2 Hv k Hk. pose proof (user_range API L2 A2 _ _ p m HMR2 Hp).
    replace (a + Z.of_nat k) with (ptr_addr L2 p + (a + Z.of_nat k - ptr_addr L2 p)) by lia.
    rewrite <- (proj1 (Om (ptr_addr L2 p + (a + Z.of_nat k - ptr_addr L2 p)) ltac:(lia) (NCB p m (a + Z.of_nat k - ptr_addr L2 p) Hp ltac:(lia)))).
    replace (ptr_addr L2 p + (a + Z.of_nat k - ptr_addr L2 p)) with (a + Z.of_nat k) by lia. exact (Hv k Hk). }
  assert (OB4 : forall p m a v, In (p, m) (user_blocks A2) -> ptr_addr L2 p <= a -> a + 4 <= ptr_addr L2 p + m -> h4 h' a v -> fld4 mem2 a v).
  { intros p m a v Hp H1 H2 Hv k Hk. pose proof (user_range API L2 A2 _ _ p m HMR2 Hp).
    replace (a + Z.of_nat k) with (ptr_addr L2 p + (a + Z.of_nat k - ptr_addr L2 p)) by lia.
    rewrite <- (proj1 (Om (ptr_addr L2 p + (a + Z.of_nat k - ptr_addr L2 p)) ltac:(lia) (NCB p m (a + Z.of_nat k - ptr_addr L2 p) Hp ltac:(lia)))).
    replace (ptr_addr L2 p + (a + Z.of_nat k - ptr_addr L2 p)) with (a + Z.of_nat k) by lia. exact (Hv k Hk). }
  set (xv := fun j : nat => Z_to_bv 64 (match j with 0%nat => ptr_addr L2 pb | _ => ptr_addr L2 pd end)).
  assert (HIGH : forall x, alloc_ceiling <= x -> ~ owned B L A x /\ ~ owned B L2 A2 x).
  { intros x Hx. split; intros Ho; [pose proof (mr_owned_low B MR LAWS _ _ _ _ x HMR Ho) | pose proof (mr_owned_low B MR LAWS _ _ _ _ x HMR2 Ho)]; lia. }
  set (E4 := env_post E K regs2 xv).
  assert (EA : env_agree K E E4) by exact (env_post_agree E K regs2 xv).
  assert (B10K : bv_unsigned (ew E4 (K + 10)) = ptr_addr L2 pr) by (rewrite <- Hr; f_equal; exact (env_post_reg E K regs2 xv 10 ltac:(lia))).
  assert (V32 : ew E4 (K + 32) = Z_to_bv 64 (ptr_addr L2 pb)) by (replace (K + 32)%nat with (K + 32 + 0)%nat by lia; exact (env_post_x E K regs2 xv 0)).
  assert (V33 : ew E4 (K + 33) = Z_to_bv 64 (ptr_addr L2 pd)) by (replace (K + 33)%nat with (K + 32 + 1)%nat by lia; exact (env_post_x E K regs2 xv 1)).
  assert (B32 : bv_unsigned (ew E4 (K + 32)) = ptr_addr L2 pb) by (rewrite V32; apply U64r; lia).
  assert (B33 : bv_unsigned (ew E4 (K + 33)) = ptr_addr L2 pd) by (rewrite V33; apply U64r; lia).
  assert (VN : sv_denot E4 (areg S) = Z_to_bv 64 n) by (rewrite (sv_denot_agree K E E4 _ EA Hna); exact HN).
  exists xv. split; [|split; [|split]].
  + (* memory outside scratch / W / exempt *)
    intros x Hx Hn' Hw' Hex. split; [exact Hex|].
    assert (N1 : ~ owned B L A x) by (intros Ho; exact (Hex (owned_Exg L A _ md x HMR Hent Ho))).
    assert (N2 : ~ owned B L2 A2 x) by (intros Ho; exact (Hex (owned_Exg L2 A2 _ _ x HMR2 Hent2 Ho))).
    destruct (Z_lt_ge_dec x alloc_ceiling) as [Lx|Lx]; [destruct (in_img_dec x) as [Ix|Ix]|].
    * destruct (Hf5 x (or_intror Ix) N1 N2 (fun Q => Hex (or_intror (or_intror Q))) (fun Q => Q)) as [F1 F2]. split; [exact F1 | exact F2].
    * destruct (in_entry_dec x) as [(p & m & Hp & Hq)|Ex]; [|exfalso; apply Hex; left; split; [lia|]; split; assumption].
      destruct (Hent p m Hp) as [HpA HpL]. unfold in_rng in Hq. rewrite <- HpL in Hq.
      replace x with (ptr_addr L p + (x - ptr_addr L p)) by lia.
      rewrite (Hf6 p m (x - ptr_addr L p) HpA (Hkeep _ HpA) ltac:(lia) (fun Q => Q)). split; [reflexivity|].
      split; intros _; [| exact (user_writable API L A _ md p m (x - ptr_addr L p) HMR HpA ltac:(lia))].
      rewrite <- (Hadr p m HpA (Hkeep _ HpA)). pose proof (user_range API L2 A2 _ _ p m HMR2 (Hkeep _ HpA)).
      pose proof (Hadr p m HpA (Hkeep _ HpA)).
      apply (proj2 (Om (ptr_addr L2 p + (x - ptr_addr L2 p)) ltac:(lia) (NCB p m (x - ptr_addr L2 p) (Hkeep _ HpA) ltac:(lia)))).
      exact (user_writable API L2 A2 _ _ p m (x - ptr_addr L2 p) HMR2 (Hkeep _ HpA) ltac:(lia)).
    * assert (Hk : alloc_ceiling <= x < 2 ^ 64 \/ in_img B x) by (left; lia).
      destruct (Hf5 x Hk N1 N2 (fun Q => Hex (or_intror (or_intror Q))) (fun Q => Q)) as [F1 F2]. split; [exact F1 | exact F2].
  + (* scratch and W stay writable *)
    intros x Hx Hn'. assert (Hrx : 0 <= x < 2 ^ 64) by (apply (Wrange API ERRNO_LOW b0 s0 ctx frame cod cid w ht alloc maxp Habi Hpre); exact Hx).
    destruct Hx as [Hx|Hx].
    * assert (Hc : alloc_ceiling <= x) by (unfold scratch_k in Hx, Hn'; rewrite Hspm, BZS in Hn'; unfold FSTK in Hx; lia).
      destruct (HIGH x Hc) as [N1 N2]. assert (Hk : alloc_ceiling <= x < 2 ^ 64 \/ in_img B x) by (left; lia).
      apply (proj1 (proj2 (Hf5 x Hk N1 N2 (ctx_hi x Hc) (fun Q => Q)))). exact (Hscr x Hx).
    * unfold Fg2OkP_1.Wg in Hx. destruct Hx as [Hx|[Hx|Hx]].
      1,2: destruct (Hent2 pf nf Hpf0) as [IpfA2 HpfL2]; assert (Ho : 0 <= x - ptr_addr L2 pf < nf) by lia;
           pose proof (user_range API L2 A2 _ _ pf nf HMR2 IpfA2);
           replace x with (ptr_addr L2 pf + (x - ptr_addr L2 pf)) by lia;
           apply (proj2 (Om (ptr_addr L2 pf + (x - ptr_addr L2 pf)) ltac:(lia) (NCB pf nf (x - ptr_addr L2 pf) IpfA2 Ho)));
           exact (user_writable API L2 A2 _ _ pf nf _ HMR2 IpfA2 Ho).
      replace x with (ALLOC_PIXELS_G + (x - ALLOC_PIXELS_G)) by lia.
      apply (proj1 (proj2 (Hf5 _ (or_intror (ALLOC_img (x - ALLOC_PIXELS_G) ltac:(lia))) (glob_not_owned L A _ md (x - ALLOC_PIXELS_G) HMR ltac:(lia)) (glob_not_owned L2 A2 _ _ (x - ALLOC_PIXELS_G) HMR2 ltac:(lia)) (ALLOC_ctx (x - ALLOC_PIXELS_G) ltac:(lia)) (fun Q => Q)))).
      apply HW. unfold Fg2OkP_1.Wg. lia.
  + (* re-entry obligations *)
    assert (BE : forall b, obase_lt K b = true -> base_val E4 b = base_val E b) by (intros b Hb; exact (base_val_agree K E E4 b EA Hb)).
    assert (OBL : forall r, In r (ss_mem (bss S)) -> obase_lt K (r_base r) = true) by (rewrite forallb_forall in Hob; exact Hob).
    pose proof img_lits as IL. pose proof (proj1 Hn) as Hn1. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll.MAXV in Hn.
    assert (STK : forall o, -176 <= o < 0 -> mbyte zsegs mem2 (sp + o) = mbyte zsegs (ms_mem ms) (sp + o) /\
        (writable_at zsegs (ms_mem ms) (sp + o) <-> writable_at zsegs mem2 (sp + o))).
    { intros o Ho. destruct (HIGH (sp + o) ltac:(lia)) as [N1 N2].
      apply HI; [lia | apply NC2; lia | left; lia | exact N1 | exact N2 | apply ctx_hi; lia]. }
    assert (IMG : forall x, in_img B x -> ~ static_owned B x -> ~ CK.ctxX x -> ~ (errno_addr B <= x < errno_addr B + 4) ->
        mbyte zsegs mem2 x = mbyte zsegs (ms_mem ms) x /\ (writable_at zsegs (ms_mem ms) x <-> writable_at zsegs mem2 x)).
    { intros x Hi Hs Hc He. pose proof (img_low x Hi) as Rl.
      apply HI; [lia | | right; exact Hi | exact (CK.plain_not_owned API AX L A _ md x HMR Hi Hc Hs) | exact (CK.plain_not_owned API AX L2 A2 _ _ x HMR2 Hi Hc Hs) | exact Hc].
      intros Hk. unfold scratch_k in Hk. rewrite Hspm, BZS in Hk. destruct Hk as [Hk|Hk]; [lia | exact (He Hk)]. }
    assert (Hrb0 : h8 h' (ptr_addr L2 pr + 0) (ptr_addr L2 pb)) by (rewrite Z.add_0_r; exact Hrb).
    assert (Hbq0 : h8 h' (ptr_addr L2 pb + 0) (ptr_addr L2 pd)) by (rewrite Z.add_0_r; exact Hbd').
    unfold reentry_obl. fold E4. split; [|split; [|split; [|split; [|split; [|split]]]]].
    * intros r dr ad Hin o Ho Hd. destruct (Hcls r dr ad Hin) as [_ Hc].
      destruct Hc as [(Rb & Rl & Rh & ->)|(Rlh & Rnd & [(p & m & Hp & H1 & H2)|(Ri & Re)])].
      -- rewrite Rb. cbn [base_val]. rewrite B2. rewrite Rl, Rh in Ho. apply indrop1_f in Hd. apply STK. lia.
      -- apply (HB p m); [exact Hp | lia].
      -- destruct (Re o Ho Hd) as (S1 & S2 & S3). apply IMG; [apply Ri; lia | exact S1 | exact S2 | exact S3].
    * intros r dr ad Hin o Ho Hd. destruct (Hcls r dr ad Hin) as [_ Hc].
      destruct Hc as [(Rb & Rl & Rh & ->)|(Rlh & Rnd & _)]; [|rewrite (Rnd o Ho) in Hd; discriminate Hd].
      apply indrop1_t in Hd. rewrite Rb. cbn [base_val]. rewrite B2. apply Hscr2. unfold scratch_k. rewrite Hspm, BZS. left. lia.
    * intros r dr ad Hin. destruct (Hcls r dr ad Hin) as [-> _]. constructor.
    * unfold buf_regs_t. constructor; [|constructor; [|constructor]]; unfold region_ok; cbn [r_base r_lo r_hi r_wlo r_whi r_chunks base_val].
      -- rewrite B10K. split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
         constructor; [|constructor; [|constructor; [|constructor]]].
         ++ apply (chunkv8_ok E4 _ _ 0 (SOff (K + 32) 0) (ptr_addr L2 pb)); [lia | rewrite denot_off0; exact V32 | apply (OB pr 24); [exact Ipr | lia | lia | exact Hrb0]].
         ++ apply (chunkv8_ok E4 _ _ 8 (SOff (K + 33) 0) (ptr_addr L2 pd)); [lia | rewrite denot_off0; exact V33 | apply (OB pr 24); [exact Ipr | lia | lia | exact Hrd]].
         ++ apply (chunkv8_ok E4 _ _ 16 (areg S) n); [lia | exact VN | apply (OB pr 24); [exact Ipr | lia | lia | exact Hrn]].
      -- rewrite B32. split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
         constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor]]]]]]]].
         ++ apply (chunkv8_ok E4 _ _ 0 (SOff (K + 33) 0) (ptr_addr L2 pd)); [lia | rewrite denot_off0; exact V33 | apply (OB pb 48); [exact Ipb | lia | lia | exact Hbq0]].
         ++ apply (chunkv8_ok E4 _ _ 8 (areg S) n); [lia | exact VN | apply (OB pb 48); [exact Ipb | lia | lia | exact Hbn]].
         ++ apply (chunkv4_ok E4 _ _ 16 (SLit 1) 1); [lia | reflexivity | apply (OB4 pb 48); [exact Ipb | lia | lia | exact X16]].
         ++ apply (chunkv8_ok E4 _ _ 24 (SLit CA_av_buffer_default_free) CA_av_buffer_default_free); [lia | reflexivity | apply (OB pb 48); [exact Ipb | lia | lia | exact X24f]].
         ++ apply (chunkv8_ok E4 _ _ 32 (SLit 0) 0); [lia | reflexivity | apply (OB pb 48); [exact Ipb | lia | lia | exact X32]].
         ++ apply (chunkv4_ok E4 _ _ 40 (SLit 0) 0); [lia | reflexivity | apply (OB4 pb 48); [exact Ipb | lia | lia | exact X40]].
         ++ apply (chunkv4_ok E4 _ _ 44 (SLit 0) 0); [lia | reflexivity | apply (OB4 pb 48); [exact Ipb | lia | lia | exact X44]].
         ++ apply (chunkv4_ok E4 _ _ 20 (SLit 0) 0); [lia | reflexivity | apply (OB4 pb 48); [exact Ipb | lia | lia | exact X20]].
    * unfold buf_regs_t. cbn [pairwise_disjoint all_disjoint]. unfold extent_disjoint. cbn [r_base r_lo r_hi base_val]. rewrite B10K, B32.
      assert (Hne : (pr, 24) <> (pb, 48)) by (intros Qe; injection Qe; lia).
      destruct (blk_disj API L2 A2 _ _ pr 24 pb 48 HMR2 Ipr Ipb Hne); repeat split; lia.
    * intros r y Hr' Hy. destruct (in_combine_ex _ cs r (eq_sym Hlen) Hr') as ([dr ad] & Hin).
      destruct (Hcls r dr ad Hin) as [_ Hc]. unfold extent_disjoint. rewrite (BE _ (OBL r Hr')).
      unfold buf_regs_t in Hy. cbn [In] in Hy.
      destruct Hc as [(Rb & Rl & Rh & _)|(Rlh & _ & [Hbk|(Ri & _)])].
      -- rewrite Rb, Rl, Rh. cbn [base_val]. rewrite B2.
         destruct Hy as [<-|[<-|[]]]; cbn [r_base r_lo r_hi base_val]; [rewrite B10K | rewrite B32]; right; lia.
      -- destruct Hy as [<-|[<-|[]]]; cbn [r_base r_lo r_hi base_val]; [rewrite B10K | rewrite B32].
         ++ destruct (DB L A L2 A2 _ _ pr 24 (base_val E (r_base r) + r_lo r) (base_val E (r_base r) + r_hi r) HMR2 ltac:(lia) ltac:(lia) Ipr Npr Hent0 Hbk); lia.
         ++ destruct (DB L A L2 A2 _ _ pb 48 (base_val E (r_base r) + r_lo r) (base_val E (r_base r) + r_hi r) HMR2 ltac:(lia) ltac:(lia) Ipb Npb Hent0 Hbk); lia.
      -- assert (Ri' : forall a, base_val E (r_base r) + r_lo r <= a < base_val E (r_base r) + r_hi r -> in_img B a) by (intros a Ha; exact (Ri a Ha)).
         destruct Hy as [<-|[<-|[]]]; cbn [r_base r_lo r_hi base_val]; [rewrite B10K | rewrite B32].
         ++ destruct (DI L2 A2 _ _ pr 24 (base_val E (r_base r) + r_lo r) (base_val E (r_base r) + r_hi r) HMR2 ltac:(lia) ltac:(lia) Ipr Ri'); lia.
         ++ destruct (DI L2 A2 _ _ pb 48 (base_val E (r_base r) + r_lo r) (base_val E (r_base r) + r_hi r) HMR2 ltac:(lia) ltac:(lia) Ipb Ri'); lia.
    * cbn [atoms_ok nfa]. unfold afact_ok, blkF. cbn [af_lo af_hi af_al2]. rewrite B10K, B32, B33.
      repeat split; lia.
  + intros ms' Hm' HFI'.
    exact (Kc L2 A2 (h_md h') E4 ms' pr pb pd HFI' EA HWF2 Hbd2 Hini2 Hent2 HRb2 Hent0 Hmc Ipr Npr Ipb Npb Ipd Npd B10K B32 B33 Hvm).
Qed.


End c.
End NativeWorldImage.
