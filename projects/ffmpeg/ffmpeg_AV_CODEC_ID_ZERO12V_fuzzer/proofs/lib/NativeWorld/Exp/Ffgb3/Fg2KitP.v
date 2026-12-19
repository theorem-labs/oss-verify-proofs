(* SPDX-License-Identifier: MIT *)
(* Fg2KitP: PROVED (helper lemmas).
   Content: engine-invariant lemmas for the phased run (FI_segL, region / chunk helpers).
   Template of the three-plane buffer-path set ffgb3 (ProofKit, FFmpeg/Composition/Ffgb3), rendered into a decoder
   root by stage_canon.py --set ffgb3 as theories/Harness/NativeExecution/Ffgb3/Fg2KitP.v (logical
   NativeWorld.Exp.Ffgb3.Fg2KitP); substitutions ZERO12V_fuzzer / ZERO12V only.  Requires the decode-rule set canon rendered
   in the same root (GbFmt, Fg2SpecP, FfgbP, FfgbEP) and the decoder-local NativeWorld.Exp.Canon.Params.
   Descends from CLJR (in-progress-proofs/ffmpeg-cljr-main) theories/Codec/Gb411/Fg2Kit411.v;
   generator chain: runs/x3-generic-chain/togen.py (CLJR Gb411 text renamed onto the R210 image by runs/r210-getbuffer), runs/x3b-wider-record (vertical chroma shift, hand edits listed in its PROGRESS.md), byte-identical through runs/ffgb-generic2/scripts/gen_x3c.py (planes_differ01/02 widening).
   Template made by runs/ffgb-template/scripts/mk_templates.py.  Comments below that name format 7 / codec 36 / 411
   are inherited from the CLJR text and describe its format-7 instance.
   Checked: Dune build at format 7 (CLJR) in a private root copy; scratch compiles at formats 75 and 0 on the R210
   image.  No Admitted / Axiom; end theorems assume only the Rocq primitives and Classical_Prop.classic. *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBLoop ExtBFrame.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import FnBaseH.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Impl0.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import CallSiteK.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import MRUser FnInv.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import Fg2EngHP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require GbFmt.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import Params.
Import ListNotations.
Open Scope Z_scope.

Lemma U64r : forall a, 0 <= a < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 a) = a.
Proof. intros a Ha. rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus; cbn; lia. Qed.

Lemma set_mem_bss : forall S R, bss (set_mem S R) =
  mkSST (ss_pc (bss S)) (ss_regs (bss S)) (ss_fregs (bss S)) R (ss_resv (bss S)) (ss_facts (bss S)).
Proof. intros [[ss x] d w n fl] R. reflexivity. Qed.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Lemma st_okB_set_mem {fx : FPState} : forall E S ms R, st_okB zsegs E S ms -> xs_rs (bxx S) = [] -> bx_d S = [] ->
  mem_ok zsegs E (ms_mem ms) R -> st_okB zsegs E (set_mem S R) ms.
Proof.
intros E [[ss [xr xl]] d w n fl] ms R ((HF & HX) & Hd & Hw & Hn) Hxr Hdd HM. cbn [bxx sx_x bx_e xs_rs bx_d] in Hxr, Hdd. subst xr d.
cbn [set_mem]. split; [split|split; [constructor|split; assumption]].
- destruct HF as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & _ & F9). cbn [sx_ss] in *.
  exact (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj F7 (conj HM F9)))))))).
- destruct HX as (X1 & X2 & X3 & X4). cbn [sx_ss sx_x xs_rs xs_le] in *. split; [exact X1|]. split; [constructor|]. split; [constructor|]. exact X4.
Qed.

Lemma region_ok_sub : forall E m r r', region_ok zsegs E m r -> r_base r' = r_base r -> r_lo r <= r_lo r' -> r_hi r' <= r_hi r ->
  r_whi r' <= r_wlo r' -> (forall c, In c (r_chunks r') -> In c (r_chunks r)) -> region_ok zsegs E m r'.
Proof.
intros E m r r' (R1 & R2 & R3 & R4) Hb Hlo Hhi Hw Hc. unfold region_ok. rewrite Hb.
split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
rewrite Forall_forall in R4 |- *. intros c Hin. exact (R4 c (Hc c Hin)).
Qed.

Lemma chunk1_lit : forall E m base off z, 0 <= z < 2 ^ 8 -> mbyte zsegs m (base + off) = Some (Z_to_bv 8 z) ->
  chunk_ok zsegs E m base (mkChunk off (CVal 1 (SLit z))).
Proof.
intros E m base off z Hz Hf i Hi. unfold c_len in Hi. cbn [c_val cv_len c_off] in Hi |- *.
assert (Hi0 : i = 0) by lia. subst i. exists (Z_to_bv 8 z). split.
- cbn [cbyte sv_denot]. unfold byte_of_word. f_equal. apply bv_eq. rewrite !Z_to_bv_unsigned.
  rewrite (bv_wrap_small 64 z) by (unfold bv_modulus; cbn; lia). change (8 * 0) with 0. rewrite Z.shiftr_0_r. reflexivity.
- rewrite Z.add_0_r. exact Hf.
Qed.
Lemma chunk4_lit : forall E m base off z, 0 <= z < 2 ^ 32 -> fld4 m (base + off) z ->
  chunk_ok zsegs E m base (mkChunk off (CVal 4 (SLit z))).
Proof.
intros E m base off z Hz Hf i Hi. unfold c_len in Hi. cbn [c_val cv_len c_off] in Hi |- *.
exists (Z_to_bv 8 (le_byte z 4 (Z.to_nat i))). split.
- cbn [cbyte sv_denot]. rewrite byte4 by lia. reflexivity.
- replace (base + off + i) with (base + off + Z.of_nat (Z.to_nat i)) by lia. apply Hf. lia.
Qed.
Lemma img_chunk_ro : forall E m a n, (forall i, 0 <= i < n -> img_byte zsegs (a + i) <> None) ->
  (forall i, 0 <= i < n -> mbyte zsegs m (a + i) = img_byte zsegs (a + i)) ->
  chunk_ok zsegs E m 0 (mkChunk a (CImg n)).
Proof.
intros E m a n Hs Hi i Hn. cbn [c_len c_val cv_len c_off] in Hn |- *. cbn [cbyte]. rewrite Z.add_0_l.
pose proof (Hi i Hn) as Q. pose proof (Hs i Hn) as S.
destruct (img_byte zsegs (a + i)) as [b|] eqn:Eb; [|contradiction]. exists b. split; [reflexivity | exact Q].
Qed.

Section c. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Variable tbl : ctable.
Hypothesis TBL : table_ok zsegs tbl.
Variables (s0 : fstate) (E0 : env) (k0 : nat) (stk : Z) (W : Z -> Prop).
Variable Ex : layout -> astate -> Z -> Prop.
Hypothesis Wdec : forall a, W a \/ ~ W a.
Hypothesis Wrange : forall a, scratch_k B stk (s_regs s0) a \/ W a -> 0 <= a < 2 ^ 64.
Local Notation FI := (FI API s0 E0 k0 stk W Ex).

Lemma FI_set_mem : forall L A md E S ms R, FI L A md E S ms -> xs_rs (bxx S) = [] -> bx_d S = [] ->
  mem_ok zsegs E (ms_mem ms) R -> FI L A md E (set_mem S R) ms.
Proof.
intros L A md E S ms R (HS & Hrest) Hx Hd HM. split; [|exact Hrest].
exact (@st_okB_set_mem (fp_of ms) E S ms R HS Hx Hd HM).
Qed.

(* FI_segL (QOI root, 2026-11-17): FI_seg for an engine segment with any number of leaves; the continuation is
   asked of every leaf (an infeasible leaf is refuted there from its path conditions). *)
Theorem FI_segL : forall L A md E S ms Ls fuel stops d Q,
  FI L A md E S ms ->
  exploreB zsegs tbl fuel stops d S = Some Ls ->
  sk_lt (bx_fl S) (skB S) (xbB S) = true -> xbB S = [] -> (k0 <= bx_fl S)%nat ->
  (forall S', In S' Ls -> ss_fregs (bss S') = ss_fregs (bss S)) -> regs_atoms_lt (bx_fl S) (ss_fregs (bss S)) = true ->
  (forall a, in_win E S a -> scratch_k B stk (s_regs s0) a \/ W a) ->
  (forall a, in_win E S a -> in_user L A a \/ ~ owned B L A a) ->
  m_halted md = None -> m_vm_lazy md = [] ->
  (forall S' E' ms', In S' Ls -> FI L A md E' S' ms' -> env_agree (bx_fl S) E E' ->
     (forall a, 0 <= a < 2 ^ 64 -> ~ in_win E S a -> ms_mem ms' (Z_to_bv 64 a) = ms_mem ms (Z_to_bv 64 a)) ->
     SR zsegs (mkCfg ms' md) Q) ->
  SR zsegs (mkCfg ms md) Q.
Proof.
intros L A md E S ms Ls fuel stops d Q (HS & Hag & HMR & Hout & Hscr & HW & Hfrm & Hfr) Hex Hsk Hxb Hk0 Hfrs Hfat Hwin Hown Hh Hlz K.
destruct (exploreB_frame zsegs tbl TBL _ _ _ S _ E ms Hex HS Hsk) as (L' & ms' & E' & HL & Hm & HS' & HA & _ & Hsk' & _ & Hf).
apply (SR_msteps zsegs ms ms' md _ Hh Hlz Hm).
assert (UN : forall a, 0 <= a < 2 ^ 64 -> ~ in_win E S a -> ms_mem ms' (Z_to_bv 64 a) = ms_mem ms (Z_to_bv 64 a)).
{ intros a Ha Hn. apply Hf; [exact Ha|]. split.
  - intros [[[[b lo] hi] wl] wh] Ht Hin. apply Hn. exists b, lo, hi, wl, wh. split; [exact Ht | exact Hin].
  - intros p Hp. rewrite Hxb in Hp. destruct Hp. }
assert (WINW : forall a, in_win E S a -> writable_at zsegs (ms_mem ms') a).
{ intros a (b & lo & hi & wl & wh & Ht & Ha). pose proof Ht as Ht0. rewrite <- Hsk' in Ht. unfold skB, skeleton in Ht.
  apply in_map_iff in Ht as (r & Hr & Hin). unfold skel in Hr. injection Hr as Hb Hlo Hhi Hwl Hwh.
  pose proof HS' as ((HF' & _) & _). pose proof HF' as (_ & _ & _ & _ & _ & _ & _ & HM' & _).
  destruct (mem_ok_region zsegs E' (ms_mem ms') _ r HM' Hin) as (_ & _ & Hw & _).
  assert (Hbv : base_val E' (r_base r) = base_val E b).
  { rewrite Hb. unfold sk_lt in Hsk. apply andb_prop in Hsk as [Hsk _]. rewrite forallb_forall in Hsk.
    pose proof (Hsk _ Ht0) as Hq. cbn in Hq. exact (base_val_agree _ E E' b HA Hq). }
  replace a with (base_val E' (r_base r) + (a - base_val E b)) by lia. apply Hw. rewrite Hwl, Hwh. lia. }
assert (KEEPW : forall a, 0 <= a < 2 ^ 64 -> writable_at zsegs (ms_mem ms) a -> writable_at zsegs (ms_mem ms') a).
{ intros a Ha Hw. destruct (in_win_dec E S a) as [Hi|Hi]; [exact (WINW a Hi)|].
  exact (proj1 (proj2 (mb_eq' (ms_mem ms) (ms_mem ms') a (UN a Ha Hi))) Hw). }
pose proof HS' as ((HF' & _) & _). pose proof HF' as (Hfo' & _ & _ & _ & Hfrm' & _).
pose proof HS as ((HF & _) & _). pose proof HF as (Hfo & _).
apply (K L' E' ms' HL); [|exact HA|exact UN]. split; [exact HS'|]. split; [|split; [|split; [|split; [|split; [|split]]]]].
- split; [|destruct HA as [_ H1]; destruct Hag as [_ H2]; congruence].
  intros n Hn. destruct HA as [HA _]. destruct Hag as [Hag _]. rewrite HA by lia. exact (Hag n Hn).
- apply (MR_after_user API AX L A (ms_mem ms) (ms_mem ms') md (in_win E S) HMR (in_win_dec E S)).
  + intros x Hx. rewrite <- (Z_to_bv_bv_unsigned 64 x). pose proof (bv_unsigned_in_range 64 x) as Rx. change (bv_modulus 64) with (2 ^ 64) in Rx.
    apply UN; [exact Rx | exact Hx].
  + exact Hown.
  + intros a Ha _. exact (WINW a Ha).
- intros a Ha Hn1 Hn2 Hn3. assert (Hi : ~ in_win E S a) by (intros Hi; destruct (Hwin a Hi); tauto).
  destruct (mb_eq' (ms_mem ms) (ms_mem ms') a (UN a Ha Hi)) as [Q1 Q2]. destruct (Hout a Ha Hn1 Hn2 Hn3) as [Q3 Q4].
  split; [congruence|]. rewrite Q4. exact Q2.
- intros x Hx. apply KEEPW; [apply Wrange; left; exact Hx | exact (Hscr x Hx)].
- intros x Hx. apply KEEPW; [apply Wrange; right; exact Hx | exact (HW x Hx)].
- exact Hfrm'.
- intros r. rewrite (Hfo' r). change (ss_fregs (sx_ss (bx_e L'))) with (ss_fregs (bss L')). rewrite (Hfrs L' HL). rewrite (sv_denot_agree _ E E' _ HA (sfr_get_atoms_lt _ _ r Hfat)). rewrite <- (Hfr r), (Hfo r). reflexivity.
Qed.
End c.
End NativeWorldImage.
