(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YL0s.v, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YL0s.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed, and its addresses and numbers named by Reusable/YAddr.v, which holds this fuzz target's plain binary's values. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YL0s.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and a `Proof using` line added to its proofs (Rocq's own suggestions), so that .vos builds skip them. *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/proofs/lib/NativeWorld/Lib/Reusable/YL0s.v: its blocks_distinct_addr, renamed blk_ne; the rest is new. *)
(* Fg2OkP_4: PROVED: fgb2_okd_P_holds.
   Content: THE CALLBACK: s_holds API (S_fgb2_okd_P (AL_PREP PIXDESC AL_JT) b0 CA_av_buffer_default_free FSTK) FGB2
   for every b0, from the allocator API / extra laws, errno and ALLOC_PIXELS facts and av_buffer_allocz's contract.
   (Renamed from fgb2_okd_411_holds.)
   Template of the contributor's three-plane buffer-path set ffgb3 (not in this repository), rendered for this
   decoder by stage_canon.py --set ffgb3 (logical name
   NativeWorld.Exp.Ffgb3.Fg2OkP_4); substitutions ZERO12V_fuzzer / ZERO12V only.  Requires the decode-rule set canon rendered
   for the same decoder (GbFmt, Fg2SpecP, FfgbP, FfgbEP) and the decoder-local NativeWorld.Exp.Canon.Params.
   Descends from the contributor's CLJR proof (not in this repository): Codec/Gb411/Fg2Ok411_4.v;
   generator chain: the script togen.py (CLJR Gb411 text renamed onto the R210 image), hand edits (vertical chroma shift), gen_x3c.py (planes_differ01/02 widening) (proves planes_differ01/02).
   Template made by the script mk_templates.py.  Comments below that name format 7 / codec 36 / 411
   are inherited from the CLJR text and describe its format-7 instance.
   Checked: Dune build at format 7 (CLJR) in a private root copy; scratch compiles at formats 75 and 0 on the R210
   image.  No Admitted / Axiom; end theorems assume only the Rocq primitives and Classical_Prop.classic. *)
(* Revision 3: fgb2_okd3_holds (S_fgb2_okd_P3); fgb2_okd_P_holds derived (s_holds_pre_weak3).  Its source is made by the recorded edits
   of edit_src.py over revision 2's source. *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import Fg2CbSpecP Fg2KitP Fg2OkP_1 Fg2OkP_2 Fg2OkP_3.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnRet.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbG2d OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.Gb2Chainr3 OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.Gb2Fill3.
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
Module D := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbG2d.



Definition rkeep : list nat := [2; 3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%nat.
Ltac inch := vm_compute; repeat (first [left; reflexivity | right]).

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation ztbl := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Lemma CH8 : forall E S ms r o v z, st_okB zsegs E S ms -> In r (ss_mem (bss S)) -> In (mkChunk o (CVal 8 v)) (r_chunks r) ->
  0 <= z < 2 ^ 64 -> sv_denot E v = Z_to_bv 64 z -> fld8 (ms_mem ms) (base_val E (r_base r) + o) z.
Proof.
intros E S ms r o v z HS Hr Hc Hz Hv. pose proof HS as ((HF & _) & _). pose proof HF as (_ & _ & _ & _ & _ & _ & _ & HM & _).
destruct (mem_ok_region zsegs E (ms_mem ms) _ r HM Hr) as (_ & _ & _ & C). rewrite Forall_forall in C.
exact (chunk_fld8 E _ _ o v z Hz Hv (C _ Hc)).
Qed.
Lemma CH4 : forall E S ms r o v z, st_okB zsegs E S ms -> In r (ss_mem (bss S)) -> In (mkChunk o (CVal 4 v)) (r_chunks r) ->
  0 <= z < 2 ^ 32 -> sv_denot E v = Z_to_bv 64 z -> fld4 (ms_mem ms) (base_val E (r_base r) + o) z.
Proof.
intros E S ms r o v z HS Hr Hc Hz Hv. pose proof HS as ((HF & _) & _). pose proof HF as (_ & _ & _ & _ & _ & _ & _ & HM & _).
destruct (mem_ok_region zsegs E (ms_mem ms) _ r HM Hr) as (_ & _ & _ & C). rewrite Forall_forall in C.
exact (chunk_fld4 E _ _ o v z Hz Hv (C _ Hc)).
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

(* two different live blocks of positive size have different addresses (as FgbG2dP.blk_ne) *)
Lemma blk_ne : forall L A m md p q n n', MR L A m md -> In (p, n) (user_blocks A) -> In (q, n') (user_blocks A) ->
  0 < n -> 0 < n' -> (p, n) <> (q, n') -> ptr_addr L p <> ptr_addr L q.
Proof.
intros L A m md p q n n' HMR Hp Hq Hn Hn' Hne Heq.
pose proof (mr_blocks_disjoint B MR LAWS L A m md HMR) as HD. unfold blocks in HD.
revert HD Hp Hq. induction (user_blocks A) as [|b bl IH]; intros HD Hp Hq; [destruct Hp|].
cbn [map pairwise] in HD. destruct HD as [Hhd Htl].
destruct Hp as [Hp|Hp]; destruct Hq as [Hq|Hq].
- apply Hne. congruence.
- subst b. specialize (Hhd (ptr_addr L q, n') ltac:(apply in_map_iff; exists (q, n'); split; [reflexivity | exact Hq])).
  unfold ranges_disjoint in Hhd. cbn [fst snd] in Hhd. lia.
- subst b. specialize (Hhd (ptr_addr L p, n) ltac:(apply in_map_iff; exists (p, n); split; [reflexivity | exact Hp])).
  unfold ranges_disjoint in Hhd. cbn [fst snd] in Hhd. lia.
- apply IH; assumption.
Qed.

(** THE CONTRACT (revision 3: over the weaker precondition fgb2_pre_fullP3) *)
Theorem fgb2_okd3_holds : forall b0, s_holds API (S_fgb2_okd_P3 (AL_PREP PIXDESC AL_JT) b0 CA_av_buffer_default_free FSTK) FGB2.
Proof.
intros b0 s a (Habi & Hfp & Hpre).
destruct a as [[[[[[[ctx frame] cod] cid] w] ht] alloc] maxp].
cbn [sc_stk sc_a sc_fp sc_pre S_fgb2_okd_P3] in Habi, Hfp, Hpre.
assert (Hfp2 : forall x, g_cells2 ctx frame cod x -> ~ scratch_k B FSTK (s_regs s) x) by exact Hfp.
apply (fg2_to_call1 API AX ERRNO_LOW ALLOC_img ALLOC_ctx ALLOC_static b0 s ctx frame cod cid w ht alloc maxp Habi Hpre).
intros E1 ms1 HFI1 HA1.
refine (fg2_calls API AX ERRNO_LOW ALLOC_img ALLOC_ctx ALLOC_static ERRNO_blk BZ b0 s ctx frame cod cid w ht alloc maxp Habi Hpre _ _ E1 ms1 HFI1 HA1).
intros L3 A3 md3 E ms6 pr1 pb1 pd1 pr2 pb2 pd2 pr3 pb3 pd3 HFI6 HA HRb3 Hent3 MCH
  Ipr1 Npr1 Ipb1 Npb1 Ipd1 Npd1 Ipr2 Npr2 Ipb2 Npb2 Ipd2 Npd2 Ipr3 Npr3 Ipb3 Npb3 Ipd3 Npd3 Hd12 Hd13 Hd23
  A266 A288 A289 A330 A352 A353 A394 A416 A417 Vm.
pose proof Habi as (Hfrm0 & Harg0 & Hcp). destruct Hcp as (HMR0 & HWF & Hbd & Hret & Hsp16 & Hceil & Hsp63 & Hstkw & Htp & Herr & _).
pose proof (pre_facts API b0 s ctx frame cod cid w ht alloc maxp Habi Hpre) as P.
destruct P as (Ht12 & Hcod & H136 & Hcap & Hw4 & Hh4 & Hal & Hmx & Hw & Hht & Ra & Rm & Rcod & Wal & Hinit & D1 & D2 & D3 & D4 & Hc0 & Hc724 & H24
  & H720 & Hds & Hjs & Dd & Dj & Hbud & Hfr0 & Hfr1 & Wfr & Wfb & DF1 & DF2 & Hwh & HCB & HFB & Hcodi & Hcodo & Hnctx).
pose proof YM05.alloc_ceiling_val as ACV. pose proof lits as (L1 & _).
destruct (sz_g w ht Hw Hht Hwh) as (SZ0 & SZ12). unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll.MAXV in SZ0, SZ12.
assert (EE : forall n, (n < 210)%nat -> ew E n = ew (E0 s cod w ht alloc maxp) n) by (intros n Hn; exact (ag _ n _ _ HA Hn)).
assert (U2 : u E 202 = w) by (exact (U2_of API b0 s ctx frame cod cid w ht alloc maxp Habi Hpre E HA)).
assert (U3 : u E 203 = ht) by (exact (U3_of API b0 s ctx frame cod cid w ht alloc maxp Habi Hpre E HA)).
assert (U4 : u E 204 = alloc).
{ rewrite (u_of s cod w ht alloc maxp E 204 HA ltac:(lia)).
  destruct (env0 API b0 s ctx frame cod cid w ht alloc maxp Habi Hpre) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Q4 & _). exact Q4. }
assert (B11 : bv_unsigned (ew E 11) = frame) by exact (B11_of API b0 s ctx frame cod cid w ht alloc maxp Habi Hpre E HA).
(* ---------- the ret leaf ---------- *)
pose proof HFI6 as (HS6 & _ & HMR6 & _).
destruct (mr_model B MR LAWS _ _ _ _ HMR6) as (Hh6 & Hlz6 & _).
pose proof HS6 as ((HF6 & _) & _). pose proof HF6 as (_ & _ & _ & _ & _ & _ & HR6 & HM6 & _).
set (sp := spZ (s_regs s)) in *.
assert (RG : forall (r : reg) v, sr_get (ss_regs (bss HC)) r = v -> getr (ms_regs ms6) r = sv_denot E v) by (intros r v Hv; rewrite (HR6 r); f_equal; exact Hv).
apply (FI_ret API ztbl OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl_ok s (E0 s cod w ht alloc maxp) 210 FSTK (Wg frame) (Exg s) L3 A3 md3 E HC ms6 _ HFI6
  ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
- replace (sr_get (ss_regs (bss HC)) 1%bv) with (SOff 1 0) by (vm_compute; reflexivity).
  rewrite denot_off0, EE by lia. unfold Fg2OkP_1.E0. rewrite h_ew_r by lia. reflexivity.
- exact Hret.
- intros r Hr0. unfold callee_saved in Hr0.
  assert (Hn : exists n : nat, r = Z.of_nat n /\ In n rkeep) by (exists (Z.to_nat r); split; [lia|]; unfold rkeep;
    assert (C : r = 2 \/ r = 3 \/ r = 4 \/ r = 8 \/ r = 9 \/ r = 18 \/ r = 19 \/ r = 20 \/ r = 21 \/ r = 22 \/ r = 23 \/ r = 24 \/
                r = 25 \/ r = 26 \/ r = 27) by lia;
    repeat (destruct C as [->|C]; [cbn; tauto|]); subst r; cbn; tauto).
  destruct Hn as (n & -> & Hn).
  assert (Rk : forallb (fun n => sv_eqb (sr_get (ss_regs (bss HC)) (Z_to_bv 5 (Z.of_nat n))) (SOff n 0)) rkeep = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in Rk. pose proof (Rk n Hn) as Hk. apply sv_eqb_eq in Hk.
  assert (Hlt : (n < 32)%nat) by (cbn in Hn; repeat (destruct Hn as [<-|Hn]; [lia|]); destruct Hn).
  rewrite Hk, denot_off0, EE by lia. unfold Fg2OkP_1.E0. apply h_ew_r. exact Hlt.
- exact Hh6.
- exact Hlz6.
- intros s' HL HA' Hmd Hm' Hr' Hrs HscrW HWW Hout'.
  unfold fc_out. exists s'. left. split; [reflexivity|]. split; [exact Hrs|]. split; [exact HscrW|].
  set (scb := fun a => ((sp - FSTK <=? a) && (a <? sp)) || ((errno_addr B <=? a) && (a <? errno_addr B + 4))).
  assert (SCB : forall a, scb a = false -> ~ scratch_k B FSTK (s_regs s) a).
  { intros a Hb Hc. unfold scb in Hb. unfold scratch_k in Hc. fold sp in Hc.
    destruct Hc as [Hc|Hc]; [assert (Q : (sp - FSTK <=? a) && (a <? sp) = true) by (apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia)
                            | assert (Q : (errno_addr B <=? a) && (a <? errno_addr B + 4) = true) by (apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia)];
      rewrite Q in Hb; [discriminate | rewrite orb_true_r in Hb; discriminate]. }
  assert (SCB' : forall a, ~ scratch_k B FSTK (s_regs s) a -> scb a = false).
  { intros a Hn. unfold scb. destruct ((sp - FSTK <=? a) && (a <? sp)) eqn:Q1; [apply andb_prop in Q1 as [Q1 Q2]; apply Z.leb_le in Q1; apply Z.ltb_lt in Q2;
      exfalso; apply Hn; left; fold sp; lia|].
    destruct ((errno_addr B <=? a) && (a <? errno_addr B + 4)) eqn:Q3; [apply andb_prop in Q3 as [Q3 Q4]; apply Z.leb_le in Q3; apply Z.ltb_lt in Q4;
      exfalso; apply Hn; right; lia | reflexivity]. }
  set (m' := fun x : word => if scb (bv_unsigned x) then s_mem s x else s_mem s' x).
  assert (M1 : forall a, 0 <= a < 2 ^ 64 -> ~ scratch_k B FSTK (s_regs s) a -> m' (Z_to_bv 64 a) = ms_mem ms6 (Z_to_bv 64 a)).
  { intros a Ha Hn. unfold m'. rewrite U64r by exact Ha. rewrite (SCB' a Hn). rewrite Hm'. reflexivity. }
  exists (HS L3 A3 m' md3). split.
  { split; [exact (eq_sym HL)|]. split; [exact (eq_sym HA')|]. split; [exact (eq_sym Hmd)|].
    intros a Ha Hn. cbn [h_mem].
    assert (Mx : m' (Z_to_bv 64 a) = s_mem s' (Z_to_bv 64 a)) by (unfold m'; rewrite U64r by exact Ha; rewrite (SCB' a Hn); reflexivity).
    destruct (mb_eq' (s_mem s') m' a Mx) as [Q1 Q2]. split; [exact Q1 | exact (iff_sym Q2)]. }
  assert (V : forall (k : nat) z, bv_unsigned (ew E k) = z -> 0 <= z < 2 ^ 64 -> sv_denot E (SOff k 0) = Z_to_bv 64 z).
  { intros k z Hk Hz. rewrite denot_off0, <- Hk. symmetry. apply Z_to_bv_bv_unsigned. }
  pose proof (user_range API _ _ _ _ pr1 24 HMR6 Ipr1) as Ur1. pose proof (user_range API _ _ _ _ pb1 48 HMR6 Ipb1) as Ub1.
  pose proof (user_range API _ _ _ _ pd1 _ HMR6 Ipd1) as Ud1.
  pose proof (user_range API _ _ _ _ pr2 24 HMR6 Ipr2) as Ur2. pose proof (user_range API _ _ _ _ pb2 48 HMR6 Ipb2) as Ub2.
  pose proof (user_range API _ _ _ _ pd2 _ HMR6 Ipd2) as Ud2.
  pose proof (user_range API _ _ _ _ pr3 24 HMR6 Ipr3) as Ur3. pose proof (user_range API _ _ _ _ pb3 48 HMR6 Ipb3) as Ub3.
  pose proof (user_range API _ _ _ _ pd3 _ HMR6 Ipd3) as Ud3.
  assert (NSB : forall p n i, In (p, n) (user_blocks A3) -> 0 <= i < n -> ~ scratch_k B FSTK (s_regs s) (ptr_addr L3 p + i)).
  { intros p n i Hp Hi Hc. pose proof (user_range API _ _ _ _ p n HMR6 Hp). unfold scratch_k in Hc. fold sp in Hc.
    destruct Hc as [Hc|Hc]; [unfold FSTK in Hc, Hceil; lia | exact (ERRNO_blk _ _ _ _ p n i HMR6 Hp Hi Hc)]. }
  assert (TB : forall p n o z, In (p, n) (user_blocks A3) -> 0 <= o -> o + 8 <= n -> fld8 (ms_mem ms6) (ptr_addr L3 p + o) z -> fld8 m' (ptr_addr L3 p + o) z).
  { intros p n o z Hp H1 H2 F. pose proof (user_range API _ _ _ _ p n HMR6 Hp). apply (fld8_tr (ms_mem ms6)); [|exact F].
    intros k Hk. replace (ptr_addr L3 p + o + Z.of_nat k) with (ptr_addr L3 p + (o + Z.of_nat k)) by lia.
    apply M1; [lia | apply (NSB p n); [exact Hp | lia]]. }
  assert (TB4 : forall p n o z, In (p, n) (user_blocks A3) -> 0 <= o -> o + 4 <= n -> fld4 (ms_mem ms6) (ptr_addr L3 p + o) z -> fld4 m' (ptr_addr L3 p + o) z).
  { intros p n o z Hp H1 H2 F. pose proof (user_range API _ _ _ _ p n HMR6 Hp). apply (fld4_tr (ms_mem ms6)); [|exact F].
    intros k Hk. replace (ptr_addr L3 p + o + Z.of_nat k) with (ptr_addr L3 p + (o + Z.of_nat k)) by lia.
    apply M1; [lia | apply (NSB p n); [exact Hp | lia]]. }
  assert (TG8 : forall a z, (forall k, 0 <= k < 8 -> g_cells2 ctx frame cod (a + k)) -> fld8 (ms_mem ms6) a z -> fld8 m' a z).
  { intros a z Hg F. apply (fld8_tr (ms_mem ms6)); [|exact F]. intros k Hk. pose proof (Hg (Z.of_nat k) ltac:(lia)) as G.
    apply M1; [unfold g_cells2, ALLOC_PIXELS_G in G; lia | exact (Hfp2 _ G)]. }
  assert (TG4 : forall a z, (forall k, 0 <= k < 4 -> g_cells2 ctx frame cod (a + k)) -> fld4 (ms_mem ms6) a z -> fld4 m' a z).
  { intros a z Hg F. apply (fld4_tr (ms_mem ms6)); [|exact F]. intros k Hk. pose proof (Hg (Z.of_nat k) ltac:(lia)) as G.
    apply M1; [unfold g_cells2, ALLOC_PIXELS_G in G; lia | exact (Hfp2 _ G)]. }
  set (rA := nth 2 (ss_mem (bss HC)) fstk). set (rB := nth 3 (ss_mem (bss HC)) fstk). set (rG := nth 4 (ss_mem (bss HC)) fstk).
  set (r6 := nth 7 (ss_mem (bss HC)) fstk). set (r7 := nth 8 (ss_mem (bss HC)) fstk). set (r8 := nth 9 (ss_mem (bss HC)) fstk).
  set (r9 := nth 10 (ss_mem (bss HC)) fstk). set (r10 := nth 11 (ss_mem (bss HC)) fstk). set (r11 := nth 12 (ss_mem (bss HC)) fstk).
  assert (IN : forall i, (i < 13)%nat -> In (nth i (ss_mem (bss HC)) fstk) (ss_mem (bss HC))) by (intros i Hi; apply nth_In; vm_compute; lia).
  assert (BF : base_val E (Some 11%nat) = frame) by exact B11.
  assert (BA : r_base rA = Some 11%nat /\ r_base rB = Some 11%nat /\ r_base rG = None /\ r_base r6 = Some 266%nat /\ r_base r7 = Some 288%nat /\
     r_base r8 = Some 330%nat /\ r_base r9 = Some 352%nat /\ r_base r10 = Some 394%nat /\ r_base r11 = Some 416%nat) by (vm_compute; repeat split).
  destruct BA as (BrA & BrB & BrG & Br6 & Br7 & Br8 & Br9 & Br10 & Br11).
  assert (F8 : forall r o v z, In r (ss_mem (bss HC)) -> In (mkChunk o (CVal 8 v)) (r_chunks r) -> 0 <= z < 2 ^ 64 -> sv_denot E v = Z_to_bv 64 z ->
     fld8 (ms_mem ms6) (base_val E (r_base r) + o) z) by (intros r o v z H1 H2 H3 H4; exact (CH8 E HC ms6 r o v z HS6 H1 H2 H3 H4)).
  assert (F4 : forall r o v z, In r (ss_mem (bss HC)) -> In (mkChunk o (CVal 4 v)) (r_chunks r) -> 0 <= z < 2 ^ 32 -> sv_denot E v = Z_to_bv 64 z ->
     fld4 (ms_mem ms6) (base_val E (r_base r) + o) z) by (intros r o v z H1 H2 H3 H4; exact (CH4 E HC ms6 r o v z HS6 H1 H2 H3 H4)).
  assert (RB : forall p n o r v z, In (p, n) (user_blocks A3) -> 0 <= o -> o + 8 <= n -> In r (ss_mem (bss HC)) ->
     In (mkChunk o (CVal 8 v)) (r_chunks r) -> base_val E (r_base r) = ptr_addr L3 p -> 0 <= z < 2 ^ 64 -> sv_denot E v = Z_to_bv 64 z ->
     fld8 m' (ptr_addr L3 p + o) z).
  { intros p n o r v z Hp H1 H2 Hr Hc Hb Hz Hv. apply (TB p n o z Hp H1 H2). rewrite <- Hb. exact (F8 r o v z Hr Hc Hz Hv). }
  assert (RB4 : forall p n o r v z, In (p, n) (user_blocks A3) -> 0 <= o -> o + 4 <= n -> In r (ss_mem (bss HC)) ->
     In (mkChunk o (CVal 4 v)) (r_chunks r) -> base_val E (r_base r) = ptr_addr L3 p -> 0 <= z < 2 ^ 32 -> sv_denot E v = Z_to_bv 64 z ->
     fld4 m' (ptr_addr L3 p + o) z).
  { intros p n o r v z Hp H1 H2 Hr Hc Hb Hz Hv. apply (TB4 p n o z Hp H1 H2). rewrite <- Hb. exact (F4 r o v z Hr Hc Hz Hv). }
  assert (RF8 : forall o r v z, 0 <= o -> o + 8 <= 216 -> In r (ss_mem (bss HC)) -> In (mkChunk o (CVal 8 v)) (r_chunks r) -> r_base r = Some 11%nat ->
     0 <= z < 2 ^ 64 -> sv_denot E v = Z_to_bv 64 z -> fld8 m' (frame + o) z).
  { intros o r v z H1 H2 Hr Hc Hb Hz Hv. apply TG8; [intros k Hk; unfold g_cells2; lia|]. rewrite <- BF, <- Hb. exact (F8 r o v z Hr Hc Hz Hv). }
  assert (RF4 : forall o r v z, 0 <= o -> o + 4 <= 216 -> In r (ss_mem (bss HC)) -> In (mkChunk o (CVal 4 v)) (r_chunks r) -> r_base r = Some 11%nat ->
     0 <= z < 2 ^ 32 -> sv_denot E v = Z_to_bv 64 z -> fld4 m' (frame + o) z).
  { intros o r v z H1 H2 Hr Hc Hb Hz Hv. apply TG4; [intros k Hk; unfold g_cells2; lia|]. rewrite <- BF, <- Hb. exact (F4 r o v z Hr Hc Hz Hv). }
  assert (B6 : base_val E (r_base r6) = ptr_addr L3 pr1) by (rewrite Br6; exact A266).
  assert (B7 : base_val E (r_base r7) = ptr_addr L3 pb1) by (rewrite Br7; exact A288).
  assert (B8 : base_val E (r_base r8) = ptr_addr L3 pr2) by (rewrite Br8; exact A330).
  assert (B9 : base_val E (r_base r9) = ptr_addr L3 pb2) by (rewrite Br9; exact A352).
  assert (B10 : base_val E (r_base r10) = ptr_addr L3 pr3) by (rewrite Br10; exact A394).
  assert (B11' : base_val E (r_base r11) = ptr_addr L3 pb3) by (rewrite Br11; exact A416).
  assert (S0 : sv_denot E size0_t = Z_to_bv 64 (sz0_P w ht)) by (rewrite zdenw_ok; f_equal; exact (size0_val E w ht U2 U3 Hw Hht)).
  assert (S1 : sv_denot E size1_t = Z_to_bv 64 (sz12_P w ht)) by (rewrite zdenw_ok; f_equal; exact (size1_val E w ht U2 U3 Hw Hht)).
  (* the added clause: the second and third data blocks are different live blocks *)
  assert (PD : D.planes_differ (HS L3 A3 m' md3) frame).
  { intros d1 d2 Hd1 Hd2 R1 R2 Heq. subst d2.
    assert (G8 : fld8 m' (frame + 8) (ptr_addr L3 pd2))
      by (apply (RF8 8 rA (SOff 353 0)); [lia | lia | apply IN; lia | inch | exact BrA | lia | apply V; [exact A353 | lia]]).
    assert (G16 : fld8 m' (frame + 16) (ptr_addr L3 pd3))
      by (apply (RF8 16 rA (SOff 417 0)); [lia | lia | apply IN; lia | inch | exact BrA | lia | apply V; [exact A417 | lia]]).
    pose proof (D.h8_inj (HS L3 A3 m' md3) (frame + 8) d1 (ptr_addr L3 pd2) Hd1 G8 R1 ltac:(lia)) as PE1.
    pose proof (D.h8_inj (HS L3 A3 m' md3) (frame + 16) d1 (ptr_addr L3 pd3) Hd2 G16 R1 ltac:(lia)) as PE2.
    assert (Nq : (pd2, sz12_P w ht) <> (pd3, sz12_P w ht)) by (intros Q; injection Q as Q; exact (Hd23 Q)).
    exact (blk_ne L3 A3 (ms_mem ms6) md3 pd2 pd3 _ _ HMR6 Ipd2 Ipd3 ltac:(lia) ltac:(lia) Nq (eq_trans (eq_sym PE1) PE2)). }
  (* X3c: data[0] differs from data[1] and data[2] (plane 0's block is live when the later blocks are new) *)
  assert (G0 : fld8 m' frame (ptr_addr L3 pd1)).
  { pose proof (RF8 0 rA (SOff 289 0)) as R. rewrite Z.add_0_r in R.
    apply R; [lia | lia | apply IN; lia | inch | exact BrA | lia | apply V; [exact A289 | lia]]. }
  assert (PD01 : planes_differ01 (HS L3 A3 m' md3) frame).
  { intros d0 d1 Hd0 Hd1 R0 R1 Heq. subst d1.
    assert (G8 : fld8 m' (frame + 8) (ptr_addr L3 pd2))
      by (apply (RF8 8 rA (SOff 353 0)); [lia | lia | apply IN; lia | inch | exact BrA | lia | apply V; [exact A353 | lia]]).
    pose proof (D.h8_inj (HS L3 A3 m' md3) frame d0 (ptr_addr L3 pd1) Hd0 G0 R0 ltac:(lia)) as PE1.
    pose proof (D.h8_inj (HS L3 A3 m' md3) (frame + 8) d0 (ptr_addr L3 pd2) Hd1 G8 R0 ltac:(lia)) as PE2.
    exact (blk_ne L3 A3 (ms_mem ms6) md3 pd1 pd2 _ _ HMR6 Ipd1 Ipd2 ltac:(lia) ltac:(lia) Hd12 (eq_trans (eq_sym PE1) PE2)). }
  assert (PD02 : planes_differ02 (HS L3 A3 m' md3) frame).
  { intros d0 d2 Hd0 Hd2 R0 R2 Heq. subst d2.
    assert (G16 : fld8 m' (frame + 16) (ptr_addr L3 pd3))
      by (apply (RF8 16 rA (SOff 417 0)); [lia | lia | apply IN; lia | inch | exact BrA | lia | apply V; [exact A417 | lia]]).
    pose proof (D.h8_inj (HS L3 A3 m' md3) frame d0 (ptr_addr L3 pd1) Hd0 G0 R0 ltac:(lia)) as PE1.
    pose proof (D.h8_inj (HS L3 A3 m' md3) (frame + 16) d0 (ptr_addr L3 pd3) Hd2 G16 R0 ltac:(lia)) as PE2.
    exact (blk_ne L3 A3 (ms_mem ms6) md3 pd1 pd3 _ _ HMR6 Ipd1 Ipd3 ltac:(lia) ltac:(lia) Hd13 (eq_trans (eq_sym PE1) PE2)). }
  unfold G.CBh, G.FBh in HCB, HFB. cbn [hs h_L h_A] in HCB, HFB.
  assert (Excells : forall x, g_cells2 ctx frame cod x -> ~ Exg s L3 A3 x).
  { intros x Hx [(Hl & Hni & Hne)|[Hs|Hc]]; [| |exact (Hnctx x Hx Hc)].
    - unfold g_cells2 in Hx. destruct Hx as [Hx|[Hx|[Hx|Hx]]].
      + destruct HCB as (pc & nc & Hp & H1 & H2). apply Hne. exists pc, nc. split; [exact Hp | unfold in_rng; lia].
      + apply Hni. replace x with (cod + 24) by lia. exact Hcodi.
      + destruct HFB as (pf & nf & Hp & H1 & H2). apply Hne. exists pf, nf. split; [exact Hp | unfold in_rng; lia].
      + apply Hni. replace x with (ALLOC_PIXELS_G + (x - ALLOC_PIXELS_G)) by lia. apply ALLOC_img. lia.
    - unfold g_cells2 in Hx. destruct Hx as [Hx|[Hx|[Hx|Hx]]].
      + destruct HCB as (pc & nc & Hp & H1 & H2). exact (user_not_owned API _ _ _ _ x HMR0 ltac:(exists pc, nc; split; [exact Hp | lia]) (or_intror Hs)).
      + apply Hcodo. replace (cod + 24) with x by lia. exact Hs.
      + destruct HFB as (pf & nf & Hp & H1 & H2). exact (user_not_owned API _ _ _ _ x HMR0 ltac:(exists pf, nf; split; [exact Hp | lia]) (or_intror Hs)).
      + apply (ALLOC_static (x - ALLOC_PIXELS_G) ltac:(lia)). replace (ALLOC_PIXELS_G + (x - ALLOC_PIXELS_G)) with x by lia. exact Hs. }
  split; [|exact (conj PD (conj PD01 PD02))].
  split; [|split].
  2: { destruct Vm as [v Q]. exists v. cbn [h_md hs s_md]. exact Q. }
  2: { intros i Hi. cbn [h_mem hs s_mem].
       assert (Hx : 0 <= frame + 208 + i < 2 ^ 64) by lia.
       assert (Hg : g_cells2 ctx frame cod (frame + 208 + i)) by (unfold g_cells2; lia).
       destruct (scb (frame + 208 + i)) eqn:Hsb.
       - assert (Mx : m' (Z_to_bv 64 (frame + 208 + i)) = s_mem s (Z_to_bv 64 (frame + 208 + i))) by (unfold m'; rewrite U64r by exact Hx; rewrite Hsb; reflexivity).
         exact (proj1 (mb_eq' (s_mem s) m' _ Mx)).
       - destruct (Hout' (frame + 208 + i) Hx (SCB _ Hsb) ltac:(unfold Fg2OkP_1.Wg; lia) (fun Q => Excells _ Hg Q)) as [Q1 _].
         assert (Mx : m' (Z_to_bv 64 (frame + 208 + i)) = s_mem s' (Z_to_bv 64 (frame + 208 + i))) by (unfold m'; rewrite U64r by exact Hx; rewrite Hsb; reflexivity).
         rewrite (proj1 (mb_eq' (s_mem s') m' _ Mx)). exact Q1. }
  split; [|split; [exact HRb3 | exact MCH]].
  cbn [fgb2_postP h_L h_A h_mem h_md hs s_L s_A s_mem s_md].
  split; [rewrite Hr', (RG 10%bv (SLit 0)) by (vm_compute; reflexivity); reflexivity|].
  split.
  { unfold h8. cbn [h_mem]. apply TG8; [intros k Hk; unfold g_cells2; lia|].
    replace ALLOC_PIXELS_G with (base_val E (r_base rG) + CA_alloc_pixels) by (rewrite BrG; cbn [base_val]; rewrite L1; lia).
    apply (F8 rG CA_alloc_pixels t_ap); [apply IN; lia | inch | apply Z.mod_pos_bound; lia | exact (t_ap_val E w ht U2 U3 Hw Hht alloc U4)]. }
  split.
  { exists pr1, pb1, pd1, pr2, pb2, pd2, pr3, pb3, pd3.
    split; [unfold G.new3; cbn [h_A hs s_A]; repeat split; assumption|].
    split; [unfold G.new3; cbn [h_A hs s_A]; repeat split; assumption|].
    split; [unfold G.new3; cbn [h_A hs s_A]; repeat split; assumption|].
    split.
    { unfold G.buf3, h8, h4. cbn [h_L h_mem]. split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]].
      - rewrite <- (Z.add_0_r (ptr_addr L3 pr1)). apply (RB pr1 24 0 r6 (SOff 288 0)); [exact Ipr1 | lia | lia | apply IN; lia | inch | exact B6 | lia | apply V; [exact A288 | lia]].
      - apply (RB pr1 24 8 r6 (SOff 289 0)); [exact Ipr1 | lia | lia | apply IN; lia | inch | exact B6 | lia | apply V; [exact A289 | lia]].
      - apply (RB pr1 24 16 r6 size0_t); [exact Ipr1 | lia | lia | apply IN; lia | inch | exact B6 | lia | exact S0].
      - rewrite <- (Z.add_0_r (ptr_addr L3 pb1)). apply (RB pb1 48 0 r7 (SOff 289 0)); [exact Ipb1 | lia | lia | apply IN; lia | inch | exact B7 | lia | apply V; [exact A289 | lia]].
      - apply (RB pb1 48 8 r7 size0_t); [exact Ipb1 | lia | lia | apply IN; lia | inch | exact B7 | lia | exact S0].
      - apply (RB4 pb1 48 16 r7 (SLit 1)); [exact Ipb1 | lia | lia | apply IN; lia | inch | exact B7 | lia | reflexivity].
      - apply (RB pb1 48 24 r7 (SLit CA_av_buffer_default_free)); [exact Ipb1 | lia | lia | apply IN; lia | inch | exact B7 | lia | reflexivity].
      - apply (RB pb1 48 32 r7 (SLit 0)); [exact Ipb1 | lia | lia | apply IN; lia | inch | exact B7 | lia | reflexivity].
      - apply (RB4 pb1 48 40 r7 (SLit 0)); [exact Ipb1 | lia | lia | apply IN; lia | inch | exact B7 | lia | reflexivity].
      - apply (RB4 pb1 48 44 r7 (SLit 0)); [exact Ipb1 | lia | lia | apply IN; lia | inch | exact B7 | lia | reflexivity].
      - apply (RB4 pb1 48 20 r7 (SLit 0)); [exact Ipb1 | lia | lia | apply IN; lia | inch | exact B7 | lia | reflexivity]. }
    split.
    { unfold G.buf3, h8, h4. cbn [h_L h_mem]. split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]].
      - rewrite <- (Z.add_0_r (ptr_addr L3 pr2)). apply (RB pr2 24 0 r8 (SOff 352 0)); [exact Ipr2 | lia | lia | apply IN; lia | inch | exact B8 | lia | apply V; [exact A352 | lia]].
      - apply (RB pr2 24 8 r8 (SOff 353 0)); [exact Ipr2 | lia | lia | apply IN; lia | inch | exact B8 | lia | apply V; [exact A353 | lia]].
      - apply (RB pr2 24 16 r8 size1_t); [exact Ipr2 | lia | lia | apply IN; lia | inch | exact B8 | lia | exact S1].
      - rewrite <- (Z.add_0_r (ptr_addr L3 pb2)). apply (RB pb2 48 0 r9 (SOff 353 0)); [exact Ipb2 | lia | lia | apply IN; lia | inch | exact B9 | lia | apply V; [exact A353 | lia]].
      - apply (RB pb2 48 8 r9 size1_t); [exact Ipb2 | lia | lia | apply IN; lia | inch | exact B9 | lia | exact S1].
      - apply (RB4 pb2 48 16 r9 (SLit 1)); [exact Ipb2 | lia | lia | apply IN; lia | inch | exact B9 | lia | reflexivity].
      - apply (RB pb2 48 24 r9 (SLit CA_av_buffer_default_free)); [exact Ipb2 | lia | lia | apply IN; lia | inch | exact B9 | lia | reflexivity].
      - apply (RB pb2 48 32 r9 (SLit 0)); [exact Ipb2 | lia | lia | apply IN; lia | inch | exact B9 | lia | reflexivity].
      - apply (RB4 pb2 48 40 r9 (SLit 0)); [exact Ipb2 | lia | lia | apply IN; lia | inch | exact B9 | lia | reflexivity].
      - apply (RB4 pb2 48 44 r9 (SLit 0)); [exact Ipb2 | lia | lia | apply IN; lia | inch | exact B9 | lia | reflexivity].
      - apply (RB4 pb2 48 20 r9 (SLit 0)); [exact Ipb2 | lia | lia | apply IN; lia | inch | exact B9 | lia | reflexivity]. }
    split.
    { unfold G.buf3, h8, h4. cbn [h_L h_mem]. split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]].
      - rewrite <- (Z.add_0_r (ptr_addr L3 pr3)). apply (RB pr3 24 0 r10 (SOff 416 0)); [exact Ipr3 | lia | lia | apply IN; lia | inch | exact B10 | lia | apply V; [exact A416 | lia]].
      - apply (RB pr3 24 8 r10 (SOff 417 0)); [exact Ipr3 | lia | lia | apply IN; lia | inch | exact B10 | lia | apply V; [exact A417 | lia]].
      - apply (RB pr3 24 16 r10 size1_t); [exact Ipr3 | lia | lia | apply IN; lia | inch | exact B10 | lia | exact S1].
      - rewrite <- (Z.add_0_r (ptr_addr L3 pb3)). apply (RB pb3 48 0 r11 (SOff 417 0)); [exact Ipb3 | lia | lia | apply IN; lia | inch | exact B11' | lia | apply V; [exact A417 | lia]].
      - apply (RB pb3 48 8 r11 size1_t); [exact Ipb3 | lia | lia | apply IN; lia | inch | exact B11' | lia | exact S1].
      - apply (RB4 pb3 48 16 r11 (SLit 1)); [exact Ipb3 | lia | lia | apply IN; lia | inch | exact B11' | lia | reflexivity].
      - apply (RB pb3 48 24 r11 (SLit CA_av_buffer_default_free)); [exact Ipb3 | lia | lia | apply IN; lia | inch | exact B11' | lia | reflexivity].
      - apply (RB pb3 48 32 r11 (SLit 0)); [exact Ipb3 | lia | lia | apply IN; lia | inch | exact B11' | lia | reflexivity].
      - apply (RB4 pb3 48 40 r11 (SLit 0)); [exact Ipb3 | lia | lia | apply IN; lia | inch | exact B11' | lia | reflexivity].
      - apply (RB4 pb3 48 44 r11 (SLit 0)); [exact Ipb3 | lia | lia | apply IN; lia | inch | exact B11' | lia | reflexivity].
      - apply (RB4 pb3 48 20 r11 (SLit 0)); [exact Ipb3 | lia | lia | apply IN; lia | inch | exact B11' | lia | reflexivity]. }
    unfold frame_okP, h8, h4. cbn [h_L h_mem].
    destruct (GbFmt.awf_facts _ pf_ok w ltac:(lia)) as (AW1 & AW2 & AW3).
    cbn [GbFmt.pf_walign pf] in AW1, AW2, AW3.
    assert (LR : 0 <= GbFmt.ls0f pf w < 2 ^ 32 /\ 0 <= GbFmt.ls12f pf w < 2 ^ 32).
    { rewrite (GbFmt.ls0f_eq _ pf_ok w ltac:(lia)), (GbFmt.ls12f_eq _ pf_ok w ltac:(lia)).
      destruct Fg2ArP.fmt_num as ((C0 & C1) & (K0 & K1) & (T0 & T1) & _ & _ & _ & PW & PH & B0 & B1 & B2). rewrite B0, B1, B2.
      assert (PC : 1 <= 2 ^ CS) by (assert (0 < 2 ^ CS) by (apply Z.pow_pos_nonneg; lia); lia).
      assert (0 <= GbFmt.awf pf w / 2 ^ CS <= GbFmt.awf pf w) by (split; [apply Z.div_pos | apply Z.div_le_upper_bound]; nia).
      nia. }
    assert (Lz0 : sv_denot E (lts 0) = Z_to_bv 64 (GbFmt.ls0f pf w)) by (rewrite zdenw_ok; f_equal; exact (lts0_val E w U2 Hw)).
    assert (Lz1 : sv_denot E (lts CS) = Z_to_bv 64 (GbFmt.ls12f pf w)) by (rewrite zdenw_ok; f_equal; exact (ltsC_val E w U2 Hw)).
    split; [rewrite <- (Z.add_0_r frame); apply (RF8 0 rA (SOff 289 0)); [lia | lia | apply IN; lia | inch | exact BrA | lia | apply V; [exact A289 | lia]]|].
    split; [apply (RF8 8 rA (SOff 353 0)); [lia | lia | apply IN; lia | inch | exact BrA | lia | apply V; [exact A353 | lia]]|].
    split; [apply (RF8 16 rA (SOff 417 0)); [lia | lia | apply IN; lia | inch | exact BrA | lia | apply V; [exact A417 | lia]]|].
    split.
    { intros i Hi. assert (Hc : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4) by lia.
      destruct Hc as [->|[->|[->|[->| ->]]]];
        [replace (frame + 24 + 8 * 0) with (frame + 24) by lia | replace (frame + 24 + 8 * 1) with (frame + 32) by lia
        | replace (frame + 24 + 8 * 2) with (frame + 40) by lia | replace (frame + 24 + 8 * 3) with (frame + 48) by lia
        | replace (frame + 24 + 8 * 4) with (frame + 56) by lia];
        (apply (RF8 _ rA (SLit 0)); [lia | lia | apply IN; lia | inch | exact BrA | lia | reflexivity]). }
    split; [apply (RF4 64 rA (lts 0)); [lia | lia | apply IN; lia | inch | exact BrA | lia | exact Lz0]|].
    split; [apply (RF4 68 rA (lts CS)); [lia | lia | apply IN; lia | inch | exact BrA | lia | exact Lz1]|].
    split; [apply (RF4 72 rA (lts CS)); [lia | lia | apply IN; lia | inch | exact BrA | lia | exact Lz1]|].
    split.
    { intros i Hi. assert (Hc : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4) by lia.
      destruct Hc as [->|[->|[->|[->| ->]]]];
        [replace (frame + 76 + 4 * 0) with (frame + 76) by lia | replace (frame + 76 + 4 * 1) with (frame + 80) by lia
        | replace (frame + 76 + 4 * 2) with (frame + 84) by lia | replace (frame + 76 + 4 * 3) with (frame + 88) by lia
        | replace (frame + 76 + 4 * 4) with (frame + 92) by lia];
        (apply (RF4 _ rA (SLit 0)); [lia | lia | apply IN; lia | inch | exact BrA | lia | reflexivity]). }
    split; [apply (RF8 96 rA (SOff 11 0)); [lia | lia | apply IN; lia | inch | exact BrA | lia | apply V; [exact B11 | lia]]|].
    split; [apply (RF8 184 rB (SOff 266 0)); [lia | lia | apply IN; lia | inch | exact BrB | lia | apply V; [exact A266 | lia]]|].
    split; [apply (RF8 192 rB (SOff 330 0)); [lia | lia | apply IN; lia | inch | exact BrB | lia | apply V; [exact A330 | lia]]|].
    apply (RF8 200 rB (SOff 394 0)); [lia | lia | apply IN; lia | inch | exact BrB | lia | apply V; [exact A394 | lia]]. }
  split.
  { intros p n Hp. destruct (Hent3 p n Hp) as [H3 E3']. split; [exact H3 | cbn [h_L hs s_L]; exact E3']. }
  intros x Hx Hnw Hnex. cbn [h_mem]. destruct (scb x) eqn:Hsb.
  + assert (Mx : m' (Z_to_bv 64 x) = s_mem s (Z_to_bv 64 x)) by (unfold m'; rewrite U64r by exact Hx; rewrite Hsb; reflexivity).
    exact (mb_eq' (s_mem s) m' x Mx).
  + assert (NW : ~ Fg2OkP_1.Wg frame x) by (intros Q; apply Hnw; unfold G.fgb2_wr, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.Gb2Fill3.Wg; unfold Fg2OkP_1.Wg in Q; lia).
    destruct (Hout' x Hx (SCB x Hsb) NW) as [Q1 Q2].
    { intros [(Hl & Hni & Hne)|Ho]; apply Hnex; [left; split; [exact Hl|]; split; [exact Hni|]; intros (bp & n & Hb & Hq); apply Hne; exists bp, n; split; [exact Hb | exact Hq]
                                                | right; exact Ho]. }
    assert (Mx : m' (Z_to_bv 64 x) = s_mem s' (Z_to_bv 64 x)) by (unfold m'; rewrite U64r by exact Hx; rewrite Hsb; reflexivity).
    destruct (mb_eq' (s_mem s') m' x Mx) as [Q3 Q4]. change (h_mem (hs s)) with (s_mem s).
    split; [rewrite Q3; exact Q1 | rewrite <- Q4; exact Q2].
Qed.

(* precondition consequence for a contract (the precondition only; abi, footprint and outcomes unchanged); SC is
   qualified because this module's own SC (a bx state) shadows the contract constructor *)
Lemma s_holds_pre_weak3 {Args} : forall stk (aa : Args -> list Z) fp (pre pre' : hstate -> Args -> Prop) R ex pc,
  s_holds API (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.FnLang.SC stk aa fp pre R ex) pc -> (forall h a, pre' h a -> pre h a) ->
  s_holds API (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.FnLang.SC stk aa fp pre' R ex) pc.
Proof. intros stk aa fp pre pre' R ex pc H HP s a (P1 & P2 & P3). exact (H s a (conj P1 (conj P2 (HP _ _ P3)))). Qed.
(* the revision-1/2 contract theorem, exact type, derived from fgb2_okd3_holds *)
Theorem fgb2_okd_P_holds : forall b0, s_holds API (S_fgb2_okd_P (AL_PREP PIXDESC AL_JT) b0 CA_av_buffer_default_free FSTK) FGB2.
Proof.
intros b0. refine (s_holds_pre_weak3 _ _ _ _ _ _ _ _ (fgb2_okd3_holds b0) _).
intros h a H. apply fgb2_pre_fullP3_of. exact H.
Qed.
End c.
End NativeWorldImage.
