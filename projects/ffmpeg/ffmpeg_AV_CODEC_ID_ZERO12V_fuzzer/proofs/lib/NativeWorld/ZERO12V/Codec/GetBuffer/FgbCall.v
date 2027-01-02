(* SPDX-License-Identifier: MIT *)
(** Generic call-step helpers over [FnInv.FI] (no address, no binary; candidates for Codec/Lang):
      [FI_add_cond]    adding a true branch condition to the engine state keeps FI;
      [FI_call_same]   [FnInv.FI_call] for a callee whose return gives [hsame (fun _ => False)] (nothing changes
                       outside its own scratch area): no region is dropped, no chunk added, layout / allocator state /
                       model are the call's; the only side condition beyond FI_call's computed ones is that the
                       engine's regions lie outside the callee's scratch area.  The continuation receives the callee's
                       post (for the returned a0) and FI at [ReEntry.post_bx];
      [s_holds_conseq_wf]  [Conseq.s_holds_conseq] whose post transformer may also use the entry facts of the ABI
                       precondition (MR, WF, bounded), needed to turn an [hsame] post into an [hframe] post. *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import MRUser FnInv FnRet CallSiteK.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbArith Gb2Spec Gb2Eng Gb2SpecN.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReEntry.
Import ListNotations.
Open Scope Z_scope.

Lemma in_combine_repeat : forall (A C : Type) (l : list A) (x : C) n a c, In (a, c) (combine l (repeat x n)) -> c = x.
Proof.
intros A C l x. induction l as [|a0 l IH]; intros n a c H; destruct n as [|n]; cbn in H; try contradiction.
destruct H as [H|H]; [injection H as _ <-; reflexivity | exact (IH n a c H)].
Qed.

Lemma in_combine_skel : forall (rs : smem) (cs : list (list (Z * Z) * list chunk)) r c,
  In (r, c) (combine rs cs) -> In (skel r, c) (combine (map skel rs) cs).
Proof.
induction rs as [|r0 rs IH]; intros cs r c H; destruct cs as [|c0 cs]; cbn in *; try contradiction.
destruct H as [H|H]; [injection H as <- <-; left; reflexivity | right; exact (IH cs r c H)].
Qed.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section c. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Variables (s0 : fstate) (E0 : env) (k0 : nat) (stk : Z) (W : Z -> Prop).
Variable Ex : layout -> astate -> Z -> Prop.
Hypothesis Wrange : forall a, scratch_k B stk (s_regs s0) a \/ W a -> 0 <= a < 2 ^ 64.
Local Notation FI := (FI API s0 E0 k0 stk W Ex).

Lemma FI_add_cond : forall L A md E S ms c a b, FI L A md E S ms ->
  branch_taken c (sv_denot E a) (sv_denot E b) = true -> FI L A md E (add_condB S (mkAC c a b)) ms.
Proof.
intros L A md E S ms c a b (HS & R) Hb. split; [|exact R].
destruct HS as ((HF & HX) & HD & HW & HN). split; [split|].
- exact (st_okF_add_cond zsegs E _ ms c a b HF Hb).
- exact HX.
- split; [exact HD | split; [exact HW | exact HN]].
Qed.

Theorem FI_call_same {Args} (Sc : scontract Args) (pc : Z) (a : Args) :
  forall L A md E S ms ra k cs Q,
  s_holds API Sc pc -> (forall h h' x, ~ sc_exit Sc h a h' x) ->
  (forall h h' r, sc_ret Sc h a h' r -> hsame (fun _ => False) h h') ->
  FnInv.FI API s0 E0 k0 stk W Ex L A md E S ms ->
  ss_pc (bss S) = pc -> ss_resv (bss S) = None ->
  ss_atoms_ltF k (bss S) = true -> (k0 <= k)%nat -> cs = repeat ([], []) (length (ss_mem (bss S))) ->
  regions_wf (post_mem (ss_mem (bss S)) cs ++ []) = true ->
  getr (ms_regs ms) 1 = Z_to_bv 64 ra ->
  call_pre_k B MR (sc_stk Sc) L A (ms_regs ms) (ms_mem ms) md ->
  arg_regs (ms_regs ms) (sc_a Sc a) ->
  sc_pre Sc (HS L A (ms_mem ms) md) a ->
  (forall x, sc_fp Sc (HS L A (ms_mem ms) md) a x -> ~ scratch_k B (sc_stk Sc) (ms_regs ms) x) ->
  (forall x, scratch_k B (sc_stk Sc) (ms_regs ms) x -> scratch_k B stk (s_regs s0) x) ->
  (forall r o, In r (ss_mem (bss S)) -> r_lo r <= o < r_hi r ->
     ~ scratch_k B (sc_stk Sc) (ms_regs ms) (base_val E (r_base r) + o)) ->
  (forall regs2 h' ms',
     sc_ret Sc (HS L A (ms_mem ms) md) a h' (bv_unsigned (getr regs2 10)) ->
     FnInv.FI API s0 E0 k0 stk W Ex L A md (env_post E k regs2 (fun _ => Z_to_bv 64 0)) (post_bx S ra k cs [] []) ms' ->
     SR zsegs (mkCfg ms' md) Q) ->
  SR zsegs (mkCfg ms md) Q.
Proof.
intros L A md E S ms ra k cs Q GS Hnx Hsame HFI Hpc Hrv Hat Hk0 Hcs Hwf Hra Hcp Harg Hpre Hfp Hsub Hreg K.
pose proof HFI as (HS & _ & _ & _ & Hscr & HW & _).
pose proof HS as ((HF & _) & _). pose proof HF as (_ & _ & _ & _ & _ & _ & _ & HM & _).
apply (FI_call API s0 E0 k0 stk W Ex Wrange Sc pc a L A md E S ms ra k cs [] [] Q GS Hnx HFI Hpc Hrv Hat Hk0
  ltac:(rewrite Hcs; apply repeat_length) Hwf Hra Hcp Harg Hpre Hfp Hsub).
intros L2 A2 regs2 mem2 md2 h' HMR2 OL OA Omd Om Hrt.
destruct (Hsame _ _ _ Hrt) as (SL & SA & Smd & Smem). cbn [h_L h_A h_md h_mem] in SL, SA, Smd, Smem.
assert (EL : L2 = L) by congruence. assert (EA : A2 = A) by congruence. assert (Emd : md2 = md) by congruence.
clear OL OA Omd. subst L2 A2 md2.
exists (fun _ => Z_to_bv 64 0). split; [|split; [|split]].
- intros x Hx _ _ Hex. split; [exact Hex|]. exact (Smem x Hx (fun f => f)).
- intros x Hx _. apply (proj1 (proj2 (Smem x (Wrange x Hx) (fun f => f)))).
  destruct Hx as [Hx|Hx]; [exact (Hscr x Hx) | exact (HW x Hx)].
- unfold reentry_obl. split; [|split; [|split; [|split; [|split; [|split]]]]].
  + intros r dr ad Hin o Ho _. pose proof (in_combine_l _ _ _ _ Hin) as Hr.
    destruct (mem_ok_region zsegs E (ms_mem ms) _ r HM Hr) as (B1 & B2 & _).
    assert (Hx : 0 <= base_val E (r_base r) + o < 2 ^ 64) by lia.
    destruct (Om _ Hx (Hreg r o Hr Ho)) as [O1 O2]. destruct (Smem _ Hx (fun f => f)) as [S1 S2].
    split; [congruence|]. rewrite S2. exact O2.
  + intros r dr ad Hin o Ho Hd. rewrite Hcs in Hin. apply in_combine_repeat in Hin. injection Hin as -> ->. discriminate Hd.
  + intros r dr ad Hin. rewrite Hcs in Hin. apply in_combine_repeat in Hin. injection Hin as -> ->. constructor.
  + constructor.
  + exact I.
  + intros r y _ [].
  + exact I.
- intros ms' HFI'. exact (K regs2 h' ms' Hrt HFI').
Qed.
End c.

Section w. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Variables (s0 : fstate) (E0 : env) (k0 : nat) (stk : Z).
Variable Ex : layout -> astate -> Z -> Prop.
(* the write set may be widened to addresses that are writable now *)
Lemma FI_widen : forall (W W' : Z -> Prop) L A md E S ms, FnInv.FI API s0 E0 k0 stk W Ex L A md E S ms ->
  (forall x, W x -> W' x) -> (forall x, W' x -> writable_at zsegs (ms_mem ms) x) ->
  FnInv.FI API s0 E0 k0 stk W' Ex L A md E S ms.
Proof.
intros W W' L A md E S ms (HS & Hag & HMR & Hout & Hscr & HW & Hf) Hsub Hw.
split; [exact HS|]. split; [exact Hag|]. split; [exact HMR|]. split; [|split; [exact Hscr|split; [exact Hw | exact Hf]]].
intros a Ha Hn1 Hn2 Hn3. apply (Hout a Ha Hn1); [intros Hx; exact (Hn2 (Hsub a Hx)) | exact Hn3].
Qed.
End w.

Section q. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Hypothesis ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.
Lemma s_holds_conseq_wf {Args} : forall (S S' : scontract Args) pc,
  s_holds API S pc ->
  (forall a, sc_a S' a = sc_a S a) ->
  0 <= sc_stk S <= sc_stk S' ->
  (forall h a x, sc_fp S h a x -> sc_fp S' h a x) ->
  (forall h a, sc_pre S' h a -> sc_pre S h a) ->
  (forall h a h' r, sc_pre S' h a -> WF (h_A h) -> bounded (h_A h) -> MR (h_L h) (h_A h) (h_mem h) (h_md h) ->
     sc_ret S h a h' r -> sc_ret S' h a h' r) ->
  (forall h a h' x, ~ sc_exit S h a h' x) ->
  (forall h a h' r x, sc_pre S' h a -> sc_ret S h a h' r -> MR (h_L h) (h_A h) (h_mem h) (h_md h) ->
     (exists m, MR (h_L h') (h_A h') m (h_md h')) ->
     alloc_ceiling <= x < 2 ^ 64 -> ~ sc_fp S' h a x ->
     writable_at zsegs (h_mem h) x -> writable_at zsegs (h_mem h') x) ->
  s_holds API S' pc.
Proof.
intros S S' pc H Ha Hs Hfp Hpre Hret Hexit Hkeep s a ((Hfrm & Harg & Hcp) & Hf & Hp).
destruct Hcp as (HMR & HWF & Hbd & Hra & H16 & Hceil & H63 & Hstk & Htp & Herr & Hinit).
pose proof YM05.alloc_ceiling_val as ACV.
assert (P : fc_pre (to_fc API S) s a).
{ split; [split; [exact Hfrm | split]|split].
  - rewrite <- Ha. exact Harg.
  - refine (conj HMR (conj HWF (conj Hbd (conj Hra (conj H16 (conj _ (conj H63 (conj _ (conj Htp (conj Herr Hinit))))))))));
      [lia | intros x Hx; apply Hstk; lia].
  - intros x Hx Hs'. apply (Hf x (Hfp _ _ _ Hx)). unfold scratch_k in *. lia.
  - apply Hpre. exact Hp. }
apply (SR_mono _ _ _ _ (H s a P)).
intros c [s' [(-> & Hstd & Hscr & (h' & Hoff & Hr)) | (xpc & -> & HM & (h' & Hoff & He))]]; [|destruct (Hexit _ _ _ _ He)].
exists s'. left. split; [reflexivity|]. split; [exact Hstd|]. split.
- intros x Hx. destruct (Z_lt_le_dec x (spZ (s_regs s) - sc_stk S)) as [Lo|Hi].
  + destruct Hx as [Hx|Hx]; [|apply Hscr; right; exact Hx].
    destruct Hoff as (OL & OA & Omd & Om).
    assert (Hn : ~ scratch_k B (sc_stk S) (s_regs s) x) by (unfold scratch_k; intros [Q|Q]; lia).
    destruct (Om x ltac:(lia) Hn) as [_ Wq]. apply Wq.
    destruct Hstd as (_ & _ & HMR').
    apply (Hkeep (hs s) a h' _ x Hp Hr); [exact HMR | exists (s_mem s'); rewrite OL, OA, Omd; exact HMR' | lia | | apply Hstk; lia].
    intros Hx'. apply (Hf x Hx'). unfold scratch_k. left. exact Hx.
  + apply Hscr. destruct Hx as [Hx|Hx]; [left; lia | right; exact Hx].
- exists h'. split.
  + destruct Hoff as (OL & OA & Omd & Om). split; [exact OL|]. split; [exact OA|]. split; [exact Omd|].
    intros x Hx Hn. apply Om; [exact Hx|]. intros Hs'. apply Hn. unfold scratch_k in *. lia.
  + exact (Hret _ _ _ _ Hp HWF Hbd HMR Hr).
Qed.
End q.
End NativeWorldImage.
Print Assumptions FI_call_same.
Print Assumptions s_holds_conseq_wf.
