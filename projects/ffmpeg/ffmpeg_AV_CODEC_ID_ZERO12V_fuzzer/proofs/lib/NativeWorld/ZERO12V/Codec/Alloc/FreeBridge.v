(* Experiment 13: the free side.  free(p) at ms_free B, from the allocator API's own free_realizes (aa_free) through
   YO0o.free_SR_res: an FnForm2 contract S_free with the harness resource bound (res_ok with rb_free).
   (Original header of AvBridge follows.)
   Experiment 13: the bridge from the harness-driver vocabulary to FnForm2.  av_realizes / av_leaf are copied VERBATIM
   (definition text) from ffmpeg-zero12v-main/theories/Harness/NativeExecution/AvGlue.v, where src0_av proves
   av_realizes B (MRx B) AV_ENTRY MAXA REPL from malloc_realizes (through PmGlue/AlGlue: posix_memalign and
   aligned_alloc with alignment 16).  From it:
     av_SR_res     : under the harness resource bound (res_ok, room: YO0o), av_malloc succeeds, adds exactly one block
                     and keeps res_ok with rb_malloc (the av_malloc analogue of YO0o.malloc_SR_res);
     av_malloc_holds : s_holds API S_av_malloc AV_ENTRY, the FnForm2 contract. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps Hoare SeqExec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YO0g YO0q.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import MRUser FnInv.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import Gb2Refuse.
Import ListNotations.
Open Scope Z_scope.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section d. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Hypothesis IMG_rng : forall a, in_img B a -> 0 <= a < 2 ^ 64.

(* free(a) with a the address of a live block (p, n) *)
Definition S_free : scontract (Z * Z * rbound) :=
  SC ALLOC_STACK (fun x => let '(a, _, _) := x in [a]) (fun _ _ _ => False)
     (fun h x => let '(a, n, b) := x in exists p, In (p, n) (user_blocks (h_A h)) /\ ptr_addr (h_L h) p = a /\ res_ok (h_A h) b)
     (fun h x h' r => let '(a, n, b) := x in exists p l1 l2,
        user_blocks (h_A h) = l1 ++ (p, n) :: l2 /\ user_blocks (h_A h') = l1 ++ l2 /\ ptr_addr (h_L h) p = a /\
        res_ok (h_A h') (rb_free b n) /\ hframe (fun y => a <= y < a + n) (fun _ => False) h h')
     s_noexit.

Theorem free_holds : s_holds API S_free (ms_free B).
Proof.
intros [fx L A regs mem md] [[a n] b] ((Hfrm & Harg & Hcp) & Hfp & (p & Hin & Hpa & HR)).
cbn [s_fx s_L s_A s_regs s_mem s_md hs h_L h_A h_mem h_md sc_stk sc_a sc_fp sc_pre S_free] in *.
assert (H10 : getr regs 10 = Z_to_bv 64 (ptr_addr L p)).
{ specialize (Harg 0%nat a eq_refl ltac:(lia)). replace (Z_to_bv 5 (10 + Z.of_nat 0)) with (10%bv : reg) in Harg by (apply bv_eq; reflexivity). rewrite Hpa. exact Harg. }
assert (Hpre : call_pre B MR L A regs mem md) by exact Hcp.
unfold f_entry, f_at. cbn [s_fx s_regs s_mem s_md].
pose proof (@free_SR_res fx rc B MR (aa_free API) L A regs mem md p n b Hpre Hin H10 HR) as K.
eapply SR_mono; [exact K|].
intros c' (A' & tr & Hcp' & (L' & regs' & mem' & md' & -> & Hpost & Hbl) & HR').
cbn [fst snd] in *.
destruct Hpost as (HMR' & HWF' & Hbd' & Hlay & Hadr & Hpres & Hvm & Hmem & Hblk & Hscr).
change (ms_segs B) with zsegs in Hmem, Hblk, Hscr.
destruct Hcp as (HMR0 & HWF0 & Hbd0 & Hret & Hsp16 & Hceil & Hsp63 & Hstkw & Htp & Herr & _).
pose proof YM05.alloc_ceiling_val as ACV.
set (sp := spZ regs) in *.
set (scb := fun x => ((sp - ALLOC_STACK <=? x) && (x <? sp)) || ((errno_addr B <=? x) && (x <? errno_addr B + 4))).
assert (SCB : forall x, scb x = false -> ~ scratch B regs x).
{ intros x Hb Hc. unfold scb in Hb. unfold scratch in Hc. fold sp in Hc.
  destruct Hc as [Hc|Hc]; [assert (Q : (sp - ALLOC_STACK <=? x) && (x <? sp) = true) by (apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia)
                          | assert (Q : (errno_addr B <=? x) && (x <? errno_addr B + 4) = true) by (apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia)];
    rewrite Q in Hb; [discriminate | rewrite orb_true_r in Hb; discriminate]. }
assert (SCB' : forall x, ~ scratch_k B ALLOC_STACK regs x -> scb x = false).
{ intros x Hn0. unfold scb. destruct ((sp - ALLOC_STACK <=? x) && (x <? sp)) eqn:Q1; [apply andb_prop in Q1 as [Q1 Q2]; apply Z.leb_le in Q1; apply Z.ltb_lt in Q2;
    exfalso; apply Hn0; left; fold sp; lia|].
  destruct ((errno_addr B <=? x) && (x <? errno_addr B + 4)) eqn:Q3; [apply andb_prop in Q3 as [Q3 Q4]; apply Z.leb_le in Q3; apply Z.ltb_lt in Q4;
    exfalso; apply Hn0; right; lia | reflexivity]. }
set (m' := fun x : word => if scb (bv_unsigned x) then mem x else mem' x).
assert (MI : forall x, 0 <= x < 2 ^ 64 -> scb x = true -> m' (Z_to_bv 64 x) = mem (Z_to_bv 64 x))
  by (intros x Hx Hb; unfold m'; rewrite U64g by exact Hx; rewrite Hb; reflexivity).
assert (MO : forall x, 0 <= x < 2 ^ 64 -> scb x = false -> m' (Z_to_bv 64 x) = mem' (Z_to_bv 64 x))
  by (intros x Hx Hb; unfold m'; rewrite U64g by exact Hx; rewrite Hb; reflexivity).
exists (FS fx L' A' regs' mem' md'). left. split; [reflexivity|].
split; [split; [split; [exact Hfrm | intros r; reflexivity] | split; [exact Hpres | exact HMR']]|].
split; [exact Hscr|].
exists (HS L' A' m' md'). split.
{ split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  intros x Hx Hn0. cbn [h_mem s_mem].
  destruct (mb_eq mem' m' x (MO x Hx (SCB' x Hn0))) as [Q1 Q2]. split; [exact Q1 | exact (iff_sym Q2)]. }
cbn [h_L h_A h_mem h_md hs s_L s_A s_mem s_md s_regs].
destruct Hbl as (l1 & l2 & E1 & E2).
exists p, l1, l2. split; [exact E1|]. split; [exact E2|]. split; [exact Hpa|]. split; [exact HR'|].
split; [exact HWF'|]. split; [exact Hbd'|]. split; [exact Hlay|]. split; [exact Hadr|]. split; [exact Hvm|]. split.
- intros x Hx N1 N2 _ Hnb. cbn [h_mem h_L h_A] in *. assert (Hr0 : 0 <= x < 2 ^ 64) by (destruct Hx as [Hx|Hx]; [lia | pose proof (IMG_rng x Hx); lia]).
  destruct (scb x) eqn:Hb.
  + exact (mb_eq mem m' x (MI x Hr0 Hb)).
  + destruct (Hmem x Hx N1 N2 (SCB x Hb) ltac:(rewrite <- Hpa in Hnb; exact Hnb)) as [Q1 Q2].
    destruct (mb_eq mem' m' x (MO x Hr0 Hb)) as [Q3 Q4]. cbn [h_mem hs s_mem]. split; [congruence|]. rewrite <- Q4. exact Q2.
- intros q k i Hq Hq' Hi _. cbn [h_mem h_L h_A hs s_L s_A s_mem] in *.
  pose proof (mr_blocks_range B MR (aa_laws API) L A mem md q k HMR0 Hq) as [Rq1 Rq2].
  destruct (scb (ptr_addr L q + i)) eqn:Hb.
  + exact (proj1 (mb_eq mem m' (ptr_addr L q + i) (MI (ptr_addr L q + i) ltac:(lia) Hb))).
  + rewrite (proj1 (mb_eq mem' m' (ptr_addr L q + i) (MO (ptr_addr L q + i) ltac:(lia) Hb))). exact (Hblk q k i Hq Hq' Hi).
Qed.
End d.
End NativeWorldImage.
Print Assumptions free_holds.
