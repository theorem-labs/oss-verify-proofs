(* Experiment 14: Exp13/AvBridge.v restated for every size 0 < n <= MAXV (= max_alloc_size), over AvGlueAll.av_realizes_all.
   av_leaf / av_realizes_all are AvGlueAll's definitions (imported). *)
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
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AlPre PmPre PmGlue.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AvPreAll AvGlueAll.
Import ListNotations.
Open Scope Z_scope.

Section c. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Variable B : malloc_syms.
Variable MR : MR_t.
Let segs := ms_segs B.


Theorem av_SR_res_all : forall pc maxa repl, av_realizes_all B MR pc maxa repl ->
  forall L A regs mem md n b,
  call_pre_k B MR AV_STACK L A regs mem md -> getr regs 10 = Z_to_bv 64 n -> 0 < n <= MAXV ->
  word_mem segs mem maxa MAXV -> (forall i, 0 <= i < 4 -> mbyte segs mem (repl + i) = Some (Z_to_bv 8 0)) ->
  res_ok A b -> room b n ->
  SR segs (mkCfg (mkst regs (Z_to_bv 64 pc) mem (seg_rom segs)) md)
    (fun c' => exists p A' tr, cpath04 (malloc n A) tr (Some p, A') /\ av_leaf B MR L A regs mem md n (Some p, A') c' /\ res_ok A' (rb_malloc b n)).
Proof.
intros pc maxa repl AVR L A regs mem md n b Hpre Hn Hr Hmax Hrepl HR HRm.
assert (HW : WF A) by (destruct Hpre as (_ & HW & _); exact HW).
eapply SR_mono; [apply (mreal_SR04 segs _ _ _ (AVR L A regs mem md n Hpre Hn Hr Hmax Hrepl)); [apply malloc_safe; [exact HW | lia] | exact (malloc_ok04_res A b n HW HR HRm)]|].
intros c' ([r A'] & tr & Hp & HL). destruct (malloc_leaf04_res A b n tr r A' HW HR HRm Hp) as [[p ->] HR'].
exists p, A', tr. auto.
Qed.
End c.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section d. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Hypothesis AVR : forall fx : PropExec.FPState, @av_realizes_all fx rc B MR AV_ENTRY MAXA REPL.
Lemma SEGS : ms_segs B = zsegs. Proof. reflexivity. Qed.
Hypothesis IMG_rng : forall a, in_img B a -> 0 <= a < 2 ^ 64.
Hypothesis ERRNO_blk : forall L A m md p n i, MR L A m md -> In (p, n) (user_blocks A) -> 0 <= i < n ->
  ~ (errno_addr B <= ptr_addr L p + i < errno_addr B + 4).

(* ---------- the FnForm2 contract ---------- *)
Definition av_cells (a : Z) : Prop := MAXA <= a < MAXA + 8 \/ REPL <= a < REPL + 4.
Definition S_av_malloc_all : scontract (Z * rbound) :=
  SC AV_STACK (fun a => let '(n, _) := a in [n]) (fun _ _ x => av_cells x)
     (fun h a => let '(n, b) := a in
        0 < n <= MAXV /\ word_mem zsegs (h_mem h) MAXA MAXV /\
        (forall i, 0 <= i < 4 -> mbyte zsegs (h_mem h) (REPL + i) = Some (Z_to_bv 8 0)) /\
        res_ok (h_A h) b /\ room b n)
     (fun h a h' r => let '(n, b) := a in exists p l1 l2,
        user_blocks (h_A h') = l1 ++ (p, n) :: l2 /\ user_blocks (h_A h) = l1 ++ l2 /\
        r = ptr_addr (h_L h') p /\ r <> 0 /\ res_ok (h_A h') (rb_malloc b n) /\
        hframe (fun _ => False) (fun _ => False) h h' /\
        (allzero_block (h_A h') p = true -> forall i, 0 <= i < n -> mbyte zsegs (h_mem h') (r + i) = Some (Z_to_bv 8 0)) /\
        OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.mstep (h_A h) p n (h_A h'))
     s_noexit.

Theorem av_malloc_all_holds : s_holds API S_av_malloc_all AV_ENTRY.
Proof.
intros [fx L A regs mem md] [n b] ((Hfrm & Harg & Hcp) & Hfp & (Hn & Hmax & Hrepl & HR & HRm)).
cbn [s_fx s_L s_A s_regs s_mem s_md hs h_L h_A h_mem h_md sc_stk sc_a sc_fp sc_pre S_av_malloc_all] in *.
assert (H10 : getr regs 10 = Z_to_bv 64 n).
{ specialize (Harg 0%nat n eq_refl ltac:(lia)). replace (Z_to_bv 5 (10 + Z.of_nat 0)) with (10%bv : reg) in Harg by (apply bv_eq; reflexivity). exact Harg. }
unfold f_entry, f_at. cbn [s_fx s_regs s_mem s_md].
pose proof (@av_SR_res_all fx rc B MR AV_ENTRY MAXA REPL (AVR fx) L A regs mem md n b Hcp H10 Hn) as K.
rewrite SEGS in K. specialize (K Hmax Hrepl HR HRm).
eapply SR_mono; [exact K|].
intros c' (p & A' & tr & Hcp' & (L' & regs' & mem' & md' & -> & Hpost & (H10' & Hnz & Hbl & Hz)) & HR').
rewrite SEGS in *. cbn [fst snd] in *.
destruct Hpost as (HMR' & HWF' & Hbd' & Hlay & Hadr & Hpres & Hvm & Hmem & Hblk & Hscr).
change (ms_segs B) with zsegs in Hmem, Hblk, Hscr, Hz.
destruct Hcp as (HMR0 & HWF0 & Hbd0 & Hret & Hsp16 & Hceil & Hsp63 & Hstkw & Htp & Herr & _).
pose proof YM05.alloc_ceiling_val as ACV.
set (sp := spZ regs) in *.
set (scb := fun a => ((sp - AV_STACK <=? a) && (a <? sp)) || ((errno_addr B <=? a) && (a <? errno_addr B + 4))).
assert (SCB : forall a, scb a = false -> ~ scratch_k B AV_STACK regs a).
{ intros a Hb Hc. unfold scb in Hb. unfold scratch_k in Hc. fold sp in Hc.
  destruct Hc as [Hc|Hc]; [assert (Q : (sp - AV_STACK <=? a) && (a <? sp) = true) by (apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia)
                          | assert (Q : (errno_addr B <=? a) && (a <? errno_addr B + 4) = true) by (apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia)];
    rewrite Q in Hb; [discriminate | rewrite orb_true_r in Hb; discriminate]. }
assert (SCB' : forall a, ~ scratch_k B AV_STACK regs a -> scb a = false).
{ intros a Hn0. unfold scb. destruct ((sp - AV_STACK <=? a) && (a <? sp)) eqn:Q1; [apply andb_prop in Q1 as [Q1 Q2]; apply Z.leb_le in Q1; apply Z.ltb_lt in Q2;
    exfalso; apply Hn0; left; fold sp; lia|].
  destruct ((errno_addr B <=? a) && (a <? errno_addr B + 4)) eqn:Q3; [apply andb_prop in Q3 as [Q3 Q4]; apply Z.leb_le in Q3; apply Z.ltb_lt in Q4;
    exfalso; apply Hn0; right; lia | reflexivity]. }
set (m' := fun x : word => if scb (bv_unsigned x) then mem x else mem' x).
assert (MI : forall a, 0 <= a < 2 ^ 64 -> scb a = true -> m' (Z_to_bv 64 a) = mem (Z_to_bv 64 a))
  by (intros a Ha Hb; unfold m'; rewrite U64g by exact Ha; rewrite Hb; reflexivity).
assert (MO : forall a, 0 <= a < 2 ^ 64 -> scb a = false -> m' (Z_to_bv 64 a) = mem' (Z_to_bv 64 a))
  by (intros a Ha Hb; unfold m'; rewrite U64g by exact Ha; rewrite Hb; reflexivity).
destruct Hbl as (l1 & l2 & E1 & E2).
assert (Ip : In (p, n) (user_blocks A')) by (rewrite E1; apply in_app_iff; right; left; reflexivity).
pose proof (mr_blocks_range B MR (aa_laws API) L' A' mem' md' p n HMR' Ip) as [Rp1 Rp2].
exists (FS fx L' A' regs' mem' md'). left. split; [reflexivity|].
split; [split; [split; [exact Hfrm | intros r; reflexivity] | split; [exact Hpres | exact HMR']]|].
split; [exact Hscr|].
exists (HS L' A' m' md'). split.
{ split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  intros a Ha Hn0. cbn [h_mem s_mem].
  assert (Mx : m' (Z_to_bv 64 a) = mem' (Z_to_bv 64 a)) by exact (MO a Ha (SCB' a Hn0)).
  destruct (mb_eq mem' m' a Mx) as [Q1 Q2]. split; [exact Q1 | exact (iff_sym Q2)]. }
cbn [h_L h_A h_mem h_md hs s_L s_A s_mem s_md s_regs].
change (h_mem (hs (FS fx L A regs mem md))) with mem. change (h_A (hs (FS fx L A regs mem md))) with A.
change (h_L (hs (FS fx L A regs mem md))) with L.
exists p, l1, l2. split; [exact E1|]. split; [exact E2|].
assert (Hr : bv_unsigned (getr regs' 10) = ptr_addr L' p) by (rewrite H10'; apply U64g; lia).
split; [exact Hr|]. split; [rewrite Hr; exact Hnz|]. split; [exact HR'|]. split; [|split].
- split; [exact HWF'|]. split; [exact Hbd'|]. split; [exact Hlay|]. split; [exact Hadr|]. split; [exact Hvm|]. split.
  + intros a Ha N1 N2 _ _. assert (Hr0 : 0 <= a < 2 ^ 64) by (destruct Ha as [Ha|Ha]; [lia | pose proof (IMG_rng a Ha); lia]).
    destruct (scb a) eqn:Hb.
    * exact (mb_eq mem m' a (MI a Hr0 Hb)).
    * destruct (Hmem a Ha N1 N2 (SCB a Hb) (fun Q => Q)) as [Q1 Q2].
      destruct (mb_eq mem' m' a (MO a Hr0 Hb)) as [Q3 Q4]. cbn [h_mem hs s_mem]. split; [congruence|]. rewrite <- Q4. exact Q2.
  + intros q k i Hq Hq' Hi _. cbn [h_mem h_L h_A hs s_L s_A s_mem] in *. pose proof (mr_blocks_range B MR (aa_laws API) L A mem md q k HMR0 Hq) as [Rq1 Rq2].
    destruct (scb (ptr_addr L q + i)) eqn:Hb.
    * exact (proj1 (mb_eq mem m' (ptr_addr L q + i) (MI (ptr_addr L q + i) ltac:(lia) Hb))).
    * rewrite (proj1 (mb_eq mem' m' (ptr_addr L q + i) (MO (ptr_addr L q + i) ltac:(lia) Hb))). exact (Hblk q k i Hq Hq' Hi).
- rewrite Hr. intros Hzb i Hi. cbn [h_mem h_L h_A hs s_L s_A s_mem] in *.
  assert (Nc : ~ scratch_k B AV_STACK regs (ptr_addr L' p + i))
    by (intros Hc; unfold scratch_k in Hc; fold sp in Hc; destruct Hc as [Hc|Hc]; [lia | exact (ERRNO_blk L' A' mem' md' p n i HMR' Ip Hi Hc)]).
  rewrite (proj1 (mb_eq mem' m' (ptr_addr L' p + i) (MO (ptr_addr L' p + i) ltac:(lia) (SCB' _ Nc)))).
  exact (Hz Hzb i Hi).
- split; [exact HWF'|]. split; [exists tr; exact Hcp'|]. exists l1, l2. split; assumption.
Qed.
End d.
End NativeWorldImage.
Print Assumptions av_malloc_all_holds.
