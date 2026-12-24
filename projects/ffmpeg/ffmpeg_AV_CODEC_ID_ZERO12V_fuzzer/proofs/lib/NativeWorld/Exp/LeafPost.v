(* zero12v-pipe3 SCRATCH (B155 link 3; PLAYBOOK rule 9): ported from runs/aura2-walks2-root/theories/Harness/NativeExecution/LeafPost.v by the installed
   retarget_decoder_next.py --add (tag Aura2=ZERO12V; literal decisions runs/zero12v-pipe3/port/a2-z12-decisions2.json) and
   runs/zero12v-pipe3/scripts/fix_names.py (AURA2 rule-table modules -> Codec.Rule.Z12Check / Z12Inst; a2_ -> z12_).  Run
   names 'zero12v-skel*', 'zero12v-walks*', 'zero12v-entry*' in the comments below are AURA2's runs (aura2-...), renamed by
   the tag pass; AURA2 job / certificate names in comments describe AURA2's data, not ZERO12V's. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2PmSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Sound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafSound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafWr.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YI5c.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0g.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0i.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0s.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation E0 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPost.E0 native_image_ctx) (only parsing).
Local Notation HW := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.HW native_image_ctx) (only parsing).
Local Notation Hctx := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0k.Hctx native_image_ctx) (only parsing).
Local Notation Inv3 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafSound.Inv3 native_image_ctx) (only parsing).
Local Notation errno_r := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.errno_r native_image_ctx) (only parsing).
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
(* The leaf: from drive3's invariant Inv3 at a state that passes leaf3 (pc = RA_LIB, a0 = 0, no reservation,
   callee-saved registers as at the entry), with res_ok A (lib_delta n b), the return configuration meets the
   current lib_post_x (as AHarnessContract.ah_post does for WAV).  Premises beyond Inv3:
   - the entry's lib_pre_x, and how the entry's env E0 relates to its registers (atom 0 = sp, l_regs0);
   - HW4: the harness-written globals hw4 lie in ms_hw.  ANULL's YAddr has HX_hw = [], so this premise is false
     until HX_hw lists them; lib_post_x's image clause needs it.
   leaf_globals states the bytes of c (0x2098e0) and av_log_level (0x1f9108) at the leaf, for the harness-state
   invariant: they are those of the leaf state's memory chunks. *)
From Stdlib Require Import ZArith NArith List Lia Bool Classical_Prop.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YM05 YO10 YI16 YK02 YK0o YK0s.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0g.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0i YL0s.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YI14 YI5b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YI5c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO05 YH03 YL00 YI06 YO09 YO0j YO0m YO0o YO0p YO0l YO0n YO0k YO0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs DrvSound Drv2PmSite Drv2Defs Drv2Sound LeafWr LeafRel LeafDefs LeafSound.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.

Lemma denot_saved : forall E E0 r, (forall n, (n < 32)%nat -> ew E n = ew E0 n) -> In r L_SAVED ->
  sv_denot E (nth (Z.to_nat r) l_regs0 (SLit 0)) = sv_denot E0 (nth (Z.to_nat r) l_regs0 (SLit 0)).
Proof.
intros E E0 r HR Hin.
repeat (destruct Hin as [<-|Hin]; [
  match goal with |- context [nth (Z.to_nat ?r) ?l ?d] =>
    let v := eval vm_compute in (nth (Z.to_nat r) l d) in change (nth (Z.to_nat r) l d) with v end;
  cbn [sv_denot]; rewrite ?HR by lia; reflexivity|]).
destruct Hin.
Qed.

Lemma env_not_hw4 {SH : sink_head} {SK : sink_syms} : forall a, @env_addr SH SK a -> SH = src0_sink_head -> SK = src0_sink -> ~ hw4 a.
Proof.
intros a Ha -> ->. unfold env_addr in Ha.
cbv [sk_ofl_head sk_threaded sk_ofl_lock sk_path_addr sk_mode_addr sk_trailer_addr sk_rwa_addr sk_highs_addr sk_ones_addr src0_sink src0_sink_head src0_D_ofl_head src0_D_ofl_lock src0_D_libc
src0_D_str_tmp_out_gif src0_D_str_wb src0_D_str_3 src0_D_str_rwa src0_D_const_HIGHS_0x8080808080808080 src0_D_const_ONES_0x0101010101010100] in Ha.
unfold hw4. lia.
Qed.

(* the harness's globals at a leaf that passes glob_chk *)
Lemma chunk_find_In : forall cs off v, chunk_find cs off = Some v -> In (mkChunk off v) cs.
Proof.
induction cs as [|c cs IH]; intros off v H; cbn in H; [discriminate|].
destruct (c_off c =? off) eqn:Ho; [| right; apply IH; exact H].
injection H as <-. apply Z.eqb_eq in Ho. left. destruct c; cbn in *. subst. reflexivity.
Qed.
Lemma abs_chunk_sound {fx : FPState} : forall E m rs off v, (forall r, In r rs -> region_ok zsegs E m r) ->
  abs_chunk rs off = Some v -> chunk_ok zsegs E m 0 (mkChunk off v).
Proof.
intros E m rs off v. induction rs as [|r rs IH]; intros Hr H; cbn in H; [discriminate|].
destruct (r_base r) as [n|] eqn:Hb; [apply IH; [intros x Hx; apply Hr; right; exact Hx | exact H]|].
destruct (chunk_find (r_chunks r) off) as [v'|] eqn:Hf.
- injection H as <-. destruct (Hr r (or_introl eq_refl)) as (_ & _ & _ & HC). rewrite Hb in HC. cbn [base_val] in HC.
  rewrite Forall_forall in HC. exact (HC _ (chunk_find_In _ _ _ Hf)).
- apply IH; [intros x Hx; apply Hr; right; exact Hx | exact H].
Qed.
Theorem leaf_globals {fx : FPState} : forall E ss ms, st_okF zsegs E ss ms -> glob_chk ss = true ->
  YO0d.word_mem zsegs (ms_mem ms) L_CADDR L_C /\
  forall i, 0 <= i < 4 -> mbyte zsegs (ms_mem ms) (L_LVL + i) = Some (Z_to_bv 8 0).
Proof.
intros E ss ms HS Hg. destruct HS as (_ & _ & _ & _ & _ & _ & _ & HM & _).
assert (HR : forall r, In r (ss_mem ss) -> region_ok zsegs E (ms_mem ms) r) by (intros r Hr; exact (mem_ok_region zsegs E _ _ r HM Hr)).
unfold glob_chk in Hg.
destruct (abs_chunk (ss_mem ss) L_CADDR) as [[w [c| | | | | | | | | |] | | | ]|] eqn:H1; try discriminate.
destruct (abs_chunk (ss_mem ss) L_LVL) as [[w' [l| | | | | | | | | |] | | | ]|] eqn:H2; try discriminate.
repeat rewrite andb_true_iff in Hg. destruct Hg as (((Hw & Hc) & Hw') & Hl).
apply N.eqb_eq in Hw. apply N.eqb_eq in Hw'. apply Z.eqb_eq in Hc. apply Z.eqb_eq in Hl. subst.
pose proof (abs_chunk_sound E _ _ _ _ HR H1) as C1. pose proof (abs_chunk_sound E _ _ _ _ HR H2) as C2.
split.
- intros k Hk. destruct (C1 (Z.of_nat k) ltac:(cbn; lia)) as (b0 & Hb0 & Hm). cbn [c_off c_val cbyte] in Hb0, Hm.
  rewrite Z.add_0_l in Hm. rewrite Hm, <- Hb0. f_equal.
  destruct k as [|[|[|[|[|[|[|[|k]]]]]]]]; try lia; apply bv_eq; vm_compute; reflexivity.
- intros i Hi. destruct (C2 i ltac:(cbn; lia)) as (b0 & Hb0 & Hm). cbn [c_off c_val cbyte] in Hb0, Hm.
  rewrite Z.add_0_l in Hm. rewrite Hm, <- Hb0. f_equal. cbn [sv_denot]. unfold byte_of_word.
  rewrite Z_to_bv_unsigned. change (bv_wrap 64 0) with 0. rewrite Z.shiftr_0_l. reflexivity.
Qed.

Section l. Context {fx : FPState} {rc : RunCeil} {LS : lib_shape}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.

Theorem leaf_post : forall (E0 : env) L0 A0 regs0 mem0 md0 p n pl b E ss ms md L A gb k,
lib_pre_x (SH:=src0_sink_head) (SK:=src0_sink) B API LIB_STACK EMPTY L0 A0 regs0 mem0 md0 RA_LIB p n pl b ->
bv_unsigned (ew E0 0) = spZ regs0 ->
(forall r, In r L_SAVED -> sv_denot E0 (nth (Z.to_nat r) l_regs0 (SLit 0)) = getr regs0 (Z_to_bv 5 r)) ->
(forall a, hw4 a -> exists q, In q (ms_hw B) /\ fst q <= a < snd q) ->
leaf3 k gb ss = true -> Inv3 API E0 mem0 md0 L0 A0 E ss ms md L A gb k -> res_ok A (lib_delta n b) ->
ms = @mkst (fp_of ms) (ms_regs ms) (Z_to_bv 64 RA_LIB) (ms_mem ms) (seg_rom zsegs) /\ frm_zero (@fp_csr (fp_of ms)) /\
lib_post_x (SH:=src0_sink_head) (SK:=src0_sink) B API LIB_STACK L0 A0 regs0 mem0 md0 p n b (LL 0 (m_fs md0) [])
  L A (ms_regs ms) (ms_mem ms) md.
Proof.
intros E0 L0 A0 regs0 mem0 md0 p n pl b E ss ms md L A gb k HP Hsp Hreg0 HW4 Hlf
  (((HS & HSA & HMR & HW & HB & HH) & Hid) & (HM0 & Hsp0 & Hk & HR & HMD & HEB & HGB & HPm & HBm & HSc & HWR)) Hres.
destruct HP as [HP [Hlen [HD [Hres0 [Hroom [HSink [Hfd [Hsorted Hsp47]]]]]]]].
destruct HP as [_ [_ [_ [_ [Hra [Hal [Hspc [HspHi [HWstack [Htp [HWerrno [Hptr [Hsize [Hlive Hro]]]]]]]]]]]]]].
unfold leaf3 in Hlf. apply andb_prop in Hlf as [Hlf Hsv]. apply andb_prop in Hlf as [Hlf Hrv]. apply andb_prop in Hlf as [Hpc Ha0].
apply Z.eqb_eq in Hpc. apply sv_eqb_eq in Ha0.
assert (Hrv' : ss_resv ss = None) by (destruct (ss_resv ss); [discriminate | reflexivity]).
split; [rewrite <- Hpc; exact (st_okF_mkst zsegs E ss ms HS Hrv')|].
split; [exact (st_okF_frm zsegs E ss ms HS)|].
pose proof (st_okF_regs_ok zsegs E ss ms HS) as Hregs.
assert (LS0 : forall a, lib_scratch B LIB_STACK regs0 a <-> (bv_unsigned (ew E0 0) - LIB_STACK <= a < bv_unsigned (ew E0 0)) \/ errno_r a)
  by (intros a; unfold lib_scratch, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.errno_r; rewrite Hsp; tauto).
unfold lib_post_x. cbn [ll_ret ll_fs ll_out].
split; [exact HMR|]. split; [exact HW|]. split; [exact HB|]. split; [exact Hid|].
split; [rewrite (Hregs 10%bv); change (sr_get (ss_regs ss) 10%bv) with (sr_get (ss_regs ss) 10); rewrite Ha0; reflexivity|].
split.
{ intros r Hr. assert (Hin : In r L_SAVED) by (unfold callee_saved in Hr; cbn; lia).
  rewrite (Hregs (Z_to_bv 5 r)). apply forallb_forall with (x := r) in Hsv; [| exact Hin]. apply sv_eqb_eq in Hsv.
  rewrite Hsv, (denot_saved E E0 r HR Hin). exact (Hreg0 r Hin). }
split.
{ destruct HMD as (vm & ->). exists vm, (m_fds md0), (m_statpins md0). split; [apply with_vmmaps_os_upd|]. reflexivity. }
split.
{ intros q sz Hin. exists q. exact (HEB q sz Hin). }
split.
{ intros a Ha Hn. apply HPm. left. split; [exact Ha|]. intros X. apply Hn. apply LS0. left. exact X. }
split.
{ intros a Himg Hst Hctx Herr Hhw. apply HPm. right. split; [exact Himg|]. split; [exact Hst|]. split; [exact Hctx|].
  split; [exact Herr|]. intros X. destruct (HW4 a X) as (q & Hq & Haq). exact (Hhw q Hq Haq). }
split.
{ intros q sz i Hin _ Hi. apply HBm. exists q, sz. split; [exact Hin | lia]. }
split.
{ intros a Ha. apply HSc. apply LS0. exact Ha. }
split; [reflexivity|]. split; [reflexivity|]. split; [exact Hsorted|].
split.
{ assert (Hs1 : sink_none (SH:=src0_sink_head) (SK:=src0_sink) B (ms_mem ms) md0).
  { eapply sink_none_frame; [| exact HSink]. intros a Ha.
    destruct (skl_env B a Ha) as (H1 & H2 & H3 & H4).
    apply HPm. right. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|].
    exact (env_not_hw4 a Ha eq_refl eq_refl). }
  destruct HMD as (vm & ->). destruct Hs1 as (X1 & X2 & X3). split; [exact X1|]. split; [exact X2|].
  rewrite with_vmmaps_fds. exact X3. }
split; [exact Hres|].
intros i Hi. destruct Hlive as [[-> _]|[_ (q & Hq & Hqa)]]; [lia|].
rewrite <- Hqa. apply HBm. exists q, n. split; [exact Hq | lia].
Qed.
End l.
Print Assumptions leaf_post.
Print Assumptions leaf_globals.

End NativeWorldImage.
