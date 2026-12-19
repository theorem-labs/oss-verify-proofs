(* zero12v-pipe3 SCRATCH (B155 link 3; PLAYBOOK rule 9): ported from runs/aura2-walks2-root/theories/Harness/NativeExecution/LeafSound.v by the installed
   retarget_decoder_next.py --add (tag Aura2=ZERO12V; literal decisions runs/zero12v-pipe3/port/a2-z12-decisions2.json) and
   runs/zero12v-pipe3/scripts/fix_names.py (AURA2 rule-table modules -> Codec.Rule.Z12Check / Z12Inst; a2_ -> z12_).  Run
   names 'zero12v-skel*', 'zero12v-walks*', 'zero12v-entry*' in the comments below are AURA2's runs (aura2-...), renamed by
   the tag pass; AURA2 job / certificate names in comments describe AURA2's data, not ZERO12V's. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2PmSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Sound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvCoal.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvMR.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPost.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPostS.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafWr.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmGlue.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteA.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteB.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation FNULL_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPost.FNULL_ok native_image_ctx) (only parsing).
Local Notation FREE_POST_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPost.FREE_POST_ok native_image_ctx) (only parsing).
Local Notation HW := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.HW native_image_ctx) (only parsing).
Local Notation Inv2 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Sound.Inv2 native_image_ctx) (only parsing).
Local Notation Inv_add_cond := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.Inv_add_cond native_image_ctx) (only parsing).
Local Notation Inv_coalesce := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.Inv_coalesce native_image_ctx) (only parsing).
Local Notation MR_RUN_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvMR.MR_RUN_ok native_image_ctx) (only parsing).
Local Notation PM_SOME_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPostS.PM_SOME_ok native_image_ctx) (only parsing).
Local Notation Rel := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.Rel native_image_ctx) (only parsing).
Local Notation bv_eqb_eq := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN3h.bv_eqb_eq native_image_ctx) (only parsing).
Local Notation drive3_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafDefs.drive3_ok native_image_ctx) (only parsing).
Local Notation free_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check native_image_ctx) (only parsing).
Local Notation free_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_hints native_image_ctx) (only parsing).
Local Notation free_hints_spec := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.free_hints_spec native_image_ctx) (only parsing).
Local Notation free_sitef := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafSite.free_sitef native_image_ctx) (only parsing).
Local Notation pm_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_check native_image_ctx) (only parsing).
Local Notation pm_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_hints native_image_ctx) (only parsing).
Local Notation pm_hints_spec := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.pm_hints_spec native_image_ctx) (only parsing).
Local Notation pm_site04f := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafSite.pm_site04f native_image_ctx) (only parsing).
Local Notation rel_coalesce := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.rel_coalesce native_image_ctx) (only parsing).
Local Notation rel_frame := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.rel_frame native_image_ctx) (only parsing).
Local Notation rel_free := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.rel_free native_image_ctx) (only parsing).
Local Notation rel_pm := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.rel_pm native_image_ctx) (only parsing).
Local Notation run_stops := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.run_stops native_image_ctx) (only parsing).
Local Notation run_stops_sound := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.run_stops_sound native_image_ctx) (only parsing).
Local Notation src0segs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0segs native_image_ctx) (only parsing).
Local Notation wr_checkb := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_checkb native_image_ctx) (only parsing).
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
(* Soundness of drive3_ok with the entry-to-current relation: Inv3 = Drv2Sound.Inv2 /\ LeafRel.Rel, carried through
   runs (run_stops_sound's frame_of), coalesces, branches, posix_memalign sites (LeafSite.pm_site04f), free sites
   (LeafSite.free_sitef) and free(NULL).  The proof is drive2_sound's, plus Rel. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX CallF.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import PmGlue PmPre AlPre PmSiteA PmSiteB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import AlgnB FoldBytes.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs DrvSound DrvPost DrvPostS DrvCoal DrvMR.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ResA ResB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Drv2PmSite Drv2Defs Drv2Sound LeafWr LeafSite LeafRel LeafDefs.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.

Section m. Context {fx : FPState} {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis PMR : forall fx' : FPState, @pm16_realizes fx' rc B MR PM_ENTRY REPL.
Hypothesis TABS : forall L A m md E, MR L A m md -> chunk_ok zsegs E m 0 (mkChunk TDEB (CImg TLEN)).
Variables (E0 : env) (mem0 : word -> option byte) (md0 : Model) (L0 : layout) (A0 : astate).

Definition Inv3 E ss ms md L A gb k : Prop :=
  Inv2 API E ss ms md L A gb k /\ Rel API E0 mem0 md0 L0 A0 E (ss_mem ss) (ms_mem ms) md L A gb k.

Variable Fin : astate -> Prop.
Variable T : TSet.
Variable rp : Z.
Variable leaf_chk : nat -> list (nat * Z) -> sstate -> bool.
Hypothesis LEAF3 : forall k gb ss E ms md L A, leaf_chk k gb ss = true -> Inv3 E ss ms md L A gb k -> Fin A ->
  realizes zsegs (mkCfg ms md) T.

Lemma node_run3 : forall E ss ms md L A gb k s1 st,
Inv3 E ss ms md L A gb k -> wr_checkb (ss_facts ss) DKEEP gb (ss_mem ss) = true ->
anch_eqb (ss_facts ss) (ss_facts s1) = true -> run_stops FUEL (STOPS3 rp) ss = (s1, st) -> st <> RS_ecall ->
(forall ms1, Inv3 E s1 ms1 md L A gb k -> realizes zsegs (mkCfg ms1 md) T) -> realizes zsegs (mkCfg ms md) T.
Proof.
intros E ss ms md L A gb k s1 st (((HS & HSA & HMR & HW & HB & HH) & Hid) & HRel) Hwr Han Hrun Hne HK.
destruct (run_stops_sound FUEL (STOPS3 rp) E ss s1 st ms HS Hrun) as (ms1 & Hms & HS1 & Hsk & Hfr).
assert (HS1' : st_okF zsegs E s1 ms1) by (destruct st; [exact HS1 | exfalso; apply Hne; reflexivity | exact HS1]).
destruct (mr_model B MR LAWS _ _ _ _ HMR) as (Hh & Hlz & _).
apply (rz_msteps zsegs ms ms1 md T Hh Hlz Hms). apply HK.
split; [split; [| exact Hid]|].
- split; [exact HS1'|]. split; [exact (anch_eqb_sound E _ _ Han HSA)|].
  split; [| exact (conj HW (conj HB HH))].
  destruct HS as (_ & _ & _ & _ & _ & _ & _ & _ & HG). destruct HS1' as (_ & _ & _ & _ & _ & _ & _ & HM1 & _).
  exact (MR_RUN_ok MR LAWS AX E (ss_facts ss) gb k L A (ms_mem ms) (ms_mem ms1) md (ss_mem ss) (ss_mem s1) HH HMR HG HSA Hwr Hfr Hsk HM1).
- destruct HS1' as (_ & _ & _ & _ & _ & _ & _ & HM1 & _).
  exact (rel_frame API AX E0 mem0 md0 L0 A0 E (ss_mem ss) (ss_mem s1) (ms_mem ms) (ms_mem ms1) md L A gb k HRel Hfr Hsk HM1).
Qed.

Theorem drive3_sound : forall c ss0 k gb E ms md L A j,
drive3_ok rp leaf_chk c ss0 k gb = true -> Inv3 E ss0 ms md L A gb k ->
(cert2_allocs c <= j)%nat -> RI2 Fin j A ->
realizes zsegs (mkCfg ms md) T.
Proof.
induction c as [| t IHt f IHf | cs IHs | c' IH | c' IH];
intros ss0 k gb E ms md L A j Hd HI0 Hm HR; cbn [OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafDefs.drive3_ok cert2_allocs] in Hd, Hm;
assert (HI : Inv3 E (coalesce_ss ss0) ms md L A gb k) by
  (destruct HI0 as ((HI0 & Hid) & HRel); split; [split; [| exact Hid] |];
   [exact (Inv_coalesce API (fun E m rs H => mem_ok_coalesce zsegs E m rs H) E ss0 ms md L A gb k HI0)
   | exact (rel_coalesce API E0 mem0 md0 L0 A0 E (ss_mem ss0) (ms_mem ms) md L A gb k HRel)]);
revert Hd; destruct (run_stops FUEL (STOPS3 rp) (coalesce_ss ss0)) as [s1 st] eqn:Hrun; intros Hd;
apply andb_prop in Hd as [Hd Hc]; apply andb_prop in Hd as [Hwr Han];
(destruct st as [| |why]; [| cbv beta iota in Hc; discriminate Hc | destruct why]); try (cbv beta iota in Hc; discriminate Hc).
- (* leaf *)
apply (node_run3 E _ ms md L A gb k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 HI1. apply (LEAF3 k gb s1 E ms1 md L A Hc HI1).
exact (HR [] ltac:(intros n [])  ltac:(cbn; lia)).
- (* branch *)
apply andb_prop in Hc as [Ht Hf].
apply (node_run3 E _ ms md L A gb k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 ((HI1 & Hid) & HRel). pose proof HI1 as (HS1 & _).
apply (st_okF_branch zsegs E s1 ms1 _ c a b HS1); intros _ HSc.
+ apply (IHt _ k gb E ms1 md L A j Ht (conj (conj (Inv_add_cond API E s1 ms1 md L A gb k _ HI1 HSc) Hid) HRel)); [lia | exact HR].
+ apply (IHf _ k gb E ms1 md L A j Hf (conj (conj (Inv_add_cond API E s1 ms1 md L A gb k _ HI1 HSc) Hid) HRel)); [lia | exact HR].
- (* posix_memalign: the block *)
destruct (pm_hints s1 k) as [pi|] eqn:Hpi; [|discriminate Hc].
apply andb_prop in Hc as [Hc Hs]. apply andb_prop in Hc as [Hpc HN]. apply Z.leb_le in HN.
destruct j as [|j]; [lia|].
apply (node_run3 E _ ms md L A gb k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 HI1. pose proof HI1 as (((HS1 & HSA1 & HMR1 & HW & HB & HH) & Hid) & HRel).
destruct (pm_hints_spec s1 k pi Hpi) as (H12 & Hst0 & Hst2).
pose proof Hpc as Hpc'. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_check in Hpc'. repeat rewrite andb_true_iff in Hpc'.
destruct Hpc' as (((((((Hck & Hat) & Hn0) & Hn1) & Hz) & Hfr) & HK) & Hsep).
apply Z.ltb_lt in Hn0. apply Z.ltb_lt in Hn1.
assert (HRm : side_ok A [AMalloc (pi_n pi)] Fin)
  by (apply HR; [apply sizes_le_mal; [lia | intros x []] | cbn; lia]).
destruct HRm as (Hok & _ & _ & _ & _ & _).
pose proof (st_okF_to_legacy zsegs E s1 ms1 HS1) as HL1.
apply ((@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafSite.pm_site04f native_image_ctx) (fp_of ms1) rc B MR LAWS AX PM_ENTRY REPL (PMR (fp_of ms1)) E s1 ms1 md L A (pi_n pi) (pi_sp pi)
  (pi_slot pi) DKEEP gb k (pi_l0 pi) (pi_l1 pi) (pi_rs0 pi) (pi_rs2 pi) (pi_ra pi) T HL1 HSA1 Hck Hst0 Hst2 Hat
  HMR1 HW HB).
+ intros Hf. rewrite Hid in Hf. discriminate.
+ rewrite (st_okF_regs_ok zsegs E s1 ms1 HS1 12%bv). change (sr_get (ss_regs s1) 12%bv) with (sr_get (ss_regs s1) 12).
  rewrite H12. reflexivity.
+ exact (conj Hn0 Hn1).
+ intros i Hi. destruct HS1 as (_ & _ & _ & _ & _ & _ & _ & HM & _).
  pose proof (zero_check_sound src0segs E (ms_mem ms1) (ss_mem s1) (SLit REPL) 4 HM Hz i ltac:(lia)) as Hb.
  cbn [sv_denot] in Hb. rewrite u64_id in Hb by (unfold REPL; lia). exact Hb.
+ intros kb sz Hin. destruct HH as (HH1 & _). destruct (HH1 kb sz Hin) as (_ & _ & p & Hp & Ha). exists p. auto.
+ exact Hok.
+ intros q A' L' ms' md' g tr HS' HSA' HMR' HW' HB' Hvm Hpath Hkeep _ Hbk Ha0 Hnz Hsplit _ FA FS FL.
  assert (Hqin : In (q, pi_n pi) (user_blocks A'))
    by (destruct Hsplit as (b1 & b2 & Hb1 & _); rewrite Hb1; apply in_or_app; right; left; reflexivity).
  eapply (IHs _ _ _ _ ms' md' L' A' j Hs).
  * split; [split|].
    -- exact (PM_SOME_ok API AX TABS E s1 ms1 md L A gb k pi q A' L' ms' md' g (proj1 (proj1 HI1)) Hpi Hpc HS' HSA' HMR' HW' HB' Hkeep Ha0 Hnz Hsplit).
    -- exact (init_done_of_block A' _ HW' Hqin).
    -- exact (rel_pm API AX E0 mem0 md0 L0 A0 E s1 (ms_mem ms1) md L A gb k pi q A' L' (ms_mem ms') md' (ms_regs ms') g
         HRel HH Hpi Hpc HMR' HW' Hvm Hkeep Hbk Hsplit FA FS FL).
  * lia.
  * intros evs Hse Hne.
    destruct (HR (AMalloc (pi_n pi) :: evs) (sizes_le_mal RES_N (pi_n pi) evs ltac:(lia) Hse) ltac:(cbn; lia)) as (_ & _ & _ & _ & _ & Hnext).
    exact (Hnext tr (Some q) A' (cpath04_cpath _ _ _ Hpath) HW').
- (* free(p) *)
destruct (free_hints s1 k) as [fi|] eqn:Hfi; [|discriminate Hc].
apply andb_prop in Hc as [Hfc Hc].
apply (node_run3 E _ ms md L A gb k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 HI1. pose proof HI1 as (((HS1 & HSA1 & HMR1 & HW & HB & HH) & Hid) & HRel).
destruct (free_hints_spec s1 k fi Hfi) as (Hfold & Hst2).
pose proof Hfc as Hfc'. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check in Hfc'.
apply andb_prop in Hfc' as [Hfc' _]. apply andb_prop in Hfc' as [Hfc' _]. apply andb_prop in Hfc' as [Hbs Hck].
destruct (blk_size gb (fi_kb fi)) as [n|] eqn:Hbsz; [|discriminate Hbs].
pose proof HH as HH0. destruct HH as (HH1 & HND & HDA).
destruct (HH1 (fi_kb fi) n (blk_size_In _ _ _ Hbsz)) as (_ & _ & p & Hp & Hpa).
pose proof (st_okF_to_legacy zsegs E s1 ms1 HS1) as HL1.
apply ((@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafSite.free_sitef native_image_ctx) (fp_of ms1) rc B API AX E s1 ms1 md L A p n (fi_sp fi) DKEEP (drop_gb (fi_kb fi) gb) k (fi_l1 fi)
  (fi_rs2 fi) (fi_ra fi) T HL1 HSA1 Hck Hst2 HMR1 HW HB Hid Hp).
+ rewrite (st_okF_regs_ok zsegs E s1 ms1 HS1 10%bv).
  destruct HS1 as (_ & _ & _ & _ & _ & _ & _ & _ & HG).
  rewrite <- (fold_bytes_sound E (ss_facts s1) _ HG). change (sr_get (ss_regs s1) 10%bv) with (sr_get (ss_regs s1) 10).
  rewrite Hfold, denot_off0, Hpa. symmetry. apply lit_of_unsigned.
+ intros kb' sz Hin. unfold drop_gb in Hin. apply filter_In in Hin as [Hin Hne]. cbn [fst] in Hne.
  apply negb_true_iff in Hne. apply Nat.eqb_neq in Hne.
  destruct (HH1 kb' sz Hin) as (_ & _ & q & Hq & Hqa). exists q. split; [exact Hq|]. split; [exact Hqa|].
  intros ->. apply (HDA kb' sz (fi_kb fi) n Hin (blk_size_In _ _ _ Hbsz) Hne). rewrite <- Hqa, <- Hpa. reflexivity.
+ intros A' L' ms' md' g tr HS' HSA' HMR' HW' HB' Hvm Hpath Hsplit Hkeep _ Hbk FA FS.
  eapply (IH _ _ _ _ ms' md' L' A' j Hc).
  * split; [split|].
    -- exact (FREE_POST_ok API TABS E s1 ms1 md L A gb k fi p n A' L' ms' md' g (proj1 (proj1 HI1)) Hfi Hfc Hbsz Hp Hpa HS' HSA' HMR' HW' HB' Hsplit Hkeep).
    -- exact (free_keeps_init_done (Some p) A tr tt A' Hid (cpath_yields _ _ _ Hpath)).
    -- exact (rel_free API E0 mem0 md0 L0 A0 E s1 (ms_mem ms1) md L A gb k fi p n A' L' (ms_mem ms') md' (ms_regs ms') g
         HRel HH0 HMR1 Hfi Hfc Hbsz Hp Hpa Hvm Hsplit Hkeep Hbk FA FS).
  * lia.
  * intros evs Hse Hne.
    destruct (HR (AFree p :: evs) (sizes_le_free RES_N p evs Hse) ltac:(cbn; lia) n Hp) as (_ & _ & _ & _ & Hnext).
    exact (Hnext tr tt A' Hpath HW').
- (* free(NULL) *)
apply andb_prop in Hc as [Hfn Hc].
apply (node_run3 E _ ms md L A gb k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 ((HI1 & Hid) & HRel). pose proof HI1 as (HS1 & HSA1 & HMR1 & HW & HB & HH).
pose proof Hfn as Hfn'. unfold fnull_check in Hfn'.
destruct (lit_of (sr_get (ss_regs s1) 1)) as [ra|] eqn:Hra; [|rewrite andb_false_r in Hfn'; discriminate].
assert (Hra' : sr_get (ss_regs s1) 1 = SLit ra) by (destruct (sr_get (ss_regs s1) 1); try discriminate; injection Hra as ->; reflexivity).
apply andb_prop in Hfn' as [Hfn' Hj]. apply andb_prop in Hj as [Hj Hra2]. apply andb_prop in Hj as [Hj Hra1].
apply andb_prop in Hfn' as [Hfn' Hrv]. apply andb_prop in Hfn' as [Hpc Ha0].
apply Z.eqb_eq in Hpc. apply sv_eqb_eq in Ha0.
destruct (mr_model B MR LAWS _ _ _ _ HMR1) as (Hh & Hlz & _).
pose proof (st_okF_to_legacy zsegs E s1 ms1 HS1) as HL1.
assert (G10 : getr (ms_regs ms1) 10%bv = Z_to_bv 64 0).
{ rewrite (st_okF_regs_ok zsegs E s1 ms1 HS1 10%bv).
  destruct HS1 as (_ & _ & _ & _ & _ & _ & _ & _ & HG).
  rewrite <- (fold_bytes_sound E (ss_facts s1) _ HG). change (sr_get (ss_regs s1) 10%bv) with (sr_get (ss_regs s1) 10).
  rewrite Ha0. reflexivity. }
assert (G1 : getr (ms_regs ms1) 1%bv = Z_to_bv 64 ra).
{ rewrite (st_okF_regs_ok zsegs E s1 ms1 HS1 1%bv). change (sr_get (ss_regs s1) 1%bv) with (sr_get (ss_regs s1) 1).
  rewrite Hra'. reflexivity. }
assert (Gr : Hoare.ret_ok (Z_to_bv 64 ra)) by (unfold Hoare.ret_ok; apply bv_eqb_eq; exact Hj).
apply (SR_realizes zsegs _ _ _ (@jfree_null (fp_of ms1) B (@aa_free_null _ _ API (fp_of ms1)) E s1 ms1 md (Z_to_bv 64 ra) HL1
  ltac:(rewrite Hpc; reflexivity) ltac:(destruct (ss_resv s1); [discriminate | reflexivity]) Hh Hlz G10 G1 Gr)).
intros c ->. apply (IH _ k gb E _ md L A j Hc); [| exact Hm | exact HR].
split; [exact (conj (FNULL_ok API E s1 ms1 md L A gb k ra HI1 Hfn Hra') Hid)|].
unfold fnull_state. rewrite Hra. exact HRel.
Qed.
End m.
Print Assumptions drive3_sound.

End NativeWorldImage.
