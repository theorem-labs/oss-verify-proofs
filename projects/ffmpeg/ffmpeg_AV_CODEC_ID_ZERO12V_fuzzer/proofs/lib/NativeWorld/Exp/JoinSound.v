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
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.JoinDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmGlue.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteA.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteB.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1a.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1b.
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
Local Notation drive3_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.JoinDefs.drive3_ok native_image_ctx) (only parsing).
Local Notation free_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check native_image_ctx) (only parsing).
Local Notation free_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_hints native_image_ctx) (only parsing).
Local Notation free_hints_spec := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.free_hints_spec native_image_ctx) (only parsing).
Local Notation free_site_hw := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1b.free_site_hw native_image_ctx) (only parsing).
Local Notation pm_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_check native_image_ctx) (only parsing).
Local Notation pm_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_hints native_image_ctx) (only parsing).
Local Notation pm_hints_spec := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.pm_hints_spec native_image_ctx) (only parsing).
Local Notation pm_site04 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2PmSite.pm_site04 native_image_ctx) (only parsing).
Local Notation run_stops := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.run_stops native_image_ctx) (only parsing).
Local Notation run_stops_sound := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.run_stops_sound native_image_ctx) (only parsing).
Local Notation src0segs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0segs native_image_ctx) (only parsing).
Local Notation wr_checkb := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_checkb native_image_ctx) (only parsing).
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
(* Soundness of drive3_ok: Drv2Sound.drive2_sound with joins.  The induction carries a continuation for the
   innermost join target: from any state J covers (Inv2 under any env, with the target's k and gb, and room for g
   more allocations), the machine realizes T.  A goto transfers Inv2 to J under renv E s (Inv2_goto); a join proves
   the continuation from its rest and passes it to its sub-certificate. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL1a YL1b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX CallF.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import PmGlue PmPre AlPre PmSiteA PmSiteB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import AlgnB FoldBytes.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs DrvSound DrvPost DrvPostS DrvCoal DrvMR.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ResA ResB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Drv2PmSite Drv2Defs Drv2Sound.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LoopCov JoinCov.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import JoinDefs.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.

Lemma anch_sub_sound {rc : RunCeil} : forall E E' G G',
  stack_anchored E G -> anch_sub (anchored_atoms G') (anchored_atoms G) = true ->
  (forall n, In n (map fst (anchored_atoms G')) -> ew E' n = ew E n) -> stack_anchored E' G'.
Proof.
intros E E' G G' HA Hs Hfix. unfold stack_anchored in *. rewrite Forall_forall in *.
unfold anch_sub in Hs. rewrite forallb_forall in Hs.
intros [n lo] Hin. cbn [fst snd]. rewrite (Hfix n (in_map fst _ _ Hin)).
destruct (proj1 (existsb_exists _ _) (Hs _ Hin)) as ([n' lo'] & Hin' & Hb).
cbn [fst snd] in Hb. apply andb_prop in Hb as [H1 H2]. apply Nat.eqb_eq in H1. apply Z.leb_le in H2. subst n'.
pose proof (HA _ Hin') as H. cbn [fst snd] in H. lia.
Qed.

Lemma HeapInv_fix : forall E E' L A gb k, HeapInv E L A gb k ->
  (forall n, In n (map fst gb) -> ew E' n = ew E n) -> HeapInv E' L A gb k.
Proof.
intros E E' L A gb k (H1 & H2 & H3) Hfix. split; [|split; [exact H2|]].
- intros a s Hin. destruct (H1 a s Hin) as (Ha & Hs & p & Hp & Hpa). split; [exact Ha|]. split; [exact Hs|].
  exists p. split; [exact Hp|]. rewrite (Hfix a (in_map fst _ _ Hin)). exact Hpa.
- intros a1 s1 a2 s2 Hi1 Hi2 Hne.
  rewrite (Hfix a1 (in_map fst _ _ Hi1)), (Hfix a2 (in_map fst _ _ Hi2)). exact (H3 a1 s1 a2 s2 Hi1 Hi2 Hne).
Qed.

Section m. Context {fx : FPState} {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis PMR : forall fx' : FPState, @pm16_realizes fx' rc B MR PM_ENTRY REPL.
Hypothesis TABS : forall L A m md E, MR L A m md -> chunk_ok zsegs E m 0 (mkChunk TDEB (CImg TLEN)).

Variable Fin : astate -> Prop.
Variable T : TSet.
Variable leaf_chk : nat -> list (nat * Z) -> sstate -> bool.
Variable xs : list Z.
Hypothesis LEAF2 : forall k gb ss E ms md L A, leaf_chk k gb ss = true -> Inv2 API E ss ms md L A gb k -> Fin A ->
  realizes zsegs (mkCfg ms md) T.

(* the invariant moves to the join state: it depends on E only through st_okF, the anchored atoms and the ghost heap
   atoms, and the renaming keeps the last two *)
Lemma Inv2_goto : forall s J L E ms md Ly A gb k, goto_ok s J L gb = true -> Inv2 API E L ms md Ly A gb k ->
  Inv2 API (renv E s) J ms md Ly A gb k.
Proof.
intros s J L E ms md Ly A gb k Hg ((HS & HSA & HMR & HW & HB & HH) & Hid).
unfold goto_ok in Hg. apply andb_prop in Hg as [Hc Ha].
destruct (ss_covers3_sound zsegs _ s J L E ms Hc HS) as (HS' & Hfix & _).
split; [| exact Hid]. split; [exact HS'|]. split.
- apply (anch_sub_sound E _ (ss_facts L) _ HSA Ha). intros n Hn. apply Hfix. apply in_or_app. right. exact Hn.
- split; [exact HMR|]. split; [exact HW|]. split; [exact HB|].
  apply (HeapInv_fix E _ Ly A gb k HH). intros n Hn. apply Hfix. apply in_or_app. left. exact Hn.
Qed.

Lemma RI2_mono : forall j j' A, (j' <= j)%nat -> RI2 Fin j A -> RI2 Fin j' A.
Proof. intros j j' A Hle H evs Hs Hn. apply H; [exact Hs | lia]. Qed.

Definition jcont (jo : option jtarget) (g : nat) : Prop :=
match jo with
| Some (J, kJ, gbJ) => forall E ms md L A, Inv2 API E J ms md L A gbJ kJ -> RI2 Fin g A -> realizes zsegs (mkCfg ms md) T
| None => True
end.

Lemma node_run3 : forall stops E ss ms md L A gb k s1 st,
Inv2 API E ss ms md L A gb k -> wr_checkb (ss_facts ss) DKEEP gb (ss_mem ss) = true ->
anch_eqb (ss_facts ss) (ss_facts s1) = true -> run_stops FUEL stops ss = (s1, st) -> st <> RS_ecall ->
(forall ms1, Inv2 API E s1 ms1 md L A gb k -> realizes zsegs (mkCfg ms1 md) T) -> realizes zsegs (mkCfg ms md) T.
Proof.
intros stops E ss ms md L A gb k s1 st ((HS & HSA & HMR & HW & HB & HH) & Hid) Hwr Han Hrun Hne HK.
destruct (run_stops_sound FUEL stops E ss s1 st ms HS Hrun) as (ms1 & Hms & HS1 & Hsk & Hfr).
assert (HS1' : st_okF zsegs E s1 ms1) by (destruct st; [exact HS1 | exfalso; apply Hne; reflexivity | exact HS1]).
destruct (mr_model B MR LAWS _ _ _ _ HMR) as (Hh & Hlz & _).
apply (rz_msteps zsegs ms ms1 md T Hh Hlz Hms). apply HK.
split; [| exact Hid]. split; [exact HS1'|]. split; [exact (anch_eqb_sound E _ _ Han HSA)|].
split; [| exact (conj HW (conj HB HH))].
destruct HS as (_ & _ & _ & _ & _ & _ & _ & _ & HG). destruct HS1' as (_ & _ & _ & _ & _ & _ & _ & HM1 & _).
exact (MR_RUN_ok MR LAWS AX E (ss_facts ss) gb k L A (ms_mem ms) (ms_mem ms1) md (ss_mem ss) (ss_mem s1) HH HMR HG HSA Hwr Hfr Hsk HM1).
Qed.

Theorem drive3_sound : forall c jo g ss0 k gb E ms md L A j,
drive3_ok leaf_chk xs jo c ss0 k gb = true -> Inv2 API E ss0 ms md L A gb k ->
(cert3_allocs g c <= j)%nat -> RI2 Fin j A -> jcont jo g ->
realizes zsegs (mkCfg ms md) T.
Proof.
induction c as [| t IHt f IHf | cs IHs | c' IH | c' IH | J kJ gbJ sub IHsub rest IHrest | s];
intros jo g ss0 k gb E ms md L A j Hd HI0 Hm HR HJ.
(* the join: rest once from J, then sub with J as the target *)
6:{ cbn [OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.JoinDefs.drive3_ok cert3_allocs] in Hd, Hm. apply andb_prop in Hd as [Hr Hs].
  apply (IHsub (Some (J, kJ, gbJ)) (cert3_allocs g rest) ss0 k gb E ms md L A j Hs HI0 Hm HR).
  cbn [jcont]. intros E' ms' md' L' A' HI' HR'.
  exact (IHrest jo g J kJ gbJ E' ms' md' L' A' (cert3_allocs g rest) Hr HI' (le_n _) HR' HJ). }
all: cbn [OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.JoinDefs.drive3_ok cert3_allocs] in Hd, Hm;
assert (HI : Inv2 API E (coalesce_ss ss0) ms md L A gb k) by
  (destruct HI0 as (HI0 & Hid); split; [| exact Hid];
   exact (Inv_coalesce API (fun E m rs H => mem_ok_coalesce zsegs E m rs H) E ss0 ms md L A gb k HI0));
revert Hd; destruct (run_stops FUEL (STOPS2 ++ xs ++ jstop jo) (coalesce_ss ss0)) as [s1 st] eqn:Hrun; intros Hd;
apply andb_prop in Hd as [Hd Hc]; apply andb_prop in Hd as [Hwr Han];
(destruct st as [| |why]; [| cbv beta iota in Hc; discriminate Hc | destruct why]); try (cbv beta iota in Hc; discriminate Hc).
- (* leaf *)
apply (node_run3 _ E _ ms md L A gb k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 HI1. apply (LEAF2 k gb s1 E ms1 md L A Hc HI1).
exact (HR [] ltac:(intros n [])  ltac:(cbn; lia)).
- (* branch *)
apply andb_prop in Hc as [Ht Hf].
apply (node_run3 _ E _ ms md L A gb k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 (HI1 & Hid). pose proof HI1 as (HS1 & _).
apply (st_okF_branch zsegs E s1 ms1 _ c a b HS1); intros _ HSc.
+ apply (IHt jo g _ k gb E ms1 md L A j Ht (conj (Inv_add_cond API E s1 ms1 md L A gb k _ HI1 HSc) Hid)); [lia | exact HR | exact HJ].
+ apply (IHf jo g _ k gb E ms1 md L A j Hf (conj (Inv_add_cond API E s1 ms1 md L A gb k _ HI1 HSc) Hid)); [lia | exact HR | exact HJ].
- (* posix_memalign: the block *)
destruct (pm_hints s1 k) as [pi|] eqn:Hpi; [|discriminate Hc].
apply andb_prop in Hc as [Hc Hs]. apply andb_prop in Hc as [Hpc HN]. apply Z.leb_le in HN.
destruct j as [|j]; [lia|].
apply (node_run3 _ E _ ms md L A gb k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 HI1. pose proof HI1 as ((HS1 & HSA1 & HMR1 & HW & HB & HH) & Hid).
destruct (pm_hints_spec s1 k pi Hpi) as (H12 & Hst0 & Hst2).
pose proof Hpc as Hpc'. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_check in Hpc'. repeat rewrite andb_true_iff in Hpc'.
destruct Hpc' as (((((((Hck & Hat) & Hn0) & Hn1) & Hz) & Hfr) & HK) & Hsep).
apply Z.ltb_lt in Hn0. apply Z.ltb_lt in Hn1.
assert (HRm : side_ok A [AMalloc (pi_n pi)] Fin)
  by (apply HR; [apply sizes_le_mal; [lia | intros x []] | cbn; lia]).
destruct HRm as (Hok & _ & _ & _ & _ & _).
pose proof (st_okF_to_legacy zsegs E s1 ms1 HS1) as HL1.
apply ((@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2PmSite.pm_site04 native_image_ctx) (fp_of ms1) rc B MR LAWS AX PM_ENTRY REPL (PMR (fp_of ms1)) E s1 ms1 md L A (pi_n pi) (pi_sp pi)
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
+ intros q A' L' ms' md' gg tr HS' HSA' HMR' HW' HB' _ Hpath Hkeep _ _ Ha0 Hnz Hsplit _.
  assert (Hqin : In (q, pi_n pi) (user_blocks A'))
    by (destruct Hsplit as (b1 & b2 & Hb1 & _); rewrite Hb1; apply in_or_app; right; left; reflexivity).
  eapply (IHs jo g _ _ _ _ ms' md' L' A' j Hs).
  * split; [exact (PM_SOME_ok API AX TABS E s1 ms1 md L A gb k pi q A' L' ms' md' gg (proj1 HI1) Hpi Hpc HS' HSA' HMR' HW' HB' Hkeep Ha0 Hnz Hsplit)|].
    exact (init_done_of_block A' _ HW' Hqin).
  * lia.
  * intros evs Hse Hne.
    destruct (HR (AMalloc (pi_n pi) :: evs) (sizes_le_mal RES_N (pi_n pi) evs ltac:(lia) Hse) ltac:(cbn; lia)) as (_ & _ & _ & _ & _ & Hnext).
    exact (Hnext tr (Some q) A' (cpath04_cpath _ _ _ Hpath) HW').
  * exact HJ.
- (* free(p) *)
destruct (free_hints s1 k) as [fi|] eqn:Hfi; [|discriminate Hc].
apply andb_prop in Hc as [Hfc Hc].
apply (node_run3 _ E _ ms md L A gb k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 HI1. pose proof HI1 as ((HS1 & HSA1 & HMR1 & HW & HB & HH) & Hid).
destruct (free_hints_spec s1 k fi Hfi) as (Hfold & Hst2).
pose proof Hfc as Hfc'. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check in Hfc'.
apply andb_prop in Hfc' as [Hfc' _]. apply andb_prop in Hfc' as [Hfc' _]. apply andb_prop in Hfc' as [Hbs Hck].
destruct (blk_size gb (fi_kb fi)) as [n|] eqn:Hbsz; [|discriminate Hbs].
destruct HH as (HH1 & HND & HDA).
destruct (HH1 (fi_kb fi) n (blk_size_In _ _ _ Hbsz)) as (_ & _ & p & Hp & Hpa).
pose proof (st_okF_to_legacy zsegs E s1 ms1 HS1) as HL1.
apply ((@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1b.free_site_hw native_image_ctx) (fp_of ms1) rc B API AX E s1 ms1 md L A p n (fi_sp fi) DKEEP (drop_gb (fi_kb fi) gb) k (fi_l1 fi)
  (fi_rs2 fi) (fi_ra fi) T HL1 HSA1 Hck Hst2 HMR1 HW HB Hid Hp).
+ rewrite (st_okF_regs_ok zsegs E s1 ms1 HS1 10%bv).
  destruct HS1 as (_ & _ & _ & _ & _ & _ & _ & _ & HG).
  rewrite <- (fold_bytes_sound E (ss_facts s1) _ HG). change (sr_get (ss_regs s1) 10%bv) with (sr_get (ss_regs s1) 10).
  rewrite Hfold, denot_off0, Hpa. symmetry. apply lit_of_unsigned.
+ intros kb' sz Hin. unfold drop_gb in Hin. apply filter_In in Hin as [Hin Hne]. cbn [fst] in Hne.
  apply negb_true_iff in Hne. apply Nat.eqb_neq in Hne.
  destruct (HH1 kb' sz Hin) as (_ & _ & q & Hq & Hqa). exists q. split; [exact Hq|]. split; [exact Hqa|].
  intros ->. apply (HDA kb' sz (fi_kb fi) n Hin (blk_size_In _ _ _ Hbsz) Hne). rewrite <- Hqa, <- Hpa. reflexivity.
+ intros A' L' ms' md' gg tr HS' HSA' HMR' HW' HB' _ Hpath Hsplit Hkeep _ _.
  eapply (IH jo g _ _ _ _ ms' md' L' A' j Hc).
  * split; [exact (FREE_POST_ok API TABS E s1 ms1 md L A gb k fi p n A' L' ms' md' gg (proj1 HI1) Hfi Hfc Hbsz Hp Hpa HS' HSA' HMR' HW' HB' Hsplit Hkeep)|].
    exact (free_keeps_init_done (Some p) A tr tt A' Hid (cpath_yields _ _ _ Hpath)).
  * lia.
  * intros evs Hse Hne.
    destruct (HR (AFree p :: evs) (sizes_le_free RES_N p evs Hse) ltac:(cbn; lia) n Hp) as (_ & _ & _ & _ & Hnext).
    exact (Hnext tr tt A' Hpath HW').
  * exact HJ.
- (* free(NULL) *)
apply andb_prop in Hc as [Hfn Hc].
apply (node_run3 _ E _ ms md L A gb k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 (HI1 & Hid). pose proof HI1 as (HS1 & HSA1 & HMR1 & HW & HB & HH).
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
intros cc ->. apply (IH jo g _ k gb E _ md L A j Hc (conj (FNULL_ok API E s1 ms1 md L A gb k ra HI1 Hfn Hra') Hid) Hm HR HJ).
- (* goto: J covers the state; continue with the join's continuation *)
destruct jo as [[[J kJ] gbJ]|]; [|discriminate Hc].
apply andb_prop in Hc as [Hc Hg]. apply andb_prop in Hc as [Hk Hgb].
apply Nat.eqb_eq in Hk. apply nzl_eqb_eq in Hgb. subst kJ gbJ.
apply (node_run3 _ E _ ms md L A gb k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 HI1. cbn [jcont] in HJ.
exact (HJ _ ms1 md L A (Inv2_goto s J s1 E ms1 md L A gb k Hg HI1) (RI2_mono j g A Hm HR)).
Qed.
End m.

(* at the harness entry: no join target, ResB's side conditions *)
Corollary drive3_anull {fx : FPState} {rc : RunCeil} : forall (API : AllocAPI B),
AllocExtra B (aa_MR API) -> (forall fx' : FPState, @pm16_realizes fx' rc B (aa_MR API) PM_ENTRY REPL) ->
(forall L A m md E, aa_MR API L A m md -> chunk_ok zsegs E m 0 (mkChunk TDEB (CImg TLEN))) ->
forall n b (T : TSet) leaf_chk xs,
(forall k gb ss E ms md L A, leaf_chk k gb ss = true -> Inv2 API E ss ms md L A gb k ->
   res_ok A (@lib_delta anull_shape n b) -> realizes zsegs (mkCfg ms md) T) ->
forall c ss k gb E ms md L A,
drive3_ok leaf_chk xs None c ss k gb = true -> Inv2 API E ss ms md L A gb k -> (cert3_allocs 0 c <= 5)%nat ->
@lib_room anull_shape b n -> res_ok A b ->
realizes zsegs (mkCfg ms md) T.
Proof.
intros API AX PMR TABS n b T leaf_chk xs LEAF2 c ss k gb E ms md L A Hd HI Hc HRm HRo.
apply (drive3_sound API AX PMR TABS _ T leaf_chk xs LEAF2 c None 0 ss k gb E ms md L A 5 Hd HI Hc); [| exact I].
intros evs Hs Hn. destruct HI as ((_ & _ & _ & HW & _) & _).
exact (anull_side_ok n b evs A HRm HW HRo Hs Hn).
Qed.
Print Assumptions drive3_sound.
Print Assumptions drive3_anull.

End NativeWorldImage.
