From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPost.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmGlue.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteA.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteB.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation HW := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.HW native_image_ctx) (only parsing).
Local Notation Inv := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.Inv native_image_ctx) (only parsing).
Local Notation pm_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_check native_image_ctx) (only parsing).
Local Notation pm_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_hints native_image_ctx) (only parsing).
Local Notation pm_hints_tabs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPost.pm_hints_tabs native_image_ctx) (only parsing).
Local Notation post_F := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPost.post_F native_image_ctx) (only parsing).
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
(* The Some branch of a posix_memalign site: DrvSound's PM_SOME. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX CallF.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import PmGlue PmPre AlPre PmSiteA PmSiteB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import AlgnB FoldBytes.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs DrvSound DrvPost.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.

Lemma pairwise_mid {T} (R : T -> T -> Prop) : forall l1 x l2 y,
  pairwise R (l1 ++ x :: l2) -> In y (l1 ++ l2) -> R x y \/ R y x.
Proof.
induction l1 as [|a l1 IH]; intros x l2 y H Hy; cbn in H, Hy.
- destruct H as [H _]. left. apply H. exact Hy.
- destruct H as [Ha Ht]. destruct Hy as [<-|Hy].
  + right. apply Ha. apply in_or_app. right. left. reflexivity.
  + exact (IH x l2 y Ht Hy).
Qed.

Lemma abs_region_index_S : forall rs a i, abs_region_index rs a (S i) = option_map S (abs_region_index rs a i).
Proof.
induction rs as [|r rs IH]; intros a i; cbn; [reflexivity|].
destruct (r_base r); [apply IH|]. destruct (in_range (r_lo r) (r_hi r) a); [reflexivity | apply IH].
Qed.
Lemma add_tabs_cons : forall r rs rt, r_base r <> None -> add_tabs rs = Some rt -> add_tabs (r :: rs) = Some (r :: rt).
Proof.
intros r rs rt Hb H. unfold add_tabs in *. cbn [abs_region_index]. destruct (r_base r) as [b|]; [|congruence].
rewrite abs_region_index_S. destruct (abs_region_index rs TDEB 0) as [i|]; [|discriminate]. cbn [option_map add_chunk_at].
rewrite H. reflexivity.
Qed.

Section m. Context {fx : FPState} {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis TABS : forall L A m md E, MR L A m md -> chunk_ok zsegs E m 0 (mkChunk TDEB (CImg TLEN)).

Lemma blocks_mid_distinct : forall L A m md b1 b2 q n p s, MR L A m md ->
  user_blocks A = b1 ++ (q, n) :: b2 -> In (p, s) (b1 ++ b2) -> 0 < n -> 0 < s -> ptr_addr L p <> ptr_addr L q.
Proof.
intros L A m md b1 b2 q n p s HMR Hu Hin Hn Hs Heq.
pose proof (mr_blocks_disjoint B MR LAWS L A m md HMR) as HD. unfold blocks in HD. rewrite Hu, map_app in HD. cbn [map] in HD.
assert (Hy : In (ptr_addr L p, s) (map (fun b => (ptr_addr L (fst b), snd b)) b1 ++ map (fun b => (ptr_addr L (fst b), snd b)) b2)).
{ rewrite <- map_app. apply in_map_iff. exists (p, s). auto. }
destruct (pairwise_mid _ _ _ _ _ HD Hy) as [H|H]; unfold ranges_disjoint in H; cbn [fst snd] in H; lia.
Qed.

Lemma pm_env_agree : forall E k regs g v, env_agree k E (pm_env E k regs g v).
Proof.
intros E k regs g v. unfold pm_env. eapply env_agree_trans; [apply post_env_agree|].
eapply env_agree_le; [| apply env_agree_ewset]. lia.
Qed.

Theorem PM_SOME_ok : forall E s1 ms md L A gb k pi q A' L' ms' md' g,
  Inv API E s1 ms md L A gb k -> pm_hints s1 k = Some pi -> pm_check s1 pi k gb = true ->
  @st_ok zsegs (fp_of ms) (pm_env E k (ms_regs ms') g (ptr_addr L' q))
    (post_state s1 (pi_ra pi) k (slot_region (pi_slot pi) (k + 17) :: pi_rs2 pi)) ms' ->
  stack_anchored (pm_env E k (ms_regs ms') g (ptr_addr L' q)) (ss_facts s1) ->
  MR L' A' (ms_mem ms') md' -> WF A' -> bounded A' ->
  (forall p sz, In (p, sz) (user_blocks A) -> In (p, sz) (user_blocks A') /\ ptr_addr L' p = ptr_addr L p) ->
  getr (ms_regs ms') 10%bv = Z_to_bv 64 0 -> ptr_addr L' q <> 0 ->
  (exists b1 b2, user_blocks A' = b1 ++ (q, pi_n pi) :: b2 /\ user_blocks A = b1 ++ b2) ->
  Inv API (pm_env E k (ms_regs ms') g (ptr_addr L' q)) (pm_some_state s1 pi k) ms' md' L' A'
    (((k + 17)%nat, pi_n pi) :: gb) (k + KSTEP).
Proof.
intros E s1 ms md L A gb k pi q A' L' ms' md' g (HS & HSA & HMR & HW & HB & HH) Hpi Hpc HS' HSA' HMR' HW' HB' Hk Ha0 Hnz
  (b1 & b2 & Hb1 & Hb2).
set (E2 := pm_env E k (ms_regs ms') g (ptr_addr L' q)) in *.
pose proof Hpc as Hpc'. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_check in Hpc'. repeat rewrite andb_true_iff in Hpc'.
destruct Hpc' as (((((((Hck & Hat) & Hn0) & Hn1) & Hz) & Hfr) & HK) & Hsep).
apply Z.ltb_lt in Hn0. apply Z.ltb_lt in Hn1.
assert (HA2 : env_agree k E E2) by apply pm_env_agree.
assert (Hqin : In (q, pi_n pi) (user_blocks A')) by (rewrite Hb1; apply in_or_app; right; left; reflexivity).
destruct (mr_blocks B MR LAWS L' A' _ md' q (pi_n pi) 0 HMR' Hqin ltac:(lia)) as (_ & Hq1 & Hq2 & _).
pose proof (mr_blocks_aligned B MR LAWS L' A' _ md' q (pi_n pi) HMR' Hqin) as Hal.
pose proof YM05.alloc_ceiling_val as ACV.
assert (Hew : ew E2 (k + 17) = Z_to_bv 64 (ptr_addr L' q)) by (unfold E2, pm_env; apply ew_ewset_same).
assert (Hewu : bv_unsigned (ew E2 (k + 17)) = ptr_addr L' q) by (rewrite Hew; apply u64_id; lia).
(* the post state with the tables, then st_okF *)
destruct (pm_hints_tabs s1 k pi Hpi) as (_ & Ht2).
assert (Ht2' : add_tabs (slot_region (pi_slot pi) (k + 17) :: pi_rs2 pi) = Some (slot_region (pi_slot pi) (k + 17) :: pi_rt2 pi))
  by (apply add_tabs_cons; [discriminate | exact Ht2]).
pose proof (post_F API TABS E E2 s1 ms ms' _ k _ _ L' A' md' HS HA2 Hfr HS' Ht2' HMR') as HF.
(* a0 = 0 *)
assert (HF1 : st_okF zsegs E2 (add_cond (post_stateF s1 (pi_ra pi) k (slot_region (pi_slot pi) (k + 17) :: pi_rt2 pi)) (a0_zero k)) ms').
{ unfold a0_zero. apply st_okF_add_cond; [exact HF|].
  assert (E4 : sv_denot E2 (SOff (k + 4) 0) = getr (ms_regs ms') 10%bv).
  { rewrite denot_off0. unfold E2, pm_env. rewrite ew_ewset_other by lia. apply post_env_a0. }
  rewrite E4, Ha0. reflexivity. }
(* the block's atom fact *)
assert (Haf : afact_ok E2 (k + 17) blk_fact).
{ unfold afact_ok, blk_fact; cbn [af_lo af_hi af_al2]. rewrite Hewu. split; [lia|]. split; [|lia].
  change (2 ^ 4) with 16. exact Hal. }
assert (HF2 : st_okF zsegs E2 (pm_some_pre s1 pi k) ms').
{ destruct HF1 as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9). unfold pm_some_pre, add_atom.
  unfold st_okF; cbn [ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts].
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (facts_ok_add_atom E2 _ _ _ H9 Haf))))))))). }
assert (HSA2 : stack_anchored E2 (ss_facts (pm_some_pre s1 pi k))).
{ unfold stack_anchored, anchored_atoms, pm_some_pre, add_atom, add_cond, post_stateF in *. cbn [ss_facts f_atoms List.filter] in *.
  replace (CEIL_MIN <=? af_lo blk_fact) with false by (unfold blk_fact; cbn; reflexivity). exact HSA'. }
(* the ghost heap's other blocks are other pointers *)
assert (Hold : forall a s, In (a, s) gb -> exists p, In (p, s) (user_blocks A') /\ ptr_addr L' p = bv_unsigned (ew E2 a) /\
  ptr_addr L' p <> ptr_addr L' q /\ (a < k)%nat).
{ intros a s Hin. destruct HH as (H1 & _). destruct (H1 a s Hin) as (Ha & Hs & p & Hp & Hpa).
  destruct (Hk p s Hp) as (Hp' & Hpa'). exists p. split; [exact Hp'|]. split; [rewrite Hpa', (proj1 HA2 a Ha); exact Hpa|].
  split; [| exact Ha]. rewrite Hb2 in Hp.
  exact (blocks_mid_distinct L' A' _ md' b1 b2 q (pi_n pi) p s HMR' Hb1 Hp ltac:(lia) Hs). }
split.
- (* memory: the block's region *)
  destruct HF2 as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
  unfold st_okF, pm_some_state, with_mem; cbn [ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts].
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj _ H9)))))))).
  unfold pm_some_mem. change (slot_region (pi_slot pi) (k + 17) :: pi_rt2 pi) with (ss_mem (pm_some_pre s1 pi k)).
  apply (mem_ok_add_wblock B MR LAWS AX E2 _ _ (ss_facts (pm_some_pre s1 pi k)) L' A' md' q (pi_n pi) (k + 17) gb []
    H8 H9 HSA2 HMR' Hqin Hewu ltac:(lia) ltac:(discriminate) Hsep).
  + intros a s Hin. destruct (Hold a s Hin) as (p & Hp & Hpa & Hne & _). exists p. split; [exact Hp|]. split; [exact Hpa|].
    intros ->. exact (Hne eq_refl).
  + constructor.
  + reflexivity.
- split; [exact HSA2|]. split; [exact HMR'|]. split; [exact HW'|]. split; [exact HB'|].
  destruct HH as (H1 & H2 & H3). split; [| split].
  + intros a s [Heq|Hin].
    * injection Heq as <- <-. split; [unfold KSTEP; lia|]. split; [lia|]. exists q. split; [exact Hqin | symmetry; exact Hewu].
    * destruct (Hold a s Hin) as (p & Hp & Hpa & _ & Ha). destruct (H1 a s Hin) as (_ & Hs & _).
      split; [lia|]. split; [exact Hs|]. exists p. auto.
  + cbn [map fst]. constructor; [| exact H2]. intros Hin. apply list_elem_of_In in Hin.
    apply in_map_iff in Hin as ([a s] & Ha & Hin). cbn [fst] in Ha. subst a.
    destruct (H1 _ s Hin) as (Hlt & _). lia.
  + intros a1 s1' a2 s2 [E1|Hi1] [E2'|Hi2] Hne.
    * injection E1 as <- <-. injection E2' as <- <-. exfalso. apply Hne. reflexivity.
    * injection E1 as <- <-. destruct (Hold a2 s2 Hi2) as (p & _ & Hpa & Hne' & _). rewrite Hewu, <- Hpa. intros Heq. apply Hne'. symmetry. exact Heq.
    * injection E2' as <- <-. destruct (Hold a1 s1' Hi1) as (p & _ & Hpa & Hne' & _). rewrite Hewu, <- Hpa. exact Hne'.
    * destruct (H1 a1 s1' Hi1) as (Ha1 & _). destruct (H1 a2 s2 Hi2) as (Ha2 & _).
      rewrite (proj1 HA2 a1 Ha1), (proj1 HA2 a2 Ha2). exact (H3 a1 s1' a2 s2 Hi1 Hi2 Hne).
Qed.
End m.
Print Assumptions PM_SOME_ok.

End NativeWorldImage.
