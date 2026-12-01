From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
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
Local Notation E0 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPost.E0 native_image_ctx) (only parsing).
Local Notation Inv := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.Inv native_image_ctx) (only parsing).
Local Notation free_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check native_image_ctx) (only parsing).
Local Notation free_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_hints native_image_ctx) (only parsing).
Local Notation pm_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_check native_image_ctx) (only parsing).
Local Notation pm_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_hints native_image_ctx) (only parsing).
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
(* Discharging the driver's post-call obligations (DrvSound's section hypotheses), one by one. *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs DrvSound.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.
Section m. Context {fx : FPState} {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.

Lemma FNULL_ok : forall E s1 ms md L A gb k ra,
  Inv API E s1 ms md L A gb k -> fnull_check s1 = true -> sr_get (ss_regs s1) 1%bv = SLit ra ->
  Inv API E (fnull_state s1) (@mkst (fp_of ms) (ms_regs ms) (Z_to_bv 64 ra) (ms_mem ms) (seg_rom zsegs)) md L A gb k.
Proof.
intros E s1 ms md L A gb k ra (HS & HSA & R) Hf Hra.
assert (Hrv : ss_resv s1 = None).
{ destruct (ss_resv s1) eqn:E0; [| reflexivity]. exfalso. unfold fnull_check in Hf. rewrite E0 in Hf.
  rewrite ?andb_false_r, ?andb_false_l in Hf. discriminate Hf. }
assert (Hfs : fnull_state s1 = setpc s1 ra).
{ unfold fnull_state. change (sr_get (ss_regs s1) 1) with (sr_get (ss_regs s1) 1%bv). rewrite Hra. reflexivity. }
rewrite Hfs. split; [| split; [exact HSA | exact R]].
destruct HS as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
unfold st_okF, setpc; cbn [ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts ms_fregs ms_pc_val ms_svc_pending ms_resv
  ms_fcsr ms_rom ms_regs ms_mem mkst fp_regs fp_csr fp_of].
rewrite Hrv. exact (conj H1 (conj eq_refl (conj eq_refl (conj eq_refl (conj H5 (conj eq_refl (conj H7 (conj H8 H9)))))))).
Qed.

(* musl's tables hold their image bytes, whatever the allocator's state: for MR = MRx, YN19.tabs_region_ok with the
   statics_ok that MRx carries *)
Hypothesis TABS : forall L A m md E, MR L A m md -> chunk_ok zsegs E m 0 (mkChunk TDEB (CImg TLEN)).

Lemma st_ok_tabs : forall (fx' : FPState) E ss ra k rs rt ms',
  @st_ok zsegs fx' E (post_state ss ra k rs) ms' -> add_tabs rs = Some rt ->
  chunk_ok zsegs E (ms_mem ms') 0 (mkChunk TDEB (CImg TLEN)) ->
  @st_ok zsegs fx' E (post_state ss ra k rt) ms'.
Proof.
intros fx' E ss ra k rs rt ms' (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9) Ht Hc.
unfold add_tabs in Ht. destruct (abs_region_index rs TDEB 0) as [i|]; [|discriminate].
unfold st_ok, post_state in *; cbn [ss_pc ss_regs ss_mem ss_resv ss_facts] in *.
repeat (split; [assumption|]). split; [| exact H9]. exact (add_chunk_at_ok B E _ _ _ _ _ H8 Ht Hc).
Qed.

Lemma post_F : forall E E' s1 ms ms' ra k rs rt L' A' md',
  st_okF zsegs E s1 ms -> env_agree k E E' -> regs_atoms_lt k (ss_fregs s1) = true ->
  @st_ok zsegs (fp_of ms) E' (post_state s1 ra k rs) ms' -> add_tabs rs = Some rt -> MR L' A' (ms_mem ms') md' ->
  st_okF zsegs E' (post_stateF s1 ra k rt) ms'.
Proof.
intros E E' s1 ms ms' ra k rs rt L' A' md' HF HA Hat HS Ht HMR.
apply (st_okF_post zsegs E E' s1 ms ms' ra k rt HF HA Hat).
exact (st_ok_tabs (fp_of ms) E' s1 ra k rs rt ms' HS Ht (TABS L' A' _ md' E' HMR)).
Qed.

Lemma HI_keep : forall E E' L L' A A' gb k k',
  HeapInv E L A gb k -> env_agree k E E' ->
  (forall p sz, In (p, sz) (user_blocks A) -> In (p, sz) (user_blocks A') /\ ptr_addr L' p = ptr_addr L p) ->
  (k <= k')%nat -> HeapInv E' L' A' gb k'.
Proof.
intros E E' L L' A A' gb k k' (H1 & H2 & H3) (HA & _) Hk Hle. split; [| split; [exact H2|]].
- intros a s Hin. destruct (H1 a s Hin) as (Ha & Hs & p & Hp & Hpa). split; [lia|]. split; [exact Hs|].
  destruct (Hk p s Hp) as (Hp' & Hpa'). exists p. split; [exact Hp'|]. rewrite Hpa', HA by exact Ha. exact Hpa.
- intros a1 s1 a2 s2 Hi1 Hi2 Hne. destruct (H1 a1 s1 Hi1) as (Ha1 & _). destruct (H1 a2 s2 Hi2) as (Ha2 & _).
  rewrite (HA a1 Ha1), (HA a2 Ha2). exact (H3 a1 s1 a2 s2 Hi1 Hi2 Hne).
Qed.

Lemma NoDup_map_filter : forall (f : nat * Z -> bool) (l : list (nat * Z)),
  NoDup (map fst l) -> NoDup (map fst (List.filter f l)).
Proof.
intros f l. induction l as [|x l IH]; intros H; cbn; [constructor|].
inversion H as [|y t Hn Hd]; subst. destruct (f x); [| apply IH; exact Hd].
cbn. constructor; [| apply IH; exact Hd]. intros Hin. apply Hn.
apply list_elem_of_In in Hin. apply list_elem_of_In.
apply in_map_iff in Hin as (z & Hz & Hzin). apply filter_In in Hzin as [Hzin _].
apply in_map_iff. exists z. auto.
Qed.

Lemma HI_free : forall E E' L L' A A' gb k k' kb n p,
  HeapInv E L A gb k -> env_agree k E E' -> blk_size gb kb = Some n ->
  ptr_addr L p = bv_unsigned (ew E kb) ->
  (forall q sz, In (q, sz) (user_blocks A) -> q <> p -> In (q, sz) (user_blocks A') /\ ptr_addr L' q = ptr_addr L q) ->
  (k <= k')%nat -> HeapInv E' L' A' (drop_gb kb gb) k'.
Proof.
intros E E' L L' A A' gb k k' kb n p (H1 & H2 & H3) (HA & _) Hbs Hpa Hk Hle.
pose proof (blk_size_In _ _ _ Hbs) as Hkb.
assert (Hin' : forall a s, In (a, s) (drop_gb kb gb) -> In (a, s) gb /\ a <> kb).
{ intros a s H. unfold drop_gb in H. apply filter_In in H as [H Hn]. cbn [fst] in Hn.
  apply negb_true_iff in Hn. apply Nat.eqb_neq in Hn. auto. }
split; [| split].
- intros a s Hin. destruct (Hin' a s Hin) as (Hin0 & Hne).
  destruct (H1 a s Hin0) as (Ha & Hs & q & Hq & Hqa). split; [lia|]. split; [exact Hs|].
  assert (Hqp : q <> p) by (intros ->; apply (H3 a s kb n Hin0 Hkb Hne); rewrite <- Hqa, <- Hpa; reflexivity).
  destruct (Hk q s Hq Hqp) as (Hq' & Hqa'). exists q. split; [exact Hq'|]. rewrite Hqa', HA by exact Ha. exact Hqa.
- apply NoDup_map_filter. exact H2.
- intros a1 s1 a2 s2 Hi1 Hi2 Hne. destruct (Hin' a1 s1 Hi1) as (Hi1' & _). destruct (Hin' a2 s2 Hi2) as (Hi2' & _).
  destruct (H1 a1 s1 Hi1') as (Ha1 & _). destruct (H1 a2 s2 Hi2') as (Ha2 & _).
  rewrite (HA a1 Ha1), (HA a2 Ha2). exact (H3 a1 s1 a2 s2 Hi1' Hi2' Hne).
Qed.

Lemma pm_hints_tabs : forall s k pi, pm_hints s k = Some pi ->
  add_tabs (pi_rs0 pi) = Some (pi_rt0 pi) /\ add_tabs (pi_rs2 pi) = Some (pi_rt2 pi).
Proof.
intros s k pi H. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_hints in H.
destruct (lit_of _); [|discriminate]. destruct (sp_of _); [|discriminate]. destruct (sp_of _); [|discriminate].
destruct (lit_of _); [|discriminate].
destruct (drv_add_statics _ _ _); [|discriminate]. destruct (drv_add_statics _ _ _); [|discriminate].
destruct (add_tabs s0) eqn:E0; [|discriminate]. destruct (add_tabs s1) eqn:E1; [|discriminate].
injection H as <-. cbn. auto.
Qed.
Lemma free_hints_tabs : forall s k fi, free_hints s k = Some fi -> add_tabs (fi_rs2 fi) = Some (fi_rt2 fi).
Proof.
intros s k fi H. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_hints in H.
destruct (lit_of _); [|discriminate]. destruct (sp_of _); [|discriminate].
destruct (fold_bytes _ _); try discriminate. match goal with H : match ?o with _ => _ end = _ |- _ => destruct o; try discriminate end.
destruct (drv_add_statics _ _ _); [|discriminate].
destruct (add_tabs s0) eqn:E0; [|discriminate]. injection H as <-. cbn. exact E0.
Qed.

Lemma pm_check_fregs : forall s pi k gb, pm_check s pi k gb = true -> regs_atoms_lt k (ss_fregs s) = true.
Proof. intros s pi k gb H. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_check in H. repeat rewrite andb_true_iff in H. tauto. Qed.
Lemma free_check_fregs : forall s fi k gb, free_check s fi k gb = true -> regs_atoms_lt k (ss_fregs s) = true.
Proof. intros s fi k gb H. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check in H. repeat rewrite andb_true_iff in H. tauto. Qed.

Theorem PM_NONE_ok : forall E s1 ms md L A gb k pi A' L' ms' md' g,
  Inv API E s1 ms md L A gb k -> pm_hints s1 k = Some pi -> pm_check s1 pi k gb = true ->
  @st_ok zsegs (fp_of ms) (post_env E k (ms_regs ms') g) (post_state s1 (pi_ra pi) k (pi_rs0 pi)) ms' ->
  stack_anchored (post_env E k (ms_regs ms') g) (ss_facts s1) ->
  MR L' A' (ms_mem ms') md' -> WF A' -> bounded A' ->
  (forall p sz, In (p, sz) (user_blocks A) -> In (p, sz) (user_blocks A') /\ ptr_addr L' p = ptr_addr L p) ->
  user_blocks A' = user_blocks A ->
  Inv API (post_env E k (ms_regs ms') g) (pm_none_state s1 pi k) ms' md' L' A' gb (k + KSTEP).
Proof.
intros E s1 ms md L A gb k pi A' L' ms' md' g (HS & _ & _ & _ & _ & HH) Hpi Hpc HS' HSA' HMR' HW' HB' Hk _.
split; [exact (post_F E _ s1 ms ms' _ k _ _ L' A' md' HS (post_env_agree E k _ g) (pm_check_fregs _ _ _ _ Hpc) HS'
  (proj1 (pm_hints_tabs s1 k pi Hpi)) HMR')|].
split; [exact HSA'|]. split; [exact HMR'|]. split; [exact HW'|]. split; [exact HB'|].
exact (HI_keep E _ L L' A A' gb k (k + KSTEP) HH (post_env_agree E k _ g) Hk ltac:(lia)).
Qed.

Theorem FREE_POST_ok : forall E s1 ms md L A gb k fi p n A' L' ms' md' g,
  Inv API E s1 ms md L A gb k -> free_hints s1 k = Some fi -> free_check s1 fi k gb = true ->
  blk_size gb (fi_kb fi) = Some n -> In (p, n) (user_blocks A) -> ptr_addr L p = bv_unsigned (ew E (fi_kb fi)) ->
  @st_ok zsegs (fp_of ms) (post_env E k (ms_regs ms') g) (post_state s1 (fi_ra fi) k (fi_rs2 fi)) ms' ->
  stack_anchored (post_env E k (ms_regs ms') g) (ss_facts s1) ->
  MR L' A' (ms_mem ms') md' -> WF A' -> bounded A' ->
  (exists b1 b2, user_blocks A = b1 ++ (p, n) :: b2 /\ user_blocks A' = b1 ++ b2) ->
  (forall q sz, In (q, sz) (user_blocks A) -> q <> p -> In (q, sz) (user_blocks A') /\ ptr_addr L' q = ptr_addr L q) ->
  Inv API (post_env E k (ms_regs ms') g) (free_state s1 fi k) ms' md' L' A' (drop_gb (fi_kb fi) gb) (k + KSTEP).
Proof.
intros E s1 ms md L A gb k fi p n A' L' ms' md' g (HS & _ & _ & _ & _ & HH) Hfi Hfc Hbs _ Hpa HS' HSA' HMR' HW' HB' _ Hk.
split; [exact (post_F E _ s1 ms ms' _ k _ _ L' A' md' HS (post_env_agree E k _ g) (free_check_fregs _ _ _ _ Hfc) HS'
  (free_hints_tabs s1 k fi Hfi) HMR')|].
split; [exact HSA'|]. split; [exact HMR'|]. split; [exact HW'|]. split; [exact HB'|].
exact (HI_free E _ L L' A A' gb k (k + KSTEP) (fi_kb fi) n p HH (post_env_agree E k _ g) Hbs Hpa Hk ltac:(lia)).
Qed.
End m.
Print Assumptions FNULL_ok.
Print Assumptions PM_NONE_ok.
Print Assumptions FREE_POST_ok.

End NativeWorldImage.
