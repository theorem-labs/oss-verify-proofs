From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CallK.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2PmSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafWr.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmGlue.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteA.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteB.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0g.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1a.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1b.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation free_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check native_image_ctx) (only parsing).
Local Notation free_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_hints native_image_ctx) (only parsing).
Local Notation pm_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_check native_image_ctx) (only parsing).
Local Notation pm_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_hints native_image_ctx) (only parsing).
Local Notation site_check_ks_sound := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteB.site_check_ks_sound native_image_ctx) (only parsing).
Local Notation src0_syms_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_syms_ok native_image_ctx) (only parsing).
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
(* The entry-to-current relation Rel, which drive3 (LeafSound.v) adds to Drv2's invariant, and its preservation by a
   run, a coalesce, a posix_memalign site and a free site.  Rel relates the current state to the entry's
   (E0, mem0, md0, L0, A0):
   - the env keeps atoms 0..31 (registers at the entry), and k >= 32;
   - the model is the entry's up to vmmaps;
   - the entry's blocks are live at their addresses, and every ghost block is a block that is not the entry's;
   - [prot]: memory above alloc_ceiling outside the entry's LIB_STACK frame, and the image outside the allocator's
     statics and context, errno and the harness-written globals hw4, keep their bytes and writability;
   - the entry's blocks keep their bytes;
   - the entry's frame and errno are writable;
   - the state's write ranges avoid prot and the entry's blocks. *)
From Stdlib Require Import ZArith NArith List Lia Bool Classical_Prop.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YM05 YO10.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0g.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL1a YL1b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX CallF.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import CallK PmGlue PmPre AlPre AvSite PmSiteA PmSiteB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import AlgnB FoldBytes.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs DrvSound Drv2PmSite Drv2Defs LeafWr.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.

Definition hw4 (a : Z) : Prop :=
  (AX_reset_cpu_flags_default_cpu_flags <= a < (AX_cpu_flags + 4)) \/ (AX_av_log_level <= a < AX_av_log_level_end) \/ (AX_c <= a < AX_av_cpu_count_printed) \/ (AX_codec_list <= a < AX_codec_list_8).
Definition errno_r (a : Z) : Prop := errno_addr B <= a < errno_addr B + 4.
Lemma errno_v : errno_addr B = AX_builtin_tls_24.
Proof. vm_compute. reflexivity. Qed.
Lemma ceil_v : CEIL_MIN = 140735332483072 /\ CEIL_MAX = 140737479966720.
Proof. split; vm_compute; reflexivity. Qed.

Lemma bvu64 : forall w : bv 64, 0 <= bv_unsigned w < 2 ^ 64.
Proof. intros w. pose proof (bv_unsigned_in_range _ w) as H. change (bv_modulus 64) with (2 ^ 64) in H. exact H. Qed.
Section R. Context {fx : FPState} {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.

Definition prot (sp0 a : Z) : Prop :=
  (alloc_ceiling <= a < 2 ^ 64 /\ ~ (sp0 - LIB_STACK <= a < sp0)) \/
  (in_img B a /\ ~ static_owned B a /\ ~ (ms_ctx B <= a < ms_ctx B + CTX_SIZE) /\ ~ errno_r a /\ ~ hw4 a).
Definition in_blk (L : layout) (A : astate) (a : Z) : Prop :=
  exists q sz, In (q, sz) (user_blocks A) /\ ptr_addr L q <= a < ptr_addr L q + sz.

Definition Rel (E0 : env) (mem0 : word -> option byte) (md0 : Model) (L0 : layout) (A0 : astate)
  (E : env) (rs : smem) (mem : word -> option byte) (md : Model) (L : layout) (A : astate)
  (gb : list (nat * Z)) (k : nat) : Prop :=
MR L0 A0 mem0 md0 /\ alloc_ceiling + LIB_STACK <= bv_unsigned (ew E0 0) /\ (32 <= k)%nat /\
(forall n, (n < 32)%nat -> ew E n = ew E0 n) /\
(exists vm, md = with_vmmaps vm md0) /\
(forall q sz, In (q, sz) (user_blocks A0) -> In (q, sz) (user_blocks A) /\ ptr_addr L q = ptr_addr L0 q) /\
(forall a s, In (a, s) gb -> exists p, In (p, s) (user_blocks A) /\ ptr_addr L p = bv_unsigned (ew E a) /\
   ~ In p (map fst (user_blocks A0))) /\
(forall a, prot (bv_unsigned (ew E0 0)) a ->
   mbyte zsegs mem a = mbyte zsegs mem0 a /\ (writable_at zsegs mem0 a <-> writable_at zsegs mem a)) /\
(forall a, in_blk L0 A0 a -> mbyte zsegs mem a = mbyte zsegs mem0 a) /\
(forall a, (bv_unsigned (ew E0 0) - LIB_STACK <= a < bv_unsigned (ew E0 0)) \/ errno_r a -> writable_at zsegs mem a) /\
(forall a, in_wrange E rs a -> ~ prot (bv_unsigned (ew E0 0)) a /\ ~ in_blk L0 A0 a).

Lemma mem_eq_at : forall (m m' : word -> option byte) a, m' (Z_to_bv 64 a) = m (Z_to_bv 64 a) ->
  mbyte zsegs m' a = mbyte zsegs m a /\ (writable_at zsegs m a <-> writable_at zsegs m' a).
Proof. intros m m' a H. unfold mbyte, writable_at, wview. rewrite H. split; reflexivity. Qed.
Lemma in_wrange_writable : forall E m rs a, mem_ok zsegs E m rs -> in_wrange E rs a -> writable_at zsegs m a.
Proof.
intros E m rs a HM (r & Hin & Ha). destruct (mem_ok_region zsegs E m rs r HM Hin) as (_ & _ & Hw & _).
replace a with (base_val E (r_base r) + (a - base_val E (r_base r))) by lia. apply Hw. lia.
Qed.
Lemma prot_range : forall sp0 a, prot sp0 a -> 0 <= a < 2 ^ 64.
Proof.
intros sp0 a [(Ha & _)|(Ha & _)].
- pose proof alloc_ceiling_val. pose proof ceil_v. lia.
- pose proof (so_img_hi _ src0_syms_ok a Ha). pose proof alloc_ceiling_val. pose proof ceil_v. lia.
Qed.
Lemma blk_range : forall L A m md a, MR L A m md -> in_blk L A a -> 0 <= a < alloc_ceiling /\ ~ in_img B a.
Proof.
intros L A m md a HM (q & sz & Hin & Ha).
destruct (mr_blocks B MR LAWS L A m md q sz (a - ptr_addr L q) HM Hin ltac:(lia)) as (_ & H1 & H2 & _).
split; [lia|]. replace a with (ptr_addr L q + (a - ptr_addr L q)) by lia.
apply (ax_blocks_img AX L A m md q sz _ HM Hin). lia.
Qed.
Lemma frame_at : forall E rs m m' a, frame_of E rs m m' -> 0 <= a < 2 ^ 64 -> ~ in_wrange E rs a ->
  m' (Z_to_bv 64 a) = m (Z_to_bv 64 a).
Proof. intros E rs m m' a H Ha Hn. apply H. rewrite u64_id by exact Ha. exact Hn. Qed.

Section e.
Variables (E0 : env) (mem0 : word -> option byte) (md0 : Model) (L0 : layout) (A0 : astate).
Let sp0 := bv_unsigned (ew E0 0).

(* a run: memory changes only in the state's write ranges *)
Lemma rel_frame : forall E rs rs' m m' md L A gb k,
Rel E0 mem0 md0 L0 A0 E rs m md L A gb k -> frame_of E rs m m' -> skeleton rs' = skeleton rs ->
mem_ok zsegs E m' rs' -> Rel E0 mem0 md0 L0 A0 E rs' m' md L A gb k.
Proof.
intros E rs rs' m m' md L A gb k (HM0 & Hsp0 & Hk & HR & HMD & HEB & HGB & HP & HB & HS & HWR) Hfr Hsk HM'.
assert (WR' : forall a, in_wrange E rs' a -> in_wrange E rs a) by (intros a H; exact (in_wrange_skeleton E rs' rs a Hsk H)).
do 7 (split; [assumption|]). split; [|split; [|split]].
- intros a Ha. destruct (HP a Ha) as [H1 H2].
  assert (Hn : ~ in_wrange E rs a) by (intros Hw; exact (proj1 (HWR a Hw) Ha)).
  destruct (mem_eq_at m m' a (frame_at E rs m m' a Hfr (prot_range _ a Ha) Hn)) as [F1 F2].
  rewrite F1. split; [exact H1|]. rewrite H2. exact F2.
- intros a Ha. pose proof (blk_range L0 A0 mem0 md0 a HM0 Ha) as (Hr & _).
  assert (Hn : ~ in_wrange E rs a) by (intros Hw; exact (proj2 (HWR a Hw) Ha)).
  destruct (mem_eq_at m m' a (frame_at E rs m m' a Hfr ltac:(pose proof ceil_v; pose proof alloc_ceiling_val; lia) Hn)) as [F1 _].
  rewrite F1. exact (HB a Ha).
- intros a Ha. destruct (classic (in_wrange E rs a)) as [Hw|Hn].
  + apply (in_wrange_writable E m' rs' a HM'). apply (in_wrange_skeleton E rs rs' a (eq_sym Hsk) Hw).
  + assert (Hr : 0 <= a < 2 ^ 64).
    { unfold errno_r in Ha. rewrite errno_v in Ha. pose proof (bvu64 (ew E0 0)).
      pose proof alloc_ceiling_val. pose proof ceil_v. lia. }
    apply (proj2 (mem_eq_at m m' a (frame_at E rs m m' a Hfr Hr Hn))). exact (HS a Ha).
- intros a Ha. exact (HWR a (WR' a Ha)).
Qed.

Lemma rel_coalesce : forall E rs m md L A gb k,
Rel E0 mem0 md0 L0 A0 E rs m md L A gb k -> Rel E0 mem0 md0 L0 A0 E (coalesce rs) m md L A gb k.
Proof.
intros E rs m md L A gb k (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & HWR).
do 10 (split; [assumption|]). intros a Ha. exact (HWR a (coalesce_wr E rs a Ha)).
Qed.

Lemma cpk_frame : forall stk ss sp_off, call_pre_check_k B stk ss sp_off = true ->
exists r, In r (ss_mem ss) /\ r_base r = Some 0%nat /\ r_wlo r <= sp_off - stk /\ sp_off <= r_whi r.
Proof.
intros stk ss sp_off H. unfold call_pre_check_k in H.
repeat match type of H with (_ && _) = true => apply andb_prop in H as [H ?] end.
match goal with Hx : existsb (fun r => obase_eqb (r_base r) (Some 0%nat) && _ && _) (ss_mem ss) = true |- _ =>
  apply existsb_exists in Hx as (r & Hr & Hc) end.
apply andb_prop in Hc as [Hc Hh]. apply andb_prop in Hc as [Hb Hl].
exists r. split; [exact Hr|]. split; [exact (obase_eqb_eq _ _ Hb)|]. split; [apply Z.leb_le; exact Hl | apply Z.leb_le; exact Hh].
Qed.
Lemma cp_frame : forall ss sp_off, call_pre_check B ss sp_off = true ->
exists r, In r (ss_mem ss) /\ r_base r = Some 0%nat /\ r_wlo r <= sp_off - ALLOC_STACK /\ sp_off <= r_whi r.
Proof.
intros ss sp_off H. unfold call_pre_check in H.
repeat match type of H with (_ && _) = true => apply andb_prop in H as [H ?] end.
match goal with Hx : existsb (fun r => obase_eqb (r_base r) (Some 0%nat) && _ && _) (ss_mem ss) = true |- _ =>
  apply existsb_exists in Hx as (r & Hr & Hc) end.
apply andb_prop in Hc as [Hc Hh]. apply andb_prop in Hc as [Hb Hl].
exists r. split; [exact Hr|]. split; [exact (obase_eqb_eq _ _ Hb)|]. split; [apply Z.leb_le; exact Hl | apply Z.leb_le; exact Hh].
Qed.
Lemma frame_wr : forall E rs r lo hi a, In r rs -> r_base r = Some 0%nat -> r_wlo r <= lo -> hi <= r_whi r ->
  bv_unsigned (ew E 0) + lo <= a < bv_unsigned (ew E 0) + hi -> in_wrange E rs a.
Proof. intros E rs r lo hi a Hin Hb Hl Hh Ha. exists r. split; [exact Hin|]. rewrite Hb. cbn [base_val]. lia. Qed.

Lemma pm_hints_spec2 : forall s k pi, pm_hints s k = Some pi ->
pi_l0 pi = precall DKEEP (pi_sp pi) PM_STACK (ss_mem s) /\ pi_l1 pi = flat_map (split_slot (pi_slot pi)) (pi_l0 pi) /\
drv_add_statics B (map snd (pi_l1 pi)) (k + 16) = Some (pi_rs2 pi) /\ add_tabs (pi_rs2 pi) = Some (pi_rt2 pi).
Proof.
intros s k pi H. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_hints in H.
destruct (lit_of (sr_get (ss_regs s) 1)) as [ra|]; [|discriminate].
destruct (sp_of (sr_get (ss_regs s) 2)) as [sp|]; [|discriminate].
destruct (sp_of (sr_get (ss_regs s) 10)) as [slot|]; [|discriminate].
destruct (lit_of (sr_get (ss_regs s) 12)) as [n|]; [|discriminate].
destruct (drv_add_statics _ _ _) as [rs0|] eqn:H0; [|discriminate].
destruct (drv_add_statics B (map snd (flat_map _ _)) _) as [rs2|] eqn:H2; [|discriminate].
destruct (add_tabs rs0); [|discriminate]. destruct (add_tabs rs2) eqn:Ht2; [|discriminate].
injection H as <-. cbn. auto.
Qed.
Lemma free_hints_spec2 : forall s k fi, free_hints s k = Some fi ->
drv_add_statics B (map snd (fi_l1 fi)) (k + 16) = Some (fi_rs2 fi) /\ add_tabs (fi_rs2 fi) = Some (fi_rt2 fi) /\
fi_l1 fi = List.filter (not_base (fi_kb fi)) (precall DKEEP (fi_sp fi) ALLOC_STACK (ss_mem s)).
Proof.
intros s k fi H. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_hints in H.
destruct (lit_of (sr_get (ss_regs s) 1)) as [ra|]; [|discriminate].
destruct (sp_of (sr_get (ss_regs s) 2)) as [sp|]; [|discriminate].
destruct (fold_bytes (ss_facts s) (sr_get (ss_regs s) 10)) eqn:Hf; try discriminate.
match type of Hf with _ = SOff _ ?o => destruct o; try discriminate end.
destruct (drv_add_statics _ _ _) as [rs2|] eqn:H2; [|discriminate].
destruct (add_tabs rs2) eqn:Ht; [|discriminate]. injection H as <-. cbn. auto.
Qed.

Lemma notin_split : forall (b1 b2 : list (sptr * Z)) q n, List.NoDup (map fst (b1 ++ (q, n) :: b2)) -> ~ In q (map fst (b1 ++ b2)).
Proof. intros b1 b2 q n H. rewrite map_app in H |- *. cbn [map fst] in H. exact (NoDup_remove_2 _ _ _ H). Qed.

Lemma blk_disj : forall L A m md p1 s1 p2 s2 a, MR L A m md -> In (p1, s1) (user_blocks A) -> In (p2, s2) (user_blocks A) ->
  p1 <> p2 -> ptr_addr L p1 <= a < ptr_addr L p1 + s1 -> ~ (ptr_addr L p2 <= a < ptr_addr L p2 + s2).
Proof.
intros L A m md p1 s1 p2 s2 a HM H1 H2 Hne Ha Hb.
pose proof (mr_blocks_disjoint B MR LAWS L A m md HM) as HD. unfold blocks in HD.
destruct (pairwise_map_two ranges_disjoint (fun b => (ptr_addr L (fst b), snd b)) _ (p1, s1) (p2, s2) HD H1 H2
  ltac:(intros E; injection E as E _; exact (Hne E))) as [D|D]; unfold ranges_disjoint in D; cbn [fst snd] in D; lia.
Qed.

(* a posix_memalign site *)
Lemma rel_pm : forall E s1 m1 md L A gb k pi q A' L' m' md' regs' g,
Rel E0 mem0 md0 L0 A0 E (ss_mem s1) m1 md L A gb k -> HeapInv E L A gb k ->
pm_hints s1 k = Some pi -> pm_check s1 pi k gb = true ->
MR L' A' m' md' -> WF A' ->
(exists vm', md' = with_vmmaps vm' md) ->
(forall p sz, In (p, sz) (user_blocks A) -> In (p, sz) (user_blocks A') /\ ptr_addr L' p = ptr_addr L p) ->
(forall p sz i, In (p, sz) (user_blocks A) -> 0 <= i < sz ->
  mbyte zsegs m' (ptr_addr L p + i) = mbyte zsegs m1 (ptr_addr L p + i)) ->
(exists b1 b2, user_blocks A' = b1 ++ (q, pi_n pi) :: b2 /\ user_blocks A = b1 ++ b2) ->
(forall a, (alloc_ceiling <= a < 2 ^ 64 \/ (in_img B a /\ ~ static_owned B a /\ ~ (ms_ctx B <= a < ms_ctx B + CTX_SIZE))) ->
  ~ (bv_unsigned (ew E 0) + pi_sp pi - PM_STACK <= a < bv_unsigned (ew E 0) + pi_sp pi) ->
  ~ (errno_addr B <= a < errno_addr B + 4) ->
  ~ (bv_unsigned (ew E 0) + pi_slot pi <= a < bv_unsigned (ew E 0) + pi_slot pi + 8) ->
  mbyte zsegs m' a = mbyte zsegs m1 a /\ (writable_at zsegs m1 a <-> writable_at zsegs m' a)) ->
(forall a, (bv_unsigned (ew E 0) + pi_sp pi - PM_STACK <= a < bv_unsigned (ew E 0) + pi_sp pi) \/
  (errno_addr B <= a < errno_addr B + 4) -> writable_at zsegs m' a) ->
(forall a, bv_unsigned (ew E 0) + pi_slot pi <= a < bv_unsigned (ew E 0) + pi_slot pi + 8 -> writable_at zsegs m' a) ->
Rel E0 mem0 md0 L0 A0 (pm_env E k regs' g (ptr_addr L' q)) (pm_some_mem pi k) m' md' L' A'
  (((k + 17)%nat, pi_n pi) :: gb) (k + KSTEP).
Proof.
intros E s1 m1 md L A gb k pi q A' L' m' md' regs' g (HM0 & Hsp0 & Hk & HR & HMD & HEB & HGB & HP & HB & HS & HWR)
  (HH1 & HND & HDA) Hpi Hpc HMR' HW' Hvm Hkeep Hbk (b1 & b2 & Hb1 & Hb2) FA FS FL.
set (E2 := pm_env E k regs' g (ptr_addr L' q)).
pose proof alloc_ceiling_val as ACV. pose proof ceil_v as CV. pose proof errno_v as EV.
assert (E0e : ew E 0 = ew E0 0) by (apply HR; lia).
assert (HA2 : env_agree k E E2) by apply pm_env_agree.
assert (E20 : ew E2 0 = ew E 0) by (apply (proj1 HA2); lia).
destruct (pm_hints_spec2 s1 k pi Hpi) as (Hl0 & Hl1 & Hrs2 & Hrt2).
pose proof Hpc as Hpc'. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_check in Hpc'. repeat rewrite andb_true_iff in Hpc'.
destruct Hpc' as (((((((Hck & _) & Hn0) & _) & _) & _) & _) & _). apply Z.ltb_lt in Hn0.
destruct (site_check_ks_sound B _ _ _ _ _ _ _ _ _ _ Hck) as (Hck0 & _ & Hma1 & _ & _ & _ & _ & _ & _ & _ &
  (rw & Hrw & Hrwb & Hrw1 & Hrw2) & _).
destruct (site_check_k_sound B PM_STACK _ _ _ _ _ _ _ _ Hck0) as (_ & _ & _ & Hcp & _).
destruct (cpk_frame PM_STACK s1 (pi_sp pi) Hcp) as (rf & Hrf & Hrfb & Hrf1 & Hrf2).
assert (Hin' : In (q, pi_n pi) (user_blocks A')) by (rewrite Hb1; apply in_or_app; right; left; reflexivity).
assert (Hqn : ~ In q (map fst (user_blocks A0))).
{ intros Hq. apply in_map_iff in Hq as ([q0 sz0] & Eq & Hq0). cbn [fst] in Eq. subst q0.
  pose proof (user_block_ptrs_NoDup A' HW') as ND. rewrite Hb1 in ND. apply (notin_split b1 b2 q (pi_n pi) ND).
  rewrite <- Hb2. apply in_map_iff. exists (q, sz0). split; [reflexivity | exact (proj1 (HEB q sz0 Hq0))]. }
destruct (mr_blocks B MR LAWS L' A' m' md' q (pi_n pi) 0 HMR' Hin' ltac:(lia)) as (_ & Hq1 & Hq2 & _).
assert (E2q : bv_unsigned (ew E2 (k + 17)) = ptr_addr L' q) by (unfold E2, pm_env; rewrite ew_ewset_same, u64_id by lia; reflexivity).
assert (CALLEE : forall a, bv_unsigned (ew E 0) + pi_sp pi - PM_STACK <= a < bv_unsigned (ew E 0) + pi_sp pi ->
  in_wrange E (ss_mem s1) a) by (intros a Ha; apply (frame_wr E _ rf (pi_sp pi - PM_STACK) (pi_sp pi) a Hrf Hrfb Hrf1 Hrf2); lia).
assert (SLOT : forall a, bv_unsigned (ew E 0) + pi_slot pi <= a < bv_unsigned (ew E 0) + pi_slot pi + 8 ->
  in_wrange E (ss_mem s1) a) by (intros a Ha; apply (frame_wr E _ rw (pi_slot pi) (pi_slot pi + 8) a Hrw Hrwb Hrw1 Hrw2); lia).
split; [exact HM0|]. split; [exact Hsp0|]. split; [unfold KSTEP; lia|].
split; [intros n Hn; unfold E2; rewrite pm_env_keeps by lia; apply HR; exact Hn|].
split; [destruct HMD as (vm & ->); destruct Hvm as (vm' & ->); exists vm'; apply with_vmmaps_twice|].
split; [intros q0 sz0 Hq0; destruct (HEB q0 sz0 Hq0) as (H1 & H2); destruct (Hkeep q0 sz0 H1) as (H3 & H4); split; [exact H3 | congruence]|].
split.
{ intros a s [Ea|Hin].
  - injection Ea as <- <-. exists q. split; [exact Hin'|]. split; [symmetry; exact E2q | exact Hqn].
  - destruct (HGB a s Hin) as (p & Hp & Hpa & Hpn). destruct (Hkeep p s Hp) as (Hp' & Hpa').
    exists p. split; [exact Hp'|]. split; [| exact Hpn]. rewrite Hpa', Hpa. unfold E2. rewrite pm_env_keeps; [reflexivity|].
    exact (proj1 (HH1 a s Hin)). }
split.
{ intros a Ha. pose proof Ha as Ha'. destruct (HP a Ha) as [H1 H2].
  assert (Hnc : ~ (bv_unsigned (ew E 0) + pi_sp pi - PM_STACK <= a < bv_unsigned (ew E 0) + pi_sp pi))
    by (intros X; exact (proj1 (HWR a (CALLEE a X)) Ha)).
  assert (Hns : ~ (bv_unsigned (ew E 0) + pi_slot pi <= a < bv_unsigned (ew E 0) + pi_slot pi + 8))
    by (intros X; exact (proj1 (HWR a (SLOT a X)) Ha)).
  assert (Hne : ~ (errno_addr B <= a < errno_addr B + 4))
    by (destruct Ha' as [(X & _)|(_ & _ & _ & X & _)]; [lia | exact X]).
  assert (Hc : alloc_ceiling <= a < 2 ^ 64 \/ (in_img B a /\ ~ static_owned B a /\ ~ (ms_ctx B <= a < ms_ctx B + CTX_SIZE)))
    by (destruct Ha' as [(X & _)|(X1 & X2 & X3 & _)]; [left; exact X | right; auto]).
  destruct (FA a Hc Hnc Hne Hns) as [F1 F2]. rewrite F1. split; [exact H1|]. rewrite H2. exact F2. }
split.
{ intros a Ha. destruct Ha as (q0 & sz0 & Hq0 & Ha). destruct (HEB q0 sz0 Hq0) as (H1 & H2).
  replace a with (ptr_addr L q0 + (a - ptr_addr L q0)) by lia. rewrite (Hbk q0 sz0 (a - ptr_addr L q0) H1 ltac:(lia)).
  replace (ptr_addr L q0 + (a - ptr_addr L q0)) with a by lia. apply HB. exists q0, sz0. auto. }
split.
{ intros a Ha.
  destruct (classic ((bv_unsigned (ew E 0) + pi_sp pi - PM_STACK <= a < bv_unsigned (ew E 0) + pi_sp pi) \/ errno_r a)) as [X|X].
  - apply FS. exact X.
  - destruct (classic (bv_unsigned (ew E 0) + pi_slot pi <= a < bv_unsigned (ew E 0) + pi_slot pi + 8)) as [Y|Y]; [apply FL; exact Y|].
    assert (Hr : sp0 - LIB_STACK <= a < sp0) by (unfold errno_r in *; destruct Ha as [Ha|Ha]; [exact Ha | exfalso; apply X; right; exact Ha]).
    pose proof (bvu64 (ew E0 0)).
    destruct (FA a ltac:(left; unfold sp0 in *; lia) ltac:(intros Z; apply X; left; exact Z) ltac:(intros Z; apply X; right; exact Z) Y) as [_ F2].
    apply F2. apply HS. exact Ha. }
intros a Ha. unfold pm_some_mem in Ha. apply in_wrange_cons in Ha as [Ha|Ha]; [|apply in_wrange_cons in Ha as [Ha|Ha]].
- unfold wblock_region in Ha. cbn [r_base r_wlo r_whi base_val] in Ha. try fold E2 in Ha. rewrite E2q in Ha.
  split.
  + intros [(X & _)|(X & _)]; [lia|].
    apply (ax_blocks_img AX L' A' m' md' q (pi_n pi) (a - ptr_addr L' q) HMR' Hin' ltac:(lia)).
    replace (ptr_addr L' q + (a - ptr_addr L' q)) with a by lia. exact X.
  + intros (q0 & sz0 & Hq0 & Hq0a). destruct (HEB q0 sz0 Hq0) as (H1 & H2). destruct (Hkeep q0 sz0 H1) as (H3 & H4).
    assert (Hne : q <> q0) by (intros <-; apply Hqn; apply in_map_iff; exists (q, sz0); auto).
    apply (blk_disj L' A' m' md' q (pi_n pi) q0 sz0 a HMR' Hin' H3 Hne ltac:(lia)). rewrite H4, H2. exact Hq0a.
- unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteB.slot_region in Ha. cbn [r_base r_wlo r_whi base_val] in Ha. try unfold E2 in Ha.
  rewrite (pm_env_keeps E k regs' g (ptr_addr L' q) 0) in Ha by lia. apply HWR, SLOT. lia.
- apply HWR. apply (in_wrange_dom E (map snd (pi_l0 pi))); [rewrite Hl0; apply wdom_skel, precall_skel|].
  apply (in_wrange_dom E (map snd (pi_l1 pi))); [rewrite Hl1; apply split_slot_dom|].
  apply (in_wrange_agree k E E2 _ a HA2 Hma1).
  apply (in_wrange_dom E2 (pi_rt2 pi)); [| exact Ha].
  apply wdom_skel. rewrite (add_tabs_skel _ _ Hrt2). exact (drv_add_statics_skel _ _ _ _ Hrs2).
Qed.

(* a free site *)
Lemma rel_free : forall E s1 m1 md L A gb k fi p n A' L' m' md' regs' g,
Rel E0 mem0 md0 L0 A0 E (ss_mem s1) m1 md L A gb k -> HeapInv E L A gb k -> MR L A m1 md ->
free_hints s1 k = Some fi -> free_check s1 fi k gb = true ->
blk_size gb (fi_kb fi) = Some n -> In (p, n) (user_blocks A) -> ptr_addr L p = bv_unsigned (ew E (fi_kb fi)) ->
(exists vm', md' = with_vmmaps vm' md) ->
(exists b1 b2, user_blocks A = b1 ++ (p, n) :: b2 /\ user_blocks A' = b1 ++ b2) ->
(forall q sz, In (q, sz) (user_blocks A) -> q <> p -> In (q, sz) (user_blocks A') /\ ptr_addr L' q = ptr_addr L q) ->
(forall q sz i, In (q, sz) (user_blocks A) -> q <> p -> 0 <= i < sz ->
  mbyte zsegs m' (ptr_addr L q + i) = mbyte zsegs m1 (ptr_addr L q + i)) ->
(forall a, (alloc_ceiling <= a < 2 ^ 64 \/ (in_img B a /\ ~ static_owned B a /\ ~ (ms_ctx B <= a < ms_ctx B + CTX_SIZE))) ->
  ~ (bv_unsigned (ew E 0) + fi_sp fi - ALLOC_STACK <= a < bv_unsigned (ew E 0) + fi_sp fi) ->
  ~ (errno_addr B <= a < errno_addr B + 4) ->
  mbyte zsegs m' a = mbyte zsegs m1 a /\ (writable_at zsegs m1 a <-> writable_at zsegs m' a)) ->
(forall a, (bv_unsigned (ew E 0) + fi_sp fi - ALLOC_STACK <= a < bv_unsigned (ew E 0) + fi_sp fi) \/
  (errno_addr B <= a < errno_addr B + 4) -> writable_at zsegs m' a) ->
Rel E0 mem0 md0 L0 A0 (post_env E k regs' g) (fi_rt2 fi) m' md' L' A' (drop_gb (fi_kb fi) gb) (k + KSTEP).
Proof.
intros E s1 m1 md L A gb k fi p n A' L' m' md' regs' g (HM0 & Hsp0 & Hk & HR & HMD & HEB & HGB & HP & HB & HS & HWR)
  (HH1 & HND & HDA) HMR Hfi Hfc Hbsz Hp Hpa Hvm (b1 & b2 & Hb1 & Hb2) Hkeep Hbk FA FS.
set (E2 := post_env E k regs' g).
pose proof alloc_ceiling_val as ACV. pose proof ceil_v as CV. pose proof errno_v as EV.
assert (HA2 : env_agree k E E2) by apply post_env_agree.
destruct (free_hints_spec2 s1 k fi Hfi) as (Hrs2 & Hrt2 & Hl1).
pose proof Hfc as Hfc'. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check in Hfc'.
apply andb_prop in Hfc' as [Hfc' _]. apply andb_prop in Hfc' as [Hfc' _]. apply andb_prop in Hfc' as [_ Hck].
destruct (site_check_hw_sound B _ _ _ _ _ _ _ _ Hck) as (_ & _ & _ & Hcp & _ & _ & _ & _ & Hma & _).
destruct (cp_frame s1 (fi_sp fi) Hcp) as (rf & Hrf & Hrfb & Hrf1 & Hrf2).
assert (CALLEE : forall a, bv_unsigned (ew E 0) + fi_sp fi - ALLOC_STACK <= a < bv_unsigned (ew E 0) + fi_sp fi ->
  in_wrange E (ss_mem s1) a) by (intros a Ha; apply (frame_wr E _ rf (fi_sp fi - ALLOC_STACK) (fi_sp fi) a Hrf Hrfb Hrf1 Hrf2); lia).
assert (Hkb := blk_size_In _ _ _ Hbsz).
(* the freed block is not one of the entry's *)
assert (Hpn : ~ In p (map fst (user_blocks A0))).
{ intros Hpe. destruct (HGB _ _ Hkb) as (p2 & Hp2 & Hp2a & Hp2n). destruct (HH1 _ _ Hkb) as (_ & Hn0 & _).
  assert (Hne : p <> p2) by (intros <-; exact (Hp2n Hpe)).
  apply (blk_disj L A m1 md p n p2 n (ptr_addr L p) HMR Hp Hp2 Hne ltac:(lia)). lia. }
assert (ENT : forall q0 sz0, In (q0, sz0) (user_blocks A0) -> q0 <> p)
  by (intros q0 sz0 Hq0 ->; apply Hpn; apply in_map_iff; exists (p, sz0); auto).
split; [exact HM0|]. split; [exact Hsp0|]. split; [unfold KSTEP; lia|].
split; [intros n0 Hn0; unfold E2; rewrite post_env_keeps by lia; apply HR; exact Hn0|].
split; [destruct HMD as (vm & ->); destruct Hvm as (vm' & ->); exists vm'; apply with_vmmaps_twice|].
split; [intros q0 sz0 Hq0; destruct (HEB q0 sz0 Hq0) as (H1 & H2); destruct (Hkeep q0 sz0 H1 (ENT q0 sz0 Hq0)) as (H3 & H4); split; [exact H3 | congruence]|].
split.
{ intros a s Hin. unfold drop_gb in Hin. apply filter_In in Hin as [Hin Hne]. cbn [fst] in Hne.
  apply negb_true_iff, Nat.eqb_neq in Hne.
  destruct (HGB a s Hin) as (p' & Hp' & Hp'a & Hp'n).
  assert (Hpp : p' <> p).
  { intros ->. apply (HDA a s (fi_kb fi) n Hin Hkb Hne). rewrite <- Hp'a, <- Hpa. reflexivity. }
  destruct (Hkeep p' s Hp' Hpp) as (H1 & H2). exists p'. split; [exact H1|]. split; [| exact Hp'n].
  rewrite H2, Hp'a. unfold E2. rewrite post_env_keeps; [reflexivity|]. exact (proj1 (HH1 a s Hin)). }
split.
{ intros a Ha. pose proof Ha as Ha'. destruct (HP a Ha) as [H1 H2].
  assert (Hnc : ~ (bv_unsigned (ew E 0) + fi_sp fi - ALLOC_STACK <= a < bv_unsigned (ew E 0) + fi_sp fi))
    by (intros X; exact (proj1 (HWR a (CALLEE a X)) Ha)).
  assert (Hne : ~ (errno_addr B <= a < errno_addr B + 4))
    by (destruct Ha' as [(X & _)|(_ & _ & _ & X & _)]; [lia | exact X]).
  assert (Hc : alloc_ceiling <= a < 2 ^ 64 \/ (in_img B a /\ ~ static_owned B a /\ ~ (ms_ctx B <= a < ms_ctx B + CTX_SIZE)))
    by (destruct Ha' as [(X & _)|(X1 & X2 & X3 & _)]; [left; exact X | right; auto]).
  destruct (FA a Hc Hnc Hne) as [F1 F2]. rewrite F1. split; [exact H1|]. rewrite H2. exact F2. }
split.
{ intros a Ha. destruct Ha as (q0 & sz0 & Hq0 & Ha). destruct (HEB q0 sz0 Hq0) as (H1 & H2).
  replace a with (ptr_addr L q0 + (a - ptr_addr L q0)) by lia. rewrite (Hbk q0 sz0 (a - ptr_addr L q0) H1 (ENT q0 sz0 Hq0) ltac:(lia)).
  replace (ptr_addr L q0 + (a - ptr_addr L q0)) with a by lia. apply HB. exists q0, sz0. auto. }
split.
{ intros a Ha.
  destruct (classic ((bv_unsigned (ew E 0) + fi_sp fi - ALLOC_STACK <= a < bv_unsigned (ew E 0) + fi_sp fi) \/ errno_r a)) as [X|X].
  - apply FS. exact X.
  - assert (Hr : sp0 - LIB_STACK <= a < sp0) by (unfold errno_r in *; destruct Ha as [Ha|Ha]; [exact Ha | exfalso; apply X; right; exact Ha]).
    pose proof (bvu64 (ew E0 0)).
    destruct (FA a ltac:(left; unfold sp0 in *; lia) ltac:(intros Z; apply X; left; exact Z) ltac:(intros Z; apply X; right; exact Z)) as [_ F2].
    apply F2. apply HS. exact Ha. }
clearbody E2. intros a Ha. apply HWR.
apply (in_wrange_dom E (map snd (precall DKEEP (fi_sp fi) ALLOC_STACK (ss_mem s1)))); [apply wdom_skel, precall_skel|].
apply (in_wrange_dom E (map snd (fi_l1 fi))); [rewrite Hl1; apply filter_snd_dom|].
apply (in_wrange_agree k E E2 _ a HA2 Hma).
apply (in_wrange_dom E2 (fi_rt2 fi)); [| exact Ha].
apply wdom_skel. rewrite (add_tabs_skel _ _ Hrt2). exact (drv_add_statics_skel _ _ _ _ Hrs2).
Qed.
End e.
End R.

End NativeWorldImage.
