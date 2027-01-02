From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CallK.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2PmSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S1.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvFSite2.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvUDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvVSound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.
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
Local Notation HA1 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN1f.HA1 native_image_ctx) (only parsing).
Local Notation HW' := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN06.HW' native_image_ctx) (only parsing).
Local Notation Ha0 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW09.Ha0 native_image_ctx) (only parsing).
Local Notation Hin := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW09.Hin native_image_ctx) (only parsing).
Local Notation Hn := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY02.Hn native_image_ctx) (only parsing).
Local Notation X2 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN1u.X2 native_image_ctx) (only parsing).
Local Notation blk_disj := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.blk_disj native_image_ctx) (only parsing).
Local Notation blk_range := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.blk_range native_image_ctx) (only parsing).
Local Notation cp_frame := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.cp_frame native_image_ctx) (only parsing).
Local Notation cpk_frame := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.cpk_frame native_image_ctx) (only parsing).
Local Notation errno_r := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.errno_r native_image_ctx) (only parsing).
Local Notation errno_v := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.errno_v native_image_ctx) (only parsing).
Local Notation free_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check native_image_ctx) (only parsing).
Local Notation free_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_hints native_image_ctx) (only parsing).
Local Notation free_hints_spec2 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.free_hints_spec2 native_image_ctx) (only parsing).
Local Notation in_wrange_writable := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.in_wrange_writable native_image_ctx) (only parsing).
Local Notation mem_eq_at := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.mem_eq_at native_image_ctx) (only parsing).
Local Notation site_check_ks_sound := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteB.site_check_ks_sound native_image_ctx) (only parsing).
Local Notation src0_syms_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_syms_ok native_image_ctx) (only parsing).
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
(* DrvFRel: the entry-to-current relation RelF of the frame layer (driveF, DrvFSound.v), LeafRel.Rel generalised to a
   callee entry.  The entry snapshot is (E0, mem0, md0, L0, A0), with the entry's ghost heap gb0, the callee's frame
   size STK below sp0 = atom 0, and KA, the atoms (the entry's registers) every env keeps.
   - footF: the callee's footprint: DKEEP's intervals, errno, and the blocks of gb0;
   - protF: memory from alloc_ceiling up outside the frame [sp0 - STK, sp0), and the image bytes that are neither the
     allocator's statics nor its context nor in footF;
   - okb q: entry block q is not one of gb0's (teardown callees free those), keptF / in_blkK: the entry's other blocks.
   RelF E rs mem md L A gb k says: the env keeps atoms < KA, k >= KA, the model is the entry's up to vmmaps, every
   kept entry block is live at its address with its bytes, every ghost block is a block that is not a kept entry block,
   protF keeps its bytes and writability, the frame and errno are writable, and every write range of rs avoids protF and
   the kept entry blocks.
   Transfers: rel_wr (any change of memory inside the old write ranges and ghost blocks, the run, the scan and the
   memset/memcpy sites are instances), rel_goto (covers_wr: a goto's target writes nowhere the state does not),
   rel_pmF / rel_rnF / rel_freeF (the allocator sites, LeafRel.rel_pm / rel_free retargeted). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YM05 YO10.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0g.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN03 YN3v.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL1a YL1b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX CallF.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import CallK PmGlue PmPre AlPre AvSite PmSiteA PmSiteB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import AlgnB FoldBytes.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs DrvSound Drv2PmSite Drv2Defs LeafWr LeafRel.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LoopCov JoinCov LinFM LinCov.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Drv6Defs Drv6S1 DrvRDefs DrvUDefs DrvVSound DrvFSite2.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.

Lemma errno_okF : errno_check B = true.
Proof. vm_compute. reflexivity. Qed.
Lemma errno_r_img : forall a, errno_r a -> in_img B a /\ ~ static_owned B a /\ ~ (ms_ctx B <= a < ms_ctx B + CTX_SIZE).
Proof. intros a H. exact (errno_check_sound B a errno_okF H). Qed.
Lemma rng_dec : forall lo hi a : Z, (lo <= a < hi) \/ ~ (lo <= a < hi).
Proof. intros lo hi a. destruct (Z_le_gt_dec lo a); destruct (Z_lt_ge_dec a hi); [left; lia | right; lia | right; lia | right; lia]. Qed.

(* renamings that keep the atoms below KA *)
Definition ren_lo (KA : nat) (s : ren) : bool := forallb (fun p => Nat.leb KA (fst p)) s.
Lemma ren_lookup_lo : forall KA s n, ren_lo KA s = true -> (n < KA)%nat -> ren_lookup s n = None.
Proof.
intros KA s n. induction s as [|[m v] s IH]; intros H Hn; [reflexivity|]. cbn [ren_lo forallb fst] in H.
apply andb_prop in H as [H1 H2]. apply Nat.leb_le in H1. cbn [ren_lookup]. destruct (Nat.eqb m n) eqn:E.
- apply Nat.eqb_eq in E. lia.
- exact (IH H2 Hn).
Qed.
Lemma renv_lo : forall KA E s n, ren_lo KA s = true -> (n < KA)%nat -> ew (renv E s) n = ew E n.
Proof. intros KA E s n H Hn. unfold renv. cbn [ew]. rewrite (ren_lookup_lo KA s n H Hn). reflexivity. Qed.

(* a goto's target writes nowhere the state does not: the covers check pairs the regions, bases and write bounds *)
Lemma mem_cov3_wr : forall E s rs rs' a, mem_cov3 s rs rs' = true -> in_wrange (renv E s) rs a -> in_wrange E rs' a.
Proof.
intros E s rs. induction rs as [|r t IH]; intros [|r' t'] a H Ha; cbn [mem_cov3] in H; try discriminate.
- destruct Ha as (x & [] & _).
- apply andb_prop in H as [Hr Ht]. apply in_wrange_cons in Ha as [Ha|Ha].
  + destruct (region_cov3_spec E s r r' Hr) as (Hb & _ & _ & H3 & H4 & _).
    exists r'. split; [left; reflexivity|]. rewrite <- Hb, <- H3, <- H4. exact Ha.
  + destruct (IH t' a Ht Ha) as (x & Hx & Hxa). exists x. split; [right; exact Hx | exact Hxa].
Qed.
Theorem covers_wr {fx : FPState} : forall ps s J L E ms a, ss_covers3L ps s J L = true -> st_okF zsegs E L ms ->
  in_wrange (renv E s) (ss_mem J) a -> in_wrange E (ss_mem L) a.
Proof.
intros ps s J L E ms a H HS Ha. unfold ss_covers3L in H. apply orb_prop in H as [H|H].
- exfalso. exact (lin_unsat_sound E _ (st_okF_facts zsegs E L ms HS) H).
- unfold ss_covers3 in H. repeat rewrite andb_true_iff in H.
  destruct H as (((((((((_ & _) & _) & _) & _) & _) & Hmc) & _) & _) & _).
  exact (mem_cov3_wr E s _ (ss_mem L) a Hmc Ha).
Qed.
Corollary gotoU_wr {fx : FPState} : forall s J L gs fz E ms a, gotoU_ok s J L gs fz = true -> st_okF zsegs E L ms ->
  in_wrange (renv E s) (ss_mem J) a -> in_wrange E (ss_mem L) a.
Proof. intros s J L gs fz E ms a H. unfold gotoU_ok in H. apply andb_prop in H as [H _]. exact (covers_wr _ s J L E ms a H). Qed.

Section R. Context {fx : FPState} {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.

Lemma blk_rangeF : forall L A m md q sz a, MR L A m md -> In (q, sz) (user_blocks A) -> ptr_addr L q <= a < ptr_addr L q + sz ->
  0 <= a < alloc_ceiling /\ ~ in_img B a.
Proof. intros L A m md q sz a HM Hin Ha. exact (blk_range API AX L A m md a HM (ex_intro _ q (ex_intro _ sz (conj Hin Ha)))). Qed.

Section e.
Variables (E0 : env) (mem0 : word -> option byte) (md0 : Model) (L0 : layout) (A0 : astate) (gb0 : list (nat * Z)).
Variables (STK : Z) (KA : nat).

Definition footF (a : Z) : Prop :=
  in_ivl DKEEP a = true \/ errno_r a \/
  (exists a0 s0, In (a0, s0) gb0 /\ bv_unsigned (ew E0 a0) <= a < bv_unsigned (ew E0 a0) + s0).
Definition protF (a : Z) : Prop :=
  (alloc_ceiling <= a < 2 ^ 64 /\ ~ (bv_unsigned (ew E0 0) - STK <= a < bv_unsigned (ew E0 0))) \/
  (in_img B a /\ ~ static_owned B a /\ ~ (ms_ctx B <= a < ms_ctx B + CTX_SIZE) /\ ~ footF a).
Definition okb (q : sptr) : Prop := ~ exists a0 s0, In (a0, s0) gb0 /\ bv_unsigned (ew E0 a0) = ptr_addr L0 q.
Definition keptF (p : sptr) : Prop := (exists sz, In (p, sz) (user_blocks A0)) /\ okb p.
Definition in_blkK (a : Z) : Prop :=
  exists q sz, In (q, sz) (user_blocks A0) /\ okb q /\ ptr_addr L0 q <= a < ptr_addr L0 q + sz.
Definition gblk (E : env) (gb : list (nat * Z)) (a : Z) : Prop :=
  exists a0 s, In (a0, s) gb /\ bv_unsigned (ew E a0) <= a < bv_unsigned (ew E a0) + s.

Definition RelF (E : env) (rs : smem) (mem : word -> option byte) (md : Model) (L : layout) (A : astate)
  (gb : list (nat * Z)) (k : nat) : Prop :=
MR L0 A0 mem0 md0 /\ 0 <= STK /\ alloc_ceiling + STK <= bv_unsigned (ew E0 0) /\ (0 < KA <= k)%nat /\
env_agree KA E0 E /\
(exists vm, md = with_vmmaps vm md0) /\
(forall q sz, In (q, sz) (user_blocks A0) -> okb q -> In (q, sz) (user_blocks A) /\ ptr_addr L q = ptr_addr L0 q) /\
(forall a s, In (a, s) gb -> exists p, In (p, s) (user_blocks A) /\ ptr_addr L p = bv_unsigned (ew E a) /\ ~ keptF p) /\
(forall a, protF a -> mbyte zsegs mem a = mbyte zsegs mem0 a /\ (writable_at zsegs mem0 a <-> writable_at zsegs mem a)) /\
(forall a, in_blkK a -> mbyte zsegs mem a = mbyte zsegs mem0 a) /\
(forall a, (bv_unsigned (ew E0 0) - STK <= a < bv_unsigned (ew E0 0)) \/ errno_r a -> writable_at zsegs mem a) /\
(forall a, in_wrange E rs a -> ~ protF a /\ ~ in_blkK a).

Lemma protF_range : forall a, protF a -> 0 <= a < 2 ^ 64.
Proof.
intros a [(Ha & _)|(Ha & _)].
- pose proof alloc_ceiling_val. pose proof ceil_v. lia.
- pose proof (so_img_hi _ src0_syms_ok a Ha). pose proof alloc_ceiling_val. pose proof ceil_v. lia.
Qed.

Lemma in_blkK_range : forall E rs m md L A gb k a, RelF E rs m md L A gb k -> in_blkK a -> 0 <= a < alloc_ceiling /\ ~ in_img B a.
Proof.
intros E rs m md L A gb k a (HM0 & _) (q & sz & Hq & _ & Ha). exact (blk_rangeF L0 A0 mem0 md0 q sz a HM0 Hq Ha).
Qed.

(* a ghost block is neither protected nor a kept entry block *)
Lemma gblk_ok : forall E rs m md L A gb k a, RelF E rs m md L A gb k -> MR L A m md -> gblk E gb a ->
  ~ protF a /\ ~ in_blkK a /\ 0 <= a < alloc_ceiling /\ ~ in_img B a.
Proof.
intros E rs m md L A gb k a (HM0 & HST & Hsp0 & Hk & HE & HMD & HEB & HGB & HP & HB & HS & HWR) HMR (a0 & s & Hin & Ha).
destruct (HGB a0 s Hin) as (p & Hp & Hpa & Hpk).
destruct (blk_rangeF L A m md p s a HMR Hp ltac:(lia)) as (Hr & Hni).
pose proof alloc_ceiling_val. pose proof ceil_v.
split; [intros [(X & _)|(X & _)]; [lia | exact (Hni X)]|].
split; [|split; [exact Hr | exact Hni]].
intros (q & sz & Hq & Hok & Hqa). destruct (HEB q sz Hq Hok) as (Hq' & Hqa').
assert (Hne : p <> q) by (intros ->; apply Hpk; split; [exists sz; exact Hq | exact Hok]).
apply (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.blk_disj API E0 L A m md p s q sz a HMR Hp Hq' Hne ltac:(lia)). rewrite Hqa'. exact Hqa.
Qed.

(* the general transfer: memory changes only inside the old write ranges and the ghost blocks, the new write ranges
   lie in the old ones or the ghost blocks, the env keeps the atoms below k *)
Lemma rel_wr : forall E E' rs rs' m m' md L A gb k k',
RelF E rs m md L A gb k -> MR L A m md -> HeapInv E L A gb k -> env_agree k E E' -> (k <= k')%nat ->
(forall x : word, ~ in_wrange E rs (bv_unsigned x) -> ~ gblk E gb (bv_unsigned x) -> m' x = m x) ->
(forall a, in_wrange E' rs' a -> in_wrange E rs a \/ gblk E gb a) ->
(forall a, 0 <= a < 2 ^ 64 -> in_wrange E rs a -> ~ gblk E gb a -> writable_at zsegs m a -> writable_at zsegs m' a) ->
RelF E' rs' m' md L A gb k'.
Proof.
intros E E' rs rs' m m' md L A gb k k' HR HMR (HH1 & _ & _) HA Hkk Hm Hw Hwr.
pose proof HR as (HM0 & HST & Hsp0 & Hk & HE & HMD & HEB & HGB & HP & HB & HS & HWR).
pose proof alloc_ceiling_val as ACV. pose proof ceil_v as CV. pose proof errno_v as EV. pose proof (bvu64 (ew E0 0)) as S64.
assert (UN : forall a, 0 <= a < 2 ^ 64 -> ~ in_wrange E rs a -> ~ gblk E gb a ->
  mbyte zsegs m' a = mbyte zsegs m a /\ (writable_at zsegs m a <-> writable_at zsegs m' a)).
{ intros a Ha H1 H2. apply mem_eq_at. apply Hm; rewrite u64_id by exact Ha; assumption. }
split; [exact HM0|]. split; [exact HST|]. split; [exact Hsp0|]. split; [lia|].
split.
{ destruct HE as [HE1 HE2]. destruct HA as [HA1 HA2]. split; [| congruence].
  intros n Hn. rewrite (HA1 n ltac:(lia)). exact (HE1 n Hn). }
split; [exact HMD|]. split; [exact HEB|].
split.
{ intros a s Hin. destruct (HGB a s Hin) as (p & Hp & Hpa & Hpk). exists p. split; [exact Hp|]. split; [|exact Hpk].
  rewrite (proj1 HA a (proj1 (HH1 a s Hin))). exact Hpa. }
split.
{ intros a Ha. destruct (HP a Ha) as [H1 H2].
  assert (Hn1 : ~ in_wrange E rs a) by (intros X; exact (proj1 (HWR a X) Ha)).
  assert (Hn2 : ~ gblk E gb a) by (intros X; exact (proj1 (gblk_ok E rs m md L A gb k a HR HMR X) Ha)).
  destruct (UN a (protF_range a Ha) Hn1 Hn2) as [F1 F2]. rewrite F1. split; [exact H1|]. rewrite H2. exact F2. }
split.
{ intros a Ha. pose proof (in_blkK_range E rs m md L A gb k a HR Ha) as (Hr & _).
  assert (Hn1 : ~ in_wrange E rs a) by (intros X; exact (proj2 (HWR a X) Ha)).
  assert (Hn2 : ~ gblk E gb a) by (intros X; exact (proj1 (proj2 (gblk_ok E rs m md L A gb k a HR HMR X)) Ha)).
  destruct (UN a ltac:(lia) Hn1 Hn2) as [F1 _]. rewrite F1. exact (HB a Ha). }
split.
{ intros a Ha.
  assert (Hr : 0 <= a < 2 ^ 64) by (destruct Ha as [Ha|Ha]; unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.errno_r in Ha; lia).
  assert (Hng : ~ gblk E gb a).
  { intros X. destruct (gblk_ok E rs m md L A gb k a HR HMR X) as (_ & _ & Hlo & Hni).
    destruct Ha as [Ha|Ha]; [lia | exact (Hni (proj1 (errno_r_img a Ha)))]. }
  destruct (in_wrange_dec E rs a) as [Hw0|Hn0].
  - exact (Hwr a Hr Hw0 Hng (HS a Ha)).
  - apply (proj2 (UN a Hr Hn0 Hng)). exact (HS a Ha). }
intros a Ha. destruct (Hw a Ha) as [X|X]; [exact (HWR a X)|].
destruct (gblk_ok E rs m md L A gb k a HR HMR X) as (G1 & G2 & _). exact (conj G1 G2).
Qed.

Lemma rel_coalF : forall E rs m md L A gb k, RelF E rs m md L A gb k -> RelF E (coalesce rs) m md L A gb k.
Proof.
intros E rs m md L A gb k (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & HWR).
do 11 (split; [assumption|]). intros a Ha. exact (HWR a (coalesce_wr E rs a Ha)).
Qed.

(* a run: memory changes only in the state's write ranges, the skeleton is kept *)
Lemma rel_frameF : forall E rs rs' m m' md L A gb k,
RelF E rs m md L A gb k -> MR L A m md -> HeapInv E L A gb k -> frame_of E rs m m' -> skeleton rs' = skeleton rs ->
mem_ok zsegs E m' rs' -> RelF E rs' m' md L A gb k.
Proof.
intros E rs rs' m m' md L A gb k HR HMR HH Hfr Hsk HM'.
apply (rel_wr E E rs rs' m m' md L A gb k k HR HMR HH (env_agree_refl k E) (le_n _)).
- intros x Hx _. exact (Hfr x Hx).
- intros a Ha. left. exact (in_wrange_skeleton E rs' rs a Hsk Ha).
- intros a _ Ha _ _. apply (in_wrange_writable E m' rs' a HM'). exact (in_wrange_skeleton E rs rs' a (eq_sym Hsk) Ha).
Qed.

(* the env changes, memory does not *)
Lemma rel_env : forall E E' rs m md L A gb k k',
RelF E rs m md L A gb k -> MR L A m md -> HeapInv E L A gb k -> env_agree k E E' -> (k <= k')%nat ->
mem_atoms_lt k rs = true -> RelF E' rs m md L A gb k'.
Proof.
intros E E' rs m md L A gb k k' HR HMR HH HA Hkk Hat.
apply (rel_wr E E' rs rs m m md L A gb k k' HR HMR HH HA Hkk).
- intros x _ _. reflexivity.
- intros a Ha. left. exact (in_wrange_agree k E E' rs a HA Hat Ha).
- intros a _ _ _ H. exact H.
Qed.

(* memset / memcpy into a ghost block (DrvFSite2.wfr) *)
Lemma rel_wfr : forall E E' rs rs' m m' md L A gb k k',
RelF E rs m md L A gb k -> MR L A m md -> HeapInv E L A gb k -> env_agree k E E' -> (k <= k')%nat ->
wfr E gb rs E' rs' m m' -> RelF E' rs' m' md L A gb k'.
Proof.
intros E E' rs rs' m m' md L A gb k k' HR HMR HH HA Hkk (nq & sz & Hin & Hm & Hw).
apply (rel_wr E E' rs rs' m m' md L A gb k k' HR HMR HH HA Hkk).
- intros x _ Hg. apply Hm. intros X. apply Hg. exists nq, sz. split; [exact Hin | exact X].
- intros a Ha. destruct (Hw a Ha) as [X|X]; [left; exact X | right; exists nq, sz; split; [exact Hin | exact X]].
- intros a Hr _ Hg Hwa. destruct (mem_eq_at m m' a) as [_ F2]; [| exact (proj1 F2 Hwa)].
  apply Hm. rewrite u64_id by exact Hr. intros X. apply Hg. exists nq, sz. split; [exact Hin | exact X].
Qed.

(* a goto: the renaming keeps the atoms below KA and the ghost heap's; the target's write ranges lie in the state's *)
Lemma rel_goto : forall s J L gs fz E ms m md Ly A k k',
RelF E (ss_mem L) m md Ly A (gbx E gs) k -> gotoU_ok s J L gs fz = true -> st_okF zsegs E L ms -> ren_lo KA s = true ->
(KA <= k')%nat -> RelF (renv E s) (ss_mem J) m md Ly A (gbx (renv E s) gs) k'.
Proof.
intros s J L gs fz E ms m md Ly A k k' (HM0 & HST & Hsp0 & Hk & HE & HMD & HEB & HGB & HP & HB & HS & HWR) Hg HSt Hs Hk'.
pose proof Hg as Hg'. unfold gotoU_ok in Hg'. apply andb_prop in Hg' as [Hc _].
destruct (ss_covers3L_sound zsegs _ s J L E ms Hc HSt) as (_ & Hfix & Hed).
assert (HG : gbx (renv E s) gs = gbx E gs)
  by (apply gbx_ren; [intros n Hn; apply Hfix; rewrite !in_app_iff; tauto | exact Hed]).
rewrite HG.
split; [exact HM0|]. split; [exact HST|]. split; [exact Hsp0|]. split; [lia|].
split.
{ split; [| cbn [renv ed]; exact (proj2 HE)]. intros n Hn. rewrite (renv_lo KA E s n Hs Hn). exact (proj1 HE n Hn). }
split; [exact HMD|]. split; [exact HEB|].
split.
{ intros a z Hin. destruct (HGB a z Hin) as (p & Hp & Hpa & Hpk). exists p. split; [exact Hp|]. split; [|exact Hpk].
  rewrite Hfix; [exact Hpa|]. rewrite !in_app_iff. left. rewrite <- (map_fst_gbx E gs). exact (in_map fst _ _ Hin). }
split; [exact HP|]. split; [exact HB|]. split; [exact HS|].
intros a Ha. apply HWR. exact (gotoU_wr s J L gs fz E ms a Hg HSt Ha).
Qed.

(* ---------- the allocator sites ---------- *)
Lemma notkept_new : forall A A' b1 b2 q n, WF A' -> user_blocks A' = b1 ++ (q, n) :: b2 -> user_blocks A = b1 ++ b2 ->
  (forall q0 sz0, In (q0, sz0) (user_blocks A0) -> okb q0 -> In (q0, sz0) (user_blocks A)) -> ~ keptF q.
Proof.
intros A A' b1 b2 q n HW' Hb1 Hb2 HEB ((sz0 & Hq0) & Hok).
pose proof (user_block_ptrs_NoDup A' HW') as ND. rewrite Hb1 in ND. apply (notin_split b1 b2 q n ND).
rewrite <- Hb2. apply in_map_iff. exists (q, sz0). split; [reflexivity | exact (HEB q sz0 Hq0 Hok)].
Qed.

(* a new block (posix_memalign, realloc(NULL)) avoids protF and the kept entry blocks *)
Lemma newblk_ok : forall L' A' m' md' q n a, MR L' A' m' md' -> In (q, n) (user_blocks A') -> ~ keptF q ->
  (forall q0 sz0, In (q0, sz0) (user_blocks A0) -> okb q0 -> In (q0, sz0) (user_blocks A') /\ ptr_addr L' q0 = ptr_addr L0 q0) ->
  ptr_addr L' q <= a < ptr_addr L' q + n -> ~ protF a /\ ~ in_blkK a.
Proof.
intros L' A' m' md' q n a HMR' Hin' Hqn HEB' Ha.
destruct (blk_rangeF L' A' m' md' q n a HMR' Hin' Ha) as (Hr & Hni).
pose proof alloc_ceiling_val. pose proof ceil_v.
split; [intros [(X & _)|(X & _)]; [lia | exact (Hni X)]|].
intros (q0 & sz0 & Hq0 & Hok & Hq0a). destruct (HEB' q0 sz0 Hq0 Hok) as (H3 & H4).
assert (Hne : q <> q0) by (intros <-; apply Hqn; split; [exists sz0; exact Hq0 | exact Hok]).
apply (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.blk_disj API E0 L' A' m' md' q n q0 sz0 a HMR' Hin' H3 Hne Ha). rewrite H4. exact Hq0a.
Qed.

(* the frame and errno stay writable across a call with the frame clause of DrvFSite1 / LeafSite *)
Lemma frame_writable : forall (m1 m' : word -> option byte) lo hi (X : Z -> Prop),
  0 <= STK -> alloc_ceiling + STK <= bv_unsigned (ew E0 0) ->
  (forall a, (bv_unsigned (ew E0 0) - STK <= a < bv_unsigned (ew E0 0)) \/ errno_r a -> writable_at zsegs m1 a) ->
  (forall a, (alloc_ceiling <= a < 2 ^ 64 \/ (in_img B a /\ ~ static_owned B a /\ ~ (ms_ctx B <= a < ms_ctx B + CTX_SIZE))) ->
    ~ (lo <= a < hi) -> ~ (errno_addr B <= a < errno_addr B + 4) -> ~ X a ->
    mbyte zsegs m' a = mbyte zsegs m1 a /\ (writable_at zsegs m1 a <-> writable_at zsegs m' a)) ->
  (forall a, (lo <= a < hi) \/ (errno_addr B <= a < errno_addr B + 4) -> writable_at zsegs m' a) ->
  (forall a, X a -> writable_at zsegs m' a) ->
  (forall a, X a \/ ~ X a) ->
  forall a, (bv_unsigned (ew E0 0) - STK <= a < bv_unsigned (ew E0 0)) \/ errno_r a -> writable_at zsegs m' a.
Proof.
intros m1 m' lo hi X HST Hsp0 HS FA FS FL Xd a Ha.
pose proof (bvu64 (ew E0 0)).
destruct (rng_dec lo hi a) as [Y|Y]; [apply FS; left; exact Y|].
destruct (rng_dec (errno_addr B) (errno_addr B + 4) a) as [Z|Z]; [apply FS; right; exact Z|].
destruct (Xd a) as [W|W]; [exact (FL a W)|].
destruct Ha as [Ha|Ha]; [| exfalso; exact (Z Ha)].
destruct (FA a ltac:(left; lia) Y Z W) as [_ F2]. apply F2. apply HS. left. exact Ha.
Qed.

Section s.
Let sp0 := bv_unsigned (ew E0 0).

(* posix_memalign: a block (q, n) with the state's region of size pi_n pi <= n *)
Lemma rel_pmF : forall E s1 m1 md L A gb k pi n q A' L' m' md' regs' g gbk,
RelF E (ss_mem s1) m1 md L A gb k -> HeapInv E L A gb k ->
site_check_ks B s1 PM_ENTRY (pi_ra pi) (pi_sp pi) (pi_slot pi) DKEEP gbk k (pi_l0 pi) (pi_l1 pi) = true ->
pi_l0 pi = precall DKEEP (pi_sp pi) PM_STACK (ss_mem s1) -> pi_l1 pi = flat_map (split_slot (pi_slot pi)) (pi_l0 pi) ->
drv_add_statics B (map snd (pi_l1 pi)) (k + 16) = Some (pi_rs2 pi) -> add_tabs (pi_rs2 pi) = Some (pi_rt2 pi) ->
0 < pi_n pi <= n ->
MR L' A' m' md' -> WF A' ->
(exists vm', md' = with_vmmaps vm' md) ->
(forall p sz, In (p, sz) (user_blocks A) -> In (p, sz) (user_blocks A') /\ ptr_addr L' p = ptr_addr L p) ->
(forall p sz i, In (p, sz) (user_blocks A) -> 0 <= i < sz ->
  mbyte zsegs m' (ptr_addr L p + i) = mbyte zsegs m1 (ptr_addr L p + i)) ->
(exists b1 b2, user_blocks A' = b1 ++ (q, n) :: b2 /\ user_blocks A = b1 ++ b2) ->
(forall a, (alloc_ceiling <= a < 2 ^ 64 \/ (in_img B a /\ ~ static_owned B a /\ ~ (ms_ctx B <= a < ms_ctx B + CTX_SIZE))) ->
  ~ (bv_unsigned (ew E 0) + pi_sp pi - PM_STACK <= a < bv_unsigned (ew E 0) + pi_sp pi) ->
  ~ (errno_addr B <= a < errno_addr B + 4) ->
  ~ (bv_unsigned (ew E 0) + pi_slot pi <= a < bv_unsigned (ew E 0) + pi_slot pi + 8) ->
  mbyte zsegs m' a = mbyte zsegs m1 a /\ (writable_at zsegs m1 a <-> writable_at zsegs m' a)) ->
(forall a, (bv_unsigned (ew E 0) + pi_sp pi - PM_STACK <= a < bv_unsigned (ew E 0) + pi_sp pi) \/
  (errno_addr B <= a < errno_addr B + 4) -> writable_at zsegs m' a) ->
(forall a, bv_unsigned (ew E 0) + pi_slot pi <= a < bv_unsigned (ew E 0) + pi_slot pi + 8 -> writable_at zsegs m' a) ->
RelF (pm_env E k regs' g (ptr_addr L' q)) (pm_some_mem pi k) m' md' L' A' (((k + 17)%nat, n) :: gb) (k + KSTEP).
Proof.
intros E s1 m1 md L A gb k pi n q A' L' m' md' regs' g gbk (HM0 & HST & Hsp0 & Hk & HE & HMD & HEB & HGB & HP & HB & HS & HWR)
  (HH1 & HND & HDA) Hck Hl0 Hl1 Hrs2 Hrt2 Hn HMR' HW' Hvm Hkeep Hbk (b1 & b2 & Hb1 & Hb2) FA FS FL.
set (E2 := pm_env E k regs' g (ptr_addr L' q)).
pose proof alloc_ceiling_val as ACV. pose proof ceil_v as CV. pose proof errno_v as EV.
assert (HA2 : env_agree k E E2) by apply pm_env_agree.
destruct (site_check_ks_sound B _ _ _ _ _ _ _ _ _ _ Hck) as (Hck0 & _ & Hma1 & _ & _ & _ & _ & _ & _ & _ &
  (rw & Hrw & Hrwb & Hrw1 & Hrw2) & _).
destruct (site_check_k_sound B PM_STACK _ _ _ _ _ _ _ _ Hck0) as (_ & _ & _ & Hcp & _).
destruct (cpk_frame PM_STACK s1 (pi_sp pi) Hcp) as (rf & Hrf & Hrfb & Hrf1 & Hrf2).
assert (Hin' : In (q, n) (user_blocks A')) by (rewrite Hb1; apply in_or_app; right; left; reflexivity).
assert (HEB' : forall q0 sz0, In (q0, sz0) (user_blocks A0) -> okb q0 -> In (q0, sz0) (user_blocks A') /\ ptr_addr L' q0 = ptr_addr L0 q0).
{ intros q0 sz0 Hq0 Hok. destruct (HEB q0 sz0 Hq0 Hok) as (H1 & H2). destruct (Hkeep q0 sz0 H1) as (H3 & H4).
  split; [exact H3 | congruence]. }
assert (Hqn : ~ keptF q)
  by exact (notkept_new A A' b1 b2 q n HW' Hb1 Hb2 (fun q0 sz0 Hq0 Hok => proj1 (HEB q0 sz0 Hq0 Hok))).
destruct (mr_blocks B MR LAWS L' A' m' md' q n 0 HMR' Hin' ltac:(lia)) as (_ & Hq1 & Hq2 & _).
assert (E2q : bv_unsigned (ew E2 (k + 17)) = ptr_addr L' q) by (unfold E2, pm_env; rewrite ew_ewset_same, u64_id by lia; reflexivity).
assert (CALLEE : forall a, bv_unsigned (ew E 0) + pi_sp pi - PM_STACK <= a < bv_unsigned (ew E 0) + pi_sp pi ->
  in_wrange E (ss_mem s1) a) by (intros a Ha; apply (frame_wr E0 E _ rf (pi_sp pi - PM_STACK) (pi_sp pi) a Hrf Hrfb Hrf1 Hrf2); lia).
assert (SLOT : forall a, bv_unsigned (ew E 0) + pi_slot pi <= a < bv_unsigned (ew E 0) + pi_slot pi + 8 ->
  in_wrange E (ss_mem s1) a) by (intros a Ha; apply (frame_wr E0 E _ rw (pi_slot pi) (pi_slot pi + 8) a Hrw Hrwb Hrw1 Hrw2); lia).
assert (NE : forall a, protF a -> ~ (errno_addr B <= a < errno_addr B + 4)).
{ intros a [(X & _)|(_ & _ & _ & X)] Y; [lia | apply X; right; left; exact Y]. }
split; [exact HM0|]. split; [exact HST|]. split; [exact Hsp0|]. split; [unfold KSTEP; lia|].
split.
{ split; [| rewrite (proj2 HA2); exact (proj2 HE)]. intros n0 Hn0. unfold E2. rewrite pm_env_keeps by lia. exact (proj1 HE n0 Hn0). }
split; [destruct HMD as (vm & ->); destruct Hvm as (vm' & ->); exists vm'; apply with_vmmaps_twice|].
split; [exact HEB'|].
split.
{ intros a s [Ea|Hin].
  - injection Ea as <- <-. exists q. split; [exact Hin'|]. split; [symmetry; exact E2q | exact Hqn].
  - destruct (HGB a s Hin) as (p & Hp & Hpa & Hpn). destruct (Hkeep p s Hp) as (Hp' & Hpa').
    exists p. split; [exact Hp'|]. split; [| exact Hpn]. rewrite Hpa', Hpa. unfold E2. rewrite pm_env_keeps; [reflexivity|].
    exact (proj1 (HH1 a s Hin)). }
split.
{ intros a Ha. destruct (HP a Ha) as [H1 H2].
  assert (Hnc : ~ (bv_unsigned (ew E 0) + pi_sp pi - PM_STACK <= a < bv_unsigned (ew E 0) + pi_sp pi))
    by (intros X; exact (proj1 (HWR a (CALLEE a X)) Ha)).
  assert (Hns : ~ (bv_unsigned (ew E 0) + pi_slot pi <= a < bv_unsigned (ew E 0) + pi_slot pi + 8))
    by (intros X; exact (proj1 (HWR a (SLOT a X)) Ha)).
  assert (Hc : alloc_ceiling <= a < 2 ^ 64 \/ (in_img B a /\ ~ static_owned B a /\ ~ (ms_ctx B <= a < ms_ctx B + CTX_SIZE)))
    by (destruct Ha as [(X & _)|(X1 & X2 & X3 & _)]; [left; exact X | right; auto]).
  destruct (FA a Hc Hnc (NE a Ha) Hns) as [F1 F2]. rewrite F1. split; [exact H1|]. rewrite H2. exact F2. }
split.
{ intros a Ha. destruct Ha as (q0 & sz0 & Hq0 & Hok & Ha). destruct (HEB q0 sz0 Hq0 Hok) as (H1 & H2).
  replace a with (ptr_addr L q0 + (a - ptr_addr L q0)) by lia. rewrite (Hbk q0 sz0 (a - ptr_addr L q0) H1 ltac:(lia)).
  replace (ptr_addr L q0 + (a - ptr_addr L q0)) with a by lia. apply HB. exists q0, sz0. auto. }
split.
{ apply (frame_writable m1 m' (bv_unsigned (ew E 0) + pi_sp pi - PM_STACK) (bv_unsigned (ew E 0) + pi_sp pi)
    (fun a => bv_unsigned (ew E 0) + pi_slot pi <= a < bv_unsigned (ew E 0) + pi_slot pi + 8) HST Hsp0 HS FA FS FL).
  intros a. apply rng_dec. }
intros a Ha. unfold pm_some_mem in Ha. apply in_wrange_cons in Ha as [Ha|Ha]; [|apply in_wrange_cons in Ha as [Ha|Ha]].
- unfold wblock_region in Ha. cbn [r_base r_wlo r_whi base_val] in Ha. try fold E2 in Ha. rewrite E2q in Ha.
  exact (newblk_ok L' A' m' md' q n a HMR' Hin' Hqn HEB' ltac:(lia)).
- unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteB.slot_region in Ha. cbn [r_base r_wlo r_whi base_val] in Ha.
  rewrite (proj1 HA2 0%nat ltac:(lia)) in Ha. apply HWR, SLOT. lia.
- apply HWR. apply (in_wrange_dom E (map snd (pi_l0 pi))); [rewrite Hl0; apply wdom_skel, precall_skel|].
  apply (in_wrange_dom E (map snd (pi_l1 pi))); [rewrite Hl1; apply split_slot_dom|].
  apply (in_wrange_agree k E E2 _ a HA2 Hma1).
  apply (in_wrange_dom E2 (pi_rt2 pi)); [| exact Ha].
  apply wdom_skel. rewrite (add_tabs_skel _ _ Hrt2). exact (drv_add_statics_skel _ _ _ _ Hrs2).
Qed.

(* realloc(NULL, n): a block (q, n) with the state's region of size ri_n ri <= n *)
Lemma rel_rnF : forall E s1 m1 md L A gb k ri n q A' L' m' md' regs' g gbk,
RelF E (ss_mem s1) m1 md L A gb k -> HeapInv E L A gb k ->
site_check_k B REALLOC_STACK s1 REA_PC (ri_ra ri) (ri_sp ri) DKEEP gbk k (ri_l1 ri) = true ->
ri_l1 ri = precall DKEEP (ri_sp ri) REALLOC_STACK (ss_mem s1) ->
drv_add_statics B (map snd (ri_l1 ri)) (k + 16) = Some (ri_rs2 ri) -> add_tabs (ri_rs2 ri) = Some (ri_rt2 ri) ->
0 < ri_n ri <= n ->
MR L' A' m' md' -> WF A' ->
(exists vm', md' = with_vmmaps vm' md) ->
(forall p sz, In (p, sz) (user_blocks A) -> In (p, sz) (user_blocks A') /\ ptr_addr L' p = ptr_addr L p) ->
(forall p sz i, In (p, sz) (user_blocks A) -> 0 <= i < sz ->
  mbyte zsegs m' (ptr_addr L p + i) = mbyte zsegs m1 (ptr_addr L p + i)) ->
getr regs' 10%bv = Z_to_bv 64 (ptr_addr L' q) ->
(exists b1 b2, user_blocks A' = b1 ++ (q, n) :: b2 /\ user_blocks A = b1 ++ b2) ->
(forall a, (alloc_ceiling <= a < 2 ^ 64 \/ (in_img B a /\ ~ static_owned B a /\ ~ (ms_ctx B <= a < ms_ctx B + CTX_SIZE))) ->
  ~ (bv_unsigned (ew E 0) + ri_sp ri - REALLOC_STACK <= a < bv_unsigned (ew E 0) + ri_sp ri) ->
  ~ (errno_addr B <= a < errno_addr B + 4) ->
  mbyte zsegs m' a = mbyte zsegs m1 a /\ (writable_at zsegs m1 a <-> writable_at zsegs m' a)) ->
(forall a, (bv_unsigned (ew E 0) + ri_sp ri - REALLOC_STACK <= a < bv_unsigned (ew E 0) + ri_sp ri) \/
  (errno_addr B <= a < errno_addr B + 4) -> writable_at zsegs m' a) ->
RelF (post_env E k regs' g) (wblock_region (k + 4) (ri_n ri) [] :: ri_rt2 ri) m' md' L' A' (((k + 4)%nat, n) :: gb) (k + KSTEP).
Proof.
intros E s1 m1 md L A gb k ri n q A' L' m' md' regs' g gbk (HM0 & HST & Hsp0 & Hk & HE & HMD & HEB & HGB & HP & HB & HS & HWR)
  (HH1 & HND & HDA) Hck Hl1 Hrs2 Hrt2 Hn HMR' HW' Hvm Hkeep Hbk Ha0 (b1 & b2 & Hb1 & Hb2) FA FS.
set (E2 := post_env E k regs' g).
pose proof alloc_ceiling_val as ACV. pose proof ceil_v as CV. pose proof errno_v as EV.
assert (HA2 : env_agree k E E2) by apply post_env_agree.
destruct (site_check_k_sound B REALLOC_STACK _ _ _ _ _ _ _ _ Hck) as (_ & _ & _ & Hcp & _ & _ & _ & _ & Hma & _).
destruct (cpk_frame REALLOC_STACK s1 (ri_sp ri) Hcp) as (rf & Hrf & Hrfb & Hrf1 & Hrf2).
assert (Hin' : In (q, n) (user_blocks A')) by (rewrite Hb1; apply in_or_app; right; left; reflexivity).
assert (HEB' : forall q0 sz0, In (q0, sz0) (user_blocks A0) -> okb q0 -> In (q0, sz0) (user_blocks A') /\ ptr_addr L' q0 = ptr_addr L0 q0).
{ intros q0 sz0 Hq0 Hok. destruct (HEB q0 sz0 Hq0 Hok) as (H1 & H2). destruct (Hkeep q0 sz0 H1) as (H3 & H4).
  split; [exact H3 | congruence]. }
assert (Hqn : ~ keptF q)
  by exact (notkept_new A A' b1 b2 q n HW' Hb1 Hb2 (fun q0 sz0 Hq0 Hok => proj1 (HEB q0 sz0 Hq0 Hok))).
destruct (mr_blocks B MR LAWS L' A' m' md' q n 0 HMR' Hin' ltac:(lia)) as (_ & Hq1 & Hq2 & _).
assert (E2q : bv_unsigned (ew E2 (k + 4)) = ptr_addr L' q) by (unfold E2; rewrite post_env_a0, Ha0; apply u64_id; lia).
assert (CALLEE : forall a, bv_unsigned (ew E 0) + ri_sp ri - REALLOC_STACK <= a < bv_unsigned (ew E 0) + ri_sp ri ->
  in_wrange E (ss_mem s1) a) by (intros a Ha; apply (frame_wr E0 E _ rf (ri_sp ri - REALLOC_STACK) (ri_sp ri) a Hrf Hrfb Hrf1 Hrf2); lia).
assert (NE : forall a, protF a -> ~ (errno_addr B <= a < errno_addr B + 4)).
{ intros a [(X & _)|(_ & _ & _ & X)] Y; [lia | apply X; right; left; exact Y]. }
split; [exact HM0|]. split; [exact HST|]. split; [exact Hsp0|]. split; [unfold KSTEP; lia|].
split.
{ split; [| rewrite (proj2 HA2); exact (proj2 HE)]. intros n0 Hn0. unfold E2. rewrite post_env_keeps by lia. exact (proj1 HE n0 Hn0). }
split; [destruct HMD as (vm & ->); destruct Hvm as (vm' & ->); exists vm'; apply with_vmmaps_twice|].
split; [exact HEB'|].
split.
{ intros a s [Ea|Hin].
  - injection Ea as <- <-. exists q. split; [exact Hin'|]. split; [symmetry; exact E2q | exact Hqn].
  - destruct (HGB a s Hin) as (p & Hp & Hpa & Hpn). destruct (Hkeep p s Hp) as (Hp' & Hpa').
    exists p. split; [exact Hp'|]. split; [| exact Hpn]. rewrite Hpa', Hpa. unfold E2. rewrite post_env_keeps; [reflexivity|].
    exact (proj1 (HH1 a s Hin)). }
split.
{ intros a Ha. destruct (HP a Ha) as [H1 H2].
  assert (Hnc : ~ (bv_unsigned (ew E 0) + ri_sp ri - REALLOC_STACK <= a < bv_unsigned (ew E 0) + ri_sp ri))
    by (intros X; exact (proj1 (HWR a (CALLEE a X)) Ha)).
  assert (Hc : alloc_ceiling <= a < 2 ^ 64 \/ (in_img B a /\ ~ static_owned B a /\ ~ (ms_ctx B <= a < ms_ctx B + CTX_SIZE)))
    by (destruct Ha as [(X & _)|(X1 & X2 & X3 & _)]; [left; exact X | right; auto]).
  destruct (FA a Hc Hnc (NE a Ha)) as [F1 F2]. rewrite F1. split; [exact H1|]. rewrite H2. exact F2. }
split.
{ intros a Ha. destruct Ha as (q0 & sz0 & Hq0 & Hok & Ha). destruct (HEB q0 sz0 Hq0 Hok) as (H1 & H2).
  replace a with (ptr_addr L q0 + (a - ptr_addr L q0)) by lia. rewrite (Hbk q0 sz0 (a - ptr_addr L q0) H1 ltac:(lia)).
  replace (ptr_addr L q0 + (a - ptr_addr L q0)) with a by lia. apply HB. exists q0, sz0. auto. }
split.
{ apply (frame_writable m1 m' (bv_unsigned (ew E 0) + ri_sp ri - REALLOC_STACK) (bv_unsigned (ew E 0) + ri_sp ri)
    (fun _ => False) HST Hsp0 HS); [| exact FS | intros a []| intros a; right; intros []].
  intros a Ha Hx Hy _. exact (FA a Ha Hx Hy). }
intros a Ha. apply in_wrange_cons in Ha as [Ha|Ha].
- unfold wblock_region in Ha. cbn [r_base r_wlo r_whi base_val] in Ha. try fold E2 in Ha. rewrite E2q in Ha.
  exact (newblk_ok L' A' m' md' q n a HMR' Hin' Hqn HEB' ltac:(lia)).
- apply HWR. apply (in_wrange_dom E (map snd (ri_l1 ri))); [rewrite Hl1; apply wdom_skel, precall_skel|].
  apply (in_wrange_agree k E E2 _ a HA2 Hma).
  apply (in_wrange_dom E2 (ri_rt2 ri)); [| exact Ha].
  apply wdom_skel. rewrite (add_tabs_skel _ _ Hrt2). exact (drv_add_statics_skel _ _ _ _ Hrs2).
Qed.

(* a free site: the freed block is a ghost block, so not a kept entry block *)
Lemma rel_freeF : forall E s1 m1 md L A gb k fi p n A' L' m' md' regs' g,
RelF E (ss_mem s1) m1 md L A gb k -> HeapInv E L A gb k -> MR L A m1 md ->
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
RelF (post_env E k regs' g) (fi_rt2 fi) m' md' L' A' (drop_gb (fi_kb fi) gb) (k + KSTEP).
Proof.
intros E s1 m1 md L A gb k fi p n A' L' m' md' regs' g (HM0 & HST & Hsp0 & Hk & HE & HMD & HEB & HGB & HP & HB & HS & HWR)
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
  in_wrange E (ss_mem s1) a) by (intros a Ha; apply (frame_wr E0 E _ rf (fi_sp fi - ALLOC_STACK) (fi_sp fi) a Hrf Hrfb Hrf1 Hrf2); lia).
assert (Hkb := blk_size_In _ _ _ Hbsz).
assert (Hpn : ~ keptF p).
{ intros Hkp. destruct (HGB _ _ Hkb) as (p2 & Hp2 & Hp2a & Hp2n). destruct (HH1 _ _ Hkb) as (_ & Hn0 & _).
  assert (Hne : p <> p2) by (intros <-; exact (Hp2n Hkp)).
  apply (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.blk_disj API E0 L A m1 md p n p2 n (ptr_addr L p) HMR Hp Hp2 Hne ltac:(lia)). lia. }
assert (ENT : forall q0 sz0, In (q0, sz0) (user_blocks A0) -> okb q0 -> q0 <> p)
  by (intros q0 sz0 Hq0 Hok ->; apply Hpn; split; [exists sz0; exact Hq0 | exact Hok]).
assert (NE : forall a, protF a -> ~ (errno_addr B <= a < errno_addr B + 4)).
{ intros a [(X & _)|(_ & _ & _ & X)] Y; [lia | apply X; right; left; exact Y]. }
split; [exact HM0|]. split; [exact HST|]. split; [exact Hsp0|]. split; [unfold KSTEP; lia|].
split.
{ split; [| rewrite (proj2 HA2); exact (proj2 HE)]. intros n0 Hn0. unfold E2. rewrite post_env_keeps by lia. exact (proj1 HE n0 Hn0). }
split; [destruct HMD as (vm & ->); destruct Hvm as (vm' & ->); exists vm'; apply with_vmmaps_twice|].
split.
{ intros q0 sz0 Hq0 Hok. destruct (HEB q0 sz0 Hq0 Hok) as (H1 & H2). destruct (Hkeep q0 sz0 H1 (ENT q0 sz0 Hq0 Hok)) as (H3 & H4).
  split; [exact H3 | congruence]. }
split.
{ intros a s Hin. unfold drop_gb in Hin. apply filter_In in Hin as [Hin Hne]. cbn [fst] in Hne.
  apply negb_true_iff, Nat.eqb_neq in Hne.
  destruct (HGB a s Hin) as (p' & Hp' & Hp'a & Hp'n).
  assert (Hpp : p' <> p).
  { intros ->. apply (HDA a s (fi_kb fi) n Hin Hkb Hne). rewrite <- Hp'a, <- Hpa. reflexivity. }
  destruct (Hkeep p' s Hp' Hpp) as (H1 & H2). exists p'. split; [exact H1|]. split; [| exact Hp'n].
  rewrite H2, Hp'a. unfold E2. rewrite post_env_keeps; [reflexivity|]. exact (proj1 (HH1 a s Hin)). }
split.
{ intros a Ha. destruct (HP a Ha) as [H1 H2].
  assert (Hnc : ~ (bv_unsigned (ew E 0) + fi_sp fi - ALLOC_STACK <= a < bv_unsigned (ew E 0) + fi_sp fi))
    by (intros X; exact (proj1 (HWR a (CALLEE a X)) Ha)).
  assert (Hc : alloc_ceiling <= a < 2 ^ 64 \/ (in_img B a /\ ~ static_owned B a /\ ~ (ms_ctx B <= a < ms_ctx B + CTX_SIZE)))
    by (destruct Ha as [(X & _)|(X1 & X2 & X3 & _)]; [left; exact X | right; auto]).
  destruct (FA a Hc Hnc (NE a Ha)) as [F1 F2]. rewrite F1. split; [exact H1|]. rewrite H2. exact F2. }
split.
{ intros a Ha. destruct Ha as (q0 & sz0 & Hq0 & Hok & Ha). destruct (HEB q0 sz0 Hq0 Hok) as (H1 & H2).
  replace a with (ptr_addr L q0 + (a - ptr_addr L q0)) by lia.
  rewrite (Hbk q0 sz0 (a - ptr_addr L q0) H1 (ENT q0 sz0 Hq0 Hok) ltac:(lia)).
  replace (ptr_addr L q0 + (a - ptr_addr L q0)) with a by lia. apply HB. exists q0, sz0. auto. }
split.
{ apply (frame_writable m1 m' (bv_unsigned (ew E 0) + fi_sp fi - ALLOC_STACK) (bv_unsigned (ew E 0) + fi_sp fi)
    (fun _ => False) HST Hsp0 HS); [| exact FS | intros a []| intros a; right; intros []].
  intros a Ha Hx Hy _. exact (FA a Ha Hx Hy). }
clearbody E2. intros a Ha. apply HWR.
apply (in_wrange_dom E (map snd (precall DKEEP (fi_sp fi) ALLOC_STACK (ss_mem s1)))); [apply wdom_skel, precall_skel|].
apply (in_wrange_dom E (map snd (fi_l1 fi))); [rewrite Hl1; apply filter_snd_dom|].
apply (in_wrange_agree k E E2 _ a HA2 Hma).
apply (in_wrange_dom E2 (fi_rt2 fi)); [| exact Ha].
apply wdom_skel. rewrite (add_tabs_skel _ _ Hrt2). exact (drv_add_statics_skel _ _ _ _ Hrs2).
Qed.
End s.
End e.
End R.

Print Assumptions rel_wr.
Print Assumptions rel_goto.
Print Assumptions rel_pmF.
Print Assumptions rel_rnF.
Print Assumptions rel_freeF.

End NativeWorldImage.
