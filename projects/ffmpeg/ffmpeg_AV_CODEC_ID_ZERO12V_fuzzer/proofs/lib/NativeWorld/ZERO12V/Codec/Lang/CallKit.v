(* Experiment 15: reusable pieces for composing allocating calls in FnForm2 (machine-memory form of call_site_k's
   continuation for allocation contracts, the scratch view and hframe for it, call_pre_k after initialisation). *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0k.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps Hoare SeqExec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YO0g YO0q.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require YN0c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AlProof AlPre AlGlue PostK PmPre PmGlue AlBig4 Mset0.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import MRUser FnInv.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import Gb2Refuse.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import CallSiteK.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AvPreAll AvmzRun AvmzRun2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc Require Import PmBridge AvBridgeAll Avmz.
Import ListNotations.
Open Scope Z_scope.


Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section d. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.

(* ---------- memory agreement at one address ---------- *)
Definition eqv (m m' : word -> option byte) (a : Z) : Prop :=
  mbyte zsegs m' a = mbyte zsegs m a /\ (writable_at zsegs m a <-> writable_at zsegs m' a).
Lemma eqv_refl : forall m a, eqv m m a. Proof. intros; split; [reflexivity | tauto]. Qed.
Lemma eqv_trans : forall m1 m2 m3 a, eqv m1 m2 a -> eqv m2 m3 a -> eqv m1 m3 a.
Proof. intros m1 m2 m3 a [A1 A2] [B1 B2]. split; [congruence | tauto]. Qed.
Lemma eqv_sym : forall m1 m2 a, eqv m1 m2 a -> eqv m2 m1 a.
Proof. intros m1 m2 a [A1 A2]. split; [congruence | tauto]. Qed.
Lemma eqv_w : forall (m m' : word -> option byte) a, m' (Z_to_bv 64 a) = m (Z_to_bv 64 a) -> eqv m m' a.
Proof. intros m m' a H. exact (mb_eq m m' a H). Qed.

(* ---------- facts of this image ---------- *)
Lemma img_rng : forall a, in_img B a -> AX_page_ro <= a < AX_page_end.
Proof. intros a H. exact (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.B1_img_range a H). Qed.
Lemma errno_img : forall a, errno_addr B <= a < errno_addr B + 4 -> in_img B a.
Proof. intros a He. exact (proj1 (errno_check_sound B _ OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0k.src0_errno_check He)). Qed.
Lemma errno_blk : forall L A m md p n i, MR L A m md -> In (p, n) (user_blocks A) -> 0 <= i < n ->
  ~ (errno_addr B <= ptr_addr L p + i < errno_addr B + 4).
Proof. intros L A m md p n i HMR Hin Hi He. exact (ax_blocks_img AX L A m md p n i HMR Hin Hi (errno_img _ He)). Qed.

(* allocator context (state-independent) and plain image data *)
Definition ctxX (a : Z) : Prop := ms_ctx B <= a < ms_ctx B + CTX_SIZE.
Definition plain (a : Z) : Prop :=
  in_img B a /\ ~ ctxX a /\ ~ static_owned B a /\ ~ (errno_addr B <= a < errno_addr B + 4).
Lemma plain_not_owned : forall L A m md a, MR L A m md -> in_img B a -> ~ ctxX a -> ~ static_owned B a -> ~ owned B L A a.
Proof. intros L A m md a HMR Hi Hc Hs [Ho|Ho]; [exact (Hc (ax_img AX L A m md a HMR Hi Ho)) | exact (Hs Ho)]. Qed.
Lemma high_not_owned : forall L A m md a, MR L A m md -> alloc_ceiling <= a -> ~ owned B L A a.
Proof. intros L A m md a HMR Ha Ho. pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR Ho). lia. Qed.

(* ---------- the scratch view ---------- *)
Definition scb (stk : Z) (regs : bvmap 5 word) (a : Z) : bool :=
  ((spZ regs - stk <=? a) && (a <? spZ regs)) || ((errno_addr B <=? a) && (a <? errno_addr B + 4)).
Lemma scb_true : forall stk regs a, scb stk regs a = true <-> scratch_k B stk regs a.
Proof.
intros stk regs a. unfold scb, scratch_k. rewrite orb_true_iff, !andb_true_iff, !Z.leb_le, !Z.ltb_lt. tauto.
Qed.
Lemma scb_false : forall stk regs a, scb stk regs a = false <-> ~ scratch_k B stk regs a.
Proof. intros stk regs a. rewrite <- scb_true. destruct (scb stk regs a); split; intros; try discriminate; try reflexivity. exfalso; auto. Qed.
Definition view (stk : Z) (regs : bvmap 5 word) (m0 m1 : word -> option byte) : word -> option byte :=
  fun x => if scb stk regs (bv_unsigned x) then m0 x else m1 x.
Lemma view_out : forall stk regs m0 m1 a, 0 <= a < 2 ^ 64 -> ~ scratch_k B stk regs a -> eqv m1 (view stk regs m0 m1) a.
Proof. intros stk regs m0 m1 a Ha Hn. apply eqv_w. unfold view. rewrite U64g by exact Ha. apply scb_false in Hn. rewrite Hn. reflexivity. Qed.
Lemma view_in : forall stk regs m0 m1 a, 0 <= a < 2 ^ 64 -> scratch_k B stk regs a -> eqv m0 (view stk regs m0 m1) a.
Proof. intros stk regs m0 m1 a Ha Hn. apply eqv_w. unfold view. rewrite U64g by exact Ha. apply scb_true in Hn. rewrite Hn. reflexivity. Qed.
Lemma view_off : forall stk fx fx2 L A regs mem md L2 A2 regs2 mem2 md2,
  off_scratch (FS fx L A regs mem md) stk (HS L2 A2 (view stk regs mem mem2) md2) (FS fx2 L2 A2 regs2 mem2 md2).
Proof.
intros. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros a Ha Hn. cbn [h_mem s_mem s_regs] in *.
destruct (view_out stk regs mem mem2 a Ha Hn) as [Q1 Q2]. split; [exact Q1 | exact (iff_sym Q2)].
Qed.
(* hframe for the view, from machine-level facts off the scratch area *)
Lemma view_hframe : forall stk (fp X : Z -> Prop) L A regs mem md L2 A2 mem2 md2,
  WF A2 -> bounded A2 -> layout_le A L L2 ->
  (forall p n, In (p, n) (user_blocks A) -> In (p, n) (user_blocks A2) -> ptr_addr L2 p = ptr_addr L p) ->
  (exists vm', md2 = with_vmmaps vm' md) ->
  (forall a, (alloc_ceiling <= a < 2 ^ 64 \/ in_img B a) -> ~ owned B L A a -> ~ owned B L2 A2 a -> ~ X a -> ~ fp a ->
     ~ scratch_k B stk regs a -> eqv mem mem2 a) ->
  (forall p n i, In (p, n) (user_blocks A) -> In (p, n) (user_blocks A2) -> 0 <= i < n -> ~ fp (ptr_addr L p + i) ->
     ~ scratch_k B stk regs (ptr_addr L p + i) -> 0 <= ptr_addr L p + i < 2 ^ 64 ->
     mbyte zsegs mem2 (ptr_addr L p + i) = mbyte zsegs mem (ptr_addr L p + i)) ->
  (forall p n, In (p, n) (user_blocks A) -> 0 <= ptr_addr L p /\ ptr_addr L p + n <= 2 ^ 64) ->
  hframe fp X (HS L A mem md) (HS L2 A2 (view stk regs mem mem2) md2).
Proof.
intros stk fp X L A regs mem md L2 A2 mem2 md2 HW HB HL HA HV M1 M2 RG.
split; [exact HW|]. split; [exact HB|]. split; [exact HL|]. split; [exact HA|]. split; [exact HV|]. cbn [h_L h_A h_mem h_md]. split.
- intros a Ha N1 N2 NX Nf. pose proof YM05.alloc_ceiling_val as ACV. assert (Hr : 0 <= a < 2 ^ 64) by (destruct Ha as [Ha|Ha]; [lia | pose proof (img_rng a Ha); lia]).
  destruct (scb stk regs a) eqn:Hb.
  + exact (view_in stk regs mem mem2 a Hr (proj1 (scb_true _ _ _) Hb)).
  + pose proof (proj1 (scb_false _ _ _) Hb) as Hn. exact (eqv_trans _ _ _ _ (M1 a Ha N1 N2 NX Nf Hn) (view_out stk regs mem mem2 a Hr Hn)).
- intros p n i Hp Hp' Hi Nf. destruct (RG p n Hp) as [R1 R2]. assert (Hr : 0 <= ptr_addr L p + i < 2 ^ 64) by lia.
  destruct (scb stk regs (ptr_addr L p + i)) eqn:Hb.
  + exact (proj1 (view_in stk regs mem mem2 _ Hr (proj1 (scb_true _ _ _) Hb))).
  + pose proof (proj1 (scb_false _ _ _) Hb) as Hn. rewrite (proj1 (view_out stk regs mem mem2 _ Hr Hn)). exact (M2 p n i Hp Hp' Hi Nf Hn Hr).
Qed.

(* hframe without its layout_le clause: layout_le is not transitive across allocations without a region-count fact *)
Definition hframe_nl (fp X : Z -> Prop) (h h' : hstate) : Prop :=
  WF (h_A h') /\ bounded (h_A h') /\
  (forall p n, In (p, n) (user_blocks (h_A h)) -> In (p, n) (user_blocks (h_A h')) -> ptr_addr (h_L h') p = ptr_addr (h_L h) p) /\
  (exists vm', h_md h' = with_vmmaps vm' (h_md h)) /\
  (forall a, (alloc_ceiling <= a < 2 ^ 64 \/ in_img B a) ->
     ~ owned B (h_L h) (h_A h) a -> ~ owned B (h_L h') (h_A h') a -> ~ X a -> ~ fp a ->
     mbyte zsegs (h_mem h') a = mbyte zsegs (h_mem h) a /\ (writable_at zsegs (h_mem h) a <-> writable_at zsegs (h_mem h') a)) /\
  (forall p n i, In (p, n) (user_blocks (h_A h)) -> In (p, n) (user_blocks (h_A h')) -> 0 <= i < n -> ~ fp (ptr_addr (h_L h) p + i) ->
     mbyte zsegs (h_mem h') (ptr_addr (h_L h) p + i) = mbyte zsegs (h_mem h) (ptr_addr (h_L h) p + i)).
Lemma hframe_nl_of : forall fp X h h', hframe fp X h h' -> hframe_nl fp X h h'.
Proof. intros fp X h h' (H1 & H2 & _ & H4 & H5 & H6 & H7). exact (conj H1 (conj H2 (conj H4 (conj H5 (conj H6 H7))))). Qed.
Lemma view_hframe_nl : forall stk (fp X : Z -> Prop) L A regs mem md L2 A2 mem2 md2,
  WF A2 -> bounded A2 ->
  (forall p n, In (p, n) (user_blocks A) -> In (p, n) (user_blocks A2) -> ptr_addr L2 p = ptr_addr L p) ->
  (exists vm', md2 = with_vmmaps vm' md) ->
  (forall a, (alloc_ceiling <= a < 2 ^ 64 \/ in_img B a) -> ~ owned B L A a -> ~ owned B L2 A2 a -> ~ X a -> ~ fp a ->
     ~ scratch_k B stk regs a -> eqv mem mem2 a) ->
  (forall p n i, In (p, n) (user_blocks A) -> In (p, n) (user_blocks A2) -> 0 <= i < n -> ~ fp (ptr_addr L p + i) ->
     ~ scratch_k B stk regs (ptr_addr L p + i) -> 0 <= ptr_addr L p + i < 2 ^ 64 ->
     mbyte zsegs mem2 (ptr_addr L p + i) = mbyte zsegs mem (ptr_addr L p + i)) ->
  (forall p n, In (p, n) (user_blocks A) -> 0 <= ptr_addr L p /\ ptr_addr L p + n <= 2 ^ 64) ->
  hframe_nl fp X (HS L A mem md) (HS L2 A2 (view stk regs mem mem2) md2).
Proof.
intros stk fp X L A regs mem md L2 A2 mem2 md2 HW HB HA HV M1 M2 RG.
split; [exact HW|]. split; [exact HB|]. split; [exact HA|]. split; [exact HV|]. cbn [h_L h_A h_mem h_md]. split.
- intros a Ha N1 N2 NX Nf. pose proof YM05.alloc_ceiling_val as ACV. assert (Hr : 0 <= a < 2 ^ 64) by (destruct Ha as [Ha|Ha]; [lia | pose proof (img_rng a Ha); lia]).
  destruct (scb stk regs a) eqn:Hb.
  + exact (view_in stk regs mem mem2 a Hr (proj1 (scb_true _ _ _) Hb)).
  + pose proof (proj1 (scb_false _ _ _) Hb) as Hn. exact (eqv_trans _ _ _ _ (M1 a Ha N1 N2 NX Nf Hn) (view_out stk regs mem mem2 a Hr Hn)).
- intros p n i Hp Hp' Hi Nf. destruct (RG p n Hp) as [R1 R2]. assert (Hr : 0 <= ptr_addr L p + i < 2 ^ 64) by lia.
  destruct (scb stk regs (ptr_addr L p + i)) eqn:Hb.
  + exact (proj1 (view_in stk regs mem mem2 _ Hr (proj1 (scb_true _ _ _) Hb))).
  + pose proof (proj1 (scb_false _ _ _) Hb) as Hn. rewrite (proj1 (view_out stk regs mem mem2 _ Hr Hn)). exact (M2 p n i Hp Hp' Hi Nf Hn Hr).
Qed.

(* word_mem moves along pointwise agreement; callee-saved registers by number *)
Lemma wm_eqv : forall (m m' : word -> option byte) a v, (forall x, a <= x < a + 8 -> eqv m m' x) -> word_mem zsegs m a v -> word_mem zsegs m' a v.
Proof. intros m m' a v H W k Hk. rewrite (proj1 (H (a + Z.of_nat k) ltac:(lia))). exact (W k Hk). Qed.
Lemma prs_lit : forall r1 r2 (k : Z) (r : reg), regs_preserved r1 r2 -> callee_saved k -> r = Z_to_bv 5 k -> getr r2 r = getr r1 r.
Proof. intros r1 r2 k r P Hk ->. exact (P k Hk). Qed.
Lemma val_of : forall (rg : bvmap 5 word) (r : reg) v, getr rg r = Z_to_bv 64 v -> 0 <= v < 2 ^ 64 -> bv_unsigned (getr rg r) = v.
Proof. intros rg r v H Hv. rewrite H. apply U64g. exact Hv. Qed.
(* list splits *)
Lemma split_in : forall {T} (l l' l1 l2 : list T) x, l' = l1 ++ x :: l2 -> l = l1 ++ l2 -> forall y, In y l' <-> (y = x \/ In y l).
Proof.
intros T l l' l1 l2 x -> -> y. rewrite !in_app_iff. cbn [In]. split; [intros [H|[H|H]]; auto | intros [H|[H|H]]; auto].
Qed.
Lemma split_len : forall {T} (l l' l1 l2 : list T) x, l' = l1 ++ x :: l2 -> l = l1 ++ l2 -> length l' = S (length l).
Proof. intros T l l' l1 l2 x -> ->. rewrite !length_app. cbn [length]. lia. Qed.
Lemma split_fresh : forall L A' m md A l1 l2 p n, MR L A' m md -> user_blocks A' = l1 ++ (p, n) :: l2 -> user_blocks A = l1 ++ l2 -> 0 < n ->
  ~ In (p, n) (user_blocks A).
Proof.
intros L A' m md A l1 l2 p n HMR E1 E2 Hn Hin. rewrite E2 in Hin.
destruct (new_disj API L A' m md l1 l2 p n p n HMR E1 Hin); lia.
Qed.

(* ---------- call_pre_k once the allocator is initialised ---------- *)
Lemma next_pre : forall stk L A regs m md,
  MR L A m md -> WF A -> bounded A -> st_init_done A = true ->
  Hoare.ret_ok (getr regs 1) -> spZ regs mod 16 = 0 -> alloc_ceiling + stk <= spZ regs -> spZ regs < 2 ^ 63 ->
  (forall a, scratch_k B stk regs a -> writable_at zsegs m a) -> getr regs 4 = Z_to_bv 64 (ms_tp B) ->
  call_pre_k B MR stk L A regs m md.
Proof.
intros stk L A regs m md H1 H2 H3 H4 H5 H6 H7 H8 H9 H10. unfold call_pre_k.
split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H5|]. split; [exact H6|]. split; [exact H7|]. split; [exact H8|].
split; [intros a Ha; apply H9; left; exact Ha|]. split; [exact H10|]. split; [intros a Ha; apply H9; right; exact Ha|].
intros Hid. rewrite H4 in Hid. discriminate.
Qed.

(* ---------- one allocating call, with the heap view eliminated ---------- *)
Definition alloc_ret (z : bool) (h : hstate) (n : Z) (b : rbound) (h' : hstate) (r : Z) : Prop :=
  exists p l1 l2, user_blocks (h_A h') = l1 ++ (p, n) :: l2 /\ user_blocks (h_A h) = l1 ++ l2 /\
   r = ptr_addr (h_L h') p /\ r <> 0 /\ res_ok (h_A h') (rb_malloc b n) /\
   hframe (fun _ => False) (fun _ => False) h h' /\
   (z = true -> forall i, 0 <= i < n -> mbyte zsegs (h_mem h') (r + i) = Some (Z_to_bv 8 0)) /\
   OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.mstep (h_A h) p n (h_A h').

Theorem alloc_site {Args} (S : scontract Args) (pc : Z) (a : Args) (z : bool) (n : Z) (b : rbound) (Q : config -> Prop) :
  forall (fx : FPState) L A md (regs1 : bvmap 5 word) (mem1 : word -> option byte),
  s_holds API S pc ->
  call_pre_k B MR (sc_stk S) L A regs1 mem1 md -> frm_zero (@fp_csr fx) -> arg_regs regs1 (sc_a S a) ->
  (forall h h' x, ~ sc_exit S h a h' x) ->
  sc_pre S (HS L A mem1 md) a ->
  (forall x, sc_fp S (HS L A mem1 md) a x -> ~ scratch_k B (sc_stk S) regs1 x) ->
  (forall h' r, sc_ret S (HS L A mem1 md) a h' r -> alloc_ret z (HS L A mem1 md) n b h' r) ->
  0 < n -> 0 <= sc_stk S ->
  (forall (fx2 : FPState) L2 A2 (regs2 : bvmap 5 word) (mem2 : word -> option byte) md2 p l1 l2,
     frm_zero (@fp_csr fx2) -> (forall r, reg_get (@fp_regs fx2) r = reg_get (@fp_regs fx) r) ->
     regs_preserved regs1 regs2 ->
     MR L2 A2 mem2 md2 -> WF A2 -> bounded A2 -> st_init_done A2 = true ->
     layout_le A L L2 -> (exists vm', md2 = with_vmmaps vm' md) ->
     user_blocks A2 = l1 ++ (p, n) :: l2 -> user_blocks A = l1 ++ l2 ->
     (forall q k, In (q, k) (user_blocks A) -> ptr_addr L2 q = ptr_addr L q) ->
     getr regs2 10 = Z_to_bv 64 (ptr_addr L2 p) -> 4096 <= ptr_addr L2 p -> ptr_addr L2 p + n <= alloc_ceiling ->
     res_ok A2 (rb_malloc b n) ->
     (forall x, scratch_k B (sc_stk S) regs1 x -> writable_at zsegs mem2 x) ->
     (forall x, alloc_ceiling <= x < 2 ^ 64 -> ~ scratch_k B (sc_stk S) regs1 x -> eqv mem1 mem2 x) ->
     (forall x, plain x -> eqv mem1 mem2 x) ->
     (forall q k i, In (q, k) (user_blocks A) -> 0 <= i < k -> mbyte zsegs mem2 (ptr_addr L q + i) = mbyte zsegs mem1 (ptr_addr L q + i)) ->
     (z = true -> forall i, 0 <= i < n -> mbyte zsegs mem2 (ptr_addr L2 p + i) = Some (Z_to_bv 8 0)) ->
     OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.mstep A p n A2 ->
     SR zsegs (mkCfg (@mkst fx2 regs2 (getr regs1 1) mem2 (seg_rom zsegs)) md2) Q) ->
  SR zsegs (mkCfg (@mkst fx regs1 (Z_to_bv 64 pc) mem1 (seg_rom zsegs)) md) Q.
Proof.
intros fx L A md regs1 mem1 GS Hcp Hfrm Harg Hnx Hpre Hfp Hret Hn Hstk K.
pose proof Hcp as (HMR0 & HWF0 & Hbd0 & _ & _ & Hceil & Hsp63 & _).
pose proof YM05.alloc_ceiling_val as ACV. pose proof (@errno_low native_image_ctx) as EL.
apply (call_site_k API S pc a Q fx L A md regs1 mem1 GS Hcp Hfrm Harg Hnx Hpre Hfp).
intros fx2 L2 A2 regs2 mem2 md2 h' Hfrm2 Hfx2 PRS HMR2 Hscr OL OA Omd Om Hr.
destruct (Hret _ _ Hr) as (p & l1 & l2 & E1 & E2 & Hr0 & Hnz & HR' & HF & Hz & Hms).
destruct h' as [hL hA hm hmd]. cbn [h_L h_A h_mem h_md] in *. subst hL hA hmd.
destruct HF as (HWF2 & Hbd2 & Hlay & Hadr & Hvm & Hmem & Hblk). cbn [h_L h_A h_mem h_md] in *.
assert (Ip : In (p, n) (user_blocks A2)) by (rewrite E1; apply in_app_iff; right; left; reflexivity).
pose proof (mr_blocks_range B MR LAWS L2 A2 mem2 md2 p n HMR2 Ip) as [Rp1 Rp2].
assert (Sub : forall q k, In (q, k) (user_blocks A) -> In (q, k) (user_blocks A2)).
{ intros q k Hq. rewrite E2 in Hq. rewrite E1. apply in_app_or in Hq as [Hq|Hq]; apply in_or_app; [left; exact Hq | right; right; exact Hq]. }
assert (NSh : forall x, spZ regs1 <= x < 2 ^ 64 -> ~ scratch_k B (sc_stk S) regs1 x) by (intros x Hx [Hs|Hs]; lia).
assert (NSl : forall x, 0 <= x < alloc_ceiling -> ~ (errno_addr B <= x < errno_addr B + 4) -> ~ scratch_k B (sc_stk S) regs1 x) by (intros x Hx He [Hs|Hs]; [lia | exact (He Hs)]).
apply (K fx2 L2 A2 regs2 mem2 md2 p l1 l2 Hfrm2 Hfx2 PRS HMR2 HWF2 Hbd2 (init_done_of_block A2 (p, n) HWF2 Ip) Hlay Hvm E1 E2).
- intros q k Hq. exact (Hadr q k Hq (Sub q k Hq)).
- apply bv_eq. rewrite Hr0, U64g by lia. reflexivity.
- exact Rp1. - exact Rp2. - exact HR'. - exact Hscr.
- intros x Hc Hns. destruct (Om x ltac:(lia) Hns) as [O1 O2].
  destruct (Hmem x (or_introl Hc) (high_not_owned _ _ _ _ x HMR0 ltac:(lia)) (high_not_owned _ _ _ _ x HMR2 ltac:(lia)) (fun f => f) (fun f => f)) as [M1 M2].
  split; [rewrite <- O1; exact M1 | tauto].
- intros x (Hi & Hc & Hs & He). pose proof (img_rng x Hi) as Rx.
  destruct (Om x ltac:(lia) (NSl x ltac:(lia) He)) as [O1 O2].
  destruct (Hmem x (or_intror Hi) (plain_not_owned _ _ _ _ x HMR0 Hi Hc Hs) (plain_not_owned _ _ _ _ x HMR2 Hi Hc Hs) (fun f => f) (fun f => f)) as [M1 M2].
  split; [rewrite <- O1; exact M1 | tauto].
- intros q k i Hq Hi. pose proof (mr_blocks_range B MR LAWS L A mem1 md q k HMR0 Hq) as [Rq1 Rq2].
  rewrite <- (proj1 (Om (ptr_addr L q + i) ltac:(lia) (NSl (ptr_addr L q + i) ltac:(lia) (errno_blk L A mem1 md q k i HMR0 Hq Hi)))).
  exact (Hblk q k i Hq (Sub q k Hq) Hi (fun f => f)).
- intros Hzt i Hi.
  rewrite <- (proj1 (Om (ptr_addr L2 p + i) ltac:(lia) (NSl (ptr_addr L2 p + i) ltac:(lia) (errno_blk L2 A2 mem2 md2 p n i HMR2 Ip Hi)))).
  rewrite <- Hr0. exact (Hz Hzt i Hi).
- exact Hms.
Qed.
End d.
End NativeWorldImage.
Print Assumptions alloc_site.
