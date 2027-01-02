(* SPDX-License-Identifier: MIT *)
(** av_image_check_size2(w, h, max_pixels, AV_PIX_FMT_NONE, 0, log_ctx), the REFUSAL case: [FfgbSpec.S_check_size2_neg]
    with stack bound 64 + AvLogEnt.AL_STK and the precondition [csn_pre] (imgutils_class's version and
    log_level_offset_offset fields, av_log_callback and av_log_level: what av_log reads besides the context).
    Structure: one engine segment from the entry with only the argument ranges as facts gives six leaves
    ([FI_segN], the list form of [FnInv.FI_seg]): five at an av_log call (four at the "invalid" site, one at the
    pixel-count site) and one at the return, whose branch conditions imply [size2_ok] (so it contradicts the
    precondition).  Each av_log leaf: the call by [FgbAvLogStk.S_av_log_stk] (the ImgUtils context is on this
    function's stack at sp - 56) through [FI_call_scr] ([FnInv.FI_call] whose continuation also receives the callee's
    scratch writability: the lower half of this function's 128-byte stack region, used by the inlined
    av_image_get_linesize, lies in av_log's stack area and is dropped at the call), then the epilogue to the return
    with a0 = -22. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps Hoare.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.images Require Plain.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBLoop ExtBFrame EngBase ZdenBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import FnBaseH.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import MRUser FnInv FnRet CallSiteK.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbArith Gb2Spec Gb2Eng Gb2SpecN.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import FfgbRo.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import ImgRo.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FfgbSpec ZdenW CsN.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LibEntry ReEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AvLogEnt AvLogImg FfgbSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FgbAvLogStk FgbEinval.
Import ListNotations.
Open Scope Z_scope.

Definition csn_facts : facts := mkFacts [(10%nat, mkAF 0 (2^31-1) 0); (11%nat, mkAF 0 (2^31-1) 0); (12%nat, mkAF 0 (2^63-2) 0)] [] [].
Definition csn_inv : bx := BX (SX (mkSST FFGB_CHECK_SIZE2 cs_rl frs [sstk] None csn_facts) (XS [] [])) [] [] [] 210.
Definition nl : list bx :=
  Eval vm_compute in match exploreB Plain.M.loaded_segments cstbl 400 [CS_RET; AV_LOG] 8 csn_inv with Some l => l | None => [] end.
Definition N0 : bx := nth 0 nl csn_inv.
Definition N1 : bx := nth 1 nl csn_inv.
Definition N2 : bx := nth 2 nl csn_inv.
Definition N3 : bx := nth 3 nl csn_inv.
Definition N4 : bx := nth 4 nl csn_inv.
Definition N5 : bx := nth 5 nl csn_inv.
Lemma nl_eq : nl = [N0; N1; N2; N3; N4; N5]. Proof. vm_compute. reflexivity. Qed.
(* at an av_log call the lower half of the stack region lies in av_log's stack area: dropped *)
Definition cs1 : list (list (Z * Z) * list chunk) := [([(-128, -64)], [])].
Definition tailB (S : bx) (ra : Z) : bx :=
  match exploreB Plain.M.loaded_segments cstbl 400 [CS_RET] 8 (post_bx S ra 264 cs1 [] []) with Some (x :: _) => x | _ => S end.
Definition n3_conds : list acond :=
  [mkAC BC_GE (SOff 12 0) (SMd M_MUL (SOff 11 0) (SOff 10 0));
   mkAC BC_LTU (SMd M_MUL (SAlu ALU_ADD stride_t (SLit 1024)) (SOff 11 128)) (SLit 2147483647);
   mkAC BC_GE (SLit 2147482622) stride_t; mkAC BC_LT (SLit 0) (SOff 11 0); mkAC BC_LT (SLit 0) (SOff 10 0)].
Definition SKN : list sk_t := [(Some 2%nat, -128, 0, -128, 0)].
Definition CSN_STK : Z := 64 + AL_STK.
Definition ckeep : list nat := [2; 3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%nat.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation ztbl := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Lemma csnE_eq : exploreB zsegs cstbl 400 [CS_RET; AV_LOG] 8 csn_inv = Some [N0; N1; N2; N3; N4; N5].
Proof. vm_compute. reflexivity. Qed.

Section fi. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Variable tbl : ctable.
Hypothesis TBL : table_ok zsegs tbl.
Variables (s0 : fstate) (E0 : env) (k0 : nat) (stk : Z) (W : Z -> Prop).
Variable Ex : layout -> astate -> Z -> Prop.
Hypothesis Wdec : forall a, W a \/ ~ W a.
Hypothesis Wrange : forall a, scratch_k B stk (s_regs s0) a \/ W a -> 0 <= a < 2 ^ 64.
Local Notation FI := (FI API s0 E0 k0 stk W Ex).

(* FnInv.FI_seg for a segment with several leaves *)
Theorem FI_segN : forall L A md E S ms l fuel stops d Q,
  FI L A md E S ms ->
  exploreB zsegs tbl fuel stops d S = Some l ->
  sk_lt (bx_fl S) (skB S) (xbB S) = true -> xbB S = [] -> (k0 <= bx_fl S)%nat ->
  Forall (fun S' => ss_fregs (bss S') = ss_fregs (bss S)) l ->
  regs_atoms_lt (bx_fl S) (ss_fregs (bss S)) = true ->
  (forall a, in_win E S a -> scratch_k B stk (s_regs s0) a \/ W a) ->
  (forall a, in_win E S a -> in_user L A a \/ ~ owned B L A a) ->
  m_halted md = None -> m_vm_lazy md = [] ->
  (forall S' E' ms', In S' l -> FI L A md E' S' ms' -> env_agree (bx_fl S) E E' -> SR zsegs (mkCfg ms' md) Q) ->
  SR zsegs (mkCfg ms md) Q.
Proof.
intros L A md E S ms l fuel stops d Q (HS & Hag & HMR & Hout & Hscr & HW & Hfrm & Hfr) Hex Hsk Hxb Hk0 Hfrs Hfat Hwin Hown Hh Hlz K.
destruct (exploreB_frame zsegs tbl TBL _ _ _ S _ E ms Hex HS Hsk) as (L' & ms' & E' & HL & Hm & HS' & HA & _ & Hsk' & _ & Hf).
apply (SR_msteps zsegs ms ms' md _ Hh Hlz Hm).
assert (UN : forall a, 0 <= a < 2 ^ 64 -> ~ in_win E S a -> ms_mem ms' (Z_to_bv 64 a) = ms_mem ms (Z_to_bv 64 a)).
{ intros a Ha Hn. apply Hf; [exact Ha|]. split.
  - intros [[[[b lo] hi] wl] wh] Ht Hin. apply Hn. exists b, lo, hi, wl, wh. split; [exact Ht | exact Hin].
  - intros p Hp. rewrite Hxb in Hp. destruct Hp. }
assert (WINW : forall a, in_win E S a -> writable_at zsegs (ms_mem ms') a).
{ intros a (b & lo & hi & wl & wh & Ht & Ha). pose proof Ht as Ht0. rewrite <- Hsk' in Ht. unfold skB, skeleton in Ht.
  apply in_map_iff in Ht as (r & Hr & Hin). unfold skel in Hr. injection Hr as Hb Hlo Hhi Hwl Hwh.
  pose proof HS' as ((HF' & _) & _). pose proof HF' as (_ & _ & _ & _ & _ & _ & _ & HM' & _).
  destruct (mem_ok_region zsegs E' (ms_mem ms') _ r HM' Hin) as (_ & _ & Hw & _).
  assert (Hbv : base_val E' (r_base r) = base_val E b).
  { rewrite Hb. unfold sk_lt in Hsk. apply andb_prop in Hsk as [Hsk _]. rewrite forallb_forall in Hsk.
    pose proof (Hsk _ Ht0) as Hq. cbn in Hq. exact (base_val_agree _ E E' b HA Hq). }
  replace a with (base_val E' (r_base r) + (a - base_val E b)) by lia. apply Hw. rewrite Hwl, Hwh. lia. }
assert (KEEPW : forall a, 0 <= a < 2 ^ 64 -> writable_at zsegs (ms_mem ms) a -> writable_at zsegs (ms_mem ms') a).
{ intros a Ha Hw. destruct (in_win_dec E S a) as [Hi|Hi]; [exact (WINW a Hi)|].
  exact (proj1 (proj2 (mb_eq' (ms_mem ms) (ms_mem ms') a (UN a Ha Hi))) Hw). }
pose proof HS' as ((HF' & _) & _). pose proof HF' as (Hfo' & _ & _ & _ & Hfrm' & _).
pose proof HS as ((HF & _) & _). pose proof HF as (Hfo & _).
rewrite Forall_forall in Hfrs. pose proof (Hfrs L' HL) as Hfrs1.
apply (K L' E' ms' HL); [|exact HA]. split; [exact HS'|]. split; [|split; [|split; [|split; [|split; [|split]]]]].
- split; [|destruct HA as [_ H1]; destruct Hag as [_ H2]; congruence].
  intros n Hn. destruct HA as [HA _]. destruct Hag as [Hag _]. rewrite HA by lia. exact (Hag n Hn).
- apply (MR_after_user API AX L A (ms_mem ms) (ms_mem ms') md (in_win E S) HMR (in_win_dec E S)).
  + intros x Hx. rewrite <- (Z_to_bv_bv_unsigned 64 x). pose proof (bv_unsigned_in_range 64 x) as Rx. change (bv_modulus 64) with (2 ^ 64) in Rx.
    apply UN; [exact Rx | exact Hx].
  + exact Hown.
  + intros a Ha _. exact (WINW a Ha).
- intros a Ha Hn1 Hn2 Hn3. assert (Hi : ~ in_win E S a) by (intros Hi; destruct (Hwin a Hi); tauto).
  destruct (mb_eq' (ms_mem ms) (ms_mem ms') a (UN a Ha Hi)) as [Q1 Q2]. destruct (Hout a Ha Hn1 Hn2 Hn3) as [Q3 Q4].
  split; [congruence|]. rewrite Q4. exact Q2.
- intros x Hx. apply KEEPW; [apply Wrange; left; exact Hx | exact (Hscr x Hx)].
- intros x Hx. apply KEEPW; [apply Wrange; right; exact Hx | exact (HW x Hx)].
- exact Hfrm'.
- intros r. rewrite (Hfo' r). change (ss_fregs (sx_ss (bx_e L'))) with (ss_fregs (bss L')). rewrite Hfrs1. rewrite (sv_denot_agree _ E E' _ HA (sfr_get_atoms_lt _ _ r Hfat)). rewrite <- (Hfr r), (Hfo r). reflexivity.
Qed.

(* FnInv.FI_call whose continuation also receives the callee's scratch writability *)
Theorem FI_call_scr {Args} (Sc : scontract Args) (pc : Z) (a : Args) :
  forall L A md E S ms ra k cs nr nfa Q,
  s_holds API Sc pc -> (forall h h' x, ~ sc_exit Sc h a h' x) ->
  FI L A md E S ms ->
  ss_pc (bss S) = pc -> ss_resv (bss S) = None ->
  ss_atoms_ltF k (bss S) = true -> (k0 <= k)%nat -> length cs = length (ss_mem (bss S)) ->
  regions_wf (post_mem (ss_mem (bss S)) cs ++ nr) = true ->
  getr (ms_regs ms) 1 = Z_to_bv 64 ra ->
  call_pre_k B MR (sc_stk Sc) L A (ms_regs ms) (ms_mem ms) md ->
  arg_regs (ms_regs ms) (sc_a Sc a) ->
  sc_pre Sc (HS L A (ms_mem ms) md) a ->
  (forall x, sc_fp Sc (HS L A (ms_mem ms) md) a x -> ~ scratch_k B (sc_stk Sc) (ms_regs ms) x) ->
  (forall x, scratch_k B (sc_stk Sc) (ms_regs ms) x -> scratch_k B stk (s_regs s0) x) ->
  (forall L2 A2 regs2 (mem2 : word -> option byte) md2 h',
     MR L2 A2 mem2 md2 -> h_L h' = L2 -> h_A h' = A2 -> h_md h' = md2 ->
     (forall x, 0 <= x < 2 ^ 64 -> ~ scratch_k B (sc_stk Sc) (ms_regs ms) x ->
        mbyte zsegs (h_mem h') x = mbyte zsegs mem2 x /\ (writable_at zsegs (h_mem h') x <-> writable_at zsegs mem2 x)) ->
     sc_ret Sc (HS L A (ms_mem ms) md) a h' (bv_unsigned (getr regs2 10)) ->
     (forall x, scratch_k B (sc_stk Sc) (ms_regs ms) x -> writable_at zsegs mem2 x) ->
     exists xv : nat -> word,
       (forall x, 0 <= x < 2 ^ 64 -> ~ scratch_k B stk (s_regs s0) x -> ~ W x -> ~ Ex L2 A2 x -> ~ Ex L A x /\
          mbyte zsegs (h_mem h') x = mbyte zsegs (ms_mem ms) x /\ (writable_at zsegs (ms_mem ms) x <-> writable_at zsegs (h_mem h') x)) /\
       (forall x, scratch_k B stk (s_regs s0) x \/ W x -> ~ scratch_k B (sc_stk Sc) (ms_regs ms) x -> writable_at zsegs (h_mem h') x) /\
       reentry_obl E S ms regs2 mem2 k cs nr nfa xv /\
       (forall ms', FI L2 A2 md2 (env_post E k regs2 xv) (post_bx S ra k cs nr nfa) ms' -> SR zsegs (mkCfg ms' md2) Q)) ->
  SR zsegs (mkCfg ms md) Q.
Proof.
intros L A md E S ms ra k cs nr nfa Q GS Hnx (HS & Hag & HMR & Hout & Hscr & HW & Hfrm & Hfr) Hpc Hrv Hat Hk0 Hlen Hwf Hra Hcp Harg Hpre Hfp Hsub K.
pose proof HS as ((HF & _) & _).
rewrite (st_okF_mkst zsegs E _ ms HF Hrv). change (ss_pc (sx_ss (bx_e S))) with (ss_pc (bss S)). rewrite Hpc.
apply (call_site_k API Sc pc a Q (fp_of ms) L A md (ms_regs ms) (ms_mem ms) GS Hcp Hfrm Harg Hnx Hpre Hfp).
intros fx2 L2 A2 regs2 mem2 md2 h' Hfrm2 Hfx2 Hcs2 HMR2 Hscr2 OL OA Omd Om Hret.
destruct (K L2 A2 regs2 mem2 md2 h' HMR2 OL OA Omd Om Hret Hscr2) as (xv & U1 & U2 & (R1 & R2 & R3 & R4 & R5 & R6 & R7) & K2).
rewrite Hra. apply K2.
assert (CSD : forall x, scratch_k B (sc_stk Sc) (ms_regs ms) x \/ ~ scratch_k B (sc_stk Sc) (ms_regs ms) x) by (intros x; unfold scratch_k; lia).
split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
- apply (reentry zsegs fx2 E S ms regs2 _ mem2 ra k cs nr nfa xv HS Hat Hlen Hwf eq_refl Hfrm2); try assumption.
  + intros i Hi Hc. apply Hcs2. unfold callee_saved. do 32 (destruct i as [|i]; [cbn in Hc; first [discriminate | lia] |]). lia.
- split; [|destruct Hag as [_ H2]; cbn; exact H2].
  intros n Hn. destruct Hag as [Hag _]. rewrite (proj1 (env_post_agree E k regs2 xv) n ltac:(lia)). exact (Hag n Hn).
- exact HMR2.
- intros x Hx Hn1 Hn2 Hn3. cbn [ms_mem mkst].
  assert (Nc : ~ scratch_k B (sc_stk Sc) (ms_regs ms) x) by (intros Hc; exact (Hn1 (Hsub x Hc))).
  destruct (Om x Hx Nc) as [Q1 Q2]. destruct (U1 x Hx Hn1 Hn2 Hn3) as [Hn4 [Q3 Q4]]. destruct (Hout x Hx Hn1 Hn2 Hn4) as [Q5 Q6].
  split; [congruence|]. rewrite Q6, Q4. exact Q2.
- intros x Hx. cbn [ms_mem mkst]. destruct (CSD x) as [Hc|Hc]; [exact (Hscr2 x Hc)|].
  assert (Hr : 0 <= x < 2 ^ 64) by (apply Wrange; left; exact Hx).
  apply (proj1 (proj2 (Om x Hr Hc))). exact (U2 x (or_introl Hx) Hc).
- intros x Hx. cbn [ms_mem mkst]. destruct (CSD x) as [Hc|Hc]; [exact (Hscr2 x Hc)|].
  assert (Hr : 0 <= x < 2 ^ 64) by (apply Wrange; right; exact Hx).
  apply (proj1 (proj2 (Om x Hr Hc))). exact (U2 x (or_intror Hx) Hc).
- exact Hfrm2.
- intros r. cbn [ms_fregs mkst]. rewrite (Hfx2 r). exact (Hfr r).
Qed.
End fi.

Section c. Context {rc : RunCeil}.
(* what av_log reads besides its context: imgutils_class's two fields, av_log_callback, av_log_level *)
Definition csn_pre (h : hstate) (_ : Z) : Prop :=
  h4 h (IMG_CLS + 24) AL_VER /\ h4 h (IMG_CLS + 28) 8 /\ h8 h AL_CBP AL_CB /\ h4 h AL_LVL 0 /\ st_init_done (h_A h) = true.
Lemma csn_cells : (IMG_CLS + 32 <= errno_addr B \/ errno_addr B + 4 <= IMG_CLS + 24) /\
  (AL_CBP + 8 <= errno_addr B \/ errno_addr B + 4 <= AL_CBP) /\ (AL_LVL + 4 <= errno_addr B \/ errno_addr B + 4 <= AL_LVL) /\
  IMG_CLS + 32 <= alloc_ceiling /\ AL_CBP + 8 <= alloc_ceiling /\ AL_LVL + 4 <= alloc_ceiling /\ 0 <= IMG_CLS /\ 0 <= AL_CBP /\ 0 <= AL_LVL.
Proof.
pose proof YM05.alloc_ceiling_val as ACV.
assert (C : (((IMG_CLS + 32 <=? errno_addr B) || (errno_addr B + 4 <=? IMG_CLS + 24)) &&
  ((AL_CBP + 8 <=? errno_addr B) || (errno_addr B + 4 <=? AL_CBP)) && ((AL_LVL + 4 <=? errno_addr B) || (errno_addr B + 4 <=? AL_LVL))) = true)
  by (vm_compute; reflexivity).
apply andb_prop in C as [C C3]. apply andb_prop in C as [C1 C2].
apply orb_prop in C1, C2, C3. rewrite !Z.leb_le in C1, C2, C3. unfold IMG_CLS, AL_CBP, AL_LVL in *. lia.
Qed.
Lemma csn_pre_low : forall h h' c, csn_pre h c -> h_A h' = h_A h ->
  (forall a, 0 <= a < alloc_ceiling -> ~ (errno_addr B <= a < errno_addr B + 4) -> mbyte zsegs (h_mem h') a = mbyte zsegs (h_mem h) a) ->
  csn_pre h' c.
Proof.
intros h h' c (H1 & H2 & H3 & H4 & H5) EA E. destruct csn_cells as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9).
unfold csn_pre, h8, h4, fld8, fld4, word_mem in *. rewrite EA.
repeat (split; [intros k Hk; rewrite E by lia; auto|]). exact H5.
Qed.
Lemma csn_pre_stable : low_stable csn_pre 800.
Proof. intros h h' c H _ _ EA _ E. exact (csn_pre_low h h' c H EA E). Qed.

(* the success leaf's branch conditions give size2_ok *)
Lemma size2_of_conds : forall E w ht maxp, u E 10 = w -> u E 11 = ht -> u E 12 = maxp ->
  0 <= w < 2 ^ 31 -> 0 <= ht < 2 ^ 31 -> 0 <= maxp < 2 ^ 63 - 1 -> conds_ok E n3_conds -> size2_ok w ht maxp.
Proof.
intros E w ht maxp U10 U11 U12 Hw Hh Hm H. cbn [n3_conds conds_ok] in H. unfold acond_ok in H. cbn [ac_c ac_a ac_b branch_taken] in H.
rewrite !zdenw_ok in H. rewrite (ev_stride E w U10 ltac:(lia)), (ev_prod E w ht U10 U11 ltac:(lia) ltac:(lia)),
  (ev_wh E w ht U10 U11 ltac:(lia) ltac:(lia)) in H. cbn [zdenw] in H. rewrite !Z.add_0_r, U10, U11, U12 in H.
unfold bv_lts, bv_ltu, bv_eqb, zcanon, M64 in H.
destruct H as (C1 & C2 & C3 & C4 & C5 & _).
rewrite ?(Z.mod_small 2147482622 (2 ^ 64)), ?(Z.mod_small 0 (2 ^ 64)), ?(Z.mod_small 2147483647 (2 ^ 64)) in * by lia.
rewrite (Z.mod_small w (2 ^ 64)), (Z.mod_small ht (2 ^ 64)) in * by lia.
rewrite (Z.mod_small maxp (2 ^ 64)) in C1 by lia.
rewrite !sgn_small in C3 by lia. apply negb_true_iff, Z.ltb_ge in C3.
rewrite !sgn_small in C4 by lia. apply Z.ltb_lt in C4.
rewrite !sgn_small in C5 by lia. apply Z.ltb_lt in C5.
assert (Hw2 : 8 * w <= 2147482622) by lia.
rewrite (Z.mod_small ((8 * w + 1024) * (ht + 128)) (2 ^ 64)) in C2 by nia.
rewrite !uns_small in C2 by nia. apply Z.ltb_lt in C2.
rewrite !sgn_small in C1 by nia. apply negb_true_iff, Z.ltb_ge in C1.
unfold size2_ok. nia.
Qed.
End c.

Section m. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.
Local Notation SCN := (S_check_size2_neg CSN_STK csn_pre).

Theorem check_size2_neg_holds : s_holds API SCN FFGB_CHECK_SIZE2.
Proof.
intros [fx L A regs mem md] [[[w ht] maxp] lc] ((Hfrm & Harg & Hcp) & Hfp & Hpre).
cbn [s_fx s_L s_A s_regs s_mem s_md hs h_L h_A h_mem h_md sc_stk sc_a sc_fp sc_pre S_check_size2_neg] in Hfrm, Harg, Hcp, Hfp, Hpre |- *.
destruct Hpre as (Hw & Hh & Hmp & Hns & _ & Hcp0).
destruct Hcp as (HMR & HWF & Hbd & Hret & Hsp16 & Hceil & Hsp63 & Hstkw & Htp & Herr & _).
pose proof YM05.alloc_ceiling_val as ACV.
unfold CSN_STK, AL_STK in *.
set (sp := spZ regs) in *.
pose proof (bv_unsigned_in_range 64 (getr regs 2)) as Rsp. change (bv_modulus 64) with (2 ^ 64) in Rsp. fold (spZ regs) sp in Rsp.
assert (Ra0 : forall i v, nth_error [w; ht; maxp; 2 ^ 64 - 1; 0; lc] i = Some v -> (i < 8)%nat -> getr regs (Z_to_bv 5 (10 + Z.of_nat i)) = Z_to_bv 64 v)
  by exact Harg.
assert (G13 : getr regs 13%bv = Z_to_bv 64 (2 ^ 64 - 1)) by exact (Ra0 3%nat _ eq_refl ltac:(lia)).
assert (G14 : getr regs 14%bv = Z_to_bv 64 0) by exact (Ra0 4%nat _ eq_refl ltac:(lia)).
set (E0 := h_env regs fp_regs (fun _ => Z_to_bv 64 0)).
assert (Ureg : forall (n : nat) v, (n < 3)%nat -> nth_error [w; ht; maxp; 2 ^ 64 - 1; 0; lc] n = Some v -> 0 <= v < 2 ^ 64 ->
  u E0 (10 + n) = v).
{ intros n v Hn Hv Hr. unfold u, E0. rewrite h_ew_r by lia. replace (Z_to_bv 5 (Z.of_nat (10 + n))) with (Z_to_bv 5 (10 + Z.of_nat n)) by (f_equal; lia).
  rewrite (Ra0 n v Hv ltac:(lia)). apply uns_small. exact Hr. }
assert (U10 : u E0 10 = w) by exact (Ureg 0%nat w ltac:(lia) eq_refl ltac:(lia)).
assert (U11 : u E0 11 = ht) by exact (Ureg 1%nat ht ltac:(lia) eq_refl ltac:(lia)).
assert (U12 : u E0 12 = maxp) by (apply (Ureg 2%nat maxp ltac:(lia) eq_refl); lia).
assert (B2 : base_val E0 (Some 2%nat) = sp) by (cbn [base_val]; unfold E0; rewrite h_ew_r by lia; reflexivity).
set (s0 := FS fx L A regs mem md).
set (W := fun _ : Z => False).
assert (Wrange : forall a, scratch_k B 6384 (s_regs s0) a \/ W a -> 0 <= a < 2 ^ 64)
  by (intros a [Ha|[]]; unfold scratch_k in Ha; change (s_regs s0) with regs in Ha; fold sp in Ha; destruct ERRNO_LOW; lia).
set (Ex := fun (_ : layout) (_ : astate) (_ : Z) => False).
set (ms0 := @mkst fx regs (Z_to_bv 64 FFGB_CHECK_SIZE2) mem (seg_rom zsegs)).
assert (HFI0 : FI API s0 E0 210 6384 W Ex L A md E0 csn_inv ms0).
{ split; [|split; [apply env_agree_refl|split; [exact HMR|split; [|split; [|split]]]]].
  - split; [split|].
    + unfold st_okF. cbn [csn_inv bss bx_e sx_ss ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts resv_denot].
      rewrite frs_h. split; [apply h_fregs_ok|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact Hfrm|]. split; [reflexivity|]. split; [apply cs_rl_ok; [exact G13 | exact G14]|]. split.
      * split; [reflexivity|]. split.
        -- constructor; [|constructor]; unfold region_ok; cbn [sstk r_base r_lo r_hi r_wlo r_whi r_chunks].
           rewrite B2. split; [lia|]. split; [lia|]. split; [intros o Ho; apply Hstkw; lia | constructor].
        -- cbn [pairwise_disjoint all_disjoint]. split; exact I.
      * split; [|split; [|exact I]].
        -- cbn [atoms_ok csn_facts f_atoms]. unfold afact_ok. cbn [af_lo af_hi af_al2].
           fold (u E0 10) (u E0 11) (u E0 12). rewrite U10, U11, U12, !Z.mod_1_r. repeat split; lia.
        -- cbn [csn_facts f_conds conds_ok]. exact I.
    + split; [constructor|]. split; [constructor|]. split; [constructor|]. intros i j x y _ Hi. destruct i; discriminate.
    + split; [constructor|]. split; constructor.
  - intros a _ _ _ _. cbn. split; [reflexivity | tauto].
  - intros x Hx. unfold scratch_k in Hx. change (s_regs s0) with regs in Hx. fold sp in Hx. destruct Hx as [Hx|Hx]; [apply Hstkw; exact Hx | apply Herr; exact Hx].
  - intros x [].
  - split; [exact Hfrm | intros r; reflexivity]. }
destruct (mr_model B MR LAWS _ _ _ _ HMR) as (Hh0 & Hlz & _).
change (SR zsegs (mkCfg ms0 md) (fc_out (to_fc API SCN) s0 (w, ht, maxp, lc))).
(* memory below the ceiling, errno apart, is the entry memory (the write set is empty) *)
assert (LOW : forall E S ms, FI API s0 E0 210 6384 W Ex L A md E S ms -> forall a, 0 <= a < alloc_ceiling ->
  ~ (errno_addr B <= a < errno_addr B + 4) -> mbyte zsegs (ms_mem ms) a = mbyte zsegs mem a).
{ intros E S ms (_ & _ & _ & Ho & _) a Ha He.
  apply (Ho a); [lia | unfold scratch_k; change (s_regs s0) with regs; fold sp; lia | exact (fun q => q) | exact (fun q => q)]. }
(* the return: a0 = -22, nothing outside the stack changed *)
assert (RET : forall E S ms, FI API s0 E0 210 6384 W Ex L A md E S ms -> (forall n, (n < 210)%nat -> ew E n = ew E0 n) ->
  clookup cstbl (ss_pc (bss S)) = Some 0x8067 -> ss_resv (bss S) = None ->
  sr_get (ss_regs (bss S)) 1%bv = SOff 1 0 -> sr_get (ss_regs (bss S)) 10%bv = SLit (2 ^ 64 - 22) ->
  forallb (fun n => sv_eqb (sr_get (ss_regs (bss S)) (Z_to_bv 5 (Z.of_nat n))) (SOff n 0)) ckeep = true ->
  SR zsegs (mkCfg ms md) (fc_out (to_fc API SCN) s0 (w, ht, maxp, lc))).
{ intros E S ms HFI EA Hl Hrv R1 R10 Rk.
  apply (FI_ret API cstbl cstbl_ok_z s0 E0 210 6384 W Ex L A md E S ms _ HFI Hl Hrv).
  + rewrite R1, denot_off0, EA by lia. unfold E0. rewrite h_ew_r by lia. reflexivity.
  + exact Hret.
  + intros r Hr. unfold callee_saved in Hr.
    assert (Hn : exists n : nat, r = Z.of_nat n /\ In n ckeep) by (exists (Z.to_nat r); split; [lia|]; unfold ckeep;
      assert (C : r = 2 \/ r = 3 \/ r = 4 \/ r = 8 \/ r = 9 \/ r = 18 \/ r = 19 \/ r = 20 \/ r = 21 \/ r = 22 \/ r = 23 \/ r = 24 \/
                  r = 25 \/ r = 26 \/ r = 27) by lia;
      repeat (destruct C as [->|C]; [cbn; tauto|]); subst r; cbn; tauto).
    destruct Hn as (n & -> & Hn). rewrite forallb_forall in Rk. pose proof (Rk n Hn) as Hk. apply sv_eqb_eq in Hk.
    assert (Hlt : (n < 32)%nat) by (cbn in Hn; repeat (destruct Hn as [<-|Hn]; [lia|]); destruct Hn).
    rewrite Hk, denot_off0, EA by lia. unfold E0. apply h_ew_r. exact Hlt.
  + exact Hh0.
  + exact Hlz.
  + intros s' SL SA Smd Smem Sregs Hstd Hscr HW Hout.
    pose proof HFI as (HS1 & _). pose proof HS1 as ((HF1 & _) & _).
    pose proof (st_okF_regs_ok zsegs E _ ms HF1) as RR.
    set (memF := ms_mem ms) in *.
    set (eA := errno_addr B).
    set (h' := HS L A (mmerge (sp - 6384) sp mem (mmerge eA (eA + 4) mem memF)) md).
    exists s'. left. split; [reflexivity|].
    split; [exact Hstd|]. split; [exact Hscr|].
    exists h'. split.
    * split; [rewrite SL; reflexivity|]. split; [rewrite SA; reflexivity|]. split; [rewrite Smd; reflexivity|].
      intros a Ha Hn. unfold scratch_k in Hn. cbn [s_regs s0 sc_stk S_check_size2_neg] in Hn. unfold CSN_STK, AL_STK in Hn. fold sp in Hn.
      assert (Q : mmerge (sp - 6384) sp mem (mmerge eA (eA + 4) mem memF) (Z_to_bv 64 a) = memF (Z_to_bv 64 a)).
      { rewrite mmerge_out by (rewrite uns_small by exact Ha; lia). apply mmerge_out. rewrite uns_small by exact Ha. unfold eA. lia. }
      rewrite Smem. destruct (mb_eq' memF _ a Q) as [Q1 Q2]. cbn [h_mem h']. split; [exact Q1 | tauto].
    * cbn [sc_ret S_check_size2_neg]. split.
      -- rewrite Sregs. rewrite (RR 10%bv). change (ss_regs (sx_ss (bx_e S))) with (ss_regs (bss S)). rewrite R10. vm_compute. reflexivity.
      -- split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. cbn [h_mem h' hs s0 s_mem].
         intros a Ha _. destruct (zdec_s (sp - 6384) a sp) as [Wq|Wq].
         { apply mb_eq'. apply mmerge_in. rewrite uns_small by exact Ha. exact Wq. }
         destruct (zdec_s eA a (eA + 4)) as [Er|Er].
         { apply mb_eq'. rewrite mmerge_out by (rewrite uns_small by exact Ha; exact Wq). apply mmerge_in. rewrite uns_small by exact Ha. exact Er. }
         assert (Q : mmerge (sp - 6384) sp mem (mmerge eA (eA + 4) mem memF) (Z_to_bv 64 a) = memF (Z_to_bv 64 a)).
         { rewrite mmerge_out by (rewrite uns_small by exact Ha; exact Wq). apply mmerge_out. rewrite uns_small by exact Ha. exact Er. }
         destruct (mb_eq' memF _ _ Q) as [Q1 Q2].
         destruct (Hout a Ha ltac:(unfold scratch_k; change (s_regs s0) with regs; fold sp; unfold eA in Er; lia) (fun q => q) ltac:(unfold Ex; tauto)) as [Q3 Q4].
         rewrite Smem in Q3, Q4. cbn [s_mem s0] in Q3, Q4. split; [congruence|]. rewrite Q4. exact Q2. }
(* an av_log leaf: the call, then the epilogue *)
assert (TAIL : forall S ra fmt i56 i48 E1 ms1, FI API s0 E0 210 6384 W Ex L A md E1 S ms1 -> (forall n, (n < 210)%nat -> ew E1 n = ew E0 n) ->
  ss_pc (bss S) = AV_LOG -> ss_resv (bss S) = None -> ss_atoms_ltF 264 (bss S) = true ->
  length (ss_mem (bss S)) = 1%nat -> regions_wf (post_mem (ss_mem (bss S)) cs1 ++ []) = true ->
  sr_get (ss_regs (bss S)) 1%bv = SLit ra -> ret_ok (Z_to_bv 64 ra) ->
  sr_get (ss_regs (bss S)) 2%bv = SOff 2 (-64) -> sr_get (ss_regs (bss S)) 4%bv = SOff 4 0 ->
  sr_get (ss_regs (bss S)) 10%bv = SOff 2 (-56) -> sr_get (ss_regs (bss S)) 11%bv = SLit 16 ->
  sr_get (ss_regs (bss S)) 12%bv = SLit fmt -> 0 <= fmt < 2 ^ 64 ->
  skB S = SKN -> nth_error (ss_mem (bss S)) 0 = Some (nth 0 (ss_mem (bss S)) sstk) ->
  nth_error (r_chunks (nth 0 (ss_mem (bss S)) sstk)) i56 = Some (mkChunk (-56) (CVal 8 (SLit IMG_CLS))) ->
  nth_error (r_chunks (nth 0 (ss_mem (bss S)) sstk)) i48 = Some (mkChunk (-48) (CVal 4 (SLit 0))) ->
  exploreB zsegs cstbl 400 [CS_RET] 8 (post_bx S ra 264 cs1 [] []) = Some [tailB S ra] ->
  sk_lt (bx_fl (post_bx S ra 264 cs1 [] [])) (skB (post_bx S ra 264 cs1 [] [])) (xbB (post_bx S ra 264 cs1 [] [])) = true ->
  xbB (post_bx S ra 264 cs1 [] []) = [] -> (210 <= bx_fl (post_bx S ra 264 cs1 [] []))%nat ->
  ss_fregs (bss (tailB S ra)) = ss_fregs (bss (post_bx S ra 264 cs1 [] [])) ->
  regs_atoms_lt (bx_fl (post_bx S ra 264 cs1 [] [])) (ss_fregs (bss (post_bx S ra 264 cs1 [] []))) = true ->
  skB (post_bx S ra 264 cs1 [] []) = SKN ->
  clookup cstbl (ss_pc (bss (tailB S ra))) = Some 0x8067 -> ss_resv (bss (tailB S ra)) = None ->
  sr_get (ss_regs (bss (tailB S ra))) 1%bv = SOff 1 0 -> sr_get (ss_regs (bss (tailB S ra))) 10%bv = SLit (2 ^ 64 - 22) ->
  forallb (fun n => sv_eqb (sr_get (ss_regs (bss (tailB S ra))) (Z_to_bv 5 (Z.of_nat n))) (SOff n 0)) ckeep = true ->
  SR zsegs (mkCfg ms1 md) (fc_out (to_fc API SCN) s0 (w, ht, maxp, lc))).
{ intros S ra fmt i56 i48 E1 ms1 HFI1 EA1 Hpc Hrv Hat Hlen Hwf R1 Hrk R2 R4 R10 R11 R12 Hfmt SK Hn0 C56 C48
    Hex Hsk Hxb Hfl Hfr Hfa SKP Hl Hrv' T1 T10 Tk.
  pose proof HFI1 as (HS1 & _ & HMR1 & _ & Hscr1 & _).
  pose proof HS1 as ((HF1 & _) & _). pose proof (st_okF_regs_ok zsegs E1 _ ms1 HF1) as RR. change (sx_ss (bx_e S)) with (bss S) in RR.
  pose proof HF1 as (_ & _ & _ & _ & _ & _ & _ & HM1 & _).
  assert (B21 : base_val E1 (Some 2%nat) = sp) by (cbn [base_val]; rewrite EA1 by lia; exact B2).
  assert (G1 : getr (ms_regs ms1) 1%bv = Z_to_bv 64 ra) by (rewrite (RR 1%bv), R1; reflexivity).
  assert (G2 : getr (ms_regs ms1) 2%bv = Z_to_bv 64 (sp - 64)).
  { rewrite (RR 2%bv), R2. cbn [sv_denot]. rewrite EA1 by lia.
    change (bv_unsigned (ew E0 2)) with (base_val E0 (Some 2%nat)). rewrite B2. reflexivity. }
  assert (Hspm : spZ (ms_regs ms1) = sp - 64) by (unfold spZ; rewrite G2; apply uns_small; lia).
  (* the region's chunks at the call *)
  assert (Hr0 : In (nth 0 (ss_mem (bss S)) sstk) (ss_mem (bss S))) by exact (nth_error_In _ _ Hn0).
  destruct (mem_ok_region zsegs E1 (ms_mem ms1) _ _ HM1 Hr0) as (_ & _ & _ & Hch).
  assert (Hb0 : r_base (nth 0 (ss_mem (bss S)) sstk) = Some 2%nat).
  { assert (Q : In (skel (nth 0 (ss_mem (bss S)) sstk)) (skB S)) by (apply in_map; exact Hr0).
    rewrite SK in Q. destruct Q as [Q|[]]. unfold skel in Q. injection Q as Q _ _ _ _. exact (eq_sym Q). }
  rewrite Hb0, B21 in Hch. rewrite Forall_forall in Hch.
  pose proof (chunk_fld8 E1 (ms_mem ms1) sp (-56) (SLit IMG_CLS) IMG_CLS ltac:(unfold IMG_CLS; lia) eq_refl (Hch _ (nth_error_In _ _ C56))) as F56.
  pose proof (chunk_fld4 E1 (ms_mem ms1) sp (-48) (SLit 0) 0 ltac:(lia) eq_refl (Hch _ (nth_error_In _ _ C48))) as F48.
  pose proof (csn_pre_low (HS L A mem md) (HS L A (ms_mem ms1) md) lc Hcp0 eq_refl (LOW E1 S ms1 HFI1)) as Hcp1.
  destruct Hcp1 as (P1 & P2 & P3 & P4 & P5). cbn [h_A] in P5.
  apply (FI_call_scr API s0 E0 210 6384 W Ex Wrange S_av_log_stk AV_LOG (sp - 56, 16, fmt)
    L A md E1 S ms1 ra 264%nat cs1 [] [] _ (av_log_stk_holds API AX ERRNO_LOW)); cbn [sc_stk sc_a sc_pre sc_fp sc_ret sc_exit S_av_log_stk].
  - intros ? ? ? [].
  - exact HFI1.
  - exact Hpc.
  - exact Hrv.
  - exact Hat.
  - lia.
  - rewrite Hlen. reflexivity.
  - exact Hwf.
  - exact G1.
  - unfold AL_STK. unfold call_pre_k. rewrite Hspm.
    refine (conj HMR1 (conj HWF (conj Hbd (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))));
      [rewrite G1; exact Hrk | rewrite Zminus_mod, Hsp16; reflexivity | lia | lia | | | | ].
    + intros x Hx. apply Hscr1. unfold scratch_k. change (s_regs s0) with regs. fold sp. left. lia.
    + rewrite (RR 4%bv), R4. rewrite denot_off0, EA1 by lia. unfold E0. rewrite h_ew_r by lia. exact Htp.
    + intros x Hx. apply Hscr1. unfold scratch_k. right. exact Hx.
    + intros Hf'. congruence.
  - intros i v Hn Hi. destruct i as [|[|[|i]]]; cbn [nth_error] in Hn; [| | | destruct i; discriminate Hn];
      injection Hn as <-; match goal with |- getr _ ?r = _ => rewrite (RR r) end.
    + replace (sr_get _ _) with (SOff 2 (-56)) by (rewrite <- R10; reflexivity). cbn [sv_denot]. rewrite EA1 by lia.
      change (bv_unsigned (ew E0 2)) with (base_val E0 (Some 2%nat)). rewrite B2. reflexivity.
    + replace (sr_get _ _) with (SLit 16) by (rewrite <- R11; reflexivity). reflexivity.
    + replace (sr_get _ _) with (SLit fmt) by (rewrite <- R12; reflexivity). reflexivity.
  - split; [|reflexivity]. unfold av_log_img_pre. split; [unfold AL_LVL; lia|]. split; [lia|].
    split; [unfold h8; cbn [h_mem]; replace (sp - 56) with (sp + -56) by lia; exact F56|].
    split; [unfold h4; cbn [h_mem]; replace (sp - 56 + 8) with (sp + -48) by lia; exact F48|].
    split; [exact P1|]. split; [exact P2|]. split; [exact P3 | exact P4].
  - intros x Hx. unfold scratch_k, AL_STK. rewrite Hspm. destruct ERRNO_LOW. lia.
  - intros x Hx. unfold scratch_k, AL_STK in Hx |- *. rewrite Hspm in Hx. change (s_regs s0) with regs. fold sp. lia.
  - intros L2 A2 regs2 mem2 md2 h' HMR2 OL OA Omd Om Hrt Hscr2.
    destruct Hrt as (SL & SA & Smd & Smem). cbn [h_L h_A h_md h_mem] in SL, SA, Smd, Smem.
    assert (EL : L2 = L) by congruence. assert (EA2 : A2 = A) by congruence. assert (Emd : md2 = md) by congruence.
    clear OL OA Omd. subst L2 A2 md2.
    assert (NS : forall x, sp - 64 <= x < sp -> ~ scratch_k B 6320 (ms_regs ms1) x).
    { intros x Hx. unfold scratch_k. rewrite Hspm. destruct ERRNO_LOW. lia. }
    exists (fun _ => Z_to_bv 64 0). split; [|split; [|split]].
    + intros x Hx _ _ Hex'. split; [exact Hex'|]. exact (Smem x Hx (fun f => f)).
    + intros x Hx _. apply (proj1 (proj2 (Smem x (Wrange x Hx) (fun f => f)))).
      destruct Hx as [Hx|[]]. exact (Hscr1 x Hx).
    + unfold reentry_obl. split; [|split; [|split; [|split; [|split; [|split]]]]].
      * intros r dr ad Hin o Ho Hd.
        assert (Hr : In r (ss_mem (bss S))) by exact (in_combine_l _ _ _ _ Hin).
        assert (Hsk1 : In (skel r) SKN) by (rewrite <- SK; apply in_map; exact Hr).
        destruct Hsk1 as [Q|[]]. unfold skel in Q. injection Q as Qb Qlo Qhi _ _.
        assert (Hdr : dr = [(-128, -64)]).
        { destruct (ss_mem (bss S)) as [|r0 [|r1 rr]] eqn:Em; cbn in Hlen; try discriminate.
          cbn in Hin. destruct Hin as [Q'|[]]. injection Q' as _ <- _. reflexivity. }
        subst dr. cbn in Hd. rewrite <- Qb, B21. rewrite <- Qlo, <- Qhi in Ho.
        assert (Ho2 : -64 <= o < 0).
        { destruct (Z_lt_ge_dec o (-64)) as [Lo|Hi]; [|lia]. exfalso.
          assert (T : (-128 <=? o) && (o <? -64) = true) by (apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
          rewrite T in Hd. discriminate. }
        destruct (Om (sp + o) ltac:(lia) (NS (sp + o) ltac:(lia))) as [O1 O2]. destruct (Smem (sp + o) ltac:(lia) (fun f => f)) as [S1 S2].
        split; [congruence|]. rewrite S2. exact O2.
      * intros r dr ad Hin o Ho Hd.
        assert (Hr : In r (ss_mem (bss S))) by exact (in_combine_l _ _ _ _ Hin).
        assert (Hsk1 : In (skel r) SKN) by (rewrite <- SK; apply in_map; exact Hr).
        destruct Hsk1 as [Q|[]]. unfold skel in Q. injection Q as Qb _ _ Qwl Qwh.
        assert (Hdr : dr = [(-128, -64)]).
        { destruct (ss_mem (bss S)) as [|r0 [|r1 rr]] eqn:Em; cbn in Hlen; try discriminate.
          cbn in Hin. destruct Hin as [Q'|[]]. injection Q' as _ <- _. reflexivity. }
        subst dr. cbn in Hd. rewrite <- Qb, B21. rewrite <- Qwl, <- Qwh in Ho.
        assert (Ho2 : -128 <= o < -64).
        { destruct (Z_lt_ge_dec o (-64)) as [Lo|Hi]; [lia|]. exfalso.
          assert (T : (-128 <=? o) && (o <? -64) = false) by (apply andb_false_intro2; apply Z.ltb_ge; lia).
          rewrite T in Hd. discriminate. }
        apply Hscr2. unfold scratch_k, AL_STK. rewrite Hspm. left. lia.
      * intros r dr ad Hin. destruct (ss_mem (bss S)) as [|r0 [|r1 rr]] eqn:Em; cbn in Hlen; try discriminate.
        cbn in Hin. destruct Hin as [Q'|[]]. injection Q' as _ _ <-. constructor.
      * constructor.
      * exact I.
      * intros r y _ [].
      * exact I.
    + intros ms' HFI'.
      set (E2 := env_post E1 264 regs2 (fun _ => Z_to_bv 64 0)) in *.
      assert (EA2 : forall n, (n < 210)%nat -> ew E2 n = ew E0 n)
        by (intros n Hn; unfold E2; rewrite (proj1 (env_post_agree E1 264 regs2 _) n ltac:(lia)); apply EA1; exact Hn).
      pose proof HFI' as (_ & _ & HMR' & _).
      apply (FI_seg API AX cstbl cstbl_ok_z s0 E0 210 6384 W Ex (fun a => or_intror (fun q : W a => q)) Wrange L A md E2 _ ms' (tailB S ra) 400 [CS_RET] 8 _ HFI'
        Hex Hsk Hxb Hfl Hfr Hfa).
      * intros a (b & lo & hi & wl & wh & Ht & Ha). rewrite SKP in Ht.
        destruct Ht as [Hq|[]]; injection Hq as <- <- <- <- <-. cbn [base_val] in Ha. rewrite EA2 in Ha by lia.
        change (bv_unsigned (ew E0 2)) with (base_val E0 (Some 2%nat)) in Ha. rewrite B2 in Ha.
        left. unfold scratch_k. change (s_regs s0) with regs. fold sp. left. lia.
      * intros a (b & lo & hi & wl & wh & Ht & Ha). right. rewrite SKP in Ht.
        destruct Ht as [Hq|[]]; injection Hq as <- <- <- <- <-. cbn [base_val] in Ha. rewrite EA2 in Ha by lia.
        change (bv_unsigned (ew E0 2)) with (base_val E0 (Some 2%nat)) in Ha. rewrite B2 in Ha. intros Ho.
        pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR' Ho). lia.
      * exact Hh0.
      * exact Hlz.
      * intros E3 ms3 HFI3 HA3.
        assert (EA3 : forall n, (n < 210)%nat -> ew E3 n = ew E0 n)
          by (intros n Hn; rewrite (proj1 HA3 n ltac:(lia)); apply EA2; exact Hn).
        exact (RET E3 (tailB S ra) ms3 HFI3 EA3 Hl Hrv' T1 T10 Tk). }
(* the segment from the entry: six leaves *)
apply (FI_segN API AX cstbl cstbl_ok_z s0 E0 210 6384 W Ex Wrange L A md E0 csn_inv ms0 [N0; N1; N2; N3; N4; N5] 400 [CS_RET; AV_LOG] 8 _ HFI0 csnE_eq
  ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; lia)).
- repeat constructor; vm_compute; reflexivity.
- vm_compute. reflexivity.
- intros a (b & lo & hi & wl & wh & Ht & Ha). assert (SK0 : skB csn_inv = SKN) by (vm_compute; reflexivity). rewrite SK0 in Ht.
  destruct Ht as [Hq|[]]; injection Hq as <- <- <- <- <-; rewrite ?B2 in Ha; cbn [base_val] in Ha.
  left. unfold scratch_k. change (s_regs s0) with regs. fold sp. left. lia.
- intros a (b & lo & hi & wl & wh & Ht & Ha). right. assert (SK0 : skB csn_inv = SKN) by (vm_compute; reflexivity). rewrite SK0 in Ht.
  destruct Ht as [Hq|[]]; injection Hq as <- <- <- <- <-; rewrite ?B2 in Ha; cbn [base_val] in Ha; intros Ho.
  pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR Ho). lia.
- exact Hh0.
- exact Hlz.
- intros S' E1 ms1 Hin HFI1 HA1.
  assert (EA1 : forall n, (n < 210)%nat -> ew E1 n = ew E0 n) by exact (proj1 HA1).
  destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
  + apply (TAIL N0 CS_RA_INVALID CS_FMT_INVALID 6%nat 5%nat E1 ms1 HFI1 EA1); first [vm_compute; reflexivity | vm_compute; lia | unfold CS_FMT_INVALID, CS_FMT_MAXPIX; lia].
  + apply (TAIL N1 CS_RA_INVALID CS_FMT_INVALID 6%nat 5%nat E1 ms1 HFI1 EA1); first [vm_compute; reflexivity | vm_compute; lia | unfold CS_FMT_INVALID, CS_FMT_MAXPIX; lia].
  + apply (TAIL N2 CS_RA_INVALID CS_FMT_INVALID 6%nat 5%nat E1 ms1 HFI1 EA1); first [vm_compute; reflexivity | vm_compute; lia | unfold CS_FMT_INVALID, CS_FMT_MAXPIX; lia].
  + (* the return leaf: its conditions give size2_ok *)
    exfalso. apply Hns. pose proof HFI1 as (HS1 & _). pose proof HS1 as ((HF1 & _) & _).
    pose proof HF1 as (_ & _ & _ & _ & _ & _ & _ & _ & (_ & Hcd & _)).
    replace (f_conds (ss_facts (sx_ss (bx_e N3)))) with n3_conds in Hcd by (vm_compute; reflexivity).
    apply (size2_of_conds E1 w ht maxp); [unfold u; rewrite EA1 by lia; exact U10 | unfold u; rewrite EA1 by lia; exact U11
      | unfold u; rewrite EA1 by lia; exact U12 | lia | lia | lia | exact Hcd].
  + apply (TAIL N4 CS_RA_MAXPIX CS_FMT_MAXPIX 6%nat 5%nat E1 ms1 HFI1 EA1); first [vm_compute; reflexivity | vm_compute; lia | unfold CS_FMT_INVALID, CS_FMT_MAXPIX; lia].
  + apply (TAIL N5 CS_RA_INVALID CS_FMT_INVALID 6%nat 5%nat E1 ms1 HFI1 EA1); first [vm_compute; reflexivity | vm_compute; lia | unfold CS_FMT_INVALID, CS_FMT_MAXPIX; lia].
Qed.
End m.
End NativeWorldImage.
Print Assumptions check_size2_neg_holds.
