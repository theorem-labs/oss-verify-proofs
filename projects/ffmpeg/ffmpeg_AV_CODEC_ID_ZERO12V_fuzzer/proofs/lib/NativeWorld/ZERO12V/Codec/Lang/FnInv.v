(* Experiment 10: a FUNCTION-LEVEL frame invariant FI for proving a function by its engine, and the two generic
   steps that preserve it:
     FI_seg  : an engine segment (exploreB to a single leaf) preserves FI; every side condition is computed except
               "the segment's windows lie in the function's scratch or its declared write set W";
     FI_call : a call by any callee contract (call_site_k) followed by re-entry (ReEntry.post_bx) preserves FI;
               the caller proves the callee's precondition and the per-region re-entry obligations.
   FI relates the current machine state to the function's ENTRY state s0: the engine state is valid, the env agrees
   with the entry env below k0 (so every entry fact is inherited), MR holds at the current (L, A, md), memory outside
   the function's scratch area and W is the entry memory, scratch and W are writable, FP state is the entry's.
   Generic in the function: W, stk, the code table and the entry are parameters. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps Hoare.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBLoop ExtBFrame.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import FnBaseH.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import CallSiteK.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import MRUser.
Import ListNotations.
Open Scope Z_scope.


Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Lemma mb_eq' : forall (m m' : word -> option byte) a, m' (Z_to_bv 64 a) = m (Z_to_bv 64 a) ->
  mbyte zsegs m' a = mbyte zsegs m a /\ (writable_at zsegs m a <-> writable_at zsegs m' a).
Proof. intros m m' a H. split; [unfold mbyte; rewrite H; reflexivity|]. unfold writable_at, wview. rewrite H. tauto. Qed.

Section c. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Variable tbl : ctable.
Hypothesis TBL : table_ok zsegs tbl.
Variables (s0 : fstate) (E0 : env) (k0 : nat) (stk : Z) (W : Z -> Prop).
(* exp11: Ex L A a, the addresses exempt from the "unchanged since entry" clause at allocator state (L, A): what an
   allocating callee may change outside the caller's footprint (allocator-owned memory, fresh blocks) *)
Variable Ex : layout -> astate -> Z -> Prop.
Hypothesis Wdec : forall a, W a \/ ~ W a.
Hypothesis Wrange : forall a, scratch_k B stk (s_regs s0) a \/ W a -> 0 <= a < 2 ^ 64.

Definition FI (L : layout) (A : astate) (md : Model) (E : env) (S : bx) (ms : machine_state) : Prop :=
  st_okB zsegs E S ms /\ env_agree k0 E0 E /\ MR L A (ms_mem ms) md /\
  (forall a, 0 <= a < 2 ^ 64 -> ~ scratch_k B stk (s_regs s0) a -> ~ W a -> ~ Ex L A a ->
     mbyte zsegs (ms_mem ms) a = mbyte zsegs (s_mem s0) a /\ (writable_at zsegs (s_mem s0) a <-> writable_at zsegs (ms_mem ms) a)) /\
  (forall x, scratch_k B stk (s_regs s0) x -> writable_at zsegs (ms_mem ms) x) /\
  (forall x, W x -> writable_at zsegs (ms_mem ms) x) /\
  frm_zero (ms_fcsr ms) /\ (forall r, reg_get (ms_fregs ms) r = reg_get (@fp_regs (s_fx s0)) r).

Definition in_win (E : env) (S : bx) (a : Z) : Prop :=
  exists b lo hi wl wh, In (b, lo, hi, wl, wh) (skB S) /\ base_val E b + wl <= a < base_val E b + wh.

Lemma in_win_dec : forall E S a, in_win E S a \/ ~ in_win E S a.
Proof.
intros E S a. unfold in_win. generalize (skB S) as l. induction l as [|[[[[b lo] hi] wl] wh] l IH].
- right. intros (b & lo & hi & wl & wh & [] & _).
- destruct (Z_le_gt_dec (base_val E b + wl) a) as [H1|H1]; [destruct (Z_lt_ge_dec a (base_val E b + wh)) as [H2|H2]|].
  + left. exists b, lo, hi, wl, wh. split; [left; reflexivity | lia].
  + destruct IH as [(b' & lo' & hi' & wl' & wh' & Hi & Ha)|IH]; [left; exists b', lo', hi', wl', wh'; split; [right; exact Hi | exact Ha]|].
    right. intros (b' & lo' & hi' & wl' & wh' & [Hq|Hi] & Ha); [injection Hq as <- <- <- <- <-; lia|]. apply IH. exists b', lo', hi', wl', wh'. tauto.
  + destruct IH as [(b' & lo' & hi' & wl' & wh' & Hi & Ha)|IH]; [left; exists b', lo', hi', wl', wh'; split; [right; exact Hi | exact Ha]|].
    right. intros (b' & lo' & hi' & wl' & wh' & [Hq|Hi] & Ha); [injection Hq as <- <- <- <- <-; lia|]. apply IH. exists b', lo', hi', wl', wh'. tauto.
Qed.

Theorem FI_seg : forall L A md E S ms S' fuel stops d Q,
  FI L A md E S ms ->
  exploreB zsegs tbl fuel stops d S = Some [S'] ->
  sk_lt (bx_fl S) (skB S) (xbB S) = true -> xbB S = [] -> (k0 <= bx_fl S)%nat ->
  ss_fregs (bss S') = ss_fregs (bss S) -> regs_atoms_lt (bx_fl S) (ss_fregs (bss S)) = true ->
  (forall a, in_win E S a -> scratch_k B stk (s_regs s0) a \/ W a) ->
  (forall a, in_win E S a -> in_user L A a \/ ~ owned B L A a) ->
  m_halted md = None -> m_vm_lazy md = [] ->
  (forall E' ms', FI L A md E' S' ms' -> env_agree (bx_fl S) E E' -> SR zsegs (mkCfg ms' md) Q) ->
  SR zsegs (mkCfg ms md) Q.
Proof.
intros L A md E S ms S' fuel stops d Q (HS & Hag & HMR & Hout & Hscr & HW & Hfrm & Hfr) Hex Hsk Hxb Hk0 Hfrs Hfat Hwin Hown Hh Hlz K.
destruct (exploreB_frame zsegs tbl TBL _ _ _ S _ E ms Hex HS Hsk) as (L' & ms' & E' & HL & Hm & HS' & HA & _ & Hsk' & _ & Hf).
destruct HL as [<-|[]].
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
assert (WD : forall a, (scratch_k B stk (s_regs s0) a \/ W a) \/ ~ (scratch_k B stk (s_regs s0) a \/ W a)).
{ intros a. destruct (Wdec a) as [Hw|Hw]; [left; right; exact Hw|].
  assert (Hs : scratch_k B stk (s_regs s0) a \/ ~ scratch_k B stk (s_regs s0) a) by (unfold scratch_k; lia). tauto. }
assert (KEEPW : forall a, 0 <= a < 2 ^ 64 -> writable_at zsegs (ms_mem ms) a -> writable_at zsegs (ms_mem ms') a).
{ intros a Ha Hw. destruct (in_win_dec E S a) as [Hi|Hi]; [exact (WINW a Hi)|].
  exact (proj1 (proj2 (mb_eq' (ms_mem ms) (ms_mem ms') a (UN a Ha Hi))) Hw). }
pose proof HS' as ((HF' & _) & _). pose proof HF' as (Hfo' & _ & _ & _ & Hfrm' & _).
pose proof HS as ((HF & _) & _). pose proof HF as (Hfo & _).
apply (K E'); [|exact HA]. split; [exact HS'|]. split; [|split; [|split; [|split; [|split; [|split]]]]].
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
- intros r. rewrite (Hfo' r). change (ss_fregs (sx_ss (bx_e S'))) with (ss_fregs (bss S')). rewrite Hfrs. rewrite (sv_denot_agree _ E E' _ HA (sfr_get_atoms_lt _ _ r Hfat)). rewrite <- (Hfr r), (Hfo r). reflexivity.
Qed.
Definition reentry_obl (E : env) (S : bx) (ms : machine_state) (regs2 : bvmap 5 word) (m2 : word -> option byte) (k : nat)
  (cs : list (list (Z * Z) * list chunk)) (nr : smem) (nfa : list (nat * afact)) (xv : nat -> word) : Prop :=
  (forall r dr ad, In (r, (dr, ad)) (combine (ss_mem (bss S)) cs) -> forall o, r_lo r <= o < r_hi r -> indrop dr o = false ->
     mbyte zsegs m2 (base_val E (r_base r) + o) = mbyte zsegs (ms_mem ms) (base_val E (r_base r) + o) /\
     (writable_at zsegs (ms_mem ms) (base_val E (r_base r) + o) <-> writable_at zsegs m2 (base_val E (r_base r) + o))) /\
  (forall r dr ad, In (r, (dr, ad)) (combine (ss_mem (bss S)) cs) -> forall o, r_wlo r <= o < r_whi r -> indrop dr o = true ->
     writable_at zsegs m2 (base_val E (r_base r) + o)) /\
  (forall r dr ad, In (r, (dr, ad)) (combine (ss_mem (bss S)) cs) ->
     Forall (chunk_ok zsegs (env_post E k regs2 xv) m2 (base_val E (r_base r))) ad) /\
  Forall (region_ok zsegs (env_post E k regs2 xv) m2) nr /\
  pairwise_disjoint (env_post E k regs2 xv) nr /\
  (forall r y, In r (ss_mem (bss S)) -> In y nr -> extent_disjoint (env_post E k regs2 xv) r y) /\
  atoms_ok (env_post E k regs2 xv) nfa.

Theorem FI_call {Args} (Sc : scontract Args) (pc : Z) (a : Args) :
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
destruct (K L2 A2 regs2 mem2 md2 h' HMR2 OL OA Omd Om Hret) as (xv & U1 & U2 & (R1 & R2 & R3 & R4 & R5 & R6 & R7) & K2).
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
End c.
End NativeWorldImage.
