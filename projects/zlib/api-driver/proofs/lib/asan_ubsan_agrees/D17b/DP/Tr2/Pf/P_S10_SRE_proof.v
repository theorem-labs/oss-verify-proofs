(*                          (api r2          PLAIN, pin            , lps         ): proof of segment P_S10_SRE
   (D17b/DP/Tr2/Seg/P_S10_SRE: frag_S0_stmtP + frag_RE_stmtP), target_run+0x3d14 .. target_run+0x1a0 | target_run+0x3dbc.
                   11-15 texts (w2 sources, plain tactics): the walks                      (tr_S0) and                     
   (tr_RE), the fragments D17b/DP/Sp/P_fr_s0.v (freed_reframe_note, frag_S0_proof) and D17b/DP/Sp/P_fr_end.v:66
   (frag_RE_proof). r2 changes: frame 1328, scratch [SPF, +80), band A at SPF+80 (any_failed word 1 @88, RSTDOUT word 2 @96,
   c0 & 3 word 14 @192, rep word 17 @216), line @280, V @520, locals @1168, saves @1224; S0 loads rep into s0 (kept for RE);
   RE has no status word (one flag store, then rep + 1 / beq on s0).
   Section hypotheses (RULING          ): TW (11-15 P_fr_s0.v:43), snprintf_c_proof_r2 (site, 11-15 Pf_iface.v:179, used at
   P_tr_S0.v:131), fwrite_stdout_proof_r2 (site, 11-15 F_fwrite_so_proof.v:32, used at P_tr_S0.v:188).
   Small pure helpers of 11-15 D17b/DP/Sp/P_fr_note.v:41-231 and P_vnote.v:109 proved locally under their names (RULING    ). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require MallocRep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib SFModel Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_fmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles Stdio_kit F_syscalls.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit RDriver_iface RDriver_ctx.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import snprintf_c_proof_r2 fwrite_stdout_proof_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep DriverD ArmSpec DslMonad DslPrimD DslRunD DslRunDFacts DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ExitKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import SegBase P_S10_SRE.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(* ====================================================================== *)
(** ** Band tactics over the r2 constant band (Tr2/PSpFrame.const_cells) *)
(* ====================================================================== *)
Local Ltac unband H := unfold const_cells in H; cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed] in H;
                       unfold P_IHDR, PDSL_STATICS, P_FMT_SHORT, ZCAP_4010, ZCAP_2010, ZCAP_80, ZCAP_8010, ZCAP_CMP in H.
Local Ltac reband := unfold const_cells; cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed];
                     unfold P_IHDR, PDSL_STATICS, P_FMT_SHORT, ZCAP_4010, ZCAP_2010, ZCAP_80, ZCAP_8010, ZCAP_CMP.

(* ====================================================================== *)
(** ** Local pure helpers (RULING    ), each named as its 11-15 source *)
(* ====================================================================== *)
(** 11-15 D17b/DP/Sp/P_tr_RX.v:18 *)
Definition flag_or (f x : Z) : Z := if f =? 0 then x else 1.

(** 11-15 D17b/DP/Sp/P_fr_note.v:41-56: footprints "the spine's stack window, or exactly the stdout FILE / its buffer" *)
Definition wnote (W : list (Z * Z)) (lo hi : Z) : Prop :=
  Forall (fun iv : Z * Z => (lo <= fst iv /\ snd iv <= hi) \/ (fst iv = RSTDOUT /\ snd iv = RSTDOUT + 232) \/ (fst iv = RSTDOUT_BUF /\ snd iv = RSTDOUT_BUF + 1024)) W.

Lemma wnote_disjoint : forall W lo hi A n, wnote W lo hi -> (A + n <= lo \/ hi <= A) ->
  (A + n <= RSTDOUT \/ RSTDOUT + 232 <= A) -> (A + n <= RSTDOUT_BUF \/ RSTDOUT_BUF + 1024 <= A) -> disjoint_from W A n.
Proof.
  intros W lo hi A n HW HA HB HC. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.

Lemma wnote_outside : forall W lo hi x, wnote W lo hi -> (x < lo \/ hi <= x) ->
  ~ (RSTDOUT <= x < RSTDOUT + 232) -> ~ (RSTDOUT_BUF <= x < RSTDOUT_BUF + 1024) -> outside W x.
Proof.
  intros W lo hi x HW Hx HB HC. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.

(** S0's footprint as a [wnote] (proved apart, small context: speed gate    ) *)
Lemma wnote_s0 : forall lo sp hi, lo <= sp -> sp + 712 <= hi ->
  wnote [(lo, sp); (sp, sp + 40); (sp + 280, sp + 520); (sp + 696, sp + 712); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] lo hi.
Proof.
  intros lo sp hi H1 H2. unfold wnote.
  constructor; [left; cbn; lia|]. constructor; [left; cbn; lia|]. constructor; [left; cbn; lia|]. constructor; [left; cbn; lia|].
  constructor; [right; left; split; reflexivity|]. constructor; [right; right; split; reflexivity|]. constructor.
Qed.

(** the summary's counters fit their conversions (small context: speed gate    ) *)
Lemma s0_bounds : forall (d : DS), vm_wf d ->
  0 <= d_steps d < 2^64 /\ 0 <= d_n_ok d < 2^64 /\ 0 <= d_n_liberr d < 2^64 /\ 0 <= d_n_skip d < 2^64 /\
  0 <= d_n_chk d < 2^64 /\ 0 <= d_n_fail d < 2^64 /\ 0 <= d_out_bytes d < 2^64 /\ 0 <= d_digest d < 2^64.
Proof.
  intros d WF. pose proof (vw_steps _ WF) as A1. pose proof (vw_budget _ WF) as A2. pose proof (vw_step_max _ WF) as A3.
  pose proof (vw_n_ok _ WF) as A4. pose proof (vw_n_liberr _ WF) as A5. pose proof (vw_n_skip _ WF) as A6. pose proof (vw_n_chk _ WF) as A7.
  pose proof (vw_n_fail _ WF) as A8. pose proof (vw_out_bytes _ WF) as A9. pose proof (vw_digest _ WF) as A10. clear WF.
  repeat split; lia.
Qed.

(** 11-15 D17b/DP/Sp/P_fr_note.v:82-99: length facts of the kit's renderers *)
Lemma udigits_aux_length : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length 23 (v / 10)). lia.
Qed.
Lemma hex_aux_length : forall k v acc, length (hex_aux k v acc) = (k + length acc)%nat.
Proof. induction k as [|k IH]; intros v acc; cbn [hex_aux]; [reflexivity|]. rewrite IH. cbn [length]. lia. Qed.
Lemma hex16_length : forall v, length (hex16 v) = 16%nat.
Proof. intros v. unfold hex16. rewrite hex_aux_length. reflexivity. Qed.

(** 11-15 D17b/DP/Sp/P_vnote.v:109: a consumed [implM] spec returns into more silent code of the caller *)
Lemma implM_post_evt_sp : forall {St A} (c : M St A) s Q Q' ms,
  implM psegs c s Q ms -> (forall a s' ms', Q a s' ms' -> evt psegs (Q' a s') ms') ->
  implM psegs c s Q' ms.
Proof.
  intros St A c s Q Q' ms H HQ. unfold implM in *.
  assert (G : forall (t : itree node (exc (A * St))) (P P' : exc (A * St) -> machine_state -> Prop) ms0,
            impl psegs (at_node psegs) t P ms0 -> (forall r ms', P r ms' -> evt psegs (P' r) ms') -> impl psegs (at_node psegs) t P' ms0).
  { induction t as [r|nd k IH]; intros P P' ms0 H0 HP; cbn in *.
    - eapply evt_cut; [exact H0|]. intros ms' H'. apply HP. exact H'.
    - eapply evt_mono; [exact H0|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp. eapply IH; eauto. }
  eapply G; [exact H|]. intros [|[a s']] ms' H'; cbn in *; [apply evt_done; exact I| apply HQ; exact H'].
Qed.

(** 11-15 D17b/DP/Sp/P_tr_S0.v:32-71 over the r2 frame: V after the summary's two stores; the conversion arguments; the
    scratch band [SPF, SPF+80) re-read as five words + 40 bytes *)
Definition s0_vmc (v : vmc) : vmc := set_arena v 0 0.

Definition s0_args (rep : Z) (v : vmc) : list parg :=
  [PA_s (DslBytes.s "zlib"%string); PA_u rep; PA_lu (mv_steps v); PA_lu (mv_n_ok v); PA_lu (mv_n_liberr v); PA_lu (mv_n_skip v);
   PA_lu (mv_n_chk v); PA_lu (mv_n_fail v); PA_lu (mv_out_bytes v); PA_lu (mv_digest v)].

Lemma scr_recast5 : forall m A (scr : list byte), rw_cells psegs m A [CB 80 scr] ->
  exists (z0 z1 z2 z3 z4 : Z) (rest : list byte),
    rw_cells psegs m A [C8 (Z_to_bv 64 z0); C8 (Z_to_bv 64 z1); C8 (Z_to_bv 64 z2); C8 (Z_to_bv 64 z3); C8 (Z_to_bv 64 z4); CB 40 rest].
Proof.
  intros m A scr H.
  assert (L : length scr = 80%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  assert (R : rw_cells psegs m A ([] ++ CB (8 * 5) (firstn 40 scr) :: [CB 40 (skipn 40 scr)])).
  { eapply rw_cells_recast; [exact H| | | reflexivity].
    - cbn. rewrite length_firstn, length_skipn. repeat split; lia.
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. apply firstn_skipn. }
  apply rw_cells_cb_words in R. cbn [app] in R.
  pose proof (zjunks_length 5 (firstn 40 scr)) as LZ.
  destruct (zjunks 5 (firstn 40 scr)) as [|z0 [|z1 [|z2 [|z3 [|z4 [|z5 l]]]]]]; cbn in LZ; try lia.
  exists z0, z1, z2, z3, z4, (skipn 40 scr). exact R.
Qed.

Lemma scr_merge5 : forall m A (w0 w1 w2 w3 w4 : word) (rest : list byte),
  rw_cells psegs m A [C8 w0; C8 w1; C8 w2; C8 w3; C8 w4; CB 40 rest] -> exists scr : list byte, rw_cells psegs m A [CB 80 scr].
Proof.
  intros m A w0 w1 w2 w3 w4 rest H.
  assert (L : length rest = 40%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  eexists. apply (rw_cells_merge psegs m A [] [C8 w0; C8 w1; C8 w2; C8 w3; C8 w4; CB 40 rest] []). rewrite app_nil_r. exact H.
Qed.

Lemma rw5_bytes_at : forall m A (w0 w1 w2 w3 w4 : word) (rest : list byte),
  rw_cells psegs m A [C8 w0; C8 w1; C8 w2; C8 w3; C8 w4; CB 40 rest] -> bytes_at psegs m A (u64s [w0; w1; w2; w3; w4]).
Proof.
  intros m A w0 w1 w2 w3 w4 rest H. pose proof (rw_cells_bytes_at _ _ _ _ H) as B. cbn [cells_bytes cbytes] in B.
  apply (proj1 (proj1 (bytes_at_app psegs m A (u64s [w0; w1; w2; w3; w4]) (rest ++ [])) ltac:(cbn [u64s]; rewrite <- ?app_assoc; cbn [app]; exact B))).
Qed.

Section Seg10.
  Hypothesis TW : towrite_stmt.
  Hypothesis snprintf_c_proof_r2 : snprintf_c_proof_r2_stmt.
  Hypothesis fwrite_stdout_proof_r2 : fwrite_stdout_proof_r2_stmt.

  (* ==================================================================== *)
  (** ** tr_S0 (11-15 P_tr_S0.v:95): target_run+0x3d14 -> target_run+0x3d9c (P_RE) *)
  (* ==================================================================== *)
  Section S0.
    Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
    Hypothesis GS : forall s so, get_so (set_so so s) = so.
    Hypothesis SS : forall s so so', set_so so' (set_so so s) = set_so so' s.

    Definition S0_post (SPF cfg cfgl : Z) (x3 x4 x9 x18 x19 x27 : word) (k : pconst) (af rep : Z) (v : vmc) (lo : Z) (canary : word)
        (m : word -> option byte) : unit -> St -> machine_state -> Prop :=
      fun _ st' ms' => exists (y1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32)
                              (scr' line' : list byte) (m' : word -> option byte),
        ms' = MS (plregs SPF cfg cfgl y1 x3 x4 t0 t1 t2 (Z_to_bv 64 rep) x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x27 t3 t4 t5 t6)
                 F' (Z_to_bv 64 P_RE) fc' None m' (seg_rom psegs)
        /\ frm0 fc'
        /\ munch [(lo, SPF); (SPF, SPF + 40); (SPF + 280, SPF + 520); (SPF + 696, SPF + 712); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m m'
        /\ wmono psegs m m' /\ mem_inv psegs m'
        /\ stk psegs m' lo SPF
        /\ VAT psegs m' (SPF + 520) (s0_vmc v)
        /\ rw_cells psegs m' SPF [CB 80 scr']
        /\ rw_cells psegs m' (SPF + 80) (const_cells k af rep)
        /\ rw_cells psegs m' (SPF + 280) [CB 240 line']
        /\ stdout_file m' (get_so st')
        /\ ssp_cells m' canary /\ stdout_ptr_cells m'.

    Lemma tr_S0 : forall (SPF cfg cfgl lo af rep : Z) (k : pconst) (v : vmc) (st : St) (canary : word) (scr line : list byte)
        (ps : list (list Z)) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
        (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 : word),
      AddrP.img_hi <= lo -> lo + 6192 <= SPF -> SPF + 1328 <= 2^47 -> SPF mod 16 = 0 ->
      VAT psegs m (SPF + 520) v -> vmc_wf v -> 0 <= rep < 2^32 ->
      rw_cells psegs m SPF [CB 80 scr] -> rw_cells psegs m (SPF + 80) (const_cells k af rep) ->
      rw_cells psegs m (SPF + 280) [CB 240 line] ->
      printf_pieces FMT_summary (s0_args rep v) = Some (ps, r) -> 1 <= zlength (concat ps) < 2^31 -> Forall (fun c => 0 <= c < 256) (concat ps) ->
      stk psegs m lo SPF -> stdout_file m (get_so st) -> ssp_cells m canary -> stdout_ptr_cells m -> mem_inv psegs m -> frm0 fc ->
      implM psegs (stdout_fwritex get_so set_so (firstn 239 (concat ps))) st
            (S0_post SPF cfg cfgl x3 x4 x9 x18 x19 x27 k af rep v lo canary m)
            (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
                F (Z_to_bv 64 P_S0) fc None m (seg_rom psegs)).
    Proof.
      intros until x31. intros LO0 LO SPB SP16 V WF RR SCR BD LN PP LR BYc ST SOF SSP SPC MI FRM.
      pose proof snprintf_c_proof_r2 as SNP. unfold snprintf_c_proof_r2_stmt in SNP.
      pose proof (fwrite_stdout_proof_r2 St get_so set_so) as FWS.
      unfold plregs, P_S0, P_RE, P_VH_OFF, P_VH_END, P_FNV_BASIS in *.
      pose proof (printf_pieces_length _ _ _ _ PP) as ER.
      pose proof SSP as SSP0. destruct SSP as [GOT GUARD]. unfold got_ssp, ssp_guard in GOT, GUARD.
      pose proof SPC as SPC0. destruct SPC as [GOTC CONC]. unfold PGOT_STDOUT, PSTDOUT_CONST, MallocRep.wz in GOTC, CONC.
      pose proof (wf_steps v WF) as R1. pose proof (wf_n_ok v WF) as R2. pose proof (wf_n_liberr v WF) as R3. pose proof (wf_n_skip v WF) as R4.
      pose proof (wf_n_chk v WF) as R5. pose proof (wf_n_fail v WF) as R6. pose proof (wf_out_bytes v WF) as R7. pose proof (wf_digest v WF) as R8.
      pose proof (wf_arena v WF) as R9. pose proof (wf_live v WF) as R10.
      unfold zu64, zu32, zi31 in R1, R2, R3, R4, R5, R6, R7, R8, R9, R10.
      destruct (scr_recast5 m SPF scr SCR) as (z0 & z1 & z2 & z3 & z4 & rest & SC5). clear SCR.
      pose proof (munch_refl [(lo, SPF); (SPF, SPF + 40); (SPF + 280, SPF + 520); (SPF + 696, SPF + 712); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m) as MU0.
      pose proof (wmono_refl psegs m) as WM0.
      pose proof (munch_refl [(lo, SPF); (SPF, SPF + 40); (SPF + 280, SPF + 520); (SPF + 696, SPF + 712)] m) as MUs.
      vat_open V. unband BD.
      eapply (implM_evt psegs). 2:{ intros ms' H; exact H. } cbv beta.
      (* 8 loads ; add a1 ; sd 0 ; sd 0 ; sd digest,32 ; auipc ; auipc ; add a0 ; li a1 ; add a2 ; add a3 ; 4 sd ; ld s0 = rep ;
         mv a4,s0 ; jal snprintf *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      (* snprintf (site snprintf_c_proof_r2): D = line, stack words = the five scratch words *)
      eapply evt_cut.
      { eapply SNP with (D := SPF + 280) (A := P_FMT_SUMMARY) (fmt := FMT_summary) (args := s0_args rep v) (ps := ps) (r := r) (lo := lo) (canary := canary)
          (stw := [Z_to_bv 64 (mv_n_skip v); Z_to_bv 64 (mv_n_chk v); Z_to_bv 64 (mv_n_fail v); Z_to_bv 64 (mv_out_bytes v); Z_to_bv 64 (mv_digest v)]);
          [ reflexivity | reflexivity | reflexivity | exact LN | vm_compute; reflexivity
          | rewrite unsigned_lit by lia; eapply rw5_bytes_at; exact SC5
          | cbn [args_static arg_static app s0_args]; rewrite !unsigned_lit by lia; repeat split; try lia; vm_compute; try reflexivity; try lia
          | exact PP | vm_compute; reflexivity
          | rewrite unsigned_lit by lia; exact ST | rewrite unsigned_lit by lia; unfold SNP_DEPTH; lia | unfold GLOBALS_TOP; lia
          | split; [exact GOT| exact GUARD] | exact MI | exact FRM
          | rewrite unsigned_lit by lia; unfold zlength; cbn [length Z.of_nat]; lia | unfold VSN_N; lia ]. }
      cbv beta. intros ms1 PO1.
      destruct PO1 as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & Ft & fc1 & junk1 & m1 & -> & MU1 & WM1 & MI1 & FRM1 & FEQ & ST1 & SSP1 & LINE1).
      rewrite unsigned_lit in MU1, ST1 by lia. unfold VSN_N in LINE1, MU1.
      rewrite (ret_pc_even (addr! (AddrP.f_target_run + 0x3d78))) by (cbn; lia).
      (* everything outside snprintf's footprint [(lo,SPF); line] survived the call *)
      lazymatch type of MU1 with munch _ ?mq ?mx =>
        assert (TR : forall A cs, rw_cells psegs mq A cs -> (SPF + 520 <= A \/ A + Z.of_nat (cells_size cs) <= SPF + 280) -> SPF <= A ->
                                  A + Z.of_nat (cells_size cs) <= 2^64 -> rw_cells psegs mx A cs)
          by (intros A0 cs H HA HB HC; eapply (rw_cells_transport psegs _ mq mx); [exact H| exact MU1| exact WM1| cbn; lia]);
        assert (TRlo : forall A (w : word), rw_cells psegs mq A [C8 w] -> A + 8 <= RSTDOUT -> rw_cells psegs mx A [C8 w])
          by (intros A0 w H HA; eapply (rw_cells_transport psegs _ mq mx); [exact H| exact MU1| exact WM1| cbn; lia])
      end.
      apply TR in SC5; [| cbn; lia| lia| cbn; lia]. apply TR in BD; [| cbn; lia| lia| cbn; lia].
      apply TR in V; [| cbn; lia| lia| cbn; lia].
      apply TRlo in GOTC; [| lia]. apply TRlo in CONC; [| lia].
      pose proof SSP1 as SSP1'. destruct SSP1 as [GOT1 GUARD1]. unfold got_ssp, ssp_guard in GOT1, GUARD1.
      clear TR TRlo GOT GUARD.
      (* the clipped line *)
      set (o := concat ps) in *. set (n := Z.min r 239).
      assert (LOR : zlength o = r) by (rewrite ER; reflexivity).
      assert (FK : firstn (Z.to_nat (Z.min (zlength o) (240 - 1))) o = firstn 239 o).
      { rewrite LOR. destruct (Z.le_gt_cases r 239) as [LE|GT].
        - rewrite Z.min_l by lia. rewrite (firstn_all2 o) by (unfold zlength in LOR; lia). symmetry. apply firstn_all2. unfold zlength in LOR; lia.
        - rewrite Z.min_r by lia. reflexivity. }
      rewrite FK in LINE1. replace (Z.min (zlength o) (240 - 1)) with n in LINE1 by (rewrite LOR; reflexivity).
      assert (NB : 1 <= n <= 239 /\ n <= r) by (subst n; lia).
      assert (LL : zlength (firstn 239 o) = n) by (subst n; unfold zlength in *; rewrite length_firstn; lia).
      assert (SRC : bytes_at psegs m1 (SPF + 280) (F_fmt_fp_lib.zb (firstn 239 o)))
        by (pose proof (rw_cells_bytes_at _ _ _ _ LINE1) as B; cbn [cells_bytes cbytes] in B; exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) B))).
      assert (BYl : Forall (fun c => 0 <= c < 256) (firstn 239 o)) by (rewrite <- (firstn_skipn 239 o) in BYc; exact (proj1 (proj1 (Forall_app _ _ _) BYc))).
      (* blez a0 (not taken) ; mv a2,a0 ; li a0,239 ; bltu a2,a0 *)
      zstep. br_f Bf. zstep. zstep. zstep.
      (* both sides of the clip meet at target_run+0x3d8c with a2 = n *)
      lazymatch goal with |- evt _ ?Q (MS ?R ?FF _ ?fcc None ?mm ?rom) =>
        lazymatch R with context C [Some (Z_to_bv 64 r)] => let R' := context C [Some (Z_to_bv 64 n)] in
          assert (K38 : evt psegs Q (MS R' FF (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x3d8c))) fcc None mm rom))
        end end.
      2:{ destruct (Z.lt_ge_cases r 239) as [LT|GE].
          - br_t Bc. clear Bc. assert (En : n = r) by (subst n; lia). rewrite En in K38. exact K38.
          - br_f Bc. clear Bc. zstep. assert (En : n = 239) by (subst n; lia). rewrite En in K38. exact K38. }
      (* add a0 = line ; li a1,1 ; ld a3 = band word 2 = RSTDOUT ; jal fwrite *)
      zstep. zstep. zstep. zstep.
      apply evt_done.
      lazymatch goal with |- implM _ _ _ _ (MS _ _ _ _ _ ?mx _) =>
        pose proof (stdout_file_munch _ m mx _ ltac:(eapply munch_trans; [exact MUs| eapply munch_weaken; [| exact MU1]; unfold sub_fp; cbn [outside]; intros; lia])
                      ltac:(eapply wmono_trans; [exact WM0| exact WM1]) ltac:(intros a Ha; unfold stdout_addr in Ha; cbn; lia) SOF) as SOF2
      end.
      eapply implM_post_evt_sp.
      { eapply FWS with (lo := lo) (canary := canary);
          [ exact GS | exact SS | exact TW | exact SOF2
          | rewrite unsigned_lit by lia; exact SRC | exact BYl | rewrite LL; lia
          | reflexivity | rewrite LL; reflexivity | reflexivity
          | rewrite unsigned_lit by lia; exact ST1 | rewrite unsigned_lit by lia; unfold FWRITE_SO_DEPTH, OUT_DEPTH; lia | unfold GLOBALS_TOP; lia
          | rewrite unsigned_lit by lia; lia | rewrite unsigned_lit by lia; rewrite LL; lia
          | rewrite !unsigned_lit by lia; right; lia
          | rewrite unsigned_lit by lia; rewrite LL; right; lia
          | rewrite unsigned_lit by lia; rewrite LL; right; lia
          | exact SSP1' | exact MI1 ]. }
      cbv beta. intros [] st2 ms2 PO2.
      destruct PO2 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m3 & -> & MU3 & WM3 & MI3 & ST3 & SOF3 & SSP3).
      rewrite unsigned_lit in MU3, ST3 by lia.
      rewrite (ret_pc_even (addr! (AddrP.f_target_run + 0x3d9c))) by (cbn; lia).
      (* everything above SPF and outside the FILE/buffer survived fwrite *)
      assert (TR3 : forall A cs, rw_cells psegs m1 A cs -> SPF <= A -> A + Z.of_nat (cells_size cs) <= 2^47 -> rw_cells psegs m3 A cs)
        by (intros A0 cs H HA HB; eapply (rw_cells_transport psegs _ m1 m3); [exact H| exact MU3| exact WM3| cbn; lia]).
      assert (TR3lo : forall A (w : word), rw_cells psegs m1 A [C8 w] -> A + 8 <= RSTDOUT -> rw_cells psegs m3 A [C8 w])
        by (intros A0 w H HA; eapply (rw_cells_transport psegs _ m1 m3); [exact H| exact MU3| exact WM3| cbn; lia]).
      apply TR3 in SC5; [| lia| cbn; lia]. apply TR3 in BD; [| lia| cbn; lia]. apply TR3 in V; [| lia| cbn; lia].
      apply TR3 in LINE1; [| lia| cbn; lia].
      apply TR3lo in GOTC; [| lia]. apply TR3lo in CONC; [| lia].
      apply evt_done. unfold S0_post.
      destruct (scr_merge5 _ _ _ _ _ _ _ _ SC5) as [scr' SCR'].
      (* the line band back to one 240-byte cell *)
      lazymatch type of LINE1 with rw_cells _ _ _ ?lc =>
        assert (LNm : rw_cells psegs m3 (SPF + 280) ([] ++ CB (cells_size lc) (cells_bytes lc) :: [])) by (apply rw_cells_merge; cbn [app]; rewrite ?app_nil_r; exact LINE1);
        replace (cells_size lc) with 240%nat in LNm by (cbn -[Z.to_nat Z.sub]; lia)
      end.
      cbn [app] in LNm.
      do 18 eexists. eexists scr', _, m3.
      split; [reflexivity|]. split; [exact FRM1|].
      split. { eapply munch_trans; [exact MU0|]. eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU3]]; unfold sub_fp; cbn [outside]; intros; lia. }
      split; [eapply wmono_trans; [exact WM0| eapply wmono_trans; [exact WM1| exact WM3]]|].
      split; [exact MI3|]. split; [exact ST3|].
      split; [unfold s0_vmc; vat_close; exact V|].
      split; [exact SCR'|]. split; [reband; exact BD|]. split; [exact LNm|].
      split; [exact SOF3|]. split; [exact SSP3| split; [exact GOTC| exact CONC]].
    Qed.
  End S0.

  (* ==================================================================== *)
  (** ** tr_RE (11-15 P_tr_RX.v:29): target_run+0x3d9c -> next repeat target_run+0x1a0 | return path target_run+0x3dbc *)
  (* ==================================================================== *)
  Lemma tr_RE : forall (Q : machine_state -> Prop) (SPF cfg cfgl af rep : Z) (k : pconst) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 : word),
    AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> 0 <= rep <= 3 -> 0 <= pk_c0 k < 256 ->
    VAT psegs m (SPF + 520) v -> vmc_wf v -> rw_cells psegs m (SPF + 80) (const_cells k af rep) -> mem_inv psegs m ->
    0 <= af <= 1 ->
    (forall (m' : word -> option byte), rep <> Z.land (pk_c0 k) 3 ->
       rw_cells psegs m' (SPF + 80) (const_cells k (flag_or (mv_failed v) af) rep) ->
       munch [(SPF + 88, SPF + 96)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 rep) x9 (Z_to_bv 64 (rep + 1)) (Z_to_bv 64 (Z.land (pk_c0 k) 3)) x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_REPEAT_HEAD) fc None m' (seg_rom psegs))) ->
    (forall (m' : word -> option byte), rep = Z.land (pk_c0 k) 3 ->
       rw_cells psegs m' (SPF + 80) (const_cells k (flag_or (mv_failed v) af) rep) ->
       munch [(SPF + 88, SPF + 96)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 rep) x9 (Z_to_bv 64 (rep + 1)) (Z_to_bv 64 (Z.land (pk_c0 k) 3)) x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_X) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 rep) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 P_RE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SP0 SPB RR C0 V WF BD MI AFR K1 K2. unfold plregs, P_VH_OFF, P_VH_END, P_FNV_BASIS, P_RE, P_X, P_REPEAT_HEAD in *.
    pose proof (munch_refl [(SPF + 88, SPF + 96)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof (wf_failed v WF) as R1. unfold zi31 in R1.
    assert (C3 : 0 <= Z.land (pk_c0 k) 3 <= 3) by (pose proof (cfg_repeats_range (pk_c0 k) C0); unfold cfg_repeats in *; lia).
    vat_open V. unband BD.
    (* lw failed ; beqz ; [li 1 ; sd 88] *)
    zstep. rewrite (sx32_small (mv_failed v)) by lia. zstep.
    assert (TAIL : forall (mq : word -> option byte) (y10 : word),
      rw_cells psegs mq (SPF + 80) (const_cells k (flag_or (mv_failed v) af) rep) ->
      munch [(SPF + 88, SPF + 96)] m mq -> wmono psegs m mq -> mem_inv psegs mq ->
      evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 (Z_to_bv 64 rep) x9 y10 x11 x12 x13 x14 x15 x16 x17 x18 x19
                          (Z_to_bv 64 (SPF + 712)) (Z_to_bv 64 1) (Z_to_bv 64 cfg) (Z_to_bv 64 (SPF + 1096)) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 1469598103934665603)
                          (Z_to_bv 64 cfgl) x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x3dac))) fc None mq (seg_rom psegs))).
    { intros mq y10 BDq MUq WMq MIq. clear BD MU WM MI V. unband BDq.
      (* addw a0,s0,1 ; ld a1,192 ; beq s0,a1 ; [j repeat head] *)
      zstep. try (match goal with |- context [Z_to_bv 64 (bv_swrap 32 ?e)] => rewrite (USpTac.swrap32_id e) by lia end).
      zstep. zstep.
      destruct (Z.eq_dec rep (Z.land (pk_c0 k) 3)) as [ER|NR].
      - br_t Br. clear Br. eapply (K2 _ ER); [reband; exact BDq| exact MUq| exact WMq| exact MIq].
      - br_f Br. clear Br. zstep. eapply (K1 _ NR); [reband; exact BDq| exact MUq| exact WMq| exact MIq]. }
    destruct (Z.eq_dec (mv_failed v) 0) as [F0|F1].
    - br_t Br. clear Br. apply (TAIL _ _); [| exact MU| exact WM| exact MI].
      unfold flag_or. rewrite (proj2 (Z.eqb_eq _ _) F0). reband. exact BD.
    - br_f Br. clear Br. zstep. zstep. apply (TAIL _ _); [| exact MU| exact WM| exact MI].
      unfold flag_or. rewrite (proj2 (Z.eqb_neq _ _) F1). reband. exact BD.
  Qed.

  Section Frags.
    Context {rc : runConstT}.
    Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
    Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
    Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
    Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
    Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
    Variable hp : option DslZlib.zobj -> Z -> Prop.

    #[local] Abbreviation TGT := (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf).
    #[local] Abbreviation mem := (word -> option byte).

    (** the six 11-15 conjuncts of [pactx_ok], read the same way before and after            C1 (R6 adds a 7th, last) *)
    Lemma pactx6 : forall F, pactx_ok F ->
      ac_sp F mod 16 = 0 /\ ATOP <= ac_lo F /\ ac_lo F + ARM_STACK_P <= ac_sp F /\ ac_sp F + P_TR_FRAME <= ac_ab F /\ ac_ab F <= 2^47
      /\ In (ac_buf F) (ac_lb F).
    Proof. intros F H. unfold pactx_ok in H. tauto. Qed.

    (** 11-15 D17b/DP/Sp/P_fr_note.v:156-231 (the note-footprint transports this fragment uses), RULING     *)
    Lemma aef_cells_frame_note : forall m m' W lo hi (d : DS),
      aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> munch W m m' -> wmono psegs m m' -> wnote W lo hi -> AddrP.img_hi <= lo ->
      aef_cells psegs PAEF_BLOCK PAEF_EXT m' d.
    Proof.
      intros m m' W lo hi d (A1 & A2 & A3 & rest & LR & A4) MU WM WB GT. unfold PAEF_BLOCK, PAEF_EXT in *.
      split; [| split; [| split]].
      - eapply rw_cells_transport; [exact A1| exact MU| exact WM| eapply wnote_disjoint; [exact WB| cbn; lia| cbn; lia| cbn; lia]].
      - eapply rw_cells_transport; [exact A2| exact MU| exact WM| eapply wnote_disjoint; [exact WB| cbn; lia| cbn; lia| cbn; lia]].
      - eapply rw_cells_transport; [exact A3| exact MU| exact WM| eapply wnote_disjoint; [exact WB| cbn; lia| cbn; lia| cbn; lia]].
      - exists rest. split; [exact LR|]. eapply rw_cells_transport; [exact A4| exact MU| exact WM|].
        (* the 4096-byte cell's size by conversion, not by cbn over a unary nat (speed gate    ) *)
        lazymatch goal with |- disjoint_from _ _ ?n => change n with 4096 end.
        eapply wnote_disjoint; [exact WB| lia| lia| lia].
    Qed.

    Lemma stdout_ptr_cells_frame_note : forall m m' W lo hi,
      stdout_ptr_cells m -> munch W m m' -> wmono psegs m m' -> wnote W lo hi -> AddrP.img_hi <= lo -> stdout_ptr_cells m'.
    Proof.
      intros m m' W lo hi UU MU WM WB GT. unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *. destruct UU as [U1 U2]. split.
      - eapply rw_cells_transport; [exact U1| exact MU| exact WM| eapply wnote_disjoint; [exact WB| cbn; lia| cbn; lia| cbn; lia]].
      - eapply rw_cells_transport; [exact U2| exact MU| exact WM| eapply wnote_disjoint; [exact WB| cbn; lia| cbn; lia| cbn; lia]].
    Qed.

    Lemma prelro_cells0_frame_note : forall m m' W lo hi,
      prelro_cells0 m -> munch W m m' -> wnote W lo hi -> AddrP.img_hi <= lo -> prelro_cells0 m'.
    Proof.
      intros m m' W lo hi UR MU WB GT a Ha. unfold PRELRO_LO, PRELRO_HI in *. rewrite <- (UR a Ha).
      apply MU. unfold wz. rewrite unsigned_lit by lia. eapply wnote_outside; [exact WB| lia| lia| lia].
    Qed.

    Lemma bytes_at_block_frame_note : forall st LB m m' W lo hi b A bs,
      bytes_at psegs m A bs -> RHEAP st LB m -> blk_addr b <= A -> In b LB -> A + zlength bs <= blk_addr b + blk_size b ->
      munch W m m' -> wnote W lo hi -> ATOP <= lo ->
      bytes_at psegs m' A bs.
    Proof.
      intros st LB m m' W lo hi b A bs BA HP IB HIN END MU WB CE.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HIN) as (_ & _ & _ & R4 & R5).
      eapply bytes_at_transport; [exact BA| exact MU|]. eapply wnote_disjoint; [exact WB| unfold zlength in END; lia| unfold zlength in END; lia| unfold zlength in END; lia].
    Qed.

    (** [presP] for the spine's window out of a note's footprint (11-15 P_fr_note.v:217, r2 frame 1328) *)
    Lemma presP_of_munch_note : forall F st LB m m' W,
      RHEAP st (ac_lb F ++ LB) m -> ATOP <= ac_lo F -> ac_lo F <= ac_sp F -> munch W m m' -> wmono psegs m m' ->
      wnote W (ac_lo F) (ac_sp F + 1328) ->
      presP F (winF F) m m'.
    Proof.
      intros F st LB m m' W HP CE LS MU WM WB a Ha HC. pose proof ATOP_lo as AL. split; [| intros X; apply WM; exact X].
      apply MU. rewrite wa_unsigned by lia.
      unfold pclient, PRELRO_LO, winF, plib_w, GLOBALS_TOP, P_TR_FRAME in *.
      destruct HC as [[H1 H2]|[HC|[HC NU]]].
      - eapply wnote_outside; [exact WB| lia| lia| lia].
      - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
        eapply wnote_outside; [exact WB| lia| lia| lia].
      - eapply wnote_outside; [exact WB| lia| |]; intros X; apply NU; [right; right; left; exact X| right; right; right; exact X].
    Qed.

    (** [FreedP] re-established across a footprint inside the frame below the locals, or the stdout FILE / its buffer
        (11-15 P_fr_s0.v:49, r2 offsets: V @520, locals @1168, frame 1328) *)
    Lemma freed_reframe_note : forall F (d d' : DS) st st' m m' W (c c' : vmc) errv,
      VAT psegs m (ac_sp F + 520) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
      RHEAP st (ac_lb F) m -> statics0 m ->
      aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
      bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
      blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
      rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> rauxv_ok m (ac_ab F) ->
      pactx_ok F ->
      (* the fragment *)
      munch W m m' -> wmono psegs m m' -> wnote W (ac_lo F) (ac_sp F + 1168) ->
      mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> stdout_file m' (ps_so st') -> ps_heap st' = ps_heap st ->
      VAT psegs m' (ac_sp F + 520) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> 0 <= mv_arena c' < 2^64 ->
      d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
      FreedP hp F d' st' m'.
    Proof.
      intros F d d' st st' m m' W c c' errv V REL WF HP S0 AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX AOK MU WM WN MI' ST' SO' HEQ V' REL' WF' AR'
             EP EC ES EN.
      pose proof (pactx6 F AOK) as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
      assert (WN' : wnote W (ac_lo F) (ac_sp F + 1328)).
      { eapply Forall_impl; [| exact WN]. intros [l h] Hx. cbn in *. lia. }
      exists c'. split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|]. split; [exact AR'|].
      split. { eapply RMalloc_iface.RHEAP_ext with (s := st); [| unfold ps_heap in HEQ; congruence| unfold ps_heap in HEQ; congruence].
               eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
               eapply Forall_impl; [| exact WN]. intros [l h] Hx. cbn in Hx.
               unfold rclient_write_ok, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. cbn. lia. }
      split. { destruct S0 as (armed & far & pad1 & pad2 & R1 & R2 & L1 & L2 & STC). exists armed, far, pad1, pad2.
               repeat (split; [assumption|]). unfold PDSL_STATICS in *.
               eapply rw_cells_transport; [exact STC| exact MU| exact WM| eapply wnote_disjoint; [exact WN| cbn; lia| cbn; lia| cbn; lia]]. }
      exists errv.
      split. { rewrite <- EC in *. unfold aef_cells. rewrite EC, ES, EN. eapply aef_cells_frame_note; [exact AEF| exact MU| exact WM| exact WN| lia]. }
      split; [exact SO'|].
      split. { rewrite EP. eapply (bytes_at_block_frame_note st (ac_lb F) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| exact INB| | exact MU| exact WN| exact CE].
               unfold zlength in *. rewrite to_bytes_length. lia. }
      split. { rewrite EC. eapply (bytes_at_block_frame_note st (ac_lb F) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| exact INB| | exact MU| exact WN| exact CE].
               unfold zlength in *. rewrite to_bytes_length. lia. }
      rewrite EP, EC.
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
      split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wnote_disjoint; [exact WN| cbn; lia| cbn; lia| cbn; lia]]. }
      split; [eapply stdout_ptr_cells_frame_note; [exact UP| exact MU| exact WM| exact WN| lia]|].
      split; [eapply prelro_cells0_frame_note; [exact UR| exact MU| exact WN| lia]|].
      split; [exact MI'|]. split; [exact ST'|].
      eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
      eapply Forall_impl; [| exact WN]. intros [l h] Hx. cbn in Hx. unfold RAUXV_CELL. cbn. lia.
    Qed.

    (* ------------------------------------------------------------------ *)
    (** ** frag_S0 (11-15 P_fr_s0.v:96) *)
    (* ------------------------------------------------------------------ *)
    Lemma frag_S0_proof : frag_S0_stmtP zstepD zkill_def zkill_inf zser_def zser_inf hp.
    Proof.
      unfold frag_S0_stmtP. intros F K d st m s sv rep x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x28 x29 x30 x31 FR fc
        SP FP SPR SL PSR DC DI RR FRM.
      subst rep.
      destruct FP as (c & V & REL & WF & ARR & HP & S0 & (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX)).
      pose proof SP as (AOK & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KR & KS). pose proof (pactx6 F AOK) as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.
      unfold P_TR_FRAME, ARM_STACK_P in *.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INB) as (R1 & R2 & R3 & R4 & R5).
      pose proof SL as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9).
      pose proof DC as (DP & DCF & DR & DT & DSM).
      pose proof SPR as ((scr & SCR) & (BD & PRM) & (hn & HN) & (line & LINE) & (loc & LOC) & SAV).
      assert (WFC : vmc_wf c).
      { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
        all: try (rewrite DP; lia). all: try (rewrite DCF; lia). all: exact (proj1 (VAT_lengths _ _ _ V)). }
      pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & Erest).
      pose proof (vw_steps _ WF) as W1. pose proof (vw_n_ok _ WF) as W2. pose proof (vw_n_liberr _ WF) as W3. pose proof (vw_n_skip _ WF) as W4.
      pose proof (vw_n_chk _ WF) as W5. pose proof (vw_n_fail _ WF) as W6. pose proof (vw_out_bytes _ WF) as W7. pose proof (vw_digest _ WF) as W8.
      pose proof (vw_budget _ WF) as W9. pose proof (vw_step_max _ WF) as W10. pose proof (vw_repeats _ WF) as W11.
      pose proof (RHEAP_ssp _ _ _ HP) as SSP.
      unfold P_BAND_OFF, P_PRIME_OFF, P_HN_OFF, P_S_OFF, P_LOCALS_OFF, P_SAVES_OFF, P_V_OFF in *.
      unfold lregsP, wz in *.
      (* the model: arena/live cleared, then the line *)
      unfold summaryD. apply implMD_modify_bind. apply implM_getD. unfold emit_raw. apply implMD_modify_bind. unfold emitD.
      set (d2 := sd_live (sd_arena d []) 0).
      (* the line as pf renders it *)
      pose proof (s0_bounds d WF) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8).
      assert (B0 : 0 <= ps_rep s < 2^32) by (clear - RR KR; lia).
      pose proof (line_summary (DslBytes.s "zlib"%string) (ps_rep s) (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_n_chk d) (d_n_fail d) (d_out_bytes d) (d_digest d)
                    ltac:(cbn; discriminate) B0 B1 B2 B3 B4 B5 B6 B7 B8) as [ps [PP CAT]].
      assert (SLD : summary_lineD TGT (ps_rep s) d2 = firstn 239 (concat ps)).
      { unfold summary_lineD. subst d2. dvcbn. rewrite KitFacts.ltakeN_firstn. rewrite CAT. reflexivity. }
      rewrite SLD.
      pose proof (printf_pieces_length _ _ _ _ PP) as ER. rewrite CAT in ER.
      assert (LNZ : 1 <= zlength (concat ps) < 2^31).
      { rewrite CAT. pose proof (udecZ_length (ps_rep s)). pose proof (udecZ_length (d_steps d)). pose proof (udecZ_length (d_n_ok d)). pose proof (udecZ_length (d_n_liberr d)).
        pose proof (udecZ_length (d_n_skip d)). pose proof (udecZ_length (d_n_chk d)). pose proof (udecZ_length (d_n_fail d)). pose proof (udecZ_length (d_out_bytes d)).
        pose proof (hex16_length (d_digest d)). unfold zlength. rewrite !length_app. cbn [length DslBytes.s]. lia. }
      assert (BYc : Forall (fun c => 0 <= c < 256) (concat ps)).
      { rewrite CAT. repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_hex16| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]. }
      eapply implMD_liftP.
      { eapply implM_keeps with (f := ps_heap); [| apply stdout_fwritex_k; intros; reflexivity].
        eapply (tr_S0 ps_so set_so_ps (fun s0 so => eq_refl) (fun s0 so so' => eq_refl) (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) (ac_lo F) (ps_af s) (ps_rep s) (ac_k F) c st CAN scr line ps _ m FR fc);
          [ lia | lia | lia | exact A16 | exact V | exact WFC | lia
          | exact SCR | exact BD | exact LINE
          | unfold s0_args; rewrite E12, E13, E14, E15, E18, E19, E22, E24; exact PP
          | exact LNZ | exact BYc | exact ST | exact SO | exact SSP | exact UP | exact MEMI | exact FRM ]. }
      cbv beta. intros [] st2 ms2 [PO HEQ].
      destruct PO as (y1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & scr' & line' & m' & -> & FRM' & MU & WM & MI' & ST' & V' & SCR' & BD' & LINE' & SO' & SSP' & UP').
      apply evt_done.
      exists y1, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m'.
      split; [reflexivity|]. split; [exact FRM'|].
      assert (WN : wnote [(ac_lo F, ac_sp F); (ac_sp F, ac_sp F + 40); (ac_sp F + 280, ac_sp F + 520); (ac_sp F + 696, ac_sp F + 712); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)]
                          (ac_lo F) (ac_sp F + 1168)) by (apply wnote_s0; clear - ALO; lia).
      split; [| split].
      - (* SummedP *)
        split; [| subst d2; dvcbn; split; reflexivity].
        eapply (freed_reframe_note F d _ st st2 m m' _ c (s0_vmc c) errv);
          try first [exact V| exact REL| exact WF| exact HP| exact S0| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                    | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU| exact WM| exact WN| exact MI'| exact ST'| exact SO'| exact HEQ| exact V'].
        + subst d2. pose proof REL as RL. unfold vm_rel, s0_vmc in RL |- *. dvcbn_in RL. dvcbn.
          repeat match type of RL with _ /\ _ => destruct RL as [? RL] end. repeat split; try assumption; try reflexivity.
        + subst d2. destruct WF; constructor; dvcbn; try assumption; try lia.
        + unfold s0_vmc. dvcbn. lia.
        + subst d2. reflexivity.
        + subst d2. reflexivity.
        + subst d2. reflexivity.
        + subst d2. reflexivity.
      - (* spriv *)
        unfold spriv, PCONSTS, P_BAND_OFF, P_PRIME_OFF, P_HN_OFF, P_S_OFF, P_LOCALS_OFF, P_SAVES_OFF.
        split; [exists scr'; exact SCR'|].
        split; [split; [exact BD'| eapply rw_cells_transport; [exact PRM| exact MU| exact WM| cbn; lia]]|].
        split; [exists hn; eapply rw_cells_transport; [exact HN| exact MU| exact WM| cbn; lia]|].
        split; [exists line'; exact LINE'|].
        split; [exists loc; eapply rw_cells_transport; [exact LOC| exact MU| exact WM| cbn; lia]|].
        eapply rw_cells_transport; [exact SAV| exact MU| exact WM| cbn; lia].
      - eapply (presP_of_munch_note F st []); [rewrite app_nil_r; exact HP| exact CE| clear - ALO; lia| exact MU| exact WM|].
        apply wnote_s0; clear - ALO; lia.
    Qed.

    (* ------------------------------------------------------------------ *)
    (** ** frag_RE (11-15 P_fr_end.v:66) *)
    (* ------------------------------------------------------------------ *)
    Lemma frag_RE_proof : frag_RE_stmtP hp.
    Proof.
      unfold frag_RE_stmtP. intros F K d st m s sv rep any_failed x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x28 x29 x30 x31 FR fc
        SP SU SPR SL FL PSR DC RR.
      subst rep.
      destruct SU as ((c & V & REL & WF & ARR & HP & S0 & (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX)) & DA & DL).
      pose proof SP as (AOK & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KR & KS). pose proof (pactx6 F AOK) as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.
      unfold P_TR_FRAME, ARM_STACK_P in *.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INB) as (R1 & R2 & R3 & R4 & R5).
      pose proof SL as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9). pose proof FL as AF0. unfold flags_slots in AF0.
      pose proof DC as (DP & DCF & DR & DT & DSM).
      pose proof SPR as ((scr & SCR) & (BD & PRM) & (hn & HN) & (line & LINE) & (loc & LOC) & SAV).
      assert (WFC : vmc_wf c).
      { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
        all: try (rewrite DP; lia). all: try (rewrite DCF; lia). all: exact (proj1 (VAT_lengths _ _ _ V)). }
      pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & Erest).
      unfold P_BAND_OFF, P_PRIME_OFF, P_HN_OFF, P_S_OFF, P_LOCALS_OFF, P_SAVES_OFF, P_V_OFF in *.
      unfold lregsP, wz in *.
      assert (AFR : 0 <= ps_af s <= 1) by (rewrite AF0; destruct any_failed; cbn; lia).
      lazymatch goal with |- evt _ ?Q _ =>
      assert (KK : forall m' (pcx : Z),
        rw_cells psegs m' (ac_sp F + 80) (const_cells (ac_k F) (flag_or (mv_failed c) (ps_af s)) (ps_rep s)) ->
        munch [(ac_sp F + 88, ac_sp F + 96)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
        pcx = (if ps_rep s + 1 =? k_repeats K then P_X else P_REPEAT_HEAD) ->
        evt psegs Q (MS (plregs (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7
                             (Z_to_bv 64 (ps_rep s)) (Z_to_bv 64 0x4010) (Z_to_bv 64 (ps_rep s + 1)) (Z_to_bv 64 (Z.land (pk_c0 (ac_k F)) 3))
                             x12 x13 x14 x15 x16 x17 (Z_to_bv 64 0x2010) x19 (Z_to_bv 64 255) x28 x29 x30 x31)
                        FR (Z_to_bv 64 pcx) fc None m' (seg_rom psegs)))
      end.
      { intros m' pcx BD' MU WM MI' ->. apply evt_done.
        exists m', (PSL (flag_or (mv_failed c) (ps_af s)) (ps_rep s)).
        split. { replace (Z.land (pk_c0 (ac_k F)) 3) with (k_repeats K - 1) by (rewrite <- N6; unfold cfg_repeats; lia). reflexivity. }
        assert (WB : wbelow [(ac_sp F + 88, ac_sp F + 96)] (ac_lo F) (ac_sp F + 1168)) by (unfold wbelow; repeat constructor; cbn; lia).
        unfold RepHeadP, BaseP, spriv, PCONSTS, P_BAND_OFF, P_PRIME_OFF, P_HN_OFF, P_S_OFF, P_LOCALS_OFF, P_SAVES_OFF, P_V_OFF.
        split; [| split; [| split; [| split; [| split]]]].
        - split; [| split; [| split]].
          + exists (vcells c). split; [| apply Nat2Z.inj; rewrite vcells_size; reflexivity].
            unfold VAT in V. eapply rw_cells_transport; [exact V| exact MU| exact WM| rewrite vcells_size; unfold VSIZE; cbn; lia].
          + destruct S0 as (armed & far & pad1 & pad2 & AR & FAR & L1 & L2 & STC). exists armed, far, pad1, pad2.
            repeat (split; [assumption|]). unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact STC| exact MU| exact WM| cbn; lia].
          + eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]. constructor; [left; cbn; lia| constructor].
          + exists errv. split; [eapply aef_cells_frame; [exact AEF| exact MU| exact WM| exact WB| lia]|].
            split; [eapply stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]|].
            split; [eapply (bytes_at_block_frame st (ac_lb F) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| exact INB| rewrite DP; unfold zlength in *; rewrite to_bytes_length; lia| exact MU| exact WB| exact CE]|].
            split; [eapply (bytes_at_block_frame st (ac_lb F) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| exact INB| rewrite DCF; unfold zlength in *; rewrite to_bytes_length; lia| exact MU| exact WB| exact CE]|].
            split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
            split; [unfold RERRNO in *; eapply rw_cells_transport; [exact ERR| exact MU| exact WM| cbn; lia]|].
            split; [eapply stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
            split; [eapply prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
            split; [exact MI'|]. split; [eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; lia]|].
            eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. constructor; [cbn; unfold RAUXV_CELL; lia| constructor].
        - split; [| split; [| split; [| split; [| split]]]].
          + exists scr. eapply rw_cells_transport; [exact SCR| exact MU| exact WM| cbn; lia].
          + unfold PCONSTS. cbn [ps_af ps_rep]. split; [exact BD'|]. eapply rw_cells_transport; [exact PRM| exact MU| exact WM| cbn; lia].
          + exists hn. eapply rw_cells_transport; [exact HN| exact MU| exact WM| cbn; lia].
          + exists line. eapply rw_cells_transport; [exact LINE| exact MU| exact WM| cbn; lia].
          + exists loc. eapply rw_cells_transport; [exact LOC| exact MU| exact WM| cbn; lia].
          + eapply rw_cells_transport; [exact SAV| exact MU| exact WM| cbn; lia].
        - exact SL.
        - reflexivity.
        - unfold flags_slots, flag_or in *. cbn [ps_af]. rewrite E20, AF0.
          destruct (d_failed d); destruct any_failed; reflexivity.
        - eapply (presP_of_munch F st []); [rewrite app_nil_r; exact HP| lia| exact MU| exact WM| unfold wbelow; repeat constructor; cbn; lia]. }
      eapply (tr_RE _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) (ps_af s) (ps_rep s) (ac_k F) c m FR fc); [lia| lia| lia| exact N1| exact V| exact WFC| exact BD| exact MEMI| exact AFR| |].
      - intros m' NE BD' MU WM MI'. eapply KK; [exact BD'| exact MU| exact WM| exact MI'|].
        rewrite <- N6 in *. unfold cfg_repeats in *. destruct (Z.eqb_spec (ps_rep s + 1) (Z.land (pk_c0 (ac_k F)) 3 + 1)); [lia| reflexivity].
      - intros m' EQ BD' MU WM MI'. eapply KK; [exact BD'| exact MU| exact WM| exact MI'|].
        rewrite <- N6 in *. unfold cfg_repeats in *. destruct (Z.eqb_spec (ps_rep s + 1) (Z.land (pk_c0 (ac_k F)) 3 + 1)); [reflexivity| lia].
    Qed.

    (** the segment: both fragment statements *)
    Theorem P_S10_SRE_proof : frag_S0_stmtP zstepD zkill_def zkill_inf zser_def zser_inf hp /\ frag_RE_stmtP hp.
    Proof. split; [exact frag_S0_proof| exact frag_RE_proof]. Qed.
  End Frags.
End Seg10.

Check P_S10_SRE_proof.
(* Print Assumptions P_S10_SRE_proof: run by checks/PA_seg10.v (kept out of this file: the command takes over 2 s, gate    ) *)
