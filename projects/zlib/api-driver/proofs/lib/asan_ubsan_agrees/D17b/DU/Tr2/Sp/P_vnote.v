(*                   (api r2          UBSAN pin         , lps         ):                         , the UBSan (DU) twin of       's
   D17b/DP/Tr2/Sp/P_vnote.v (     same module base name, same lemma names, same Section parameters), so that the DU twins of
   A_noteGO / A_reportGO / PA_note / PA_report / P_arm_note are the DP texts with DP -> DU names.
   The definitions are the DP ones (w2 D17b/DP/Sp/P_vnote.v:35-70) over the DU image. The two specs P_dsl_vnote_spec and
   P_dsl_note_spec are the DP statements with ONE extra premise, vA mod 8 = 0: the r2 UBSan dsl_vnote_v checks V's alignment
   (and a0,s0,7 at dsl_vnote_v+0x3c, unimp on a misaligned V), which plain r2 does not. Each spec is proved from the r2 UBSan walk
   D17b/DU/Tr2/Sp/U_vnote.v (the 11-15 UBSan walk of dsl_note / dsl_vnote / dsl_vnote_v, retargeted to r2 by       ; it calls
   dsl_fold out of line, D17b/DU/Sp/H_fold) by one application: the posts are the same cells (U_vnote's vnote_vmc fold v l em with
   fold = 1 / 0 is vnote_vmc_f true / false l v (zlength l) em), and printf_pieces + concat is U_vnote's renders (renders_intro).
   The Section keeps DP's hypothesis VSN : vsnprintf_c_stmt (Proof using), so callers pass the same arguments as on plain. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr ITree Nodes Decode SysStep MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFModel F_fmt_fp_lib Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg F_syscalls StdioFiles Stdio_kit F_fwrite_so F_fwrite_so_proof RDriver_iface RDriver_ctx.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg F_vsnprintf Pf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocRep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.   (* the r2 UBSan frame module (VmCells, USpTac) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require U_vnote.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P_DSL_VNOTE_V : Z := AddrU.f_dsl_vnote_v.
(** stack below the CALLER's sp the note may use: shim 64 + dsl_vnote_v 272 + vsnprintf's chain (Pf VSN_DEPTH 5856)
    (= U_vnote.VNOTE_DEPTH; dsl_fold and fwrite use less than vsnprintf's chain below dsl_vnote_v's frame) *)
Definition P_VNOTE_DEPTH : Z := 6192.
Definition DSL_OUT_MAX : Z := 262144.
Definition DSL_LINE_CLIP : Z := 239.

(** V after a note of clipped length [n]: out_bytes always counted, out_written only when emitted *)
Definition vnote_vmc (v : vmc) (n : Z) (emitted : bool) : vmc :=
  set_out v (mv_out_bytes v + n) (if emitted then mv_out_written v + n else mv_out_written v) (mv_digest v).

Definition vnote_emitted (v : vmc) (n : Z) : bool := (mv_terse v =? 0) && (mv_out_written v + n <=? DSL_OUT_MAX).

(** the same with dsl_note's digest fold (fold = 1): digest := FNV(digest, the clipped line's bytes) *)
Definition vnote_vmc_f (fold : bool) (lineb : list Z) (v : vmc) (n : Z) (emitted : bool) : vmc :=
  set_out v (mv_out_bytes v + n) (if emitted then mv_out_written v + n else mv_out_written v) (if fold then fnv_fold (mv_digest v) lineb else mv_digest v).
(** V inside dsl_vnote_v after "out_bytes += n" (and the fold): the rest only bumps out_written when the line is emitted *)
Definition vnote_vmc2 (v2 : vmc) (n : Z) (emitted : bool) : vmc :=
  set_out v2 (mv_out_bytes v2) (if emitted then mv_out_written v2 + n else mv_out_written v2) (mv_digest v2).
Lemma vnote_vmc2_f : forall (fold : bool) (lineb : list Z) v n (em : bool),
  vnote_vmc2 (set_out v (mv_out_bytes v + n) (mv_out_written v) (if fold then fnv_fold (mv_digest v) lineb else mv_digest v)) n em = vnote_vmc_f fold lineb v n em.
Proof. intros fold lineb v n em. destruct v; reflexivity. Qed.
Lemma vnote_emitted_set_out : forall v ob dg n, vnote_emitted (set_out v ob (mv_out_written v) dg) n = vnote_emitted v n.
Proof. intros v ob dg n. destruct v; reflexivity. Qed.
Lemma set_out_wf : forall v ob dg, vmc_wf v -> 0 <= ob < 2^64 -> 0 <= dg < 2^64 -> vmc_wf (set_out v ob (mv_out_written v) dg).
Proof. intros v ob dg WF HO HD. destruct WF; constructor; cbn; try assumption. Qed.
Definition P_DSL_NOTE : Z := AddrU.f_dsl_note.

Lemma land_ones64' : forall x, Z.land x 18446744073709551615 = x mod 2^64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma unsigned_lit8' : forall b, 0 <= b < 256 -> bv_unsigned (Z_to_bv 8 b) = b.
Proof. intros b H. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8)%Z with 256. apply Z.mod_small. exact H. Qed.
Lemma fnv_step_range' : forall h b, 0 <= fnv_step h b < 2^64.
Proof. intros h b. unfold fnv_step, m64. change ones64 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. Qed.
Lemma fnv_fold_range' : forall l h, 0 <= h < 2^64 -> 0 <= fnv_fold h l < 2^64.
Proof. intros l. induction l as [|b l IH]; intros h H; cbn [fnv_fold fold_left]; [exact H|]. apply IH. apply fnv_step_range'. Qed.

(** a consumed [implM] spec returns into more silent code of the caller (= DP/F_fwrite.implM_post_evt'') *)
Lemma implM_post_evt_sp : forall {St A} (c : M St A) s Q Q' ms,
  implM psegs c s Q ms -> (forall a s' ms', Q a s' ms' -> evt psegs (Q' a s') ms') ->
  implM psegs c s Q' ms.
Proof. exact (@U_vnote.implM_post_evt_sp). Qed.

Section Vnote.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Hypothesis GS : forall s so, get_so (set_so so s) = so.
  Hypothesis SS : forall s so so', set_so so' (set_so so s) = set_so so' s.
  Hypothesis TW : towrite_stmt.
  Hypothesis VSN : vsnprintf_c_stmt.

  (** the note's post (DP P_vnote.v:339): sp and the callee-saved registers back, V's out cells updated, stdout written *)
  Definition P_vnote_postf (fold : bool) (lineb : list Z) (sp : Z) (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (ra : word)
      (vA : Z) (v : vmc) (n : Z) (emitted : bool) (lo : Z) (canary : word) (m : word -> option byte)
      : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : word -> option byte),
      ms' = MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F' (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc'
      /\ munch [(lo, sp); (vA + 144, vA + 168); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m m'
      /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ stk psegs m' lo sp
      /\ VAT psegs m' vA (vnote_vmc_f fold lineb v n emitted)
      /\ stdout_file m' (get_so st')
      /\ ssp_cells m' canary /\ stdout_ptr_cells m'.

  Definition P_vnote_post := P_vnote_postf false [].
  Lemma vnote_vmc_f_false : forall lineb v n em, vnote_vmc_f false lineb v n em = vnote_vmc v n em.
  Proof. intros. reflexivity. Qed.

  (** *** dsl_vnote(V, fmt, a2, ..., a7, stack words) at P_DSL_VNOTE: fold = 0 (DP P_vnote.v:357, plus vA mod 8 = 0) *)
  Lemma P_dsl_vnote_spec : forall (sp vA lo A : Z) (v : vmc) (st : St) (canary : word) (fmt : list Z) (args : list parg) (ps : list (list Z)) (r : Z)
      (stw : list word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 gp tp x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31 : word),
    let l := firstn (Z.to_nat DSL_LINE_CLIP) (concat ps) in let n := zlength l in let em := vnote_emitted v n in
    AddrU.img_hi <= lo -> lo + P_VNOTE_DEPTH <= sp -> sp + 8 * zlength stw <= vA -> vA + 648 <= 2^47 -> sp mod 16 = 0 -> vA mod 8 = 0 ->
    VAT psegs m vA v -> vmc_wf v -> mv_out_bytes v + 239 < 2^64 -> mv_out_written v + 239 < 2^64 ->
    fmt_static A fmt = true -> args_static ([x12; x13; x14; x15; x16; x17] ++ stw) args ->
    printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] -> 1 <= zlength (concat ps) < 2^31 ->
    Forall (fun c => 0 <= c < 256) (concat ps) ->
    bytes_at psegs m sp (u64s stw) ->
    stk psegs m lo sp -> stdout_file m (get_so st) -> ssp_cells m canary -> stdout_ptr_cells m -> mem_inv psegs m -> frm0 fc ->
    implM psegs (if em then stdout_fwritex get_so set_so l else mret tt) st
          (P_vnote_post sp gp tp x8 x9 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x1 vA v n em lo canary m)
          (MS (mkR x1 (Z_to_bv 64 sp) gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 A) x12 x13 x14 x15 x16 x17
                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
              F (Z_to_bv 64 P_DSL_VNOTE) fc None m (seg_rom psegs)).
  Proof using GS SS TW VSN.
    intros until x31. cbv zeta. intros LO0 LO STW VB SP16 VA8 V WF B1 B2 FS AS PP FPC LR BYc STWB ST SOF SSP SPC MI FRM.
    exact (U_vnote.dsl_vnote_spec get_so set_so GS SS TW sp vA lo A v st canary fmt args (concat ps) stw m F fc
             x1 gp tp x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31
             LO0 LO STW VB SP16 VA8 V WF B1 B2 FS AS (renders_intro _ _ _ ps r PP eq_refl) FPC LR BYc STWB ST SOF SSP SPC MI FRM).
  Qed.

  (** *** dsl_note(V, fmt, ...) at P_DSL_NOTE: the same shim with fold = 1 (DP P_vnote.v:497, plus vA mod 8 = 0) *)
  Lemma P_dsl_note_spec : forall (sp vA lo A : Z) (v : vmc) (st : St) (canary : word) (fmt : list Z) (args : list parg) (ps : list (list Z)) (r : Z)
      (stw : list word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 gp tp x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31 : word),
    let l := firstn (Z.to_nat DSL_LINE_CLIP) (concat ps) in let n := zlength l in let em := vnote_emitted v n in
    AddrU.img_hi <= lo -> lo + P_VNOTE_DEPTH <= sp -> sp + 8 * zlength stw <= vA -> vA + 648 <= 2^47 -> sp mod 16 = 0 -> vA mod 8 = 0 ->
    VAT psegs m vA v -> vmc_wf v -> mv_out_bytes v + 239 < 2^64 -> mv_out_written v + 239 < 2^64 ->
    fmt_static A fmt = true -> args_static ([x12; x13; x14; x15; x16; x17] ++ stw) args ->
    printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] -> 1 <= zlength (concat ps) < 2^31 ->
    Forall (fun c => 0 <= c < 256) (concat ps) ->
    bytes_at psegs m sp (u64s stw) ->
    stk psegs m lo sp -> stdout_file m (get_so st) -> ssp_cells m canary -> stdout_ptr_cells m -> mem_inv psegs m -> frm0 fc ->
    implM psegs (if em then stdout_fwritex get_so set_so l else mret tt) st
          (P_vnote_postf true l sp gp tp x8 x9 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x1 vA v n em lo canary m)
          (MS (mkR x1 (Z_to_bv 64 sp) gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 A) x12 x13 x14 x15 x16 x17
                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
              F (Z_to_bv 64 P_DSL_NOTE) fc None m (seg_rom psegs)).
  Proof using GS SS TW VSN.
    intros until x31. cbv zeta. intros LO0 LO STW VB SP16 VA8 V WF B1 B2 FS AS PP FPC LR BYc STWB ST SOF SSP SPC MI FRM.
    exact (U_vnote.dsl_note_spec get_so set_so GS SS TW sp vA lo A v st canary fmt args (concat ps) stw m F fc
             x1 gp tp x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31
             LO0 LO STW VB SP16 VA8 V WF B1 B2 FS AS (renders_intro _ _ _ ps r PP eq_refl) FPC LR BYc STWB ST SOF SSP SPC MI FRM).
  Qed.
End Vnote.
