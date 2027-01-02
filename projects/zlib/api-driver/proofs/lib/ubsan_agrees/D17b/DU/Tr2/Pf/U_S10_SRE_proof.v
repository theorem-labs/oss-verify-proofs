(*                           D17b/DU/Tr2/Seg/U_S10_SRE_proof.v = the proof of segment U_S10_SRE (api r2          UBSAN, pin
                       , lps         ): frag_S0_stmtP and frag_RE_stmtP of D17b/DU/Tr2/Seg/U_S10_SRE.v (statement file never
   edited). Entry target_run+0x2b8c; exits target_run+0x1ac (next repeat) or target_run+0x2c34.
   Route (RULING R1, port by symbol plus offset): the 11-15 plain proofs D17b/DP/Sp/P_tr_S0.tr_S0 + P_fr_s0.frag_S0_proof (S0)
   and D17b/DP/Sp/P_tr_RX.tr_RE + P_fr_end.frag_RE_proof (RE), with the r2 UBSan frame (1312; V @504, band A @96 with any_failed
   @104 and RSTDOUT @112, band B @152 with repeats-1 @208 and rep @240, line @264, the five snprintf stack words at [SPF, SPF+40)),
   the r2 UBSan loop registers (PSpFrame.plregs: S0 leaves rep in s0) and no status word (RE sets only any_failed).
   Section hypotheses (             ): TW (11-15 P_fr_s0.v:51), snprintf_c_proof_r2 (sites/du, 11-15 DU Pf_iface.v:147),
   fwrite_stdout_proof_r2 (sites/du, 11-15 DU F_fwrite_so_proof.v:34). RE uses none.
   Small pure lemmas proved here under their 11-15 names (   ), each with its 11-15 source. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles Stdio_kit F_syscalls.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_kit RDriver_iface RDriver_ctx.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import snprintf_c_proof_r2 fwrite_stdout_proof_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep DriverD ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase U_S10_SRE.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(* ====================================================================== *)
(** ** Footprints "inside [lo, hi), or exactly the stdout FILE / its buffer" (     11-15 D17b/DU/Sp/U_fr_note.v:41-58,
       with the StdioFiles names RSTDOUT / RSTDOUT_BUF for the two image objects) *)
(* ====================================================================== *)
Definition wnote (W : list (Z * Z)) (lo hi : Z) : Prop :=
  Forall (fun iv : Z * Z => (lo <= fst iv /\ snd iv <= hi) \/ (fst iv = RSTDOUT /\ snd iv = RSTDOUT + 232)
                            \/ (fst iv = RSTDOUT_BUF /\ snd iv = RSTDOUT_BUF + 1024)) W.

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

(** the image objects lie below the stack floor *)
Lemma stdout_below : RSTDOUT + 232 <= AddrU.img_hi /\ RSTDOUT_BUF + 1024 <= AddrU.img_hi /\ 0 <= RSTDOUT /\ 0 <= RSTDOUT_BUF.
Proof. cbn. lia. Qed.

(**      11-15 D17b/DP/Sp/P_fr_lib.v (to_bytes_length) *)
Lemma to_bytes_length : forall l, length (to_bytes l) = length l.
Proof. intros. unfold to_bytes. apply length_map. Qed.

Section FrLibU.
  Context {rc : runConstT}.

  (**      11-15 D17b/DU/Sp/U_fr_note.v:173 (                    ) *)
  Lemma allocinj_cells_frame_note : forall m m' W lo hi (d : DS),
    allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d -> munch W m m' -> wmono psegs m m' -> wnote W lo hi -> AddrU.img_hi <= lo ->
    allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d.
  Proof.
    intros m m' W lo hi d (A1 & A2 & A3 & rest & LR & A4) MU WM WB GT. unfold PAEF_BLOCK, PAEF_EXT in *.
    split; [| split; [| split]].
    - eapply rw_cells_transport; [exact A1| exact MU| exact WM| eapply wnote_disjoint; [exact WB| cbn; lia| cbn; lia| cbn; lia]].
    - eapply rw_cells_transport; [exact A2| exact MU| exact WM| eapply wnote_disjoint; [exact WB| cbn; lia| cbn; lia| cbn; lia]].
    - eapply rw_cells_transport; [exact A3| exact MU| exact WM| eapply wnote_disjoint; [exact WB| cbn; lia| cbn; lia| cbn; lia]].
    - exists rest. split; [exact LR|]. eapply rw_cells_transport; [exact A4| exact MU| exact WM|].
      change (Z.of_nat (cells_size [CB 4096 _])) with 4096.
      eapply wnote_disjoint; [exact WB| cbn; lia| cbn; lia| cbn; lia].
  Qed.

  (**      11-15 D17b/DU/Sp/U_fr_note.v (ustdout_ptr_cells_frame_note), over the Tr2 name stdout_ptr_cells *)
  Lemma stdout_ptr_cells_frame_note : forall m m' W lo hi,
    stdout_ptr_cells m -> munch W m m' -> wmono psegs m m' -> wnote W lo hi -> AddrU.img_hi <= lo -> stdout_ptr_cells m'.
  Proof.
    intros m m' W lo hi UU MU WM WB GT. unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *. destruct UU as [U1 U2]. split.
    - eapply rw_cells_transport; [exact U1| exact MU| exact WM| eapply wnote_disjoint; [exact WB| cbn; lia| cbn; lia| cbn; lia]].
    - eapply rw_cells_transport; [exact U2| exact MU| exact WM| eapply wnote_disjoint; [exact WB| cbn; lia| cbn; lia| cbn; lia]].
  Qed.

  (**      11-15 D17b/DU/Sp/U_fr_note.v (urelro_cells0_frame_note), over the Tr2 name prelro_cells0 *)
  Lemma prelro_cells0_frame_note : forall m m' W lo hi,
    prelro_cells0 m -> munch W m m' -> wnote W lo hi -> AddrU.img_hi <= lo -> prelro_cells0 m'.
  Proof.
    intros m m' W lo hi UR MU WB GT a Ha. unfold PRELRO_LO, PRELRO_HI in *. rewrite <- (UR a Ha).
    apply MU. unfold wz. rewrite unsigned_lit by (cbn in *; lia). eapply wnote_outside; [exact WB| cbn in *; lia| cbn in *; lia| cbn in *; lia].
  Qed.

  (**      11-15 D17b/DU/Sp/U_fr_note.v:201 (bytes_at_block_frame_note) *)
  Lemma bytes_at_block_frame_note : forall st LB m m' W lo hi b A bs,
    bytes_at psegs m A bs -> RHEAP st LB m -> blk_addr b <= A -> In b LB -> A + zlength bs <= blk_addr b + blk_size b ->
    munch W m m' -> wnote W lo hi -> ATOP <= lo ->
    bytes_at psegs m' A bs.
  Proof.
    intros st LB m m' W lo hi b A bs BA HP IB HIN END MU WB CE.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HIN) as (R1 & R2 & R3 & R4 & R5). cbn in R1, R2, R3, R4, R5.
    pose proof stdout_below as SB. pose proof ATOP_lo as AL.
    eapply bytes_at_transport; [exact BA| exact MU|].
    eapply wnote_disjoint; [exact WB| unfold zlength in END; lia| unfold zlength in END; lia| unfold zlength in END; lia].
  Qed.

  (**      11-15 D17b/DU/Sp/U_fr_note.v (presU_of_munch_note), over the Tr2 presP / pclient / plib_w *)
  Lemma presP_of_munch_note : forall F st LB m m' W,
    RHEAP st (ac_lb F ++ LB) m -> ATOP <= ac_lo F -> ac_lo F <= ac_sp F -> munch W m m' -> wmono psegs m m' ->
    wnote W (ac_lo F) (ac_sp F + P_TR_FRAME) ->
    presP F (winF F) m m'.
  Proof.
    intros F st LB m m' W HP CE LS MU WM WB a Ha HC. pose proof ATOP_lo as AL. pose proof stdout_below as SB.
    split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia.
    unfold pclient, winF, plib_w, P_TR_FRAME in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - eapply wnote_outside; [exact WB| lia| lia| lia].
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (R1 & R2 & R3 & R4 & R5).
      cbn in R1, R2, R3, R4, R5. eapply wnote_outside; [exact WB| lia| lia| lia].
    - assert (GT : PRELRO_LO <= a < AddrU.img_hi) by (unfold GLOBALS_TOP in HC; exact HC).
      eapply wnote_outside; [exact WB| lia| |]; intros X; apply NU; [right; right; left; exact X| right; right; right; exact X].
  Qed.

  (** [BaseP] across a footprint of the spine's frame / the stdout FILE and buffer (the body of 11-15 P_fr_s0.freed_reframe_note's
      BaseP part and of P_fr_end.frag_RE_proof's), the stack predicate and mem_inv given at the new memory *)
  Lemma BaseP_frame_note : forall F (d : DS) st st' m m' W,
    pactx_ok F -> BaseP F d st m -> RHEAP st (ac_lb F) m ->
    munch W m m' -> wmono psegs m m' -> wnote W (ac_lo F) (ac_sp F + P_TR_FRAME) ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> stdout_file m' (ps_so st') ->
    BaseP F d st' m'.
  Proof.
    intros F d st st' m m' W AOK (errv & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX) HP MU WM WN MI' ST' SO'.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof stdout_below as SB.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    assert (GT : AddrU.img_hi <= ac_lo F) by (cbn; lia).
    exists errv.
    split; [eapply allocinj_cells_frame_note; [exact ALLOCINJ| exact MU| exact WM| exact WN| exact GT]|].
    split; [exact SO'|].
    split. { eapply (bytes_at_block_frame_note st (ac_lb F) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| exact INB| | exact MU| exact WN| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { eapply (bytes_at_block_frame_note st (ac_lb F) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| exact INB| | exact MU| exact WN| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wnote_disjoint; [exact WN| cbn; lia| cbn; lia| cbn; lia]]. }
    split; [eapply stdout_ptr_cells_frame_note; [exact UP| exact MU| exact WM| exact WN| exact GT]|].
    split; [eapply prelro_cells0_frame_note; [exact UR| exact MU| exact WN| exact GT]|].
    split; [exact MI'|]. split; [exact ST'|].
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    clear -WN AAB ALO AL SB GT. induction W as [|[l h] W IH]; [constructor|]. inversion WN as [|iv W' F1 F2]; subst. cbn in F1.
    constructor; [cbn; unfold RAUXV_CELL; cbn in *; lia| apply IH; exact F2].
  Qed.

  (** [statics0] across such a footprint *)
  Lemma statics0_frame_note : forall m m' W lo hi,
    statics0 m -> munch W m m' -> wmono psegs m m' -> wnote W lo hi -> AddrU.img_hi <= lo -> statics0 m'.
  Proof.
    intros m m' W lo hi (armed & far & pad1 & pad2 & R1 & R2 & L1 & L2 & STC) MU WM WN GT. exists armed, far, pad1, pad2.
    repeat (split; [assumption|]). unfold PDSL_STATICS in *.
    eapply rw_cells_transport; [exact STC| exact MU| exact WM| eapply wnote_disjoint; [exact WN| cbn; lia| cbn; lia| cbn; lia]].
  Qed.
End FrLibU.

(* ====================================================================== *)
(** ** RE: target_run+0x2c14 .. target_run+0x2c30 *)
(* ====================================================================== *)
(** 11-15 D17b/DP/Sp/P_tr_RX.v:20 *)
Definition flag_or (f x : Z) : Z := if f =? 0 then x else 1.

Local Ltac unband H := unfold const_cells, const_cellsB in H; cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed] in H.
Local Ltac reband := unfold const_cells, const_cellsB; cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed].

(** tr_RE (11-15 D17b/DP/Sp/P_tr_RX.v:28) on r2 UBSan: "if (V.failed) any_failed = 1; rep++; rep < repeats ?":
    lw V.failed (SPF+640) ; beqz ; [li 1 ; sd any_failed (SPF+104)] ; addw a0 = s0 + 1 ; ld a1 = repeats - 1 (SPF+208) ;
    beq s0, a1 -> target_run+0x2c34 ; j target_run+0x1ac *)
Lemma tr_RE_u : forall (Q : machine_state -> Prop) (SPF cfg cfgl af rep : Z) (k : pconst) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SPF -> SPF + P_TR_FRAME <= 2^64 -> 0 <= rep <= 3 -> 0 <= pk_c0 k < 256 ->
  VAT psegs m (SPF + P_V_OFF) v -> zi31 (mv_failed v) ->
  rw_cells psegs m (SPF + P_BAND_OFF) (const_cells k af rep) -> rw_cells psegs m (SPF + P_BANDB_OFF) (const_cellsB k rep) -> mem_inv psegs m ->
  (forall m' : word -> option byte, rep <> Z.land (pk_c0 k) 3 ->
     rw_cells psegs m' (SPF + P_BAND_OFF) (const_cells k (flag_or (mv_failed v) af) rep) ->
     munch [(SPF + 104, SPF + 112)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 rep) x9 (Z_to_bv 64 (rep + 1)) (Z_to_bv 64 (Z.land (pk_c0 k) 3))
                             x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
           F (Z_to_bv 64 P_REPEAT_HEAD) fc None m' (seg_rom psegs))) ->
  (forall m' : word -> option byte, rep = Z.land (pk_c0 k) 3 ->
     rw_cells psegs m' (SPF + P_BAND_OFF) (const_cells k (flag_or (mv_failed v) af) rep) ->
     munch [(SPF + 104, SPF + 112)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 rep) x9 (Z_to_bv 64 (rep + 1)) (Z_to_bv 64 (Z.land (pk_c0 k) 3))
                             x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
           F (Z_to_bv 64 P_X) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 rep) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_RE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB RR C0 V WF BD BB MI K1 K2.
  unfold plregs, P_RE, P_X, P_REPEAT_HEAD, P_TR_FRAME, P_V_OFF, P_BAND_OFF, P_BANDB_OFF, P_VH_OFF, P_VH_END in *.
  pose proof (munch_refl [(SPF + 104, SPF + 112)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold zi31 in WF.
  assert (C3 : 0 <= Z.land (pk_c0 k) 3 <= 3) by (pose proof (cfg_repeats_range (pk_c0 k) C0); unfold cfg_repeats in *; lia).
  vat_open V. unband BD. unband BB.
  (* lw V.failed ; beqz *)
  zstep. rewrite (sx32_small (mv_failed v)) by lia. zstep.
  assert (TAIL : forall (mq : word -> option byte) (y10 : word),
    rw_cells psegs mq (SPF + 96) (const_cells k (flag_or (mv_failed v) af) rep) ->
    rw_cells psegs mq (SPF + 152) (const_cellsB k rep) ->
    munch [(SPF + 104, SPF + 112)] m mq -> wmono psegs m mq -> mem_inv psegs mq ->
    evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 (Z_to_bv 64 rep) x9 y10 x11 x12 x13 x14 x15 x16 x17 x18
                        (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) x21 (Z_to_bv 64 (SPF + 696)) (Z_to_bv 64 255) (Z_to_bv 64 PDSL_STATICS)
                        (Z_to_bv 64 (SPF + 1080)) x26 (Z_to_bv 64 1) x28 x29 x30 x31)
                    F (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x2c24))) fc None mq (seg_rom psegs))).
  { intros mq y10 BDq BBq MUq WMq MIq. clear BD BB MU WM MI V. unband BDq. unband BBq.
    (* addw a0, s0, 1 ; ld a1, 208(sp) ; beq s0, a1 ; j *)
    zstep. match goal with |- context [Z_to_bv 64 (bv_swrap 32 ?e)] => rewrite (swrap32_id e) by lia | _ => idtac end.
    zstep. zstep.
    destruct (Z.eq_dec rep (Z.land (pk_c0 k) 3)) as [ER|NR].
    - br_t Br. clear Br. eapply (K2 _ ER); [reband; exact BDq| exact MUq| exact WMq| exact MIq].
    - br_f Br. clear Br. zstep. eapply (K1 _ NR); [reband; exact BDq| exact MUq| exact WMq| exact MIq]. }
  destruct (Z.eq_dec (mv_failed v) 0) as [F0|F1].
  - br_t Br. clear Br. apply (TAIL _ _); [| reband; exact BB| exact MU| exact WM| exact MI].
    unfold flag_or. rewrite (proj2 (Z.eqb_eq _ _) F0). reband. exact BD.
  - br_f Br. clear Br. zstep. zstep. apply (TAIL _ _); [| reband; exact BB| exact MU| exact WM| exact MI].
    unfold flag_or. rewrite (proj2 (Z.eqb_neq _ _) F1). reband. exact BD.
Qed.

Section FrRE.
  Context {rc : runConstT}.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** frag_RE (11-15 D17b/DP/Sp/P_fr_end.v:66) *)
  Lemma frag_RE_proof : frag_RE_stmtP hp.
  Proof.
    unfold frag_RE_stmtP. intros F K d st m s sv rep any_failed x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 FR fc
      SP SU SPR SL FL PSR DC RR.
    destruct SU as ((c & V & REL & WF & ARR & HP & S0 & BASE) & DA & DL).
    pose proof SP as (AOK & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KR & KS).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof stdout_below as SB.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof SL as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9).
    pose proof SPR as ((scr & SCR) & (sc2 & SCR2) & (sc3 & SCR3) & (BC & BD & BB) & (line & LINE) & (loc & LOC) & SAV).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & Erest).
    assert (FW : zi31 (mv_failed c)) by (rewrite E20; unfold zi31; destruct (d_failed d); cbn; lia).
    assert (RK : k_repeats K = Z.land (pk_c0 (ac_k F)) 3 + 1) by (rewrite <- N6; reflexivity).
    (* the common post at either exit *)
    assert (POST : forall (m' : word -> option byte),
      rw_cells psegs m' (ac_sp F + P_BAND_OFF) (const_cells (ac_k F) (flag_or (mv_failed c) (ps_af s)) (ps_rep s)) ->
      munch [(ac_sp F + 104, ac_sp F + 112)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
      RepHeadP F d st m' /\ spriv F (PSL (flag_or (mv_failed c) (ps_af s)) (ps_rep s)) sv m'
      /\ slots_inv F K (PSL (flag_or (mv_failed c) (ps_af s)) (ps_rep s)) /\ ps_rep (PSL (flag_or (mv_failed c) (ps_af s)) (ps_rep s)) = rep
      /\ flags_slots (PSL (flag_or (mv_failed c) (ps_af s)) (ps_rep s)) (any_failed || d_failed d) /\ presP F (winF F) m m').
    { intros m' BD' MU WM MI'.
      assert (WN : wnote [(ac_sp F + 104, ac_sp F + 112)] (ac_lo F) (ac_sp F + 1312)) by (unfold wnote; repeat constructor; cbn; lia).
      assert (TR : forall A cs, rw_cells psegs m A cs -> (A + Z.of_nat (cells_size cs) <= ac_sp F + 104 \/ ac_sp F + 112 <= A) -> rw_cells psegs m' A cs)
        by (intros A cs H D; eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn; lia]).
      assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)).
      { destruct BASE as (errv & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST & _). eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; lia]. }
      assert (SO' : stdout_file m' (ps_so st)).
      { destruct BASE as (errv & _ & SO & _). destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
        exists flags, mode, tail, bufbytes. split; [apply TR; [exact F1| cbn; lia]|]. split; [exact F2|]. split; [apply TR; [exact F3| cbn; lia]| auto]. }
      split; [| split; [| split; [| split; [| split]]]].
      - split; [| split; [| split]].
        + exists (vcells c). split; [| apply Nat2Z.inj; rewrite vcells_size; reflexivity].
          unfold VAT in V. apply TR; [exact V| rewrite vcells_size; unfold VSIZE, P_V_OFF; lia].
        + eapply statics0_frame_note; [exact S0| exact MU| exact WM| exact WN| cbn; lia].
        + eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]. constructor; [left; cbn; lia| constructor].
        + eapply BaseP_frame_note; [exact AOK| exact BASE| exact HP| exact MU| exact WM| exact WN| exact MI'| exact ST'| exact SO'].
      - split; [exists scr; apply TR; [exact SCR| cbn; lia]|].
        split; [exists sc2; apply TR; [exact SCR2| cbn; lia]|].
        split; [exists sc3; apply TR; [exact SCR3| cbn; lia]|].
        split. { unfold PCONSTS. cbn [ps_af ps_rep]. split; [apply TR; [exact BC| cbn; unfold P_BANDC_OFF; lia]|].
                 split; [exact BD'| apply TR; [exact BB| cbn; unfold P_BANDB_OFF; lia]]. }
        split; [exists line; apply TR; [exact LINE| cbn; unfold P_S_OFF; lia]|].
        split; [exists loc; apply TR; [exact LOC| cbn; unfold P_LOCALS_OFF; lia]|].
        apply TR; [exact SAV| cbn; unfold P_SAVES_OFF; lia].
      - exact SL.
      - cbn [ps_rep]. exact PSR.
      - unfold flags_slots, flag_or in *. cbn [ps_af]. rewrite E20, FL.
        destruct (d_failed d); destruct any_failed; reflexivity.
      - eapply (presP_of_munch_note F st []); [rewrite app_nil_r; exact HP| lia| lia| exact MU| exact WM| unfold P_TR_FRAME; exact WN]. }
    unfold lregsP, hregsP, wz.
    rewrite PSR in BD, BB.
    assert (MEMI : mem_inv psegs m) by (destruct BASE as (errv & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & _); exact MEMI).
    assert (RR3 : 0 <= rep <= 3) by lia.
    assert (SPB : ac_sp F + P_TR_FRAME <= 2^64) by (unfold P_TR_FRAME; lia).
    assert (IMG : AddrU.img_hi <= ac_sp F) by (cbn; lia).
    apply (tr_RE_u _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) (ps_af s) rep (ac_k F) c m FR fc
             _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ IMG SPB RR3 N1 V FW BD BB MEMI).
    all: intros m' HR BD' MU WM MI'; apply evt_done.
    all: rewrite <- PSR in BD'.
    all: destruct (POST m' BD' MU WM MI') as (P1 & P2 & P3 & P4 & P5 & P6).
    all: exists m', (PSL (flag_or (mv_failed c) (ps_af s)) (ps_rep s)).
    all: refine (conj _ (conj P1 (conj P2 (conj P3 (conj P4 (conj P5 P6)))))).
    - replace (Z.land (pk_c0 (ac_k F)) 3) with (k_repeats K - 1) by lia.
      destruct (Z.eqb_spec (rep + 1) (k_repeats K)) as [E|E]; [lia| reflexivity].
    - replace (Z.land (pk_c0 (ac_k F)) 3) with (k_repeats K - 1) by lia.
      destruct (Z.eqb_spec (rep + 1) (k_repeats K)) as [E|E]; [reflexivity| lia].
  Qed.
End FrRE.

(* ====================================================================== *)
(** ** S0: target_run+0x2b8c .. target_run+0x2c10 (summary line), returns at target_run+0x2c14 *)
(* ====================================================================== *)
(**      11-15 D17b/DP/Sp/P_fr_note.v:82-99 (length facts of the kit's renderers) *)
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

(**      11-15 D17b/DP/Sp/P_vnote.v:109 (= D17b/DU/Sp/U_vnote.v:56): a consumed [implM] spec returns into more silent code *)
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

(** 11-15 D17b/DP/Sp/P_tr_S0.v:30-35: V after the summary's two stores; the conversion arguments off V and rep *)
Definition s0_vmc (v : vmc) : vmc := set_arena v 0 0.

Definition s0_args (rep : Z) (v : vmc) : list parg :=
  [PA_s (DslBytes.s "zlib"%string); PA_u rep; PA_lu (mv_steps v); PA_lu (mv_n_ok v); PA_lu (mv_n_liberr v); PA_lu (mv_n_skip v);
   PA_lu (mv_n_chk v); PA_lu (mv_n_fail v); PA_lu (mv_out_bytes v); PA_lu (mv_digest v)].

(** the eight V counters the summary reads fit 64 bits (what the 11-15 tr_S0 took from [vmc_wf v]) *)
Definition s0_ranges (v : vmc) : Prop :=
  0 <= mv_steps v < 2^64 /\ 0 <= mv_n_ok v < 2^64 /\ 0 <= mv_n_liberr v < 2^64 /\ 0 <= mv_n_skip v < 2^64 /\
  0 <= mv_n_chk v < 2^64 /\ 0 <= mv_n_fail v < 2^64 /\ 0 <= mv_out_bytes v < 2^64 /\ 0 <= mv_digest v < 2^64.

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

(** 11-15 D17b/DP/Sp/P_tr_S0.v:38-71 over the r2 UBSan scratch [SPF, SPF+48): five words + 8 bytes *)
Lemma scr_recast5 : forall m A (scr : list byte), rw_cells psegs m A [CB 48 scr] ->
  exists (z0 z1 z2 z3 z4 : Z) (rest : list byte),
    rw_cells psegs m A [C8 (Z_to_bv 64 z0); C8 (Z_to_bv 64 z1); C8 (Z_to_bv 64 z2); C8 (Z_to_bv 64 z3); C8 (Z_to_bv 64 z4); CB 8 rest].
Proof.
  intros m A scr H.
  assert (L : length scr = 48%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  assert (R : rw_cells psegs m A ([] ++ CB (8 * 5) (firstn 40 scr) :: [CB 8 (skipn 40 scr)])).
  { eapply rw_cells_recast; [exact H| | | reflexivity].
    - cbn. rewrite length_firstn, length_skipn. repeat split; lia.
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. apply firstn_skipn. }
  apply rw_cells_cb_words in R. cbn [app] in R.
  pose proof (zjunks_length 5 (firstn 40 scr)) as LZ.
  destruct (zjunks 5 (firstn 40 scr)) as [|z0 [|z1 [|z2 [|z3 [|z4 [|z5 l]]]]]]; cbn in LZ; try lia.
  exists z0, z1, z2, z3, z4, (skipn 40 scr). exact R.
Qed.

Lemma scr_merge5 : forall m A (w0 w1 w2 w3 w4 : word) (rest : list byte),
  rw_cells psegs m A [C8 w0; C8 w1; C8 w2; C8 w3; C8 w4; CB 8 rest] -> exists scr : list byte, rw_cells psegs m A [CB 48 scr].
Proof.
  intros m A w0 w1 w2 w3 w4 rest H.
  assert (L : length rest = 8%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  eexists. apply (rw_cells_merge psegs m A [] [C8 w0; C8 w1; C8 w2; C8 w3; C8 w4; CB 8 rest] []). rewrite app_nil_r. exact H.
Qed.

Lemma rw5_bytes_at : forall m A (w0 w1 w2 w3 w4 : word) (rest : list byte),
  rw_cells psegs m A [C8 w0; C8 w1; C8 w2; C8 w3; C8 w4; CB 8 rest] -> bytes_at psegs m A (u64s [w0; w1; w2; w3; w4]).
Proof.
  intros m A w0 w1 w2 w3 w4 rest H. pose proof (rw_cells_bytes_at _ _ _ _ H) as B. cbn [cells_bytes cbytes] in B.
  apply (proj1 (proj1 (bytes_at_app psegs m A (u64s [w0; w1; w2; w3; w4]) (rest ++ [])) ltac:(cbn [u64s]; rewrite <- ?app_assoc; cbn [app]; exact B))).
Qed.

(** S0's footprint as a [wnote] (small context: speed gate    ) *)
Lemma wnote_s0 : forall lo sp hi, lo <= sp -> sp + 696 <= hi ->
  wnote [(lo, sp); (sp, sp + 40); (sp + 264, sp + 504); (sp + 680, sp + 696); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] lo hi.
Proof.
  intros lo sp hi H1 H2. unfold wnote.
  constructor; [left; cbn; lia|]. constructor; [left; cbn; lia|]. constructor; [left; cbn; lia|]. constructor; [left; cbn; lia|].
  constructor; [right; left; split; reflexivity|]. constructor; [right; right; split; reflexivity|]. constructor.
Qed.

(** [BaseP] only reads prog / cfg / sched32 / alloc_n of the D-state (as PSpInv.SummedP_RepHeadP uses it) *)
Lemma BaseP_d_eq : forall {rc : runConstT} F (d d' : DS) st m,
  d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
  BaseP F d st m -> BaseP F d' st m.
Proof.
  intros rc F d d' st m E1 E2 E3 E4 (errv & ALLOCINJ & SO & P1 & P2 & I1 & I2 & I3 & ER & UP & UR & MI & ST & AU). exists errv.
  unfold allocinj_cells in *. rewrite E1, E2, E3, E4. repeat (split; [assumption|]). assumption.
Qed.

(**      the reduction whitelists of w2 D17b/DP/Tr2/Pf/P_fr_lib.v:89-111 (11-15 D17b/DP/Sp/PA_fr_lib.v:66), image-free *)
Local Ltac dvcbn :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t hclr
       app mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max
       mv_budget mv_steps mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
       mv_out_written mv_digest mv_rng mv_arena mv_live mv_h mv_bits mv_nbits mv_scratch
       set_pc set_op_off set_fe set_hdr set_bits set_h set_arena set_out set_rng fst snd].
Local Ltac dvcbn_in H :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t hclr
       app mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max
       mv_budget mv_steps mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
       mv_out_written mv_digest mv_rng mv_arena mv_live mv_h mv_bits mv_nbits mv_scratch
       set_pc set_op_off set_fe set_hdr set_bits set_h set_arena set_out set_rng fst snd] in H.

Section Seg10.
  Hypothesis TW : towrite_stmt.
  Hypothesis snprintf_c_proof_r2 : snprintf_c_proof_r2_stmt.
  Hypothesis fwrite_stdout_proof_r2 : fwrite_stdout_proof_r2_stmt.

  (* ==================================================================== *)
  (** ** tr_S0 (11-15 D17b/DP/Sp/P_tr_S0.v:95) on r2 UBSan: target_run+0x2b8c -> target_run+0x2c14 (P_RE) *)
  (* ==================================================================== *)
  Section S0.
    Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
    Hypothesis GS : forall s so, get_so (set_so so s) = so.
    Hypothesis SS : forall s so so', set_so so' (set_so so s) = set_so so' s.

    Definition S0_post (SPF cfg cfgl : Z) (x3 x4 x9 x18 x21 x26 : word) (k : pconst) (af rep : Z) (v : vmc) (lo : Z) (canary : word)
        (m : word -> option byte) : unit -> St -> machine_state -> Prop :=
      fun _ st' ms' => exists (y1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32)
                              (scr' line' : list byte) (m' : word -> option byte),
        ms' = MS (plregs SPF cfg cfgl y1 x3 x4 t0 t1 t2 (Z_to_bv 64 rep) x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x21 x26 t3 t4 t5 t6)
                 F' (Z_to_bv 64 P_RE) fc' None m' (seg_rom psegs)
        /\ frm0 fc'
        /\ munch [(lo, SPF); (SPF, SPF + 40); (SPF + 264, SPF + 504); (SPF + 680, SPF + 696); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m m'
        /\ wmono psegs m m' /\ mem_inv psegs m'
        /\ stk psegs m' lo SPF
        /\ VAT psegs m' (SPF + 504) (s0_vmc v)
        /\ rw_cells psegs m' SPF [CB 48 scr']
        /\ rw_cells psegs m' (SPF + 96) (const_cells k af rep)
        /\ rw_cells psegs m' (SPF + 152) (const_cellsB k rep)
        /\ rw_cells psegs m' (SPF + 264) [CB 240 line']
        /\ stdout_file m' (get_so st')
        /\ ssp_cells m' canary /\ stdout_ptr_cells m'.

    Lemma tr_S0 : forall (SPF cfg cfgl lo af rep : Z) (k : pconst) (v : vmc) (st : St) (canary : word) (scr line : list byte)
        (ps : list (list Z)) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
        (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
      AddrU.img_hi <= lo -> lo + 65536 <= SPF -> SPF + 1312 <= 2^47 -> SPF mod 16 = 0 ->
      VAT psegs m (SPF + 504) v -> s0_ranges v -> 0 <= rep < 2^32 ->
      rw_cells psegs m SPF [CB 48 scr] -> rw_cells psegs m (SPF + 96) (const_cells k af rep) ->
      rw_cells psegs m (SPF + 152) (const_cellsB k rep) -> rw_cells psegs m (SPF + 264) [CB 240 line] ->
      printf_pieces FMT_summary (s0_args rep v) = Some (ps, r) -> 1 <= zlength (concat ps) < 2^31 -> Forall (fun c => 0 <= c < 256) (concat ps) ->
      stk psegs m lo SPF -> stdout_file m (get_so st) -> ssp_cells m canary -> stdout_ptr_cells m -> mem_inv psegs m -> frm0 fc ->
      implM psegs (stdout_fwritex get_so set_so (firstn 239 (concat ps))) st
            (S0_post SPF cfg cfgl x3 x4 x9 x18 x21 x26 k af rep v lo canary m)
            (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                F (Z_to_bv 64 P_S0) fc None m (seg_rom psegs)).
    Proof.
      intros until x31. intros LO0 LO SPB SP16 V WF RR SCR BD BB LN PP LR BYc ST SOF SSP SPC MI FRM.
      pose proof snprintf_c_proof_r2 as SNP. unfold snprintf_c_proof_r2_stmt in SNP.
      pose proof (fwrite_stdout_proof_r2 St get_so set_so) as FWS.
      unfold plregs, P_S0, P_RE, P_VH_OFF, P_VH_END, P_FNV_BASIS in *.
      pose proof (printf_pieces_length _ _ _ _ PP) as ER.
      pose proof SSP as SSP0. destruct SSP as [GOT GUARD]. unfold got_ssp, ssp_guard in GOT, GUARD.
      pose proof SPC as SPC0. destruct SPC as [GOTC CONC]. unfold PGOT_STDOUT, PSTDOUT_CONST in GOTC, CONC.
      destruct WF as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8).
      pose proof stdout_below as SB. pose proof LO0 as LO0c. cbn in SB, LO0c.
      destruct (scr_recast5 m SPF scr SCR) as (z0 & z1 & z2 & z3 & z4 & rest & SC5). clear SCR.
      pose proof (munch_refl [(lo, SPF); (SPF, SPF + 40); (SPF + 264, SPF + 504); (SPF + 680, SPF + 696); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m) as MU0.
      pose proof (wmono_refl psegs m) as WM0.
      pose proof (munch_refl [(lo, SPF); (SPF, SPF + 40); (SPF + 264, SPF + 504); (SPF + 680, SPF + 696)] m) as MUs.
      vat_open V. unband BD. unband BB.
      eapply (implM_evt psegs). 2:{ intros ms' H; exact H. } cbv beta.
      (* 8 loads ; add a1 ; sd 0 ; sd 0 ; sd digest,32 ; auipc ; auipc ; add a0 ; li a1 ; add a2 ; add a3 ; 4 sd ; ld s0 = rep ;
         mv a4,s0 ; jal snprintf *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      (* snprintf (site snprintf_c_proof_r2): D = line, stack words = the five scratch words; the format address is the
         one a2 holds (taken by unification, checked by fmt_static) *)
      eapply evt_cut.
      { eapply SNP with (D := SPF + 264) (fmt := FMT_summary) (args := s0_args rep v) (ps := ps) (r := r) (lo := lo) (canary := canary)
          (stw := [Z_to_bv 64 (mv_n_skip v); Z_to_bv 64 (mv_n_chk v); Z_to_bv 64 (mv_n_fail v); Z_to_bv 64 (mv_out_bytes v); Z_to_bv 64 (mv_digest v)]).
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - exact LN.
        - vm_compute. reflexivity.
        - rewrite unsigned_lit by lia. eapply rw5_bytes_at. exact SC5.
        - cbn [args_static arg_static app s0_args]. rewrite !unsigned_lit by lia. repeat split; try lia; vm_compute; try reflexivity; try lia.
        - exact PP.
        - vm_compute. reflexivity.
        - rewrite unsigned_lit by lia. exact ST.
        - rewrite unsigned_lit by lia. unfold SNP_DEPTH. lia.
        - unfold GLOBALS_TOP. lia.
        - split; [exact GOT| exact GUARD].
        - exact MI.
        - exact FRM.
        - rewrite unsigned_lit by lia. unfold zlength. cbn [length Z.of_nat]. lia.
        - unfold VSN_N. lia. }
      cbv beta. intros ms1 PO1.
      destruct PO1 as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & Ft & fc1 & junk1 & m1 & -> & MU1 & WM1 & MI1 & FRM1 & FEQ & ST1 & SSP1 & LINE1).
      rewrite unsigned_lit in MU1, ST1 by lia. unfold VSN_N in LINE1, MU1.
      rewrite (ret_pc_even (addr! (AddrU.f_target_run + 0x2bf0))) by (cbn; lia).
      (* everything outside snprintf's footprint [(lo,SPF); line] survived the call *)
      lazymatch type of MU1 with munch _ ?mq ?mx =>
        assert (TR : forall A cs, rw_cells psegs mq A cs -> (SPF + 504 <= A \/ A + Z.of_nat (cells_size cs) <= SPF + 264) -> SPF <= A ->
                                  A + Z.of_nat (cells_size cs) <= 2^64 -> rw_cells psegs mx A cs)
          by (intros A0 cs H HA HB HC; eapply (rw_cells_transport psegs _ mq mx); [exact H| exact MU1| exact WM1| cbn; lia]);
        assert (TRlo : forall A (w : word), rw_cells psegs mq A [C8 w] -> A + 8 <= lo -> rw_cells psegs mx A [C8 w])
          by (intros A0 w H HA; eapply (rw_cells_transport psegs _ mq mx); [exact H| exact MU1| exact WM1| cbn; lia])
      end.
      apply TR in SC5; [| cbn; lia| lia| cbn; lia]. apply TR in BD; [| cbn; lia| lia| cbn; lia]. apply TR in BB; [| cbn; lia| lia| cbn; lia].
      apply TR in V; [| cbn; lia| lia| cbn; lia].
      apply TRlo in GOTC; [| cbn; lia]. apply TRlo in CONC; [| cbn; lia].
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
      assert (SRC : bytes_at psegs m1 (SPF + 264) (F_fmt_fp_lib.zb (firstn 239 o)))
        by (pose proof (rw_cells_bytes_at _ _ _ _ LINE1) as B; cbn [cells_bytes cbytes] in B; exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) B))).
      assert (BYl : Forall (fun c => 0 <= c < 256) (firstn 239 o)) by (rewrite <- (firstn_skipn 239 o) in BYc; exact (proj1 (proj1 (Forall_app _ _ _) BYc))).
      (* blez a0 (not taken) ; mv a2,a0 ; li a0,239 ; bltu a2,a0 *)
      zstep. br_f Bf. zstep. zstep. zstep.
      (* both sides of the clip meet at target_run+0x2c04 with a2 = n *)
      lazymatch goal with |- evt _ ?Q (MS ?R ?FF _ ?fcc None ?mm ?rom) =>
        lazymatch R with context C [Some (Z_to_bv 64 r)] => let R' := context C [Some (Z_to_bv 64 n)] in
          assert (K38 : evt psegs Q (MS R' FF (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x2c04))) fcc None mm rom))
        end end.
      2:{ destruct (Z.lt_ge_cases r 239) as [LT|GE].
          - br_t Bc. clear Bc. assert (En : n = r) by (subst n; lia). rewrite En in K38. exact K38.
          - br_f Bc. clear Bc. zstep. assert (En : n = 239) by (subst n; lia). rewrite En in K38. exact K38. }
      (* add a0 = line ; li a1,1 ; ld a3 = band A word 2 = RSTDOUT ; jal fwrite *)
      zstep. zstep. zstep. zstep.
      apply evt_done.
      lazymatch goal with |- implM _ _ _ _ (MS _ _ _ _ _ ?mx _) =>
        pose proof (stdout_file_munch _ m mx _ ltac:(eapply munch_trans; [exact MUs| eapply munch_weaken; [| exact MU1]; unfold sub_fp; cbn [outside]; intros; lia])
                      ltac:(eapply wmono_trans; [exact WM0| exact WM1]) ltac:(intros a Ha; unfold stdout_addr in Ha; cbn in Ha |- *; lia) SOF) as SOF2
      end.
      eapply implM_post_evt_sp.
      { eapply FWS with (lo := lo) (canary := canary).
        - exact GS.
        - exact SS.
        - exact TW.
        - exact SOF2.
        - rewrite unsigned_lit by lia. exact SRC.
        - exact BYl.
        - rewrite LL. lia.
        - reflexivity.
        - rewrite LL. reflexivity.
        - reflexivity.
        - rewrite unsigned_lit by lia. exact ST1.
        - rewrite unsigned_lit by lia. unfold FWRITE_SO_DEPTH, OUT_DEPTH. lia.
        - unfold GLOBALS_TOP. lia.
        - rewrite unsigned_lit by lia. lia.
        - rewrite unsigned_lit by lia. rewrite LL. lia.
        - rewrite !unsigned_lit by lia. right. lia.
        - rewrite unsigned_lit by lia. rewrite LL. right. cbn in SB |- *. lia.
        - rewrite unsigned_lit by lia. rewrite LL. right. cbn in SB |- *. lia.
        - exact SSP1'.
        - exact MI1. }
      cbv beta. intros [] st2 ms2 PO2.
      destruct PO2 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m3 & -> & MU3 & WM3 & MI3 & ST3 & SOF3 & SSP3).
      rewrite unsigned_lit in MU3, ST3 by lia.
      rewrite (ret_pc_even (addr! (AddrU.f_target_run + 0x2c14))) by (cbn; lia).
      (* everything above SPF and outside the FILE/buffer survived fwrite *)
      assert (TR3 : forall A cs, rw_cells psegs m1 A cs -> SPF <= A -> A + Z.of_nat (cells_size cs) <= 2^47 -> rw_cells psegs m3 A cs)
        by (intros A0 cs H HA HB; eapply (rw_cells_transport psegs _ m1 m3); [exact H| exact MU3| exact WM3| cbn in SB |- *; lia]).
      assert (TR3lo : forall A (w : word), rw_cells psegs m1 A [C8 w] -> A + 8 <= lo -> (A + 8 <= RSTDOUT \/ RSTDOUT + 232 <= A) ->
                        (A + 8 <= RSTDOUT_BUF \/ RSTDOUT_BUF + 1024 <= A) -> rw_cells psegs m3 A [C8 w])
        by (intros A0 w H HA HB HC; eapply (rw_cells_transport psegs _ m1 m3); [exact H| exact MU3| exact WM3| cbn; lia]).
      apply TR3 in SC5; [| lia| cbn; lia]. apply TR3 in BD; [| lia| cbn; lia]. apply TR3 in BB; [| lia| cbn; lia].
      apply TR3 in V; [| lia| cbn; lia]. apply TR3 in LINE1; [| lia| cbn; lia].
      apply TR3lo in GOTC; [| cbn; lia| cbn; lia| cbn; lia]. apply TR3lo in CONC; [| cbn; lia| cbn; lia| cbn; lia].
      apply evt_done. unfold S0_post.
      destruct (scr_merge5 _ _ _ _ _ _ _ _ SC5) as [scr' SCR'].
      (* the line band back to one 240-byte cell *)
      lazymatch type of LINE1 with rw_cells _ _ _ ?lc =>
        assert (LNm : rw_cells psegs m3 (SPF + 264) ([] ++ CB (cells_size lc) (cells_bytes lc) :: [])) by (apply rw_cells_merge; cbn [app]; rewrite ?app_nil_r; exact LINE1);
        replace (cells_size lc) with 240%nat in LNm by (cbn -[Z.to_nat Z.sub]; lia)
      end.
      cbn [app] in LNm.
      do 18 eexists. eexists scr', _, m3.
      split; [reflexivity|]. split; [exact FRM1|].
      split. { eapply munch_trans; [exact MU0|]. eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU3]]; unfold sub_fp; cbn [outside]; intros; lia. }
      split; [eapply wmono_trans; [exact WM0| eapply wmono_trans; [exact WM1| exact WM3]]|].
      split; [exact MI3|]. split; [exact ST3|].
      split; [unfold s0_vmc; vat_close; exact V|].
      split; [exact SCR'|]. split; [reband; exact BD|]. split; [reband; exact BB|]. split; [exact LNm|].
      split; [exact SOF3|]. split; [exact SSP3| split; [exact GOTC| exact CONC]].
    Qed.
  End S0.

  Section FrS0.
    Context {rc : runConstT}.
    Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
    Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
    Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
    Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
    Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
    Variable hp : option DslZlib.zobj -> Z -> Prop.

    #[local] Abbreviation TGT := (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf).

    (* ------------------------------------------------------------------ *)
    (** ** frag_S0 (11-15 D17b/DP/Sp/P_fr_s0.v:96) *)
    (* ------------------------------------------------------------------ *)
    Lemma frag_S0_proof : frag_S0_stmtP zstepD zkill_def zkill_inf zser_def zser_inf hp.
    Proof.
      unfold frag_S0_stmtP. intros F K d st m s sv rep x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 FR fc
        SP FP SPR SL PSR DC DI RR FRM.
      subst rep.
      destruct FP as (c & V & REL & WF & ARR & HP & S0 & BASE).
      pose proof BASE as (errv & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
      pose proof SP as (AOK & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KR & KS).
      pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof stdout_below as SB.
      unfold P_TR_FRAME, ARM_STACK_P in *.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INB) as (R1 & R2 & R3 & R4 & R5).
      pose proof SL as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9).
      pose proof DC as (DP & DCF & DR & DT & DSM).
      pose proof SPR as ((scr & SCR) & (sc2 & SCR2) & (sc3 & SCR3) & (BC & BD & BB) & (line & LINE) & (loc & LOC) & SAV).
      pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
      pose proof (RHEAP_ssp _ _ _ HP) as SSP.
      unfold P_V_OFF, P_BAND_OFF, P_BANDB_OFF, P_BANDC_OFF, P_S_OFF, P_LOCALS_OFF, P_SAVES_OFF in *.
      unfold lregsP, wz in *.
      (* the model: arena/live cleared, then the line *)
      unfold summaryD. apply implMD_modify_bind. apply implM_getD. unfold emit_raw. apply implMD_modify_bind. unfold emitD.
      set (d2 := sd_live (sd_arena d []) 0).
      (* the line as pf renders it *)
      pose proof (s0_bounds d WF) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8).
      assert (B0 : 0 <= ps_rep s < 2^32) by (clear - RR KR; lia).
      assert (VR : s0_ranges c) by (unfold s0_ranges; rewrite E12, E13, E14, E15, E18, E19, E22, E24; repeat split; lia).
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
        eapply (tr_S0 ps_so set_so_ps (fun s0 so => eq_refl) (fun s0 so so' => eq_refl) (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) (ac_lo F) (ps_af s) (ps_rep s) (ac_k F) c st CAN scr line ps _ m FR fc).
        - cbn. clear - CE AL. lia.
        - clear - ALO. lia.
        - clear - AAB AB47. lia.
        - exact A16.
        - exact V.
        - exact VR.
        - exact B0.
        - exact SCR.
        - exact BD.
        - exact BB.
        - exact LINE.
        - unfold s0_args. rewrite E12, E13, E14, E15, E18, E19, E22, E24. exact PP.
        - exact LNZ.
        - exact BYc.
        - exact ST.
        - exact SO.
        - exact SSP.
        - exact UP.
        - exact MEMI.
        - exact FRM. }
      cbv beta. intros [] st2 ms2 [PO HEQ].
      destruct PO as (y1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & scr' & line' & m' & -> & FRM' & MU & WM & MI' & ST' & V' & SCR' & BD' & BB' & LINE' & SO' & SSP' & UP').
      apply evt_done.
      exists y1, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m'.
      split; [reflexivity|]. split; [exact FRM'|].
      assert (WN : wnote [(ac_lo F, ac_sp F); (ac_sp F, ac_sp F + 40); (ac_sp F + 264, ac_sp F + 504); (ac_sp F + 680, ac_sp F + 696); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)]
                          (ac_lo F) (ac_sp F + 1312)) by (apply wnote_s0; clear - ALO; lia).
      assert (TR : forall A cs, rw_cells psegs m A cs -> ac_sp F + 40 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + 264 \/ ac_sp F + 696 <= A ->
                     (A + Z.of_nat (cells_size cs) <= ac_sp F + 680 \/ ac_sp F + 696 <= A) -> A + Z.of_nat (cells_size cs) <= 2^47 -> rw_cells psegs m' A cs).
      { intros A cs H HA HB HC HD. eapply rw_cells_transport; [exact H| exact MU| exact WM|].
        cbn in SB |- *. clear - SB CE AL ALO HA HB HC. lia. }
      split; [| split].
      - (* SummedP *)
        split; [| subst d2; dvcbn; split; reflexivity].
        exists (s0_vmc c). split; [exact V'|].
        split. { subst d2. pose proof REL as RL. unfold vm_rel, s0_vmc in RL |- *. dvcbn_in RL. dvcbn.
                 repeat match type of RL with _ /\ _ => destruct RL as [? RL] end. repeat split; try assumption; try reflexivity. }
        split. { subst d2. destruct WF; constructor; dvcbn; try assumption; try lia. }
        split. { unfold s0_vmc. dvcbn. lia. }
        split. { eapply RMalloc_iface.RHEAP_ext with (s := st); [| unfold ps_heap in HEQ; congruence| unfold ps_heap in HEQ; congruence].
                 eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
                 eapply Forall_impl; [| exact WN]. clear - CE AL ALO. intros [l h] Hx. cbn in Hx.
                 unfold rclient_write_ok, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. cbn. lia. }
        split. { eapply statics0_frame_note; [exact S0| exact MU| exact WM| exact WN| cbn; clear - CE AL; lia]. }
        eapply (BaseP_d_eq F d); [subst d2; reflexivity| subst d2; reflexivity| subst d2; reflexivity| subst d2; reflexivity|].
        eapply BaseP_frame_note; [exact AOK| exact BASE| exact HP| exact MU| exact WM| unfold P_TR_FRAME; exact WN| exact MI'| exact ST'| exact SO'].
      - (* spriv *)
        unfold spriv, PCONSTS, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF, P_LOCALS_OFF, P_SAVES_OFF.
        split; [exists scr'; exact SCR'|].
        split; [exists sc2; apply TR; [exact SCR2| lia| cbn; lia| cbn; lia| cbn; lia]|].
        split; [exists sc3; apply TR; [exact SCR3| lia| cbn; lia| cbn; lia| cbn; lia]|].
        split. { split; [apply TR; [exact BC| lia| cbn; lia| cbn; lia| cbn; lia]|]. split; [exact BD'| exact BB']. }
        split; [exists line'; exact LINE'|].
        split; [exists loc; apply TR; [exact LOC| lia| cbn; lia| cbn; lia| cbn; lia]|].
        apply TR; [exact SAV| lia| cbn; lia| cbn; lia| cbn; lia].
      - eapply (presP_of_munch_note F st []); [rewrite app_nil_r; exact HP| exact CE| clear - ALO; lia| exact MU| exact WM|].
        unfold P_TR_FRAME. exact WN.
    Qed.
  End FrS0.
End Seg10.

(** the segment: both fragment statements *)
Theorem U_S10_SRE_proof {rc : runConstT} :
  towrite_stmt -> snprintf_c_proof_r2_stmt -> fwrite_stdout_proof_r2_stmt ->
  forall zstepD zkill_def zkill_inf zser_def zser_inf hp,
    frag_S0_stmtP zstepD zkill_def zkill_inf zser_def zser_inf hp /\ frag_RE_stmtP hp.
Proof.
  intros TW SNP FWS zstepD zkill_def zkill_inf zser_def zser_inf hp.
  split; [exact (frag_S0_proof TW SNP FWS zstepD zkill_def zkill_inf zser_def zser_inf hp)| exact (frag_RE_proof hp)].
Qed.
