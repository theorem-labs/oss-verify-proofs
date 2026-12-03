(*                      (row A_A20;    ): the r2 proof, from           's e11 base of         D17b/DUA/Sp/A20_rihA.v,
   over my r2 walk D17b/DUA/Tr2/Sp/A_tr_20A (        ) and my r2 statement A20_rihT. The r2 code differs in its shape:
   - &ihdr is reloaded from target_run's frame slot 376 (11-15: held in s3), so the state between the calls (rihM20)
     carries the cell [S1 + 376] (kept by each call: stk_keep20o) and the slot's footprint is re-derived at each step;
   - the extra and the name reports return to a reload (+0x35d4 / +0x35f8: a20A_s9r / a20A_s10r) before the join
     (+0x35d8 / +0x35fc): between the sections rihM20 is at the return OR at the join with a0 = &ihdr (rihM20_joinE /
     rihM20_joinN step the return to the join); the comment report returns to keep's set-up +0x3620 itself;
   - registers: V in s10, SHB in s6 (both kept by the calls), s3 and s11 the caller's;
   - the r2 walk lemmas take the Section variables F fc S1 vA FB; FB (the fake frame's base) is not in these lemmas'
     statements, so it is given as 0;
   - the line-length facts are proved here (11-15: A_copyTA / ATopKitA, the same statements), and h's granule fact is
     A20_kitPA.shz0_gran20 (11-15: A10_topCA.shz0_gran10, the same statement); A8_tailA was not cited;
   -     (r39scan): U_vnote is Required at its one Tr2/Sp copy D17b.DU.Tr2.Sp (as the note sites A_nsiteS / A_nsiteSo),
     names only.
   Everything else as the 11-15 text. *)
(*                   (            's lane, arm 20 on the NO-PATCH ASan image): THE PROOF OF MY A20_rihT.rih20o_stmt,
   arm 20's INLINED report_ihdr (      's A_tr_20A a20A_s8 .. a20A_s11). UNREAD. Nothing is called proved.
   It is        's patched-shape site proof A_rihdrA (the mover's twin) restated for the inlined code:
   - no frame of its own: the two stack words of the header note (xlen, hcrc) go to [S1 - 16, S1), carved from the free
     stack; the opened invariant after that store is       's A8_lemA.minvo_close_nbA (no new block);
   - the note (A_nsiteSo, from S1 - 16, two stack words) and up to three reports (A_rsiteSo, from S1); between the
     calls the record (an image global), the three buffers (rih_bufA, kept by each call: the twin's rih_bufA_keepA),
     every heap block's cells and bytes (A_noteKeepA), and every byte at and above S1 are kept;
   - extra_len's 4 bytes are read by `lw` (signed): the cell C4 (wz xlen) is recast to the signed value (c4_recast20o).
   Generic in the library representation; Section hypotheses: the laws minvo_close_nbA takes, the two sites, FrameShA.
   Every proof is closed; nothing is assumed beyond the named Section hypotheses. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem MState SysStep Nodes InitMem CellBridge Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Printf_model Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameShA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp Require U_vnote. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require A_rihL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA A_nsiteS A_nsiteSo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_noteKeepA A_zallocA A_hsiteA A_rsiteS A_rsiteSo ArmFrameA A_tr_closeA A_tr_20A A20_rihS A20_rihT A20_kitPA ASpPres ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import AFpkTacA.   (*         release path *)
Local Coercion OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le >-> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
Local Notation wz z := (Z_to_bv 64 z).
Module PL := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.

(* ------------------------------------------------------------------ *)
(** ** small facts (the twin's, over A20_rihS)                          *)
(* ------------------------------------------------------------------ *)
Lemma vnotes_dA_snoc20o : forall ls l (d : DS),
  A20_rihS.vnotes_dA (ls ++ [l]) d = vnote_dA true l (A20_rihS.vnotes_dA ls d).
Proof. intros. unfold A20_rihS.vnotes_dA. rewrite fold_left_app. reflexivity. Qed.
Lemma vnotes_vmcA_snoc20o : forall ls l c,
  A20_rihS.vnotes_vmcA (ls ++ [l]) c
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_vmc 1 (A20_rihS.vnotes_vmcA ls c) l
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_emitted (A20_rihS.vnotes_vmcA ls c) (zlength l)).
Proof. intros. unfold A20_rihS.vnotes_vmcA. rewrite fold_left_app. reflexivity. Qed.
Lemma vnote_dA_out_bytes20o : forall l (d : DS), d_out_bytes (vnote_dA true l d) = d_out_bytes d + zlength l.
Proof.
  intros l d. unfold vnote_dA. destruct (d_terse d); [reflexivity|].
  destruct (262144 <? _); reflexivity.
Qed.
Lemma vnotes_dA_out_bytes20o : forall ls (d : DS), Forall (fun l => zlength l <= 239) ls ->
  d_out_bytes (A20_rihS.vnotes_dA ls d) <= d_out_bytes d + 239 * Z.of_nat (length ls).
Proof.
  induction ls as [|l ls IH]; intros d HF; [cbn; lia|]. inversion HF as [|? ? H1 H2]; subst.
  unfold A20_rihS.vnotes_dA in *. cbn [fold_left length]. pose proof (IH (vnote_dA true l d) H2) as X.
  rewrite vnote_dA_out_bytes20o in X. lia.
Qed.

(** the renderers' lengths (11-15: A_copyTA's udecZ_lengthCT / sdecZ_lengthCT and ATopKitA's report_line_lenA; the
    same statements, the proofs of r2's ATopKitA b3e7703f l.148-171) *)
Lemma udigits_aux_length20o : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length20o : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length20o 23 (v / 10)). lia.
Qed.
Lemma sdecZ_length20o : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length20o (- v)). pose proof (udecZ_length20o v). destruct (v <? 0); cbn [length]; lia. Qed.
Lemma hex_aux_length20o : forall k v acc, length (hex_aux k v acc) = (k + length acc)%nat.
Proof. induction k as [|k IH]; intros v acc; cbn [hex_aux]; [reflexivity|]. rewrite IH. cbn [length]. lia. Qed.
Lemma hex16_length20o : forall v, length (hex16 v) = 16%nat.
Proof. intros v. unfold hex16. rewrite hex_aux_length20o. reflexivity. Qed.
Lemma report_line_len20o : forall what rc p, (length what <= 64)%nat -> 1 <= @zlength Z (report_line what rc p) <= 239.
Proof.
  intros what rc p H. unfold report_line, zlength. rewrite !length_app. cbn [length DslBytes.s String.length Ascii.N_of_ascii].
  pose proof (sdecZ_length20o rc). pose proof (udecZ_length20o (Z.of_N (lengthN p))). unfold udecN. rewrite hex16_length20o. lia.
Qed.

(** the header line *)
Lemma rih_note_line_len20o : forall g, 0 <= gzh_time g < 2^64 -> 0 <= gzh_extra_len g < 2^32 ->
  1 <= zlength (A20_rihS.rih_note_lineA g) <= 239.
Proof.
  intros g T X. unfold A20_rihS.rih_note_lineA, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (udecZ_length20o (gzh_time g)) as L1. pose proof (udecZ_length20o (gzh_extra_len g)) as L2.
  pose proof (sdecZ_length20o (gzh_done g)) as L3. pose proof (sdecZ_length20o (gzh_text g)) as L4.
  pose proof (sdecZ_length20o (gzh_xflags g)) as L5. pose proof (sdecZ_length20o (gzh_os g)) as L6.
  pose proof (sdecZ_length20o (gzh_hcrc g)) as L7.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5, L6, L7.
  generalize dependent (udecZ (gzh_time g)). generalize dependent (udecZ (gzh_extra_len g)).
  generalize dependent (sdecZ (gzh_done g)). generalize dependent (sdecZ (gzh_text g)).
  generalize dependent (sdecZ (gzh_xflags g)). generalize dependent (sdecZ (gzh_os g)).
  generalize dependent (sdecZ (gzh_hcrc g)). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma rih_note_line_bytes20o : forall g, Forall (fun ch => 0 <= ch < 256) (A20_rihS.rih_note_lineA g).
Proof.
  intros. unfold A20_rihS.rih_note_lineA, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.

(** the vararg slots: a word's low 32 bits *)
Lemma mod64_mod32_20o : forall x, bv_unsigned (Z_to_bv 64 x) mod 2^32 = x mod 2^32.
Proof.
  intros x. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
  rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity].
Qed.

(** a 4-byte cell holds a value mod 2^32 *)
Lemma c4_recast20o : forall m a x y, x mod 2^32 = y mod 2^32 ->
  rw_cells psegs m a [C4 (wz x)] -> rw_cells psegs m a [C4 (wz y)].
Proof.
  intros m a x y E H. eapply InitMem.rw_cells_recast; [exact H| cbn; tauto| | reflexivity].
  cbn [cells_bytes cbytes]. rewrite !CellBridge.le4_Z_to_bv.
  rewrite <- (Mem.Z_to_le_bytes_mod 4 y 32) by lia. rewrite <- (Mem.Z_to_le_bytes_mod 4 x 32) by lia.
  rewrite E. reflexivity.
Qed.

(** an optional report line (the twin's rih_optA_ok, over report_line_len20o) *)
Lemma rih_opt_ok20o : forall w o, (length w <= 64)%nat ->
  Forall (fun l => zlength l <= 239) (A20_rihS.rih_optA w o) /\ (length (A20_rihS.rih_optA w o) <= 1)%nat.
Proof.
  intros w [l|] Hw; cbn [A20_rihS.rih_optA length]; [| split; [constructor| lia]].
  split; [| lia]. constructor; [| constructor]. pose proof (report_line_len20o w 0 l Hw). lia.
Qed.

(** the signed reading of a 32-bit value *)
Definition sgn32_20o (x : Z) : Z := if x <? 2^31 then x else x - 2^32.
Lemma sgn32_20o_facts : forall x, 0 <= x < 2^32 ->
  -2^31 <= sgn32_20o x < 2^31 /\ sgn32_20o x mod 2^32 = x.
Proof.
  intros x H. unfold sgn32_20o. destruct (Z.ltb_spec x (2^31)).
  - split; [lia|]. apply Z.mod_small. lia.
  - split; [lia|]. replace (x - 2^32) with (x + (-1) * 2^32) by lia. rewrite Z_mod_plus_full. apply Z.mod_small. lia.
Qed.

Section RihA20.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
    d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegs m (wa (shadow_of a)) <> None -> wview psegs m' (wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  (** the opened note site (stack words), the opened report site *)
  Hypothesis NOTEO : note_siteAo_stmt librep hp AI glob_shzA.
  Hypothesis RSITEO : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_rsiteSo.report_siteAo_stmt librep hp AI glob_shzA.
  (** FrameShA's laws: a heap block lies apart from the fake region, which is 4096-aligned *)
  Hypothesis FHB : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameShA.frame_hb_a AI.
  Hypothesis FGEO : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameShA.frame_geo_a AI.

  #[local] Abbreviation MINVO := (MemInvAo librep hp AI glob_shzA).
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  (** dsl.c's ihdr record lies in the image, off every window of a note (the twin's ihdr_keepA) *)
  Lemma ihdr_keep20o : forall F sp' (m m' : mem) cs,
    actx_siteA F -> sp' <= ac_sp F -> Z.of_nat (cells_size cs) = 48 ->
    munch (noteWA F sp') m m' -> wmono psegs m m' ->
    rw_cells psegs m AddrA.d_ihdr cs -> rw_cells psegs m' AddrA.d_ihdr cs.
  Proof.
    intros F sp' m m' cs AOK SPS CS MU WM RC.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RVA & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKR.
    eapply rw_cells_transport; [exact RC| exact MU| exact WM|]. rewrite CS.
    unfold noteWA. cbn [disjoint_from]. rewrite !shadow_of_div.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ, V_A, A_V_OFF, A_V_SIZE, SHB, ARM_STACK_A in *.
    clear - ALO ALS AL AH FKR VIM SPS. Z.div_mod_to_equations. repeat split; lia.
  Qed.

  (** r2: a cell of the stack at or above a note's sp and below the arm's sp is off every window of the note (the
      stack is above ATOP, the fake region and V below it, the image's stdout file and buffer below the heap) *)
  Lemma stk_keep20o : forall F sp' (m m' : mem) A cs,
    actx_siteA F -> sp' <= A -> ac_lo F <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F ->
    munch (noteWA F sp') m m' -> wmono psegs m m' ->
    rw_cells psegs m A cs -> rw_cells psegs m' A cs.
  Proof.
    intros F sp' m m' A cs AOK SPS ALA AH' MU WM RC.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RVA & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (RSO : RSTDOUT_BUF + 1024 <= 2 ^ 32 /\ RSTDOUT + 232 <= 2 ^ 32)
      by (split; apply Z.leb_le; vm_compute; reflexivity).
    pose proof VFK as (cf & INF & VSZ).
    pose proof (FKA _ INF) as FKV. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr
                                       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKV.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKR, FKV.
    eapply rw_cells_transport; [exact RC| exact MU| exact WM|].
    unfold noteWA. cbn [disjoint_from]. rewrite !shadow_of_div.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ, V_A, A_V_OFF, A_V_SIZE, SHB, ARM_STACK_A in *.
    clear - ALO ALS AL AH FKR FKV VSZ SPS ALA AH' RSO. Z.div_mod_to_equations. repeat split; lia.
  Qed.

  (** A_hsiteA.blk_rng_subA at any length, 0 included (the twin's blk_rng_sub0A) *)
  Lemma blk_rng_sub20o : forall L RNG st LB m p A n P len,
    AHEAPa L RNG st LB m -> In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A n) LB ->
    A <= P -> P + len <= A + n -> 0 <= len ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG P len
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (shadow_of P) (Z.of_nat (nshz P len)).
  Proof.
    intros L RNG st LB m p A n P len HPa IN L1 L2 L0.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HPa IN)
      as (NB & (ABK & N0 & ATP & A16) & R1 & R2 & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in ABK.
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact R1| lia| lia]|].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact R2| |].
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF,
        shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      assert (A / 8 <= P / 8) by (apply Z.div_le_mono; lia). lia.
    - unfold nshz, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, shadow_of, SHB.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
  Qed.

  (** a buffer the driver sees, across a note (the twin's rih_bufA_keepA) *)
  Lemma rih_bufA_keep20o : forall F LA LBL RA st m m' sp' RNG RNG' lo sp o p cap st' m'',
    actx_siteA F -> sp' <= ac_sp F ->
    AHEAPa (ac_L F) RA st (LBa F LA LBL) m -> munch (noteWA F sp') m m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' ->
    AHEAPa (ac_L F) RNG' st' (LBa F LA LBL) m'' ->
    A20_rihS.rih_bufA m RNG LA lo sp o p cap -> A20_rihS.rih_bufA m' RNG' LA lo sp o p cap.
  Proof.
    intros F LA LBL RA st m m' sp' RNG RNG' lo sp o p cap st' m'' AOK SPS HP MU FPLE HP' BU.
    destruct o as [l|]; [|exact BU]. cbn [A20_rihS.rih_bufA] in BU |- *.
    destruct BU as (P0 & CAP & LL & FB & U & SZ & P47 & PLO & R1 & R2 & (b & Hb & B1 & B2)).
    assert (INb : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
    assert (RB : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG' p (zlength l)
                 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG' (shadow_of p) (Z.of_nat (nshz p (zlength l)))).
    { destruct b as [[pb Ab] nb]. unfold ab3_addr, ab3_size in B1, B2. cbn [fst snd] in B1, B2.
      apply (blk_rng_sub20o _ _ _ _ _ pb Ab nb p (zlength l) HP'); [| lia| lia| unfold zlength; lia].
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap pb) Ab nb) with (to_ablock (pb, Ab, nb)).
      apply In_LBa_l. exact INb. }
    assert (LB : Z.of_nat (length (to_bytes l)) = zlength l) by (unfold to_bytes, zlength; rewrite length_map; reflexivity).
    split; [exact P0|]. split; [exact CAP|]. split; [exact LL|]. split; [exact FB|].
    split. { unfold u8ro in *. eapply (A_noteKeepA.note_keeps_heap_bytesA AI FHB F LA LBL RA st m m' sp' b); try eassumption.
             rewrite LB. exact B2. }
    split. { intros NZ. eapply (A_noteKeepA.note_keeps_heap_shzA AI FHB FGEO F LA LBL RA st m m' sp' b);
             [eassumption ..| exact (SZ NZ)]. }
    split; [exact P47|]. split; [exact PLO|].
    split; [exact (proj1 RB)|].
    split; [exact (proj2 RB)|].
    exists b. auto.
  Qed.

  (** a ZMD bind through an intermediate postcondition (the twin's implMDA_bindD_midA) *)
  Lemma implMDA_bindD_mid20o : forall {A B} RNG (mm : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj A)
      (f : A -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj B) (d : DS) s Q1 Q ms,
    implMDA RNG (mm d) s Q1 ms ->
    (forall r s' RNG' ms', Q1 r s' RNG' ms' -> implMDA RNG' (f (fst r) (snd r)) s' Q ms') ->
    implMDA RNG (bindD mm f d) s Q ms.
  Proof.
    intros A B RNG mm f d s Q1 Q ms H1 H2. apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono; [exact H1|]. exact H2.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** between the inlined report_ihdr's calls                         *)
  (* ------------------------------------------------------------------ *)
  (** at [pc] with sp = [spr] (target_run's s1, s6 = SHB, s10 = V and the rest kept; a0 as [A0] says), [ls] printed so
      far, the record, the frame slot 376 (= &ihdr) and the three buffers in place, and what changed from [m0] *)
  Definition rihM20 (F : actxA) (d0 : DS) (c0 : vmc) (LA LBL : list ablk3) (errv : word) (m0 : mem) (RNG0 : footprint)
      (spr pc : Z) (A0 : word -> Prop) (x8 x18 x19 x20 x21 x23 x24 x25 x27 : word)
      (h e n cc emax nmax cmax : Z) (pad : list byte) (oe on oc : option (list Z)) (ls : list (list Z))
      : unit * DS -> PStateA -> footprint -> machine_state -> Prop :=
    fun r s' RNG' ms' =>
      exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
        ms' = MS (mkR ra (wz spr) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 (wz (ac_s1 F)) a0 a1 a2 a3 a4 a5 a6 a7
                      x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz (V_A F)) x27 t3 t4 t5 t6)
                 FR' (wz pc) fc' None m' (seg_rom psegs)
        /\ A0 a0
        /\ frm0 fc' /\ snd r = A20_rihS.vnotes_dA ls d0
        /\ MINVO F RNG' (snd r) s' m' (A20_rihS.vnotes_vmcA ls c0) LA LBL errv
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG'
        /\ rw_cells psegs m' AddrA.d_ihdr [C8 (wz h); C8 (wz e); C8 (wz n); C8 (wz cc); C4 (wz emax); C4 (wz nmax);
                                           C4 (wz cmax); CB 4 pad]
        /\ rw_cells psegs m' (ac_s1 F + 376) [C8 (wz A_tr_20A.A_IHDR)]
        /\ A20_rihS.rih_bufA m' RNG' LA (ac_lo F) (ac_s1 F) oe e emax
        /\ A20_rihS.rih_bufA m' RNG' LA (ac_lo F) (ac_s1 F) on n nmax
        /\ A20_rihS.rih_bufA m' RNG' LA (ac_lo F) (ac_s1 F) oc cc cmax
        /\ presFA AI F (winVA F) m0 m'
        /\ (forall a, ac_s1 F <= a < 2^64 -> m' (Mem.wa a) = m0 (Mem.wa a))
        /\ (forall b A cs, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= A ->
              A + Z.of_nat (cells_size cs) <= ab3_addr b + ab3_size b -> rw_cells psegs m0 A cs -> rw_cells psegs m' A cs)
        /\ (forall b A bs, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= A ->
              A + Z.of_nat (length bs) <= ab3_addr b + ab3_size b -> bytes_at psegs m0 A bs -> bytes_at psegs m' A bs).

  (** a note or a report from sp = [spc] (at or below S1), returning to [pc], lands in [rihM20] *)
  Lemma rihM20_step : forall F (d0 : DS) c0 LA LBL errv (m0 : mem) RNG0 spc pc
      (x8 x18 x19 x20 x21 x23 x24 x25 x27 : word) h e n cc emax nmax cmax pad oe on oc ls l
      (d1 : DS) s1 (m1 : mem) RNG1 c1 r s2 RNG2 ms2,
    actx_siteA F -> spc <= ac_s1 F -> ac_s1 F + 384 <= ac_sp F -> ac_lo F <= ac_s1 F ->
    d1 = A20_rihS.vnotes_dA ls d0 -> c1 = A20_rihS.vnotes_vmcA ls c0 -> ret_pc (wz pc) = wz pc ->
    MINVO F RNG1 d1 s1 m1 c1 LA LBL errv -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG1 ->
    rw_cells psegs m1 AddrA.d_ihdr [C8 (wz h); C8 (wz e); C8 (wz n); C8 (wz cc); C4 (wz emax); C4 (wz nmax);
                                    C4 (wz cmax); CB 4 pad] ->
    rw_cells psegs m1 (ac_s1 F + 376) [C8 (wz A_tr_20A.A_IHDR)] ->
    A20_rihS.rih_bufA m1 RNG1 LA (ac_lo F) (ac_s1 F) oe e emax ->
    A20_rihS.rih_bufA m1 RNG1 LA (ac_lo F) (ac_s1 F) on n nmax ->
    A20_rihS.rih_bufA m1 RNG1 LA (ac_lo F) (ac_s1 F) oc cc cmax ->
    presFA AI F (winVA F) m0 m1 ->
    (forall a, ac_s1 F <= a < 2^64 -> m1 (Mem.wa a) = m0 (Mem.wa a)) ->
    (forall b A cs, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= A ->
       A + Z.of_nat (cells_size cs) <= ab3_addr b + ab3_size b -> rw_cells psegs m0 A cs -> rw_cells psegs m1 A cs) ->
    (forall b A bs, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= A ->
       A + Z.of_nat (length bs) <= ab3_addr b + ab3_size b -> bytes_at psegs m0 A bs -> bytes_at psegs m1 A bs) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG1 RNG2 ->
    note_postAo librep hp AI glob_shzA F d1 c1 l LA LBL errv m1 spc (wz pc) x8 (wz (ac_s1 F))
      x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz (V_A F)) x27 r s2 RNG2 ms2 ->
    rihM20 F d0 c0 LA LBL errv m0 RNG0 spc pc (fun _ => True) x8 x18 x19 x20 x21 x23 x24 x25 x27
      h e n cc emax nmax cmax pad oe on oc (ls ++ [l]) r s2 RNG2 ms2.
  Proof.
    intros F d0 c0 LA LBL errv m0 RNG0 spc pc x8 x18 x19 x20 x21 x23 x24 x25 x27 h e n cc emax nmax cmax pad
      oe on oc ls l d1 s1 m1 RNG1 c1 r s2 RNG2 ms2 AOK SPL SPH SLO -> -> RPC MO1 FP01 IH1 S3761 BE1 BN1 BC1 PR01 KF01
      KC01 KB01 FP12 PO.
    pose proof MO1 as (_ & _ & _ & _ & _ & HP1 & _). fold (LBa F LA LBL) in HP1.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m2 & -> & FRM2
                    & D2 & MO2 & PR12 & MU12 & WM12 & K12).
    pose proof MO2 as (_ & _ & _ & _ & _ & HP2 & _). fold (LBa F LA LBL) in HP2.
    exists (wz pc), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m2.
    split; [rewrite RPC; reflexivity|]. split; [exact I|]. split; [exact FRM2|].
    rewrite vnotes_dA_snoc20o, vnotes_vmcA_snoc20o. split; [exact D2|]. split; [exact MO2|].
    split; [fptr; eassumption|].
    split; [eapply (ihdr_keep20o F spc); [exact AOK| lia| reflexivity| exact MU12| exact WM12| exact IH1]|].
    split; [eapply (stk_keep20o F spc); [exact AOK| lia| lia| cbn [cells_size csize]; lia| exact MU12| exact WM12| exact S3761]|].
    split; [eapply rih_bufA_keep20o; [exact AOK| | exact HP1| exact MU12| exact FP12| exact HP2| exact BE1]; lia|].
    split; [eapply rih_bufA_keep20o; [exact AOK| | exact HP1| exact MU12| exact FP12| exact HP2| exact BN1]; lia|].
    split; [eapply rih_bufA_keep20o; [exact AOK| | exact HP1| exact MU12| exact FP12| exact HP2| exact BC1]; lia|].
    split; [eapply A_hsiteA.presFA_transA; eassumption|].
    split; [intros a Ha; rewrite (K12 a ltac:(lia)); apply KF01; exact Ha|].
    split.
    { intros b0 A cs Hb H1 H2 RC. pose proof (KC01 b0 A cs Hb H1 H2 RC) as RC1.
      apply (ShadowKitA.rw_cells_munch psegs _ m1 m2 A cs RC1 MU12). intros x Hx.
      exact (proj2 (A_noteKeepA.note_outside_heapA AI FHB F LA LBL RNG1 _ m1 spc b0 x AOK ltac:(lia) HP1 Hb ltac:(lia))). }
    intros b0 A bs Hb H1 H2 BY. pose proof (KB01 b0 A bs Hb H1 H2 BY) as BY1.
    exact (A_noteKeepA.note_keeps_heap_bytesA AI FHB F LA LBL RNG1 _ m1 m2 spc b0 A bs AOK ltac:(lia) HP1 Hb MU12 H1 H2 BY1).
  Qed.

  (** r2: the extra report returns to + 0x35d4, the reload a0 = [S1 + 376]; one step (a20A_s9r) lands at the join
      + 0x35d8 with a0 = &ihdr, where the no-extra path lands too *)
  Lemma rihM20_joinE : forall {T} (cm : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Monad.M PStateA T) Qc F (d0 : DS) c0 LA LBL
      errv (m0 : mem) RNG0 (x8 x18 x19 x20 x21 x23 x24 x25 x27 : word) h e n cc emax nmax cmax pad oe on oc ls r s' RNG' ms,
    actx_siteA F -> fpA F RNG0 -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    (rihM20 F d0 c0 LA LBL errv m0 RNG0 (ac_s1 F) A_tr_20A.A20_RET_R2 (fun _ => True) x8 x18 x19 x20 x21 x23 x24 x25 x27
       h e n cc emax nmax cmax pad oe on oc ls r s' RNG' ms
     \/ rihM20 F d0 c0 LA LBL errv m0 RNG0 (ac_s1 F) A_tr_20A.A20_H2 (fun w => w = wz A_tr_20A.A_IHDR)
          x8 x18 x19 x20 x21 x23 x24 x25 x27 h e n cc emax nmax cmax pad oe on oc ls r s' RNG' ms) ->
    (forall ms', rihM20 F d0 c0 LA LBL errv m0 RNG0 (ac_s1 F) A_tr_20A.A20_H2 (fun w => w = wz A_tr_20A.A_IHDR)
                   x8 x18 x19 x20 x21 x23 x24 x25 x27 h e n cc emax nmax cmax pad oe on oc ls r s' RNG' ms' ->
                 implMDA RNG' cm s' Qc ms') ->
    implMDA RNG' cm s' Qc ms.
  Proof.
    intros T cm Qc F d0 c0 LA LBL errv m0 RNG0 x8 x18 x19 x20 x21 x23 x24 x25 x27 h e n cc emax nmax cmax pad oe on oc ls
      r s' RNG' ms AOK FP ESP [M|M] K; [| exact (K ms M)].
    destruct M as (ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & -> & _
                   & FC & D & MO & FPK & IH & S376 & BE & BN & BC & PR & KF & KC & KB).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & _). pose proof (@ATOP_lo rc) as AL.
    assert (FPR : fpA F RNG') by (fpAk FPK; exact FP).
    pose proof FPR as (FSTK & _).
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    assert (R376 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG' (ac_s1 F + 376) 8)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| unfold ARM_STACK_A in *; lia| lia]).
    assert (RP : ret_pc (wz A_tr_20A.A20_RET_R2) = wz A_tr_20A.A20_RET_R2) by (apply bv_eq; vm_compute; reflexivity).
    rewrite <- RP. apply A_zallocA.implMDA_prefix.
    eapply (A_tr_20A.a20A_s9r FR' fc' (ac_s1 F) (V_A F) 0 _ RNG' m');
      [ unfold ARM_STACK_A in *; lia | lia | exact S376 | exact R376 | ].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. apply K.
    exists ra, t0, t1, t2, (wz A_tr_20A.A_IHDR), a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m'.
    split; [reflexivity|]. split; [reflexivity|].
    repeat (split; [eassumption|]). eassumption.
  Qed.

  (** r2: the name report returns to + 0x35f8, the reload; one step (a20A_s10r) lands at the join + 0x35fc *)
  Lemma rihM20_joinN : forall {T} (cm : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Monad.M PStateA T) Qc F (d0 : DS) c0 LA LBL
      errv (m0 : mem) RNG0 (x8 x18 x19 x20 x21 x23 x24 x25 x27 : word) h e n cc emax nmax cmax pad oe on oc ls r s' RNG' ms,
    actx_siteA F -> fpA F RNG0 -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    (rihM20 F d0 c0 LA LBL errv m0 RNG0 (ac_s1 F) A_tr_20A.A20_RET_R3 (fun _ => True) x8 x18 x19 x20 x21 x23 x24 x25 x27
       h e n cc emax nmax cmax pad oe on oc ls r s' RNG' ms
     \/ rihM20 F d0 c0 LA LBL errv m0 RNG0 (ac_s1 F) A_tr_20A.A20_H3 (fun w => w = wz A_tr_20A.A_IHDR)
          x8 x18 x19 x20 x21 x23 x24 x25 x27 h e n cc emax nmax cmax pad oe on oc ls r s' RNG' ms) ->
    (forall ms', rihM20 F d0 c0 LA LBL errv m0 RNG0 (ac_s1 F) A_tr_20A.A20_H3 (fun w => w = wz A_tr_20A.A_IHDR)
                   x8 x18 x19 x20 x21 x23 x24 x25 x27 h e n cc emax nmax cmax pad oe on oc ls r s' RNG' ms' ->
                 implMDA RNG' cm s' Qc ms') ->
    implMDA RNG' cm s' Qc ms.
  Proof.
    intros T cm Qc F d0 c0 LA LBL errv m0 RNG0 x8 x18 x19 x20 x21 x23 x24 x25 x27 h e n cc emax nmax cmax pad oe on oc ls
      r s' RNG' ms AOK FP ESP [M|M] K; [| exact (K ms M)].
    destruct M as (ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & -> & _
                   & FC & D & MO & FPK & IH & S376 & BE & BN & BC & PR & KF & KC & KB).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & _). pose proof (@ATOP_lo rc) as AL.
    assert (FPR : fpA F RNG') by (fpAk FPK; exact FP).
    pose proof FPR as (FSTK & _).
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    assert (R376 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG' (ac_s1 F + 376) 8)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| unfold ARM_STACK_A in *; lia| lia]).
    assert (RP : ret_pc (wz A_tr_20A.A20_RET_R3) = wz A_tr_20A.A20_RET_R3) by (apply bv_eq; vm_compute; reflexivity).
    rewrite <- RP. apply A_zallocA.implMDA_prefix.
    eapply (A_tr_20A.a20A_s10r FR' fc' (ac_s1 F) (V_A F) 0 _ RNG' m');
      [ unfold ARM_STACK_A in *; lia | lia | exact S376 | exact R376 | ].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. apply K.
    exists ra, t0, t1, t2, (wz A_tr_20A.A_IHDR), a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m'.
    split; [reflexivity|]. split; [reflexivity|].
    repeat (split; [eassumption|]). eassumption.
  Qed.

  (** THE PROOF *)
  Theorem rih20o : A20_rihT.rih20o_stmt librep hp AI glob_shzA.
  Proof.
    unfold A20_rihT.rih20o_stmt.
    intros F RNG d s m c LA LBL errv B k Q y1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27
           x28 x29 x30 x31 FR fc AOK FP MO SF0 SF3 ESP C376 RC OBR FC KK.
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK
                    & AUX & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RVA & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    assert (S1R : 2 ^ 32 <= ac_s1 F /\ ac_s1 F + 704 <= 2 ^ 47) by (unfold ARM_STACK_A in *; lia).
    assert (S116 : (ac_s1 F - 16) mod 16 = 0) by (clear - A32 ESPn; Z.div_mod_to_equations; lia).
    (* ---- the two stack words below S1 (the header note's xlen / hcrc) ---- *)
    destruct (stk_split psegs m (ac_lo F) (ac_s1 F) (ac_sp F) STK ltac:(unfold ARM_STACK_A in *; lia)) as [STL STH].
    destruct (stk_carve psegs m (ac_lo F) (ac_s1 F) 8%nat STL ltac:(unfold ARM_STACK_A in *; lia)) as [STL8 (k8 & K8)].
    destruct (stk_carve psegs m (ac_lo F) (ac_s1 F - Z.of_nat 8) 8%nat STL8 ltac:(unfold ARM_STACK_A in *; lia))
      as [STL16 (k0 & K0)].
    replace (ac_s1 F - Z.of_nat 8 - Z.of_nat 8) with (ac_s1 F - 16) in STL16, K0 by lia.
    replace (ac_s1 F - Z.of_nat 8) with (ac_s1 F - 8) in K8 by lia.
    assert (K016 : rw_cells psegs m (ac_s1 F - 16) [CB 8 k0; CB 8 k8]).
    { apply (proj2 (Startup_kit.rw_cells_app psegs m (ac_s1 F - 16) [CB 8 k0] [CB 8 k8])). split; [exact K0|].
      cbn [cells_size csize Nat.add]. replace (ac_s1 F - 16 + Z.of_nat 8) with (ac_s1 F - 8) by lia.
      exact K8. }
    assert (R16 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (ac_s1 F - 16) 16)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| unfold ARM_STACK_A in *; lia| lia]).
    assert (R376 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (ac_s1 F + 376) 8)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| unfold ARM_STACK_A in *; lia| lia]).
    (* ==== t <- zget ==== *)
    apply A_hsiteA.implMDA_bindD_cps.
    unfold ZArmsGen.report_ihdr, DslPrimD.tget.
    apply (A_hsiteA.implMDA_run_bind RNG _ (fun d0 : DS => (d_t d0, d0))); [intros s0'; reflexivity|].
    cbn [fst snd].
    pose proof RC as (h & e & n & cc & emax & nmax & cmax & pad & IH & RCASE).
    assert (IH0 : rw_cells psegs m A_tr_20A.A_IHDR [C8 (wz h)]) by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 IH).
    destruct (zt_ihdr (d_t d) =? 0) eqn:IZ.
    - (* ===== no header requested: a20A_s8's NULL exit to keep's set-up, ret ===== *)
      try rewrite IZ in RCASE. subst h.
      apply A_zallocA.implMDA_retD.
      eapply (A_tr_20A.a20A_s8 FR fc (ac_s1 F) (V_A F) 0 _ RNG m 0 0 0 0 0 0 0 (wz 0) k0 k8);
        [ lia | intros X; exfalso; apply X; reflexivity | lia | lia | lia | lia | lia | lia | lia | lia
        | exact MEMI | exact C376 | exact IH0 | exact K016 | intros X; exfalso; apply X; reflexivity
        | exact FIMG | exact R376 | exact R16 | intros _ | intros m' X; exfalso; apply X; reflexivity ].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbv beta. cbn [fst snd].
      assert (EL : A20_rihS.rih_linesA (d_t d) = []) by (unfold A20_rihS.rih_linesA; rewrite IZ; reflexivity).
      rewrite EL in KK. cbn [A20_rihS.vnotes_dA A20_rihS.vnotes_vmcA fold_left] in KK.
      eapply KK.
      + exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le_refl RNG).
      + exact FC.
      + exact MO0.
      + exact (ASpPres.presFA_refl AI F (winVA F) m).
      + intros a Ha. reflexivity.
      + intros b0 A cs _ _ _ X. exact X.
      + intros b0 A bs _ _ _ X. exact X.
    - (* ===== a header was requested ===== *)
      try rewrite IZ in RCASE. cbv iota.
      set (g := hd_lookup (zt_heads (d_t d)) (zt_ihdr (d_t d))) in *.
      set (b := ib_lookup (zt_ibufs (d_t d)) (zt_ihdr (d_t d))) in *.
      destruct RCASE as (H0 & H8 & HLO & HBLK & SHZh & RH80 & RHSH & CT & CTI & CX & CO & CXL & CHC & CD & RT & RTI & RX
                         & RO & RXL & RHC & RD & BE & BN & BC).
      cbv zeta.
      (* ---- h's block, h's granules ---- *)
      pose proof HBLK as (bh & Hbh & BH1 & BH2).
      assert (HbL : In bh (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hbh).
      pose proof (blkA_range AI _ _ _ F LA LBL m _ HP HbL) as (BKh & _ & BTh).
      destruct bh as [[pbh Abh] kbh]. unfold ab3_addr, ab3_size in BH1, BH2, BKh, BTh. cbn [fst snd] in BH1, BH2, BKh, BTh.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BKh.
      assert (HB20 : A_tr_20A.hblk20 (ac_s1 F) h).
      { unfold A_tr_20A.hblk20, HIGHMEM_LO. unfold SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        unfold ARM_STACK_A in *. clear - BKh BH1 BH2 BTh H0 AL AH ALO ALS AAB AB47 ESPn S1R.
        Z.div_mod_to_equations. lia. }
      assert (GR : forall o kk, 0 <= kk < 10 -> 8 * kk <= o < 8 * kk + 8 ->
                   u8ro psegs m (Z.shiftr (h + o) 3 + SHB) [Z_to_bv 8 0]).
      { intros o kk Hk Ho.
        replace (Z.shiftr (h + o) 3) with (Z.shiftr (h + 8 * kk) 3)
          by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - H8 Ho; Z.div_mod_to_equations; lia).
        exact (A20_kitPA.shz0_gran20 m h 80 kk SHZh H8 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). }
      assert (G0 : u8ro psegs m (Z.shiftr h 3 + SHB) [Z_to_bv 8 0]).
      { pose proof (GR 0 0 ltac:(lia) ltac:(lia)) as X0. rewrite Z.add_0_r in X0. exact X0. }
      (* ---- the header's fields as a20A_s8 reads them ---- *)
      destruct (sgn32_20o_facts (gzh_extra_len g) RXL) as [N32R N32E].
      set (n32 := sgn32_20o (gzh_extra_len g)) in *.
      assert (CXLs : rw_cells psegs m (h + 32) [C4 (wz n32)]) by (apply (c4_recast20o m _ (gzh_extra_len g)); [lia| exact CXL]).
      assert (C1620 : rw_cells psegs m (h + 16) [C4 (wz (gzh_xflags g)); C4 (wz (gzh_os g))]).
      { apply (proj2 (Startup_kit.rw_cells_app psegs m (h + 16) [C4 (wz (gzh_xflags g))] [C4 (wz (gzh_os g))])).
        split; [exact CX|]. cbn [cells_size csize]. replace (h + 16 + Z.of_nat 4) with (h + 20) by lia. exact CO. }
      assert (C6872 : rw_cells psegs m (h + 68) [C4 (wz (gzh_hcrc g)); C4 (wz (gzh_done g))]).
      { apply (proj2 (Startup_kit.rw_cells_app psegs m (h + 68) [C4 (wz (gzh_hcrc g))] [C4 (wz (gzh_done g))])).
        split; [exact CHC|]. cbn [cells_size csize]. replace (h + 68 + Z.of_nat 4) with (h + 72) by lia. exact CD. }
      unfold shadow_of in RHSH.
      (* ==== a20A_s8: the two stack words ; the note's registers ; jal dsl_note ==== *)
      apply A_hsiteA.implMDA_bindD_cps.
      apply A_zallocA.implMDA_prefix.
      eapply (A_tr_20A.a20A_s8 FR fc (ac_s1 F) (V_A F) 0 _ RNG m h (gzh_text g) (gzh_xflags g) (gzh_os g) n32 (gzh_hcrc g)
                (gzh_done g) (wz (gzh_time g)) k0 k8);
        [ lia | intros _; exact HB20 | lia | lia | lia | lia | lia | lia | lia | lia
        | exact MEMI | exact C376 | exact IH0 | exact K016
        | intros _;
          split; [exact CT|]; split; [exact CTI|]; split; [exact C1620|]; split; [exact CXLs|];
          split; [exact C6872|]; split; [exact G0|];
          split; [exact (GR 8 1 ltac:(lia) ltac:(lia))|]; split; [exact (GR 16 2 ltac:(lia) ltac:(lia))|];
          split; [exact (GR 20 2 ltac:(lia) ltac:(lia))|]; split; [exact (GR 32 4 ltac:(lia) ltac:(lia))|];
          split; [exact (GR 68 8 ltac:(lia) ltac:(lia))|]; split; [exact (GR 72 9 ltac:(lia) ltac:(lia))|];
          split; [exact RH80| exact RHSH]
        | exact FIMG | exact R376 | exact R16 | intros X; exfalso; lia | ].
      intros m1 _ MU1 WM1 MI1 C16.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      (* ---- the opened invariant after the two stack words (A8_lemA.minvo_close_nbA, no new block) ---- *)
      set (W0 := [(ac_s1 F - 16, ac_s1 F)]) in MU1.
      assert (DW0 : forall A0 n0, A0 + n0 <= ac_s1 F - 16 \/ ac_s1 F <= A0 -> disjoint_from W0 A0 n0).
      { intros A0 n0 H. subst W0. cbn [disjoint_from]. split; [lia| exact I]. }
      assert (WA0 : warmA F W0 []).
      { subst W0. apply warmA_cons_stk; [unfold ARM_STACK_A in *; lia| lia|]. apply warmA_nil. }
      assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)).
      { assert (SA : stk psegs m1 (ac_lo F) (ac_s1 F - 16)).
        { eapply stk_transport_disjoint; [exact STL16| exact MU1| exact WM1|]. apply DW0. left. lia. }
        assert (SB : stk psegs m1 (ac_s1 F - 16) (ac_s1 F)).
        { pose proof (stk_of_rw_cells psegs m1 _ _ C16) as SBx. cbn [cells_size csize Nat.add] in SBx.
          replace (ac_s1 F - 16 + Z.of_nat 16) with (ac_s1 F) in SBx by lia. exact SBx. }
        assert (SC : stk psegs m1 (ac_s1 F) (ac_sp F)).
        { eapply stk_transport_disjoint; [exact STH| exact MU1| exact WM1|]. apply DW0. right. lia. }
        eapply stk_merge; [eapply stk_merge; [exact SA| exact SB| unfold ARM_STACK_A in *; lia]| exact SC
                          | unfold ARM_STACK_A in *; lia]. }
      pose proof VFK as (cf & INF & VSZ).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP
                    (In_LBa_fk _ _ _ _ INF)) as (VB0 & _ & VBB).
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size]
        in VB0, VBB.
      assert (V1 : VAT psegs m1 (V_A F) c).
      { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1|]. rewrite vcells_size. apply DW0. left.
        unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A in *. lia. }
      assert (SO1 : stdout_file m1 (psa_so s)).
      { eapply (A_hsiteA.stdout_file_munchA W0 m m1); [exact SO| exact MU1| exact WM1| |]; apply DW0; left;
          unfold ARM_STACK_A in *; lia. }
      assert (SZ1 : stk_shz0 psegs m1 (ac_sp F) ARM_STACK_A).
      { unfold stk_shz0, shz0, u8ro in *.
        eapply bytes_at_transport; [exact SZ0| exact MU1|]. rewrite repeat_length, nshz_val by (unfold ARM_STACK_A in *; lia).
        apply DW0. left. rewrite shadow_of_div. unfold ARM_STACK_A, SHB in *. clear - AL AH ALO ALS AAB AB47 ESPn.
        Z.div_mod_to_equations; lia. }
      assert (SCR1 : scratch_okA m1 d LA).
      { eapply (A_hsiteA.scratch_okA_munchA W0 m m1 d d LA); [exact SCR| reflexivity| exact MU1| exact WM1| | | | |].
        1-4: apply DW0; left; unfold ARM_STACK_A in *; lia.
        intros b0 Hb0. pose proof (blkA_range AI _ _ _ F LA LBL m b0 HP
                                     ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb0)) as (_ & _ & BT0).
        apply DW0. left. unfold ARM_STACK_A in *. lia. }
      destruct (minvo_close_nbA librep hp AI glob_shzA LR_FRAME LR_VM LR_ARENA GS_FRAME ACI_FILE ACI_BUF
                  F RNG d d s m m1 W0 [] c [] LA LBL errv MO0 AOK MU1 WM1 WA0 (fun iv H => match H with end)
                  MI1 ST1 SO1 SZ1 SCR1 V1 LR (arena_chain_blocks_ofA _ _ _ _ CH)
                  eq_refl eq_refl eq_refl eq_refl) as [MO1 _].
      assert (PR1 : presFA AI F (winVA F) m m1)
        by exact (A_minvA.presF_armA AI F RNG s LA LBL m m1 W0 [] HP AOK MU1 WM1 WA0 (fun iv H => match H with end)).
      assert (MU1n : munch (noteWA F (ac_s1 F)) m m1).
      { eapply munch_weaken; [| exact MU1]. unfold sub_fp, noteWA. intros x Ox. cbn [outside] in Ox |- *.
        destruct Ox as [O1 _]. subst W0. split; [unfold ARM_STACK_A in *; lia| exact I]. }
      pose proof MO1 as (_ & _ & _ & _ & _ & HP1 & _). fold (LBa F LA LBL) in HP1.
      (* ---- what the calls read, at m1 ---- *)
      assert (IHB : AddrA.d_ihdr + 48 <= 2 ^ 32) by (apply Z.leb_le; vm_compute; reflexivity).
      assert (IH1 : rw_cells psegs m1 AddrA.d_ihdr [C8 (wz h); C8 (wz e); C8 (wz n); C8 (wz cc); C4 (wz emax);
                                                     C4 (wz nmax); C4 (wz cmax); CB 4 pad]).
      { eapply rw_cells_transport; [exact IH| exact MU1| exact WM1|]. apply DW0. left.
        change (Z.of_nat (cells_size [C8 (wz h); C8 (wz e); C8 (wz n); C8 (wz cc); C4 (wz emax); C4 (wz nmax);
                                      C4 (wz cmax); CB 4 pad])) with 48.
        lia. }
      assert (C3761 : rw_cells psegs m1 (ac_s1 F + 376) [C8 (wz A_tr_20A.A_IHDR)]).
      { eapply rw_cells_transport; [exact C376| exact MU1| exact WM1|]. apply DW0. right. lia. }
      assert (FPR0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le_refl RNG).
      pose proof (rih_bufA_keep20o F LA LBL RNG _ m m1 (ac_s1 F) RNG RNG (ac_lo F) (ac_s1 F) _ e emax _ _ AOK
                    ltac:(lia) HP MU1n FPR0 HP1 BE) as BE1.
      pose proof (rih_bufA_keep20o F LA LBL RNG _ m m1 (ac_s1 F) RNG RNG (ac_lo F) (ac_s1 F) _ n nmax _ _ AOK
                    ltac:(lia) HP MU1n FPR0 HP1 BN) as BN1.
      pose proof (rih_bufA_keep20o F LA LBL RNG _ m m1 (ac_s1 F) RNG RNG (ac_lo F) (ac_s1 F) _ cc cmax _ _ AOK
                    ltac:(lia) HP MU1n FPR0 HP1 BC) as BC1.
      assert (KF1 : forall a, ac_s1 F <= a < 2^64 -> m1 (Mem.wa a) = m (Mem.wa a)).
      { intros a Ha. apply MU1. rewrite Mem.wa_unsigned by lia. subst W0. cbn [outside]. split; [lia| exact I]. }
      assert (KC1 : forall b0 A cs, In b0 (ac_lb F ++ LA ++ LBL) -> ab3_addr b0 <= A ->
                    A + Z.of_nat (cells_size cs) <= ab3_addr b0 + ab3_size b0 -> rw_cells psegs m A cs ->
                    rw_cells psegs m1 A cs).
      { intros b0 A cs Hb H1 H2 RC0. apply (ShadowKitA.rw_cells_munch psegs W0 m m1 A cs RC0 MU1). intros x Hx.
        pose proof (blkA_range AI _ _ _ F LA LBL m b0 HP Hb) as (_ & _ & BT0). subst W0. cbn [outside].
        unfold ARM_STACK_A in *. split; [lia| exact I]. }
      assert (KB1 : forall b0 A bs, In b0 (ac_lb F ++ LA ++ LBL) -> ab3_addr b0 <= A ->
                    A + Z.of_nat (length bs) <= ab3_addr b0 + ab3_size b0 -> bytes_at psegs m A bs ->
                    bytes_at psegs m1 A bs).
      { intros b0 A bs Hb H1 H2 BY0. eapply bytes_at_transport; [exact BY0| exact MU1|]. apply DW0. left.
        pose proof (blkA_range AI _ _ _ F LA LBL m b0 HP Hb) as (_ & _ & BT0). unfold ARM_STACK_A in *. lia. }
      assert (RPN3 : ret_pc (wz A_tr_20A.A20_RET_N3) = wz A_tr_20A.A20_RET_N3) by (apply bv_eq; vm_compute; reflexivity).
      assert (RPR2 : ret_pc (wz A_tr_20A.A20_RET_R2) = wz A_tr_20A.A20_RET_R2) by (apply bv_eq; vm_compute; reflexivity).
      assert (RPR3 : ret_pc (wz A_tr_20A.A20_RET_R3) = wz A_tr_20A.A20_RET_R3) by (apply bv_eq; vm_compute; reflexivity).
      assert (RPKP : ret_pc (wz A_tr_20A.A20_KEEP) = wz A_tr_20A.A20_KEEP) by (apply bv_eq; vm_compute; reflexivity).
      assert (S1S : ac_s1 F mod 16 = 0) by (clear - A32 ESPn; Z.div_mod_to_equations; lia).
      (* ==== the header note (A_nsiteSo, from S1 - 16, two stack words) ==== *)
      assert (L0 : 1 <= zlength (A20_rihS.rih_note_lineA g) <= 239) by (apply rih_note_line_len20o; lia).
      set (L1 := [A20_rihS.rih_note_lineA g]).
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (NOTEO F RNG d s m1 c LA LBL errv OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zfmts.ZF_done
                 (A20_rihS.rih_note_lineA g)
                 [PL.PA_s (DslBytes.s "hdr"%string); PL.PA_i (gzh_done g); PL.PA_i (gzh_text g); PL.PA_lu (gzh_time g);
                  PL.PA_i (gzh_xflags g); PL.PA_i (gzh_os g); PL.PA_u (gzh_extra_len g); PL.PA_i (gzh_hcrc g)]
                 A_tr_20A.A_FMT115 (ac_s1 F - 16) [wz n32; wz (gzh_hcrc g)]).
        - exact AOK.
        - exact FP.
        - exact MO1.
        - exact SF0.
        - exact SF3.
        - unfold ARM_STACK_A, NOTE_STACK_A in *. lia.
        - unfold zlength. cbn [length Z.of_nat]. lia.
        - exact S116.
        - change (u64s [wz n32; wz (gzh_hcrc g)]) with (cells_bytes [C8 (wz n32); C8 (wz (gzh_hcrc g))]).
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.SysStep.rw_cells_bytes_at. exact C16.
        - vm_compute. reflexivity.
        - cbn [args_staticA arg_staticA app].
          (*      the argument checks need only the header fields' ranges (11-15: one sentence, 4.5 s u here) *)
          clear - RT RTI RX RO RXL RHC RD N32R N32E.
          repeat split;
            first [ apply mod64_mod32_20o
                  | rewrite mod64_mod32_20o, N32E; reflexivity
                  | rewrite mod64_mod32_20o, N32E; symmetry; apply Z.mod_small; lia
                  | rewrite unsigned_lit by lia; reflexivity
                  | lia | vm_compute; reflexivity ].
        - unfold A20_rihS.rih_note_lineA, nl.
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp.A_rihL.zline_done; [unfold zlength; cbn; lia| lia ..].
        - vm_compute. reflexivity.
        - exact L0.
        - apply rih_note_line_bytes20o.
        - lia.
        - exact FC. }
      cbv beta. intros r1 s1 RNG1 ms1 [FPLE1 PO1].
      pose proof (rihM20_step F d c LA LBL errv m RNG (ac_s1 F - 16) A_tr_20A.A20_RET_N3 x8 x18 x19 x20 x21 x23 x24 x25
                    x27 h e n cc emax nmax cmax pad (ib_extra b) (ib_name b) (ib_comm b) [] (A20_rihS.rih_note_lineA g)
                    d s m1 RNG c r1 s1 RNG1 ms1 AOK ltac:(lia) ltac:(lia) ltac:(unfold ARM_STACK_A in *; lia) eq_refl eq_refl
                    RPN3 MO1 FPR0 IH1 C3761 BE1 BN1 BC1
                    PR1 KF1 KC1 KB1 FPLE1 PO1) as M1.
      cbn [app] in M1. fold L1 in M1.
      destruct M1 as (ra2 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR2 & fc2 & m2 & ->
                      & _ & FC2 & D2 & MO2 & FP02 & IH2 & S3762 & BE2 & BN2 & BC2 & PR02 & KF2 & KC2 & KB2).
      destruct r1 as [u1 d1]. cbn [fst snd] in *. subst d1.
      pose proof MO2 as (_ & _ & _ & _ & _ & HP2 & _). fold (LBa F LA LBL) in HP2.
      assert (FPR2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.fpA F RNG1) by (fpAk FP02; exact FP).
      pose proof FPR2 as (FSTK2 & _ & FIMG2 & _).
      assert (R3762 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG1 (ac_s1 F + 376) 8)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| unfold ARM_STACK_A in *; lia| lia]).
      assert (LF1 : Forall (fun l => zlength l <= 239) L1) by (unfold L1; constructor; [lia| constructor]).
      assert (OB2 : d_out_bytes (A20_rihS.vnotes_dA L1 d) + 239 < 2^63).
      { pose proof (vnotes_dA_out_bytes20o L1 d LF1) as X. replace (Z.of_nat (length L1)) with 1 in X by reflexivity. lia. }
      (* ==== a20A_s9: sp back ; the extra buffer: dsl_report(V, "  hdr_extra", 0, e, extra_max) or not ==== *)
      assert (IE2 : rw_cells psegs m2 (A_tr_20A.A_IHDR + 8) [C8 (wz e)])
        by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 1 IH2)).
      assert (IEM2 : rw_cells psegs m2 (A_tr_20A.A_IHDR + 32) [C4 (wz emax)])
        by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 4 IH2)).
      set (LE := L1 ++ A20_rihS.rih_optA (DslBytes.s "  hdr_extra"%string) (ib_extra b)).
      eapply (implMDA_bindD_mid20o RNG1 _ _ (A20_rihS.vnotes_dA L1 d) s1
                (fun r s' RNG' ms' =>
                   rihM20 F d c LA LBL errv m RNG (ac_s1 F) A_tr_20A.A20_RET_R2 (fun _ => True)
                     x8 x18 x19 x20 x21 x23 x24 x25 x27 h e n cc emax nmax cmax pad (ib_extra b) (ib_name b) (ib_comm b) LE
                     r s' RNG' ms'
                   \/ rihM20 F d c LA LBL errv m RNG (ac_s1 F) A_tr_20A.A20_H2 (fun w => w = wz A_tr_20A.A_IHDR)
                        x8 x18 x19 x20 x21 x23 x24 x25 x27 h e n cc emax nmax cmax pad (ib_extra b) (ib_name b) (ib_comm b)
                        LE r s' RNG' ms')).
      { unfold LE. destruct (ib_extra b) as [le|] eqn:EB; try rewrite EB in BE2.
        - pose proof BE2 as (EP & ECAP & ELEN & EF & EBY & ESHZ & E47 & ELO & ER1 & ER2 & EBLK). subst emax.
          assert (ELEN0 : 0 <= zlength le) by (unfold zlength; lia).
          apply A_zallocA.implMDA_prefix.
          rewrite <- RPN3.
          eapply (A_tr_20A.a20A_s9 FR2 fc2 (ac_s1 F) (V_A F) 0 _ RNG1 m2 e (zlength le));
            [ lia | lia | lia | lia | exact S3762 | exact IE2 | exact IEM2 | exact FIMG2 | exact R3762
            | intros X; exfalso; lia | intros _ ].
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
          { eapply (RSITEO F RNG1 (A20_rihS.vnotes_dA L1 d) s1 m2 (A20_rihS.vnotes_vmcA L1 c) LA LBL errv
                     (DslBytes.s "  hdr_extra"%string) le A_tr_20A.A_FMT116 e 0 (ac_s1 F) (wz 0)).
            - exact AOK.
            - exact FPR2.
            - exact MO2.
            - exact SF0.
            - exact SF3.
            - unfold ARM_STACK_A, NOTE_STACK_A in *. lia.
            - lia.
            - exact S1S.
            - vm_compute. reflexivity.
            - unfold zlength. cbn. lia.
            - lia.
            - vm_compute. reflexivity.
            - exact EF.
            - exact EBY.
            - exact ESHZ.
            - lia.
            - exact E47.
            - exact ELO.
            - exact ER1.
            - exact ER2.
            - exact OB2.
            - exact FC2. }
          intros r2 s2 RNG2 ms2 [FPLE2 PO2]. left.
          eapply (rihM20_step F d c LA LBL errv m RNG (ac_s1 F) A_tr_20A.A20_RET_R2 x8 x18 x19 x20 x21 x23 x24 x25 x27
                    h e n cc (zlength le) nmax cmax pad (Some le) (ib_name b) (ib_comm b) L1
                    (report_line (DslBytes.s "  hdr_extra"%string) 0 le) (A20_rihS.vnotes_dA L1 d) s1 m2 RNG1
                    (A20_rihS.vnotes_vmcA L1 c));
            [ exact AOK| lia| lia| unfold ARM_STACK_A in *; lia| reflexivity| reflexivity| exact RPR2
            | exact MO2| exact FP02| exact IH2| exact S3762| exact BE2| exact BN2| exact BC2| exact PR02| exact KF2
            | exact KC2| exact KB2| exact FPLE2| exact PO2].
        - cbn [A20_rihS.rih_bufA] in BE2. subst e.
          apply A_zallocA.implMDA_retD.
          rewrite <- RPN3.
          pose proof (Z.mod_pos_bound emax (2^32) ltac:(lia)) as EMR.
          eapply (A_tr_20A.a20A_s9 FR2 fc2 (ac_s1 F) (V_A F) 0 _ RNG1 m2 0 (emax mod 2^32));
            [ lia | lia | lia | lia | exact S3762 | exact IE2
            | exact (c4_recast20o m2 _ emax (emax mod 2^32) ltac:(rewrite Zmod_mod; reflexivity) IEM2)
            | exact FIMG2 | exact R3762 | intros _ | intros X; exfalso; apply X; reflexivity ].
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbv beta. right.
          cbn [A20_rihS.rih_optA]. rewrite app_nil_r.
          unfold rihM20.
          exists ra2, t0, t1, t2, (wz A_tr_20A.A_IHDR), a1, a2, (wz 0), a4, a5, a6, a7, t3, t4, t5, t6, FR2, fc2, m2.
          split; [reflexivity|]. split; [reflexivity|].
          split; [exact FC2|]. split; [reflexivity|]. split; [exact MO2|]. split; [exact FP02|].
          split; [exact IH2|]. split; [exact S3762|]. split; [reflexivity|]. split; [exact BN2|]. split; [exact BC2|].
          split; [exact PR02|]. split; [exact KF2|]. split; [exact KC2| exact KB2]. }
      intros r3 s3 RNG3 ms3 M3. cbv beta.
      eapply rihM20_joinE; [exact AOK| exact FP| exact ESP| exact M3|]. clear M3 ms3. intros ms3 M3.
      destruct M3 as (ra3 & p0 & p1 & p2 & b0' & b1' & b2' & b3' & b4' & b5' & b6' & b7' & p3 & p4 & p5 & p6 & FR3 & fc3 & m3
                      & -> & EB0 & FC3 & D3 & MO3 & FP03 & IH3 & S3763 & BE3 & BN3 & BC3 & PR03 & KF3 & KC3 & KB3).
      subst b0'.
      destruct r3 as [w3 d3]. cbn [fst snd] in *. subst d3.
      pose proof MO3 as (_ & _ & _ & _ & _ & HP3 & _). fold (LBa F LA LBL) in HP3.
      assert (FPR3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.fpA F RNG3) by (fpAk FP03; exact FP).
      pose proof FPR3 as (FSTK3 & _ & FIMG3 & _).
      assert (R3763 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG3 (ac_s1 F + 376) 8)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK3| unfold ARM_STACK_A in *; lia| lia]).
      destruct (rih_opt_ok20o (DslBytes.s "  hdr_extra"%string) (ib_extra b) ltac:(cbn; lia)) as [OFE OLE].
      assert (LFE : Forall (fun l => zlength l <= 239) LE) by (unfold LE; apply Forall_app; split; [exact LF1| exact OFE]).
      assert (OB3 : d_out_bytes (A20_rihS.vnotes_dA LE d) + 239 < 2^63).
      { assert (LL : (length LE <= 2)%nat) by (unfold LE, L1; rewrite length_app; cbn [length]; lia).
        pose proof (vnotes_dA_out_bytes20o LE d LFE) as X. lia. }
      (* ==== a20A_s10: the name buffer ==== *)
      assert (IN3 : rw_cells psegs m3 (A_tr_20A.A_IHDR + 16) [C8 (wz n)])
        by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 2 IH3)).
      assert (INM3 : rw_cells psegs m3 (A_tr_20A.A_IHDR + 36) [C4 (wz nmax)])
        by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 5 IH3)).
      set (LN := LE ++ A20_rihS.rih_optA (DslBytes.s "  hdr_name"%string) (ib_name b)).
      eapply (implMDA_bindD_mid20o RNG3 _ _ (A20_rihS.vnotes_dA LE d) s3
                (fun r s' RNG' ms' =>
                   rihM20 F d c LA LBL errv m RNG (ac_s1 F) A_tr_20A.A20_RET_R3 (fun _ => True)
                     x8 x18 x19 x20 x21 x23 x24 x25 x27 h e n cc emax nmax cmax pad (ib_extra b) (ib_name b) (ib_comm b) LN
                     r s' RNG' ms'
                   \/ rihM20 F d c LA LBL errv m RNG (ac_s1 F) A_tr_20A.A20_H3 (fun w => w = wz A_tr_20A.A_IHDR)
                        x8 x18 x19 x20 x21 x23 x24 x25 x27 h e n cc emax nmax cmax pad (ib_extra b) (ib_name b) (ib_comm b)
                        LN r s' RNG' ms')).
      { unfold LN. destruct (ib_name b) as [ln|] eqn:EN; try rewrite EN in BN3.
        - pose proof BN3 as (NP & NCAP & NLEN & NF & NBY & NSHZ & N47 & NLO & NR1 & NR2 & NBLK). subst nmax.
          assert (NLEN0 : 0 <= zlength ln) by (unfold zlength; lia).
          apply A_zallocA.implMDA_prefix.
          eapply (A_tr_20A.a20A_s10 FR3 fc3 (ac_s1 F) (V_A F) 0 _ RNG3 m3 n (zlength ln));
            [ lia | lia | lia | lia | exact IN3 | exact INM3 | exact FIMG3 | intros X; exfalso; lia | intros _ ].
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
          { eapply (RSITEO F RNG3 (A20_rihS.vnotes_dA LE d) s3 m3 (A20_rihS.vnotes_vmcA LE c) LA LBL errv
                     (DslBytes.s "  hdr_name"%string) ln A_tr_20A.A_FMT117 n 0 (ac_s1 F) (wz 0)).
            - exact AOK.
            - exact FPR3.
            - exact MO3.
            - exact SF0.
            - exact SF3.
            - unfold ARM_STACK_A, NOTE_STACK_A in *. lia.
            - lia.
            - exact S1S.
            - vm_compute. reflexivity.
            - unfold zlength. cbn. lia.
            - lia.
            - vm_compute. reflexivity.
            - exact NF.
            - exact NBY.
            - exact NSHZ.
            - lia.
            - exact N47.
            - exact NLO.
            - exact NR1.
            - exact NR2.
            - exact OB3.
            - exact FC3. }
          intros r4 s4 RNG4 ms4 [FPLE4 PO4]. left.
          eapply (rihM20_step F d c LA LBL errv m RNG (ac_s1 F) A_tr_20A.A20_RET_R3 x8 x18 x19 x20 x21 x23 x24 x25 x27
                    h e n cc emax (zlength ln) cmax pad (ib_extra b) (Some ln) (ib_comm b) LE
                    (report_line (DslBytes.s "  hdr_name"%string) 0 ln) (A20_rihS.vnotes_dA LE d) s3 m3 RNG3
                    (A20_rihS.vnotes_vmcA LE c));
            [ exact AOK| lia| lia| unfold ARM_STACK_A in *; lia| reflexivity| reflexivity| exact RPR3
            | exact MO3| exact FP03| exact IH3| exact S3763| exact BE3| exact BN3| exact BC3| exact PR03| exact KF3
            | exact KC3| exact KB3| exact FPLE4| exact PO4].
        - cbn [A20_rihS.rih_bufA] in BN3. subst n.
          apply A_zallocA.implMDA_retD.
          pose proof (Z.mod_pos_bound nmax (2^32) ltac:(lia)) as NMR.
          eapply (A_tr_20A.a20A_s10 FR3 fc3 (ac_s1 F) (V_A F) 0 _ RNG3 m3 0 (nmax mod 2^32));
            [ lia | lia | lia | lia | exact IN3
            | exact (c4_recast20o m3 _ nmax (nmax mod 2^32) ltac:(rewrite Zmod_mod; reflexivity) INM3)
            | exact FIMG3 | intros _ | intros X; exfalso; apply X; reflexivity ].
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbv beta. right.
          cbn [A20_rihS.rih_optA]. rewrite app_nil_r.
          unfold rihM20.
          exists ra3, p0, p1, p2, (wz A_tr_20A.A_IHDR), b1', b2', (wz 0), b4', b5', b6', b7', p3, p4, p5, p6, FR3, fc3, m3.
          split; [reflexivity|]. split; [reflexivity|].
          split; [exact FC3|]. split; [reflexivity|]. split; [exact MO3|]. split; [exact FP03|].
          split; [exact IH3|]. split; [exact S3763|]. split; [exact BE3|]. split; [reflexivity|]. split; [exact BC3|].
          split; [exact PR03|]. split; [exact KF3|]. split; [exact KC3| exact KB3]. }
      intros r5 s5 RNG5 ms5 M5. cbv beta.
      eapply rihM20_joinN; [exact AOK| exact FP| exact ESP| exact M5|]. clear M5 ms5. intros ms5 M5.
      destruct M5 as (ra5 & v0 & v1 & v2 & c0' & c1' & c2' & c3' & c4' & c5' & c6' & c7' & v3 & v4 & v5 & v6 & FR5 & fc5 & m5
                      & -> & EC0 & FC5 & D5 & MO5 & FP05 & IH5 & S3765 & BE5 & BN5 & BC5 & PR05 & KF5 & KC5 & KB5).
      subst c0'.
      destruct r5 as [w5 d5]. cbn [fst snd] in *. subst d5.
      pose proof MO5 as (_ & _ & _ & _ & _ & HP5 & _). fold (LBa F LA LBL) in HP5.
      assert (FPR5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.fpA F RNG5) by (fpAk FP05; exact FP).
      pose proof FPR5 as (FSTK5 & _ & FIMG5 & _).
      assert (R3765 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG5 (ac_s1 F + 376) 8)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK5| unfold ARM_STACK_A in *; lia| lia]).
      destruct (rih_opt_ok20o (DslBytes.s "  hdr_name"%string) (ib_name b) ltac:(cbn; lia)) as [OFN OLN].
      assert (LFN : Forall (fun l => zlength l <= 239) LN) by (unfold LN; apply Forall_app; split; [exact LFE| exact OFN]).
      assert (OB5 : d_out_bytes (A20_rihS.vnotes_dA LN d) + 239 < 2^63).
      { assert (LL : (length LN <= 3)%nat) by (unfold LN, LE, L1; rewrite !length_app; cbn [length]; lia).
        pose proof (vnotes_dA_out_bytes20o LN d LFN) as X. lia. }
      (* ==== a20A_s11: the comment buffer, then the end of report_ihdr ==== *)
      assert (IC5 : rw_cells psegs m5 (A_tr_20A.A_IHDR + 24) [C8 (wz cc)])
        by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 3 IH5)).
      assert (ICM5 : rw_cells psegs m5 (A_tr_20A.A_IHDR + 40) [C4 (wz cmax)])
        by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 6 IH5)).
      set (LC := LN ++ A20_rihS.rih_optA (DslBytes.s "  hdr_comm"%string) (ib_comm b)).
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono
        with (Q := rihM20 F d c LA LBL errv m RNG (ac_s1 F) A_tr_20A.A20_KEEP (fun _ => True)
                     x8 x18 x19 x20 x21 x23 x24 x25 x27 h e n cc emax nmax cmax pad (ib_extra b) (ib_name b) (ib_comm b) LC).
      { unfold LC. destruct (ib_comm b) as [lc|] eqn:EC; try rewrite EC in BC5.
        - pose proof BC5 as (CP & CCAP & CLEN & CF & CBY & CSHZ & C47 & CLO & CR1 & CR2 & CBLK). subst cmax.
          assert (CLEN0 : 0 <= zlength lc) by (unfold zlength; lia).
          apply A_zallocA.implMDA_prefix.
          eapply (A_tr_20A.a20A_s11 FR5 fc5 (ac_s1 F) (V_A F) 0 _ RNG5 m5 cc (zlength lc));
            [ lia | lia | lia | lia | exact S3765 | exact IC5 | exact ICM5 | exact FIMG5 | exact R3765
            | intros X; exfalso; lia | intros _ ].
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
          { eapply (RSITEO F RNG5 (A20_rihS.vnotes_dA LN d) s5 m5 (A20_rihS.vnotes_vmcA LN c) LA LBL errv
                     (DslBytes.s "  hdr_comm"%string) lc A_tr_20A.A_FMT118 cc 0 (ac_s1 F) (wz 0)).
            - exact AOK.
            - exact FPR5.
            - exact MO5.
            - exact SF0.
            - exact SF3.
            - unfold ARM_STACK_A, NOTE_STACK_A in *. lia.
            - lia.
            - exact S1S.
            - vm_compute. reflexivity.
            - unfold zlength. cbn. lia.
            - lia.
            - vm_compute. reflexivity.
            - exact CF.
            - exact CBY.
            - exact CSHZ.
            - lia.
            - exact C47.
            - exact CLO.
            - exact CR1.
            - exact CR2.
            - exact OB5.
            - exact FC5. }
          intros r6 s6 RNG6 ms6 [FPLE6 PO6].
          eapply (rihM20_step F d c LA LBL errv m RNG (ac_s1 F) A_tr_20A.A20_KEEP x8 x18 x19 x20 x21 x23 x24 x25 x27
                    h e n cc emax nmax (zlength lc) pad (ib_extra b) (ib_name b) (Some lc) LN
                    (report_line (DslBytes.s "  hdr_comm"%string) 0 lc) (A20_rihS.vnotes_dA LN d) s5 m5 RNG5
                    (A20_rihS.vnotes_vmcA LN c));
            [ exact AOK| lia| lia| unfold ARM_STACK_A in *; lia| reflexivity| reflexivity| exact RPKP
            | exact MO5| exact FP05| exact IH5| exact S3765| exact BE5| exact BN5| exact BC5| exact PR05| exact KF5
            | exact KC5| exact KB5| exact FPLE6| exact PO6].
        - cbn [A20_rihS.rih_bufA] in BC5. subst cc.
          apply A_zallocA.implMDA_retD.
          pose proof (Z.mod_pos_bound cmax (2^32) ltac:(lia)) as CMR.
          eapply (A_tr_20A.a20A_s11 FR5 fc5 (ac_s1 F) (V_A F) 0 _ RNG5 m5 0 (cmax mod 2^32));
            [ lia | lia | lia | lia | exact S3765 | exact IC5
            | exact (c4_recast20o m5 _ cmax (cmax mod 2^32) ltac:(rewrite Zmod_mod; reflexivity) ICM5)
            | exact FIMG5 | exact R3765 | intros _ | intros X; exfalso; apply X; reflexivity ].
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
          cbn [A20_rihS.rih_optA]. rewrite app_nil_r.
          unfold rihM20.
          exists ra5, v0, v1, v2, (wz A_tr_20A.A_IHDR), c1', c2', (wz 0), c4', c5', c6', c7', v3, v4, v5, v6, FR5, fc5, m5.
          split; [reflexivity|]. split; [exact I|].
          split; [exact FC5|]. split; [reflexivity|]. split; [exact MO5|]. split; [exact FP05|].
          split; [exact IH5|]. split; [exact S3765|]. split; [exact BE5|]. split; [exact BN5|]. split; [reflexivity|].
          split; [exact PR05|]. split; [exact KF5|]. split; [exact KC5| exact KB5]. }
      (* ==== the end: the continuation at keep's set-up A20_KEEP ==== *)
      intros r7 s7 RNG7 ms7 M7. cbv beta.
      destruct M7 as (ra7 & z0 & z1 & z2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & z3 & z4 & z5 & z6 & FR7 & fc7 & m7
                      & -> & _ & FC7 & D7 & MO7 & FP07 & IH7 & _ & BE7 & BN7 & BC7 & PR07 & KF7 & KC7 & KB7).
      destruct r7 as [w7 d7]. destruct w7. cbn [fst snd] in *. subst d7.
      assert (EL : A20_rihS.rih_linesA (d_t d) = LC).
      { unfold A20_rihS.rih_linesA. rewrite IZ. cbv zeta. fold g b. unfold LC, LN, LE, L1. rewrite <- !app_assoc.
        reflexivity. }
      rewrite <- EL in MO7 |- *.
      eapply KK; [exact FP07| exact FC7| exact MO7| exact PR07| exact KF7| exact KC7| exact KB7].
  Qed.
End RihA20.
