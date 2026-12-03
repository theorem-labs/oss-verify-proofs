(*                      (row AU_A20,              ;                   ): the row-local lemma file of arm 20's INLINED
   report_ihdr on the AU image (     the AU home of its statement; no AU A20_rihT). Statement rih20A_stmt: the ASan
   D17b/DUA/Tr2/Sp/A20_rihT.rih20o_stmt form at the AU walk (Pf/AU_A20_walk2 ed.2: au20_h0 / au20_h1 / au20_x1 / au20_xr /
   au20_xb) and the AU frame (way B: s1 = sp = ac_sp F; &ihdr in slot 336, SHB in slot 392, s9 := slot 152). Proof after
            's ASan A20_rihA (rihM20 between the calls, the joins by explicit continuations), over Sp/A20_rihS's
   definitions and             's cells (placed, l0bx). What differs from the ASan text:
   - the ASan A_noteKeepA (FrameShA.frame_hb_a / frame_geo_a, no AU module) is replaced by HEAPFK (a live heap block apart
     from the fake region; AsanLawsAIH.heapfkI closes it at the instance) and the heap layout: note_outside_heap20A;
     a buffer's shadow and footprint after a call are re-derived from the heap (A_ksiteA.blk_factsK, AI_block), only its
     bytes are carried;
   - the opened sites are the AU A_nsiteSo / A_rsiteSo; the two stack words of the header note by A8_lemA.minvo_close_nbA.
   Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState SysStep InitMem CellBridge Cells Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit FrameOccA CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A_rihL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_nsiteSo A_rsiteSo A8_lemA A_zallocA A_hsiteA A_ksiteA
  A20_rihS A20_rihcA ASpPres ShadowKitA AFpZoneA ArmKit25A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A20_walk1 AU_A20_walk2 AU_A16_proof AU_A26_frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA.
Local Notation wz z := (Z_to_bv 64 z).
Module PL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.

(* ------------------------------------------------------------------ *)
(** ** small facts (the ASan A20_rihA's, over A20_rihS)                 *)
(* ------------------------------------------------------------------ *)
Lemma vnotes_dA_snoc20A : forall ls l (d : DS),
  A20_rihS.vnotes_dA (ls ++ [l]) d = note_siteA_r2.vnote_dA true l (A20_rihS.vnotes_dA ls d).
Proof. intros. unfold A20_rihS.vnotes_dA. rewrite fold_left_app. reflexivity. Qed.
Lemma vnotes_vmcA_snoc20A : forall ls l c,
  A20_rihS.vnotes_vmcA (ls ++ [l]) c
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_vmc 1 (A20_rihS.vnotes_vmcA ls c) l
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_emitted (A20_rihS.vnotes_vmcA ls c) (zlength l)).
Proof. intros. unfold A20_rihS.vnotes_vmcA. rewrite fold_left_app. reflexivity. Qed.
Lemma vnote_dA_out_bytes20A : forall l (d : DS), d_out_bytes (note_siteA_r2.vnote_dA true l d) = d_out_bytes d + zlength l.
Proof.
  intros l d. unfold note_siteA_r2.vnote_dA. destruct (d_terse d); [reflexivity|].
  destruct (262144 <? _); reflexivity.
Qed.
Lemma vnotes_dA_out_bytes20A : forall ls (d : DS), Forall (fun l => zlength l <= 239) ls ->
  d_out_bytes (A20_rihS.vnotes_dA ls d) <= d_out_bytes d + 239 * Z.of_nat (length ls).
Proof.
  induction ls as [|l ls IH]; intros d HF; [cbn; lia|]. inversion HF as [|? ? H1 H2]; subst.
  unfold A20_rihS.vnotes_dA in *. cbn [fold_left length]. pose proof (IH (note_siteA_r2.vnote_dA true l d) H2) as X.
  rewrite vnote_dA_out_bytes20A in X. lia.
Qed.

(** the lines printed so far, as the arm's line count (ArmKit25A.mf: one per line) *)
Lemma mf_vnotes20A : forall ls (d : DS), Forall (fun l => zlength l <= 239) ls -> d_pc d <= d_fe d ->
  ArmKit25A.mf (Z.of_nat (length ls)) d (A20_rihS.vnotes_dA ls d).
Proof.
  induction ls as [|l ls IH]; intros d HF PC.
  - cbn. apply ArmKit25A.mf_refl; [lia| exact PC].
  - inversion HF as [|? ? H1 H2]; subst. unfold A20_rihS.vnotes_dA in *. cbn [fold_left length].
    assert (M1 : ArmKit25A.mf 1 d (note_siteA_r2.vnote_dA true l d)).
    { change (note_siteA_r2.vnote_dA true l d) with (ArmKit25A.vnote_d true l d).
      apply ArmKit25A.vnote_d_mf; assumption. }
    pose proof (ArmKit25A.mf_pcfe _ _ _ M1) as PC1.
    replace (Z.of_nat (S (length ls))) with (1 + Z.of_nat (length ls)) by lia.
    eapply ArmKit25A.mf_trans; [exact M1| exact (IH _ H2 PC1)| lia| lia].
Qed.

(** the lines keep the handle table, V's handle record and dinv (the ASan A20_topTA.vnotes_dA_keep20o /
    vnotes_vmcA_h20o / vnotes_dinv20o) *)
Lemma vnotes_dA_dh20A : forall ls (d : DS), d_h (A20_rihS.vnotes_dA ls d) = d_h d.
Proof.
  induction ls as [|l ls IH]; intros d; [reflexivity|]. unfold A20_rihS.vnotes_dA in *. cbn [fold_left]. rewrite IH.
  unfold note_siteA_r2.vnote_dA. destruct (d_terse d); [reflexivity|]. destruct (262144 <? _); reflexivity.
Qed.
Lemma vnotes_vmcA_h20A : forall ls c, mv_h (A20_rihS.vnotes_vmcA ls c) = mv_h c.
Proof.
  induction ls as [|l ls IH]; intros c; [reflexivity|]. unfold A20_rihS.vnotes_vmcA in *. cbn [fold_left]. rewrite IH.
  reflexivity.
Qed.
Lemma vnotes_dinv20A : forall ls (d : DS), Forall (fun l => zlength l <= 239) ls ->
  d_out_bytes d + 239 * Z.of_nat (length ls) < 2^63 -> dinv d -> dinv (A20_rihS.vnotes_dA ls d).
Proof.
  induction ls as [|l ls IH]; intros d HF OB DI; [exact DI|]. inversion HF as [|? ? H1 H2]; subst.
  unfold A20_rihS.vnotes_dA in *. cbn [fold_left]. cbn [length] in OB. rewrite Nat2Z.inj_succ in OB.
  apply IH; [exact H2| |].
  - rewrite vnote_dA_out_bytes20A. lia.
  - change (note_siteA_r2.vnote_dA true l d) with (ArmKit25A.vnote_d true l d).
    apply (ArmKit25A.vnote_d_dinv true l d H1); [lia| exact DI].
Qed.

(** the header line *)
Lemma rih_note_line_len20A : forall g, 0 <= gzh_time g < 2^64 -> 0 <= gzh_extra_len g < 2^32 ->
  1 <= zlength (A20_rihS.rih_note_lineA g) <= 239.
Proof.
  intros g T X. unfold A20_rihS.rih_note_lineA, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (AU_A16_proof.udecZ_lengthSD (gzh_time g)) as L1. pose proof (AU_A16_proof.udecZ_lengthSD (gzh_extra_len g)) as L2.
  pose proof (AU_A16_proof.sdecZ_lengthSD (gzh_done g)) as L3. pose proof (AU_A16_proof.sdecZ_lengthSD (gzh_text g)) as L4.
  pose proof (AU_A16_proof.sdecZ_lengthSD (gzh_xflags g)) as L5. pose proof (AU_A16_proof.sdecZ_lengthSD (gzh_os g)) as L6.
  pose proof (AU_A16_proof.sdecZ_lengthSD (gzh_hcrc g)) as L7.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5, L6, L7.
  generalize dependent (udecZ (gzh_time g)). generalize dependent (udecZ (gzh_extra_len g)).
  generalize dependent (sdecZ (gzh_done g)). generalize dependent (sdecZ (gzh_text g)).
  generalize dependent (sdecZ (gzh_xflags g)). generalize dependent (sdecZ (gzh_os g)).
  generalize dependent (sdecZ (gzh_hcrc g)). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add String.length]. lia.
Qed.
Lemma rih_note_line_bytes20A : forall g, Forall (fun ch => 0 <= ch < 256) (A20_rihS.rih_note_lineA g).
Proof.
  intros. unfold A20_rihS.rih_note_lineA, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.

(** the vararg slots: a word's low 32 bits *)
Lemma mod64_mod32_20A : forall x, bv_unsigned (Z_to_bv 64 x) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite MState.unsigned_lit_wrap. apply AU_A16_proof.mod64_mod32SD. Qed.

(** a 4-byte cell holds a value mod 2^32 *)
Lemma c4_recast20A : forall m a x y, x mod 2^32 = y mod 2^32 ->
  rw_cells psegs m a [C4 (wz x)] -> rw_cells psegs m a [C4 (wz y)].
Proof.
  intros m a x y E H. eapply InitMem.rw_cells_recast; [exact H| cbn; tauto| | reflexivity].
  cbn [cells_bytes cbytes]. rewrite !CellBridge.le4_Z_to_bv.
  rewrite <- (Mem.Z_to_le_bytes_mod 4 y 32) by lia. rewrite <- (Mem.Z_to_le_bytes_mod 4 x 32) by lia.
  rewrite E. reflexivity.
Qed.

(** an optional report line *)
Lemma rih_opt_ok20A : forall w o, (length w <= 64)%nat ->
  Forall (fun l => zlength l <= 239) (A20_rihS.rih_optA w o) /\ (length (A20_rihS.rih_optA w o) <= 1)%nat.
Proof.
  intros w [l|] Hw; cbn [A20_rihS.rih_optA length]; [| split; [constructor| lia]].
  split; [| lia]. constructor; [| constructor]. exact (proj2 (AU_A16_proof.report_line_lenSD w 0 l Hw)).
Qed.

(** the signed reading of a 32-bit value *)
Definition sgn32_20A (x : Z) : Z := if x <? 2^31 then x else x - 2^32.
Lemma sgn32_20A_facts : forall x, 0 <= x < 2^32 ->
  -2^31 <= sgn32_20A x < 2^31 /\ sgn32_20A x mod 2^32 = x.
Proof.
  intros x H. unfold sgn32_20A. destruct (Z.ltb_spec x (2^31)).
  - split; [lia|]. apply Z.mod_small. lia.
  - split; [lia|]. replace (x - 2^32) with (x + (-1) * 2^32) by lia. rewrite Z_mod_plus_full. apply Z.mod_small. lia.
Qed.

(** one granule of a zero-shadow run *)
Lemma shz0_gran20R : forall m P len k, shz0 psegs m P len -> P mod 8 = 0 -> 0 <= P -> P + len <= 2 ^ 60 ->
  0 <= k -> 8 * k + 8 <= len -> u8ro psegs m (Z.shiftr (P + 8 * k) 3 + SHB) [Z_to_bv 8 0].
Proof.
  intros m P len k SZ P8 P0 PT K0 KL.
  pose proof (ShadowKitA.shz0_sub psegs m P len (P + 8 * k) 8 P0 ltac:(lia) ltac:(lia) ltac:(lia) PT SZ) as S1.
  unfold shz0 in S1.
  assert (N1 : nshz (P + 8 * k) 8 = 1%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    replace ((P + 8 * k + 8 - 1) / 8) with ((P + 8 * k) / 8) by (clear - P8 P0 K0; Z.div_mod_to_equations; lia).
    replace ((P + 8 * k) / 8 - (P + 8 * k) / 8 + 1) with 1 by lia. reflexivity. }
  rewrite N1 in S1. exact S1.
Qed.

(** dsl.c's ihdr record's cells, one by one *)
Lemma ihdr_cells20A : forall (m : mem) A h e n c emax nmax cmax pad,
  rw_cells psegs m A [C8 (wz h); C8 (wz e); C8 (wz n); C8 (wz c); C4 (wz emax); C4 (wz nmax); C4 (wz cmax); CB 4 pad] ->
  rw_cells psegs m A [C8 (wz h)] /\ rw_cells psegs m (A + 8) [C8 (wz e)] /\ rw_cells psegs m (A + 16) [C8 (wz n)]
  /\ rw_cells psegs m (A + 24) [C8 (wz c)] /\ rw_cells psegs m (A + 32) [C4 (wz emax)]
  /\ rw_cells psegs m (A + 36) [C4 (wz nmax)] /\ rw_cells psegs m (A + 40) [C4 (wz cmax)].
Proof.
  intros m A h e n c emax nmax cmax pad H.
  assert (R : forall pre mid post k, Z.of_nat (cells_size pre) = k -> pre ++ mid ++ post
             = [C8 (wz h); C8 (wz e); C8 (wz n); C8 (wz c); C4 (wz emax); C4 (wz nmax); C4 (wz cmax); CB 4 pad] ->
             rw_cells psegs m (A + k) mid).
  { intros pre mid post k Ek E. eapply AU_A26_frame.rw_cells_mid; [exact Ek|]. rewrite E. exact H. }
  split; [pose proof (R [] [C8 (wz h)] _ 0 eq_refl eq_refl) as X0; rewrite Z.add_0_r in X0; exact X0|].
  split; [exact (R [C8 (wz h)] [C8 (wz e)] _ 8 eq_refl eq_refl)|].
  split; [exact (R [C8 (wz h); C8 (wz e)] [C8 (wz n)] _ 16 eq_refl eq_refl)|].
  split; [exact (R [C8 (wz h); C8 (wz e); C8 (wz n)] [C8 (wz c)] _ 24 eq_refl eq_refl)|].
  split; [exact (R [C8 (wz h); C8 (wz e); C8 (wz n); C8 (wz c)] [C4 (wz emax)] _ 32 eq_refl eq_refl)|].
  split; [exact (R [C8 (wz h); C8 (wz e); C8 (wz n); C8 (wz c); C4 (wz emax)] [C4 (wz nmax)] _ 36 eq_refl eq_refl)|].
  exact (R [C8 (wz h); C8 (wz e); C8 (wz n); C8 (wz c); C4 (wz emax); C4 (wz nmax)] [C4 (wz cmax)] _ 40 eq_refl eq_refl).
Qed.

(** cells at or above [S] survive a step that keeps every byte at or above [S] *)
Lemma keep_cells20A : forall (m m' : mem) S A cs, 0 <= S -> S <= A ->
  (forall a, S <= a < 2^64 -> m' (Mem.wa a) = m (Mem.wa a)) ->
  rw_cells psegs m A cs -> rw_cells psegs m' A cs.
Proof.
  intros m m' S A cs S0 SA K RC. apply (ShadowKitA.rw_cells_munch psegs [(0, S)] m m' A cs RC).
  - intros x Hx. cbn [outside] in Hx. destruct Hx as [Hx _].
    pose proof (bv_unsigned_in_range _ x) as R. unfold bv_modulus in R. change (2 ^ Z.of_N 64) with (2^64) in R.
    rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Nodes.wa_unsigned_id x). apply K. lia.
  - intros x Hx. cbn [outside]. split; [lia| exact I].
Qed.

Section RihA20.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  (** A8_lemA's Section A8LA laws (minvo_close_nbA), word for word *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
    d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  (** the opened note site (stack words), the opened report site *)
  Hypothesis NOTEO : A_nsiteSo.note_siteAo_stmt librep hp AI glob_shzA.
  Hypothesis RSITEO : A_rsiteSo.report_siteAo_stmt librep hp AI glob_shzA.
  (** a live heap block lies apart from the fake region (the row's HEAPFK) *)
  Hypothesis HEAPFK : forall L RNG st LB m p A n, AHEAPa L RNG st LB m ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n) LB ->
    A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L
    \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ <= A.

  #[local] Abbreviation MINVO := (MemInvAo librep hp AI glob_shzA).

  (** THE STATEMENT: from note_msg's return (target_run+0x16d8) at sp = s1 = ac_sp F to keep's set-up (+0x1850) *)
  Definition rih20A_stmt : Prop :=
    forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (LA LBL : list ablk3) (errv : word)
           (B : Type) (k : unit -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj B)
           (Q : B * DS -> PStateA -> footprint -> machine_state -> Prop) (p8 : Z)
           (y1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG -> MINVO F RNG d s m c LA LBL errv ->
      ac_sp F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 0 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 3 ->
      rw_cells psegs m (ac_sp F + 336) [C8 (wz AddrAU.d_ihdr)] ->
      rw_cells psegs m (ac_sp F + 152) [C8 (wz p8)] ->
      rw_cells psegs m (ac_sp F + 392) [C8 (wz SHB)] ->
      A20_rihS.rih_cellsA m RNG LA (ac_lo F) (ac_sp F) (d_t d) ->
      d_out_bytes d + 4 * 239 < 2^63 -> d_pc d <= d_fe d -> dinv d -> frm0 fc ->
      (forall (s' : PStateA) (RNG' : footprint) (m' : mem) (FR' : bvmap 5 word) (fc' : bv 32)
              (y1' x5' x6' x7' x10' x11' x12' x13' x14' x15' x16' x17' x28' x29' x30' x31' : word),
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' -> frm0 fc' ->
         MINVO F RNG' (A20_rihS.vnotes_dA (A20_rihS.rih_linesA (d_t d)) d) s' m'
           (A20_rihS.vnotes_vmcA (A20_rihS.rih_linesA (d_t d)) c) LA LBL errv ->
         presFA AI F (winVA F) m m' ->
         (forall a, ac_sp F <= a < 2^64 -> m' (Mem.wa a) = m (Mem.wa a)) ->
         (forall b A cs, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= A ->
            A + Z.of_nat (cells_size cs) <= ab3_addr b + ab3_size b ->
            rw_cells psegs m A cs -> rw_cells psegs m' A cs) ->
         (forall b A bs, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= A ->
            A + Z.of_nat (length bs) <= ab3_addr b + ab3_size b ->
            bytes_at psegs m A bs -> bytes_at psegs m' A bs) ->
         ArmKit25A.mf 4 d (A20_rihS.vnotes_dA (A20_rihS.rih_linesA (d_t d)) d) ->
         dinv (A20_rihS.vnotes_dA (A20_rihS.rih_linesA (d_t d)) d) ->
         implMDA RNG' (k tt (A20_rihS.vnotes_dA (A20_rihS.rih_linesA (d_t d)) d)) s' Q
           (MS (mkR y1' (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5' x6' x7' x8 (wz (ac_sp F))
                    x10' x11' x12' x13' x14' x15' x16' x17'
                    x18 x19 x20 x21 x22 x23 (wz 1) (wz p8) (wz (V_A F)) x27 x28' x29' x30' x31')
               FR' (wz AU_A20_walk2.AU20_KEEP) fc' None m' (seg_rom psegs))) ->
      implMDA RNG (bindD (ZArmsGen.report_ihdr (ptr:=aptrA) psa_so set_so_psa (DslBytes.s "hdr"%string)) k d) s Q
        (MS (mkR y1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 (wz (ac_sp F)) x10 x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
            FR (ret_pc (wz AU_A20_walk2.AU20_RET_NM)) fc None m (seg_rom psegs)).

  (** a live heap block's bytes are off every window of a note (the ASan A_noteKeepA.note_outside_heapA, by HEAPFK and the
      layout: the stack and its shadow above ATOP / in the shadow band, the fake region and V's frame apart, the stdout file
      and buffer in the image) *)
  Lemma note_outside_heap20A : forall F LA LBL RNG st m sp (b : ablk3) x,
    actx_siteA F -> sp <= ac_sp F -> AHEAPa (ac_L F) RNG st (LBa F LA LBL) m -> In b (ac_lb F ++ LA ++ LBL) ->
    ab3_addr b <= x < ab3_addr b + ab3_size b -> outside (note_siteA_r2.noteWA F sp) x.
  Proof.
    intros F LA LBL RNG st m sp [[p A] n] x AOK SPS HP Hb Hx.
    pose proof (HEAPFK _ _ _ _ _ p A n HP (In_LBa_l _ _ _ _ Hb)) as HFK.
    pose proof (blkA_range AI _ _ _ F LA LBL m _ HP Hb) as (BK & _ & BT).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & _ & _ & _ & _ & FKL1 & FKL2).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _ & _ & _ & VIM & _).
    destruct VFK as (cf & INF & VSZ).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_zone AI _ _ _ _ _ HP) as (_ & ZF).
    pose proof (ZF cf (ac_fr F) _ (In_LBa_fk _ _ _ _ INF)) as (ZF1 & ZF2 & _).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    unfold ab3_addr, ab3_size in Hx, BK, BT. cbn [fst snd] in Hx, BK, BT.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
    unfold note_siteA_r2.noteWA. cbn [outside].
    clear - Hx HFK BK BT FKL1 FKL2 ZF1 ZF2 VSZ ALO ALS AAB AB47 SPS AR VIM.
    unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ, V_A, A_V_OFF, A_V_SIZE,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, ARM_STACK_A in *.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    Z.div_mod_to_equations. repeat split; try exact I; lia.
  Qed.

  (** A_hsiteA.blk_rng_subA at any length, 0 included (the ASan A20_rihA.blk_rng_sub20o) *)
  Lemma blk_rng_sub20A : forall L RNG st LB m p A n P len,
    AHEAPa L RNG st LB m -> In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n) LB ->
    A <= P -> P + len <= A + n -> 0 <= len ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG P len
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of P) (Z.of_nat (nshz P len)).
  Proof.
    intros L RNG st LB m p A n P len HPa IN L1 L2 L0.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HPa IN)
      as (NB & (ABK & N0 & ATP & A16) & R1 & R2 & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ABK.
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact R1| lia| lia]|].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact R2| |].
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF,
        shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      assert (A / 8 <= P / 8) by (apply Z.div_le_mono; lia). lia.
    - unfold nshz, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, shadow_of, SHB.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
  Qed.

  (** the header's 14 shadow bytes (the walk's window), from the heap's zone around its block *)
  Lemma hd_shad14_20A : forall L RNG st LB m p A n hd,
    AHEAPa L RNG st LB m -> In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n) LB ->
    A <= hd -> hd + 80 <= A + n -> hd mod 8 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (Z.shiftr hd 3 + SHB) 14.
  Proof.
    intros L RNG st LB m p A n hd HPa IN L1 L2 H8.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HPa IN)
      as (NB & (ABK & N0 & ATP & A16) & _ & _ & _ & _ & _ & (RLO & RHI & RL4 & RH4 & RL64 & RH64 & RZ & _)).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RZ| |];
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, SHB in *;
      rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
  Qed.

  (** a buffer the driver sees, across a call that keeps the heap's bytes: its bytes carried, its shadow and footprint
      re-derived from the heap at the new state (the ASan A20_rihA.rih_bufA_keep20o without FrameShA) *)
  Lemma rih_bufA_keep20A : forall F LA LBL RA st m m' RNG RNG' lo sp o p cap st',
    (forall b A bs, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= A ->
       A + Z.of_nat (length bs) <= ab3_addr b + ab3_size b -> bytes_at psegs m A bs -> bytes_at psegs m' A bs) ->
    AHEAPa (ac_L F) RA st (LBa F LA LBL) m ->
    AHEAPa (ac_L F) RNG' st' (LBa F LA LBL) m' ->
    A20_rihS.rih_bufA m RNG LA lo sp o p cap -> A20_rihS.rih_bufA m' RNG' LA lo sp o p cap.
  Proof.
    intros F LA LBL RA st m m' RNG RNG' lo sp o p cap st' KB HP HP' BU.
    destruct o as [l|]; [|exact BU]. cbn [A20_rihS.rih_bufA] in BU |- *.
    destruct BU as (P0 & CAP & LL & FB & U & SZ & P47 & PLO & R1 & R2 & (b & Hb & B1 & B2)).
    assert (INb : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
    destruct b as [[pb Ab] nb]. unfold ab3_addr, ab3_size in B1, B2. cbn [fst snd] in B1, B2.
    assert (INB' : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb) Ab nb) (LBa F LA LBL))
      by exact (In_LBa_l _ _ _ _ INb).
    assert (ZL : 0 <= zlength l) by (unfold zlength; lia).
    destruct (blk_rng_sub20A _ _ _ _ _ pb Ab nb p (zlength l) HP' INB' ltac:(lia) ltac:(lia) ZL) as (RB1 & RB2).
    assert (LB : Z.of_nat (length (to_bytes l)) = zlength l) by (unfold to_bytes, zlength; rewrite length_map; reflexivity).
    split; [exact P0|]. split; [exact CAP|]. split; [exact LL|]. split; [exact FB|].
    split. { unfold u8ro in *. apply (KB (pb, Ab, nb) p (to_bytes l) INb); [unfold ab3_addr; cbn; lia| | exact U].
             unfold ab3_addr, ab3_size. cbn [fst snd]. rewrite LB. lia. }
    split. { intros NZ. exact (proj1 (A_ksiteA.blk_factsK AI _ _ _ _ m' pb Ab nb p (zlength l) HP' INB' ltac:(lia) ltac:(lia) NZ)). }
    split; [exact P47|]. split; [exact PLO|].
    split; [exact RB1|]. split; [exact RB2|].
    exists (pb, Ab, nb). split; [exact Hb|]. unfold ab3_addr, ab3_size. cbn [fst snd]. lia.
  Qed.

  (** a ZMD bind through an intermediate postcondition *)
  Lemma implMDA_bindD_mid20A : forall {A B} RNG (mm : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj A)
      (f : A -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj B) (d : DS) s Q1 Q ms,
    implMDA RNG (mm d) s Q1 ms ->
    (forall r s' RNG' ms', Q1 r s' RNG' ms' -> implMDA RNG' (f (fst r) (snd r)) s' Q ms') ->
    implMDA RNG (bindD mm f d) s Q ms.
  Proof.
    intros A B RNG mm f d s Q1 Q ms H1 H2. apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono; [exact H1|]. exact H2.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** between the inlined report_ihdr's calls                         *)
  (* ------------------------------------------------------------------ *)
  (** at [pc] with sp = [spr] (s1 = ac_sp F, s8 = 1, s9 = p8, s10 = V, the callee-saved kept; a0 as [A0] says), [ls]
      printed so far, the record, the slot 336 (= &ihdr) and the three buffers in place, and what changed from [m0] *)
  Definition rihM20A (F : actxA) (d0 : DS) (c0 : vmc) (LA LBL : list ablk3) (errv : word) (m0 : mem) (RNG0 : footprint)
      (spr pc : Z) (A0 : word -> Prop) (p8 : Z) (x8 x18 x19 x20 x21 x22 x23 x27 : word)
      (h e n cc emax nmax cmax : Z) (pad : list byte) (oe on oc : option (list Z)) (ls : list (list Z))
      : unit * DS -> PStateA -> footprint -> machine_state -> Prop :=
    fun r s' RNG' ms' =>
      exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
        ms' = MS (mkR ra (wz spr) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 (wz (ac_sp F)) a0 a1 a2 a3 a4 a5 a6 a7
                      x18 x19 x20 x21 x22 x23 (wz 1) (wz p8) (wz (V_A F)) x27 t3 t4 t5 t6)
                 FR' (wz pc) fc' None m' (seg_rom psegs)
        /\ A0 a0
        /\ frm0 fc' /\ snd r = A20_rihS.vnotes_dA ls d0
        /\ MINVO F RNG' (snd r) s' m' (A20_rihS.vnotes_vmcA ls c0) LA LBL errv
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG'
        /\ rw_cells psegs m' AddrAU.d_ihdr [C8 (wz h); C8 (wz e); C8 (wz n); C8 (wz cc); C4 (wz emax); C4 (wz nmax);
                                            C4 (wz cmax); CB 4 pad]
        /\ rw_cells psegs m' (ac_sp F + 336) [C8 (wz AddrAU.d_ihdr)]
        /\ A20_rihS.rih_bufA m' RNG' LA (ac_lo F) (ac_sp F) oe e emax
        /\ A20_rihS.rih_bufA m' RNG' LA (ac_lo F) (ac_sp F) on n nmax
        /\ A20_rihS.rih_bufA m' RNG' LA (ac_lo F) (ac_sp F) oc cc cmax
        /\ presFA AI F (winVA F) m0 m'
        /\ (forall a, ac_sp F <= a < 2^64 -> m' (Mem.wa a) = m0 (Mem.wa a))
        /\ (forall b A cs, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= A ->
              A + Z.of_nat (cells_size cs) <= ab3_addr b + ab3_size b -> rw_cells psegs m0 A cs -> rw_cells psegs m' A cs)
        /\ (forall b A bs, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= A ->
              A + Z.of_nat (length bs) <= ab3_addr b + ab3_size b -> bytes_at psegs m0 A bs -> bytes_at psegs m' A bs).

  (** dsl.c's ihdr record lies in the image, off every window of a note (the ASan A20_rihA.ihdr_keep20o) *)
  Lemma ihdr_keep20A : forall F sp' (m m' : mem) cs,
    actx_siteA F -> sp' <= ac_sp F -> Z.of_nat (cells_size cs) = 48 ->
    munch (note_siteA_r2.noteWA F sp') m m' -> wmono psegs m m' ->
    rw_cells psegs m AddrAU.d_ihdr cs -> rw_cells psegs m' AddrAU.d_ihdr cs.
  Proof.
    intros F sp' m m' cs AOK SPS CS MU WM RC.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RVA & VIM & VAB & _).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKR.
    eapply rw_cells_transport; [exact RC| exact MU| exact WM|]. rewrite CS.
    unfold note_siteA_r2.noteWA. cbn [disjoint_from]. rewrite !shadow_of_div.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ, V_A, A_V_OFF, A_V_SIZE, SHB, ARM_STACK_A in *.
    clear - ALO ALS AAB AB47 AR FKR VIM SPS. Z.div_mod_to_equations. repeat split; lia.
  Qed.

  (** walk2's frame context at the call sp ac_sp F (sc_out's word, any positive DO) *)
  Lemma ctx2_20A : forall F RNG, actx_siteA F -> fpA F RNG ->
    ac_sp F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) ->
    AU_A20_walk2.au20_ctx2 RNG (ac_sp F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE 1.
  Proof.
    intros F RNG AOK FP STOP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof FP as (FSTK & FSTKS & FIMG & _).
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.sc_bases as (_ & SCB2 & _).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    unfold AU_A20_walk2.au20_ctx2. unfold ARM_STACK_A in *.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
           | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG| lia| lia]].
  Qed.

  (** a note or a report from sp = [spc] (at or below sp), returning to [pc], lands in [rihM20A] *)
  Lemma rihM20A_step : forall F (d0 : DS) c0 LA LBL errv (m0 : mem) RNG0 spc pc p8
      (x8 x18 x19 x20 x21 x22 x23 x27 : word) h e n cc emax nmax cmax pad oe on oc ls l
      (d1 : DS) s1 (m1 : mem) RNG1 c1 r s2 RNG2 ms2,
    actx_siteA F -> spc <= ac_sp F -> 0 <= spc ->
    d1 = A20_rihS.vnotes_dA ls d0 -> c1 = A20_rihS.vnotes_vmcA ls c0 -> ret_pc (wz pc) = wz pc ->
    MINVO F RNG1 d1 s1 m1 c1 LA LBL errv -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG1 ->
    rw_cells psegs m1 AddrAU.d_ihdr [C8 (wz h); C8 (wz e); C8 (wz n); C8 (wz cc); C4 (wz emax); C4 (wz nmax);
                                     C4 (wz cmax); CB 4 pad] ->
    rw_cells psegs m1 (ac_sp F + 336) [C8 (wz AddrAU.d_ihdr)] ->
    A20_rihS.rih_bufA m1 RNG1 LA (ac_lo F) (ac_sp F) oe e emax ->
    A20_rihS.rih_bufA m1 RNG1 LA (ac_lo F) (ac_sp F) on n nmax ->
    A20_rihS.rih_bufA m1 RNG1 LA (ac_lo F) (ac_sp F) oc cc cmax ->
    presFA AI F (winVA F) m0 m1 ->
    (forall a, ac_sp F <= a < 2^64 -> m1 (Mem.wa a) = m0 (Mem.wa a)) ->
    (forall b A cs, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= A ->
       A + Z.of_nat (cells_size cs) <= ab3_addr b + ab3_size b -> rw_cells psegs m0 A cs -> rw_cells psegs m1 A cs) ->
    (forall b A bs, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= A ->
       A + Z.of_nat (length bs) <= ab3_addr b + ab3_size b -> bytes_at psegs m0 A bs -> bytes_at psegs m1 A bs) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG1 RNG2 ->
    A_nsiteSo.note_postAo librep hp AI glob_shzA F d1 c1 l LA LBL errv m1 spc (wz pc) x8 (wz (ac_sp F))
      x18 x19 x20 x21 x22 x23 (wz 1) (wz p8) (wz (V_A F)) x27 r s2 RNG2 ms2 ->
    rihM20A F d0 c0 LA LBL errv m0 RNG0 spc pc (fun _ => True) p8 x8 x18 x19 x20 x21 x22 x23 x27
      h e n cc emax nmax cmax pad oe on oc (ls ++ [l]) r s2 RNG2 ms2.
  Proof.
    intros F d0 c0 LA LBL errv m0 RNG0 spc pc p8 x8 x18 x19 x20 x21 x22 x23 x27 h e n cc emax nmax cmax pad
      oe on oc ls l d1 s1 m1 RNG1 c1 r s2 RNG2 ms2 AOK SPL SP0 -> -> RPC MO1 FP01 IH1 S3361 BE1 BN1 BC1 PR01 KF01
      KC01 KB01 FP12 PO.
    pose proof MO1 as (_ & _ & _ & _ & _ & HP1 & _). fold (LBa F LA LBL) in HP1.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m2 & -> & FRM2
                    & D2 & MO2 & PR12 & MU12 & WM12 & K12).
    pose proof MO2 as (_ & _ & _ & _ & _ & HP2 & _). fold (LBa F LA LBL) in HP2.
    assert (KB12 : forall b A bs, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= A ->
                   A + Z.of_nat (length bs) <= ab3_addr b + ab3_size b -> bytes_at psegs m1 A bs -> bytes_at psegs m2 A bs).
    { intros b0 A bs Hb H1 H2 BY. eapply ShadowKitA.bytes_at_munch; [exact BY| exact MU12|]. intros i Hi.
      apply (note_outside_heap20A F LA LBL RNG1 _ m1 spc b0 _ AOK SPL HP1 Hb). lia. }
    exists (wz pc), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m2.
    split; [rewrite RPC; reflexivity|]. split; [exact I|]. split; [exact FRM2|].
    rewrite vnotes_dA_snoc20A, vnotes_vmcA_snoc20A. split; [exact D2|]. split; [exact MO2|].
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FP01 FP12)|].
    split; [eapply (ihdr_keep20A F spc); [exact AOK| exact SPL| reflexivity| exact MU12| exact WM12| exact IH1]|].
    split; [eapply (keep_cells20A m1 m2 spc); [exact SP0| clear - SPL; lia| exact K12| exact S3361]|].
    split; [exact (rih_bufA_keep20A F LA LBL RNG1 _ m1 m2 RNG1 RNG2 _ _ _ _ _ _ KB12 HP1 HP2 BE1)|].
    split; [exact (rih_bufA_keep20A F LA LBL RNG1 _ m1 m2 RNG1 RNG2 _ _ _ _ _ _ KB12 HP1 HP2 BN1)|].
    split; [exact (rih_bufA_keep20A F LA LBL RNG1 _ m1 m2 RNG1 RNG2 _ _ _ _ _ _ KB12 HP1 HP2 BC1)|].
    split; [eapply ASpPres.presFA_trans; eassumption|].
    split; [intros a Ha; rewrite (K12 a ltac:(lia)); apply KF01; exact Ha|].
    split.
    { intros b0 A cs Hb H1 H2 RC. pose proof (KC01 b0 A cs Hb H1 H2 RC) as RC1.
      apply (ShadowKitA.rw_cells_munch psegs _ m1 m2 A cs RC1 MU12). intros x Hx.
      apply (note_outside_heap20A F LA LBL RNG1 _ m1 spc b0 x AOK SPL HP1 Hb). lia. }
    intros b0 A bs Hb H1 H2 BY. exact (KB12 b0 A bs Hb H1 H2 (KB01 b0 A bs Hb H1 H2 BY)).
  Qed.

  (** fpA across a call's fpk, the heap taken from the invariant after it (AFpZoneA.fpA_fpk) *)
  Lemma fpA_k20A : forall F RNG RNG' d s m c LA LBL errv,
    actx_siteA F -> MINVO F RNG' d s m c LA LBL errv ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' -> fpA F RNG -> fpA F RNG'.
  Proof.
    intros F RNG RNG' d s m c LA LBL errv AOK MO FK FP. pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    exact (AFpZoneA.fpA_fpk AI F RNG RNG' _ _ _ _ AOK HP FK FP).
  Qed.

  (** a report's return (+0x1808 / +0x182c): one step (au20_xr: a0 := &ihdr) lands at the next buffer's entry, where the
      buffer-skipped path lands too *)
  Lemma rihM20A_join : forall {T} (cm : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M PStateA T) Qc F (d0 : DS) c0 LA LBL
      errv (m0 : mem) RNG0 p8 (x8 x18 x19 x20 x21 x22 x23 x27 : word) h e n cc emax nmax cmax pad oe on oc ls r s' RNG' ms
      pc nx,
    (pc, nx) = (AU_A20_walk2.AU20_RET_X1, AU_A20_walk2.AU20_X2) \/ (pc, nx) = (AU_A20_walk2.AU20_RET_X2, AU_A20_walk2.AU20_X3) ->
    actx_siteA F -> fpA F RNG0 ->
    ac_sp F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) ->
    (rihM20A F d0 c0 LA LBL errv m0 RNG0 (ac_sp F) pc (fun _ => True) p8 x8 x18 x19 x20 x21 x22 x23 x27
       h e n cc emax nmax cmax pad oe on oc ls r s' RNG' ms
     \/ rihM20A F d0 c0 LA LBL errv m0 RNG0 (ac_sp F) nx (fun w => w = wz AddrAU.d_ihdr) p8 x8 x18 x19 x20 x21 x22 x23 x27
          h e n cc emax nmax cmax pad oe on oc ls r s' RNG' ms) ->
    (forall ms', rihM20A F d0 c0 LA LBL errv m0 RNG0 (ac_sp F) nx (fun w => w = wz AddrAU.d_ihdr) p8 x8 x18 x19 x20 x21 x22 x23
                   x27 h e n cc emax nmax cmax pad oe on oc ls r s' RNG' ms' ->
                 implMDA RNG' cm s' Qc ms') ->
    implMDA RNG' cm s' Qc ms.
  Proof.
    intros T cm Qc F d0 c0 LA LBL errv m0 RNG0 p8 x8 x18 x19 x20 x21 x22 x23 x27 h e n cc emax nmax cmax pad oe on oc ls
      r s' RNG' ms pc nx CASE AOK FP0 STOP [M|M] K; [| exact (K ms M)].
    destruct M as (ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & -> & _
                   & FC & D & MO & FPK & IH & S336 & BE & BN & BC & PR & KF & KC & KB).
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _).
    pose proof (fpA_k20A F RNG0 RNG' _ _ _ _ _ _ _ AOK MO FPK FP0) as FPR.
    apply A_zallocA.implMDA_prefix.
    eapply (AU_A20_walk2.au20_xr FR' fc' (ac_sp F) (V_A F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE 1
              _ RNG' m' pc nx AddrAU.d_ihdr); [exact CASE| exact (ctx2_20A F RNG' AOK FPR STOP)| exact MI| exact S336|].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. apply K.
    exists ra, t0, t1, t2, (wz AddrAU.d_ihdr), a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m'.
    split; [reflexivity|]. split; [reflexivity|].
    repeat (split; [eassumption|]). eassumption.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** THE LEMMA                                                       *)
  (* ------------------------------------------------------------------ *)
  Theorem rih20A : rih20A_stmt.
  Proof.
    unfold rih20A_stmt.
    intros F RNG d s m c LA LBL errv B k Q p8 y1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
           x27 x28 x29 x30 x31 FR fc AOK FP MO STOP SF0 SF3 S336 S152 S392 RC OBR PC DI FC KK.
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK
                    & AUX & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    pose proof FP as (FSTK & FSTKS & FIMG & _).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    unfold ARM_STACK_A in ALS.
    assert (RPNM : ret_pc (wz AU_A20_walk2.AU20_RET_NM) = wz AU_A20_walk2.AU20_RET_NM) by (apply bv_eq; vm_compute; reflexivity).
    rewrite RPNM.
    pose proof (ctx2_20A F RNG AOK FP STOP) as CTX.
    assert (RHB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.d_ihdr 48)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG| lia| lia]).
    (* ==== t <- zget ==== *)
    apply A_hsiteA.implMDA_bindD_cps.
    unfold ZArmsGen.report_ihdr, DslPrimD.tget.
    apply (A_hsiteA.implMDA_run_bind RNG _ (fun d0 : DS => (d_t d0, d0))); [intros s0'; reflexivity|].
    cbn [fst snd].
    pose proof RC as (h & e & n & cc & emax & nmax & cmax & pad & IH & RCASE).
    pose proof (ihdr_cells20A m _ h e n cc emax nmax cmax pad IH) as (IH0 & _).
    destruct (zt_ihdr (d_t d) =? 0) eqn:IZ.
    - (* ===== no header requested (+0x16d8, hdr = NULL): to keep's set-up, ret ===== *)
      try rewrite IZ in RCASE. cbv iota in RCASE. subst h.
      apply A_zallocA.implMDA_retD.
      eapply (AU_A20_walk2.au20_h0 FR fc (ac_sp F) (V_A F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE 1
                _ RNG m AddrAU.d_ihdr p8);
        [exact CTX| lia| lia| exact RHB| exact MEMI| exact S336| exact IH0| exact S152|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta. cbn [fst snd].
      assert (EL : A20_rihS.rih_linesA (d_t d) = []) by (unfold A20_rihS.rih_linesA; rewrite IZ; reflexivity).
      rewrite EL in KK. cbn [A20_rihS.vnotes_dA A20_rihS.vnotes_vmcA fold_left] in KK.
      eapply KK.
      + exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_refl (ac_L F) RNG).
      + exact FC.
      + exact MO0.
      + exact (ASpPres.presFA_refl AI F (winVA F) m).
      + intros a Ha. reflexivity.
      + intros b0 A cs _ _ _ X. exact X.
      + intros b0 A bs _ _ _ X. exact X.
      + exact (ArmKit25A.mf_refl 4 d ltac:(lia) PC).
      + exact DI.
    - (* ===== a header was requested ===== *)
      try rewrite IZ in RCASE. cbv iota in RCASE. cbv iota.
      set (g := hd_lookup (zt_heads (d_t d)) (zt_ihdr (d_t d))) in *.
      set (b := ib_lookup (zt_ibufs (d_t d)) (zt_ihdr (d_t d))) in *.
      cbv zeta in RCASE.
      destruct RCASE as (H0 & H8 & HLO & HBLK & SHZh & RH80 & RHSH & CT & CTI & CX & CO & CXL & CHC & CD & RT & RTI & RX
                         & RO & RXL & RHC & RD & BE & BN & BC).
      cbv zeta.
      (* ---- h's block: its shadow window (14 bytes) ; h's granules ---- *)
      pose proof HBLK as (bh & Hbh & BH1 & BH2).
      assert (HbL : In bh (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hbh).
      destruct bh as [[pbh Abh] kbh]. unfold ab3_addr, ab3_size in BH1, BH2. cbn [fst snd] in BH1, BH2.
      pose proof (hd_shad14_20A _ _ _ _ _ pbh Abh kbh h HP (In_LBa_l _ _ _ _ HbL) BH1 BH2 H8) as RH14.
      assert (HR : 0 < h /\ h + 80 <= 2^47) by (clear - H0 HLO ALS AAB AB47; lia).
      assert (GR : forall o kk, ((0 <=? kk) && (kk <? 10) && (8 * kk <=? o) && (o <? 8 * kk + 8))%bool = true ->
                   u8ro psegs m (Z.shiftr (h + o) 3 + SHB) [Z_to_bv 8 0]).
      { intros o kk Hb. apply andb_prop in Hb as [Hb Hd]. apply andb_prop in Hb as [Hb Hc].
        apply andb_prop in Hb as [Ha Hb']. apply Z.leb_le in Ha. apply Z.ltb_lt in Hb'. apply Z.leb_le in Hc.
        apply Z.ltb_lt in Hd.
        replace (Z.shiftr (h + o) 3) with (Z.shiftr (h + 8 * kk) 3)
          by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - H8 Hc Hd HR; Z.div_mod_to_equations; lia).
        apply (shz0_gran20R m h 80 kk SHZh H8); clear - HR Ha Hb'; lia. }
      assert (G0 : u8ro psegs m (Z.shiftr h 3 + SHB) [Z_to_bv 8 0]).
      { pose proof (GR 0 0 eq_refl) as X0. rewrite Z.add_0_r in X0. exact X0. }
      (* ---- the header's fields as the walk reads them ---- *)
      destruct (sgn32_20A_facts (gzh_extra_len g) RXL) as [N32R N32E].
      set (n32 := sgn32_20A (gzh_extra_len g)) in *.
      assert (CXLs : rw_cells psegs m (h + 32) [C4 (wz n32)]).
      { apply (c4_recast20A m _ (gzh_extra_len g)); [| exact CXL]. rewrite N32E. apply Z.mod_small. exact RXL. }
      assert (C1620 : rw_cells psegs m (h + 16) [C4 (wz (gzh_xflags g)); C4 (wz (gzh_os g))]).
      { apply (proj2 (Startup_kit.rw_cells_app psegs m (h + 16) [C4 (wz (gzh_xflags g))] [C4 (wz (gzh_os g))])).
        split; [exact CX|]. cbn [cells_size csize Nat.add]. replace (h + 16 + Z.of_nat 4) with (h + 20) by lia. exact CO. }
      assert (C6872 : rw_cells psegs m (h + 68) [C4 (wz (gzh_hcrc g)); C4 (wz (gzh_done g))]).
      { apply (proj2 (Startup_kit.rw_cells_app psegs m (h + 68) [C4 (wz (gzh_hcrc g))] [C4 (wz (gzh_done g))])).
        split; [exact CHC|]. cbn [cells_size csize Nat.add]. replace (h + 68 + Z.of_nat 4) with (h + 72) by lia. exact CD. }
      (* ---- the two stack words below sp (the header note's xlen / hcrc) ---- *)
      destruct (stk_carve psegs m (ac_lo F) (ac_sp F) 8%nat STK ltac:(clear - ALS; lia)) as [STL8 (k8 & K8)].
      destruct (stk_carve psegs m (ac_lo F) (ac_sp F - Z.of_nat 8) 8%nat STL8 ltac:(clear - ALS; lia)) as [STL16 (k0 & K0)].
      replace (ac_sp F - Z.of_nat 8 - Z.of_nat 8) with (ac_sp F - 16) in STL16, K0 by lia.
      replace (ac_sp F - Z.of_nat 8) with (ac_sp F - 8) in K8 by lia.
      apply AU_A26_frame.cb8_c8_26 in K0. apply AU_A26_frame.cb8_c8_26 in K8.
      assert (K016 : exists ws0 ws8 : word, rw_cells psegs m (ac_sp F - 16) [C8 ws0; C8 ws8]).
      { eexists. eexists. apply (proj2 (Startup_kit.rw_cells_app psegs m (ac_sp F - 16) [C8 _] [C8 _])).
        split; [exact K0|]. cbn [cells_size csize Nat.add]. replace (ac_sp F - 16 + Z.of_nat 8) with (ac_sp F - 8) by lia.
        exact K8. }
      destruct K016 as (ws0 & ws8 & K016).
      assert (R16 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ac_sp F - 16) 16)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| clear - ALS; lia| lia]).
      (* ==== +0x16d8 .. jal dsl_note: s8, s9, the checks, the two stack words, the note's registers ==== *)
      apply A_hsiteA.implMDA_bindD_cps.
      apply A_zallocA.implMDA_prefix.
      eapply (AU_A20_walk2.au20_h1 FR fc (ac_sp F) (V_A F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE 1
                _ RNG m AddrAU.d_ihdr h p8 (gzh_done g) (gzh_text g) (gzh_time g) (gzh_xflags g) (gzh_os g) n32
                (gzh_hcrc g) ws0 ws8);
        [ exact CTX | exact H0 | exact (proj2 HR) | exact H8 | lia | lia | exact RHB | clear - ALO ALS AR; lia | exact R16
        | exact RD | exact RT | exact RTI | exact RX | exact RO | exact N32R | exact RHC | exact MEMI
        | exact S336 | exact IH0 | exact S152 | exact S392 | exact K016
        | exact CT | exact CTI | exact C1620 | exact CXLs | exact C6872
        | exact G0 | exact (GR 8 1 eq_refl) | exact (GR 16 2 eq_refl) | exact (GR 20 2 eq_refl) | exact (GR 32 4 eq_refl)
        | exact (GR 68 8 eq_refl) | exact (GR 72 9 eq_refl) | exact RH80 | exact RH14 | ].
      intros m1 MU1 WM1 MI1 C16.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      (* ---- the opened invariant after the two stack words (A8_lemA.minvo_close_nbA, no new block) ---- *)
      set (W0 := [(ac_sp F - 16, ac_sp F)]) in MU1.
      assert (DW0 : forall A0 n0, A0 + n0 <= ac_sp F - 16 \/ ac_sp F <= A0 -> disjoint_from W0 A0 n0).
      { intros A0 n0 H. subst W0. cbn [disjoint_from]. split; [exact H| exact I]. }
      assert (WA0 : warmA F W0 []).
      { subst W0. apply warmA_cons_stk; [clear - ALS; lia| lia|]. apply warmA_nil. }
      assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)).
      { assert (SA : stk psegs m1 (ac_lo F) (ac_sp F - 16)).
        { eapply stk_transport_disjoint; [exact STL16| exact MU1| exact WM1|]. apply DW0. left. lia. }
        pose proof (stk_of_rw_cells psegs m1 _ _ C16) as SB. cbn [cells_size csize Nat.add] in SB.
        replace (ac_sp F - 16 + Z.of_nat 16) with (ac_sp F) in SB by lia.
        eapply stk_merge; [exact SA| exact SB| clear - ALS; lia]. }
      pose proof VFK as (cf & INF & VSZ).
      assert (VT : V_A F + VSIZE <= ATOP).
      { pose proof (FKA _ INF) as FKk.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKk.
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKk.
        clear - FKk VSZ AR. unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
      assert (V1 : VAT psegs m1 (V_A F) c).
      { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1|]. rewrite vcells_size. apply DW0. left.
        clear - VT ALO ALS. lia. }
      assert (SO1 : stdout_file m1 (psa_so s)).
      { eapply (A_hsiteA.stdout_file_munchA W0 m m1); [exact SO| exact MU1| exact WM1| |]; apply DW0; left;
          clear - ALO ALS AR; lia. }
      assert (SZ1 : stk_shz0 psegs m1 (ac_sp F) ARM_STACK_A).
      { unfold stk_shz0, shz0, u8ro in SZ0 |- *.
        eapply bytes_at_transport; [exact SZ0| exact MU1|].
        rewrite repeat_length, nshz_val by (unfold ARM_STACK_A; clear - ALS ALO AR; lia).
        apply DW0. left. rewrite shadow_of_div. unfold ARM_STACK_A, SHB. clear - AR ALO ALS AAB AB47.
        Z.div_mod_to_equations; lia. }
      assert (SCR1 : scratch_okA m1 d LA).
      { eapply (A_hsiteA.scratch_okA_munchA W0 m m1 d d LA); [exact SCR| reflexivity| exact MU1| exact WM1| | | | |].
        1-4: apply DW0; left; clear - ALO ALS AR; lia.
        intros b0 Hb0. pose proof (blkA_range AI _ _ _ F LA LBL m b0 HP
                                     ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb0)) as (_ & _ & BT0).
        apply DW0. left. clear - BT0 ALO ALS AR. lia. }
      destruct (A8_lemA.minvo_close_nbA librep hp AI glob_shzA LR_FRAME LR_VM LR_ARENA GS_FRAME ACI_FILE ACI_BUF
                  F RNG d d s m m1 W0 [] c [] LA LBL errv MO0 AOK MU1 WM1 WA0 (fun iv H => match H with end)
                  MI1 ST1 SO1 SZ1 SCR1 V1 LR (arena_chain_blocks_ofA _ _ _ _ CH)
                  eq_refl eq_refl eq_refl eq_refl) as [MO1 _].
      assert (PR1 : presFA AI F (winVA F) m m1)
        by exact (A_minvA.presF_armA AI F RNG s LA LBL m m1 W0 [] HP AOK MU1 WM1 WA0 (fun iv H => match H with end)).
      pose proof MO1 as (_ & _ & _ & _ & _ & HP1 & _). fold (LBa F LA LBL) in HP1.
      (* ---- what the calls read, at m1 ---- *)
      assert (KB1 : forall b0 A bs, In b0 (ac_lb F ++ LA ++ LBL) -> ab3_addr b0 <= A ->
                    A + Z.of_nat (length bs) <= ab3_addr b0 + ab3_size b0 -> bytes_at psegs m A bs ->
                    bytes_at psegs m1 A bs).
      { intros b0 A bs Hb H1 H2 BY0. eapply bytes_at_transport; [exact BY0| exact MU1|]. apply DW0. left.
        pose proof (blkA_range AI _ _ _ F LA LBL m b0 HP Hb) as (_ & _ & BT0). clear - BT0 H2 ALO ALS AR. lia. }
      assert (KC1 : forall b0 A cs, In b0 (ac_lb F ++ LA ++ LBL) -> ab3_addr b0 <= A ->
                    A + Z.of_nat (cells_size cs) <= ab3_addr b0 + ab3_size b0 -> rw_cells psegs m A cs ->
                    rw_cells psegs m1 A cs).
      { intros b0 A cs Hb H1 H2 RC0. eapply rw_cells_transport; [exact RC0| exact MU1| exact WM1|]. apply DW0. left.
        pose proof (blkA_range AI _ _ _ F LA LBL m b0 HP Hb) as (_ & _ & BT0). clear - BT0 H2 ALO ALS AR. lia. }
      assert (KF1 : forall a, ac_sp F <= a < 2^64 -> m1 (Mem.wa a) = m (Mem.wa a)).
      { intros a Ha. apply MU1. rewrite Mem.wa_unsigned by lia. subst W0. cbn [outside]. split; [clear - Ha; lia| exact I]. }
      pose proof (rih_bufA_keep20A F LA LBL RNG _ m m1 RNG RNG _ _ _ _ _ _ KB1 HP HP1 BE) as BE1.
      pose proof (rih_bufA_keep20A F LA LBL RNG _ m m1 RNG RNG _ _ _ _ _ _ KB1 HP HP1 BN) as BN1.
      pose proof (rih_bufA_keep20A F LA LBL RNG _ m m1 RNG RNG _ _ _ _ _ _ KB1 HP HP1 BC) as BC1.
      assert (IH1 : rw_cells psegs m1 AddrAU.d_ihdr [C8 (wz h); C8 (wz e); C8 (wz n); C8 (wz cc); C4 (wz emax);
                                                      C4 (wz nmax); C4 (wz cmax); CB 4 pad]).
      { eapply rw_cells_transport; [exact IH| exact MU1| exact WM1|]. apply DW0. left.
        change (Z.of_nat (cells_size [C8 (wz h); C8 (wz e); C8 (wz n); C8 (wz cc); C4 (wz emax); C4 (wz nmax);
                                      C4 (wz cmax); CB 4 pad])) with 48.
        clear - ALO ALS AR. lia. }
      assert (S3361 : rw_cells psegs m1 (ac_sp F + 336) [C8 (wz AddrAU.d_ihdr)]).
      { eapply rw_cells_transport; [exact S336| exact MU1| exact WM1|]. apply DW0. right. lia. }
      assert (RPHN : ret_pc (wz AU_A20_walk2.AU20_RET_HN) = wz AU_A20_walk2.AU20_RET_HN) by (apply bv_eq; vm_compute; reflexivity).
      assert (RPX1 : ret_pc (wz AU_A20_walk2.AU20_RET_X1) = wz AU_A20_walk2.AU20_RET_X1) by (apply bv_eq; vm_compute; reflexivity).
      assert (RPX2 : ret_pc (wz AU_A20_walk2.AU20_RET_X2) = wz AU_A20_walk2.AU20_RET_X2) by (apply bv_eq; vm_compute; reflexivity).
      assert (RPKP : ret_pc (wz AU_A20_walk2.AU20_KEEP) = wz AU_A20_walk2.AU20_KEEP) by (apply bv_eq; vm_compute; reflexivity).
      assert (S1S : ac_sp F mod 16 = 0) by (clear - A32; Z.div_mod_to_equations; lia).
      assert (S116 : (ac_sp F - 16) mod 16 = 0) by (clear - A32; Z.div_mod_to_equations; lia).
      assert (NSB : ac_sp F - ARM_STACK_A + note_siteA_r2.NOTE_STACK_A <= ac_sp F - 16)
        by (unfold ARM_STACK_A, note_siteA_r2.NOTE_STACK_A; lia).
      (* ==== the header note (A_nsiteSo, from sp - 16, two stack words) ==== *)
      assert (L0 : 1 <= zlength (A20_rihS.rih_note_lineA g) <= 239) by (apply rih_note_line_len20A; [exact RTI| exact RXL]).
      set (L1 := [A20_rihS.rih_note_lineA g]).
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (NOTEO F RNG d s m1 c LA LBL errv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_done
                 (A20_rihS.rih_note_lineA g)
                 [PL.PA_s (DslBytes.s "hdr"%string); PL.PA_i (gzh_done g); PL.PA_i (gzh_text g); PL.PA_lu (gzh_time g);
                  PL.PA_i (gzh_xflags g); PL.PA_i (gzh_os g); PL.PA_u (gzh_extra_len g); PL.PA_i (gzh_hcrc g)]
                 AddrAU.d___str__115 (ac_sp F - 16) [wz n32; wz (gzh_hcrc g)]).
        - exact AOK.
        - exact FP.
        - exact MO1.
        - exact SF0.
        - exact SF3.
        - exact NSB.
        - unfold zlength. cbn [length Z.of_nat]. lia.
        - exact S116.
        - change (u64s [wz n32; wz (gzh_hcrc g)]) with (cells_bytes [C8 (wz n32); C8 (wz (gzh_hcrc g))]).
          apply SysStep.rw_cells_bytes_at. exact C16.
        - vm_compute. reflexivity.
        - cbn [note_siteA_r2.args_staticA note_siteA_r2.arg_staticA app].
          (*      the argument checks need only the header fields' ranges *)
          clear - RT RTI RX RO RXL RHC RD N32R N32E.
          repeat split;
            first [ apply mod64_mod32_20A
                  | rewrite mod64_mod32_20A, N32E; reflexivity
                  | rewrite MState.unsigned_lit_wrap; apply Z.mod_small; lia
                  | lia | vm_compute; reflexivity ].
        - unfold A20_rihS.rih_note_lineA, nl.
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.A_rihL.zline_done;
            [unfold zlength; cbn; lia| exact RD| exact RT| exact RTI| exact RX| exact RO| exact RXL| exact RHC].
        - vm_compute. reflexivity.
        - exact L0.
        - apply rih_note_line_bytes20A.
        - clear - OBR. lia.
        - exact FC. }
      cbv beta. intros r1 s1 RNG1 ms1 [FPLE1 PO1].
      pose proof (rihM20A_step F d c LA LBL errv m RNG (ac_sp F - 16) AU_A20_walk2.AU20_RET_HN p8 x8 x18 x19 x20 x21 x22 x23
                    x27 h e n cc emax nmax cmax pad (ib_extra b) (ib_name b) (ib_comm b) [] (A20_rihS.rih_note_lineA g)
                    d s m1 RNG c r1 s1 RNG1 ms1 AOK ltac:(lia) ltac:(clear - ALO ALS AR; lia) eq_refl eq_refl
                    RPHN MO1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_refl (ac_L F) RNG)
                    IH1 S3361 BE1 BN1 BC1 PR1 KF1 KC1 KB1 FPLE1 PO1) as M1.
      cbn [app] in M1. fold L1 in M1.
      destruct M1 as (ra2 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR2 & fc2 & m2 & ->
                      & _ & FC2 & D2 & MO2 & FP02 & IH2 & S3362 & BE2 & BN2 & BC2 & PR02 & KF2 & KC2 & KB2).
      destruct r1 as [u1 d1]. cbn [fst snd] in D2 |- *. subst d1.
      pose proof MO2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI2 & _).
      assert (FPR2 : fpA F RNG1) by exact (fpA_k20A F RNG RNG1 _ _ _ _ _ _ _ AOK MO2 FP02 FP).
      pose proof FPR2 as (_ & _ & FIMG2 & _).
      assert (LF1 : Forall (fun l => zlength l <= 239) L1) by (unfold L1; constructor; [exact (proj2 L0)| constructor]).
      assert (OB2 : d_out_bytes (A20_rihS.vnotes_dA L1 d) + 239 < 2^63).
      { pose proof (vnotes_dA_out_bytes20A L1 d LF1) as X. replace (Z.of_nat (length L1)) with 1 in X by reflexivity.
        clear - X OBR. lia. }
      pose proof (ihdr_cells20A m2 _ h e n cc emax nmax cmax pad IH2) as (_ & IE2 & _ & _ & IEM2 & _ & _).
      (* ==== +0x17e0: sp back ; the extra buffer: dsl_report(V, "  hdr_extra", 0, e, extra_max) or not ==== *)
      set (LE := L1 ++ A20_rihS.rih_optA (DslBytes.s "  hdr_extra"%string) (ib_extra b)).
      eapply (implMDA_bindD_mid20A RNG1 _ _ (A20_rihS.vnotes_dA L1 d) s1
                (fun r s' RNG' ms' =>
                   rihM20A F d c LA LBL errv m RNG (ac_sp F) AU_A20_walk2.AU20_RET_X1 (fun _ => True) p8
                     x8 x18 x19 x20 x21 x22 x23 x27 h e n cc emax nmax cmax pad (ib_extra b) (ib_name b) (ib_comm b) LE
                     r s' RNG' ms'
                   \/ rihM20A F d c LA LBL errv m RNG (ac_sp F) AU_A20_walk2.AU20_X2 (fun w => w = wz AddrAU.d_ihdr) p8
                        x8 x18 x19 x20 x21 x22 x23 x27 h e n cc emax nmax cmax pad (ib_extra b) (ib_name b) (ib_comm b)
                        LE r s' RNG' ms')).
      { unfold LE. destruct (ib_extra b) as [le|] eqn:EB; try rewrite EB in BE2.
        - pose proof BE2 as (EP & ECAP & ELEN & EF & EBY & ESHZ & E47 & ELO & ER1 & ER2 & EBLK). subst emax.
          assert (ELEN0 : 0 <= zlength le) by (unfold zlength; lia).
          apply A_zallocA.implMDA_prefix.
          eapply (AU_A20_walk2.au20_x1 FR2 fc2 (ac_sp F) (V_A F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE 1
                    _ RNG1 m2 AddrAU.d_ihdr e (zlength le));
            [ exact (ctx2_20A F RNG1 AOK FPR2 STOP) | lia | lia
            | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG2| lia| lia]
            | clear - EP E47 ELEN0; lia | clear - ELEN ELEN0; lia | exact MI2 | exact S3362 | exact IE2 | exact IEM2
            | intros _ | intros X; exfalso; clear - X EP; lia ].
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
          { eapply (RSITEO F RNG1 (A20_rihS.vnotes_dA L1 d) s1 m2 (A20_rihS.vnotes_vmcA L1 c) LA LBL errv
                     (DslBytes.s "  hdr_extra"%string) le AU_A20_walk2.AU20_W_extra e 0 (ac_sp F) (wz 0)).
            - exact AOK.
            - exact FPR2.
            - exact MO2.
            - exact SF0.
            - exact SF3.
            - clear - NSB. lia.
            - lia.
            - exact S1S.
            - vm_compute. reflexivity.
            - unfold zlength. cbn. lia.
            - lia.
            - vm_compute. reflexivity.
            - exact EF.
            - exact EBY.
            - exact ESHZ.
            - clear - EP. lia.
            - intros _. exact EP.
            - exact E47.
            - exact ELO.
            - exact ER1.
            - exact ER2.
            - exact OB2.
            - exact FC2. }
          intros r2 s2 RNG2 ms2 [FPLE2 PO2]. left.
          eapply (rihM20A_step F d c LA LBL errv m RNG (ac_sp F) AU_A20_walk2.AU20_RET_X1 p8 x8 x18 x19 x20 x21 x22 x23 x27
                    h e n cc (zlength le) nmax cmax pad (Some le) (ib_name b) (ib_comm b) L1
                    (report_line (DslBytes.s "  hdr_extra"%string) 0 le) (A20_rihS.vnotes_dA L1 d) s1 m2 RNG1
                    (A20_rihS.vnotes_vmcA L1 c));
            [ exact AOK| lia| clear - ALO ALS AR; lia| reflexivity| reflexivity| exact RPX1
            | exact MO2| exact FP02| exact IH2| exact S3362| exact BE2| exact BN2| exact BC2| exact PR02| exact KF2
            | exact KC2| exact KB2| exact FPLE2| exact PO2].
        - cbn [A20_rihS.rih_bufA] in BE2. subst e.
          apply A_zallocA.implMDA_retD.
          pose proof (Z.mod_pos_bound emax (2^32) ltac:(lia)) as EMR.
          eapply (AU_A20_walk2.au20_x1 FR2 fc2 (ac_sp F) (V_A F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE 1
                    _ RNG1 m2 AddrAU.d_ihdr 0 (emax mod 2^32));
            [ exact (ctx2_20A F RNG1 AOK FPR2 STOP) | lia | lia
            | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG2| lia| lia]
            | lia | exact EMR | exact MI2 | exact S3362 | exact IE2
            | exact (c4_recast20A m2 _ emax (emax mod 2^32) ltac:(rewrite Zmod_mod; reflexivity) IEM2)
            | intros X; exfalso; apply X; reflexivity | intros _ ].
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta. right.
          cbn [A20_rihS.rih_optA]. rewrite app_nil_r.
          unfold rihM20A.
          exists ra2, t0, t1, t2, (wz AddrAU.d_ihdr), a1, a2, (wz 0), a4, a5, a6, a7, t3, t4, t5, t6, FR2, fc2, m2.
          split; [reflexivity|]. split; [reflexivity|].
          split; [exact FC2|]. split; [reflexivity|]. split; [exact MO2|]. split; [exact FP02|].
          split; [exact IH2|]. split; [exact S3362|]. split; [reflexivity|]. split; [exact BN2|]. split; [exact BC2|].
          split; [exact PR02|]. split; [exact KF2|]. split; [exact KC2| exact KB2]. }
      intros r3 s3 RNG3 ms3 M3. cbv beta.
      eapply rihM20A_join; [left; reflexivity| exact AOK| exact FP| exact STOP| exact M3|]. clear M3 ms3. intros ms3 M3.
      destruct M3 as (ra3 & p0 & p1 & p2 & b0' & b1' & b2' & b3' & b4' & b5' & b6' & b7' & p3 & p4 & p5 & p6 & FR3 & fc3 & m3
                      & -> & EB0 & FC3 & D3 & MO3 & FP03 & IH3 & S3363 & BE3 & BN3 & BC3 & PR03 & KF3 & KC3 & KB3).
      subst b0'.
      destruct r3 as [w3 d3]. cbn [fst snd] in D3 |- *. subst d3.
      pose proof MO3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI3 & _).
      assert (FPR3 : fpA F RNG3) by exact (fpA_k20A F RNG RNG3 _ _ _ _ _ _ _ AOK MO3 FP03 FP).
      pose proof FPR3 as (_ & _ & FIMG3 & _).
      destruct (rih_opt_ok20A (DslBytes.s "  hdr_extra"%string) (ib_extra b) ltac:(cbn; lia)) as [OFE OLE].
      assert (LFE : Forall (fun l => zlength l <= 239) LE) by (unfold LE; apply Forall_app; split; [exact LF1| exact OFE]).
      assert (OB3 : d_out_bytes (A20_rihS.vnotes_dA LE d) + 239 < 2^63).
      { assert (LL : (length LE <= 2)%nat) by (unfold LE, L1; rewrite length_app; cbn [length]; lia).
        pose proof (vnotes_dA_out_bytes20A LE d LFE) as X. clear - X LL OBR. lia. }
      pose proof (ihdr_cells20A m3 _ h e n cc emax nmax cmax pad IH3) as (_ & _ & IN3 & _ & _ & INM3 & _).
      (* ==== +0x180c: the name buffer ==== *)
      set (LN := LE ++ A20_rihS.rih_optA (DslBytes.s "  hdr_name"%string) (ib_name b)).
      eapply (implMDA_bindD_mid20A RNG3 _ _ (A20_rihS.vnotes_dA LE d) s3
                (fun r s' RNG' ms' =>
                   rihM20A F d c LA LBL errv m RNG (ac_sp F) AU_A20_walk2.AU20_RET_X2 (fun _ => True) p8
                     x8 x18 x19 x20 x21 x22 x23 x27 h e n cc emax nmax cmax pad (ib_extra b) (ib_name b) (ib_comm b) LN
                     r s' RNG' ms'
                   \/ rihM20A F d c LA LBL errv m RNG (ac_sp F) AU_A20_walk2.AU20_X3 (fun w => w = wz AddrAU.d_ihdr) p8
                        x8 x18 x19 x20 x21 x22 x23 x27 h e n cc emax nmax cmax pad (ib_extra b) (ib_name b) (ib_comm b)
                        LN r s' RNG' ms')).
      { unfold LN. destruct (ib_name b) as [ln|] eqn:EN; try rewrite EN in BN3.
        - pose proof BN3 as (NP & NCAP & NLEN & NF & NBY & NSHZ & N47 & NLO & NR1 & NR2 & NBLK). subst nmax.
          assert (NLEN0 : 0 <= zlength ln) by (unfold zlength; lia).
          apply A_zallocA.implMDA_prefix.
          eapply (AU_A20_walk2.au20_xb FR3 fc3 (ac_sp F) (V_A F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE 1
                    _ RNG3 m3 AU_A20_walk2.AU20_X2 AU_A20_walk2.AU20_RET_X2 AU_A20_walk2.AU20_X3 AU_A20_walk2.AU20_W_name 16 36
                    AddrAU.d_ihdr n (zlength ln));
            [ left; reflexivity | exact (ctx2_20A F RNG3 AOK FPR3 STOP) | lia | lia
            | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG3| lia| lia]
            | clear - NP N47 NLEN0; lia | clear - NLEN NLEN0; lia | exact MI3 | exact IN3 | exact INM3
            | intros _ | intros X; exfalso; clear - X NP; lia ].
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
          { eapply (RSITEO F RNG3 (A20_rihS.vnotes_dA LE d) s3 m3 (A20_rihS.vnotes_vmcA LE c) LA LBL errv
                     (DslBytes.s "  hdr_name"%string) ln AU_A20_walk2.AU20_W_name n 0 (ac_sp F) (wz 0)).
            - exact AOK.
            - exact FPR3.
            - exact MO3.
            - exact SF0.
            - exact SF3.
            - clear - NSB. lia.
            - lia.
            - exact S1S.
            - vm_compute. reflexivity.
            - unfold zlength. cbn. lia.
            - lia.
            - vm_compute. reflexivity.
            - exact NF.
            - exact NBY.
            - exact NSHZ.
            - clear - NP. lia.
            - intros _. exact NP.
            - exact N47.
            - exact NLO.
            - exact NR1.
            - exact NR2.
            - exact OB3.
            - exact FC3. }
          intros r4 s4 RNG4 ms4 [FPLE4 PO4]. left.
          eapply (rihM20A_step F d c LA LBL errv m RNG (ac_sp F) AU_A20_walk2.AU20_RET_X2 p8 x8 x18 x19 x20 x21 x22 x23 x27
                    h e n cc emax (zlength ln) cmax pad (ib_extra b) (Some ln) (ib_comm b) LE
                    (report_line (DslBytes.s "  hdr_name"%string) 0 ln) (A20_rihS.vnotes_dA LE d) s3 m3 RNG3
                    (A20_rihS.vnotes_vmcA LE c));
            [ exact AOK| lia| clear - ALO ALS AR; lia| reflexivity| reflexivity| exact RPX2
            | exact MO3| exact FP03| exact IH3| exact S3363| exact BE3| exact BN3| exact BC3| exact PR03| exact KF3
            | exact KC3| exact KB3| exact FPLE4| exact PO4].
        - cbn [A20_rihS.rih_bufA] in BN3. subst n.
          apply A_zallocA.implMDA_retD.
          pose proof (Z.mod_pos_bound nmax (2^32) ltac:(lia)) as NMR.
          eapply (AU_A20_walk2.au20_xb FR3 fc3 (ac_sp F) (V_A F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE 1
                    _ RNG3 m3 AU_A20_walk2.AU20_X2 AU_A20_walk2.AU20_RET_X2 AU_A20_walk2.AU20_X3 AU_A20_walk2.AU20_W_name 16 36
                    AddrAU.d_ihdr 0 (nmax mod 2^32));
            [ left; reflexivity | exact (ctx2_20A F RNG3 AOK FPR3 STOP) | lia | lia
            | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG3| lia| lia]
            | lia | exact NMR | exact MI3 | exact IN3
            | exact (c4_recast20A m3 _ nmax (nmax mod 2^32) ltac:(rewrite Zmod_mod; reflexivity) INM3)
            | intros X; exfalso; apply X; reflexivity | intros _ ].
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta. right.
          cbn [A20_rihS.rih_optA]. rewrite app_nil_r.
          unfold rihM20A.
          exists ra3, p0, p1, p2, (wz AddrAU.d_ihdr), b1', b2', (wz 0), b4', b5', b6', b7', p3, p4, p5, p6, FR3, fc3, m3.
          split; [reflexivity|]. split; [reflexivity|].
          split; [exact FC3|]. split; [reflexivity|]. split; [exact MO3|]. split; [exact FP03|].
          split; [exact IH3|]. split; [exact S3363|]. split; [exact BE3|]. split; [reflexivity|]. split; [exact BC3|].
          split; [exact PR03|]. split; [exact KF3|]. split; [exact KC3| exact KB3]. }
      intros r5 s5 RNG5 ms5 M5. cbv beta.
      eapply rihM20A_join; [right; reflexivity| exact AOK| exact FP| exact STOP| exact M5|]. clear M5 ms5. intros ms5 M5.
      destruct M5 as (ra5 & v0 & v1 & v2 & c0' & c1' & c2' & c3' & c4' & c5' & c6' & c7' & v3 & v4 & v5 & v6 & FR5 & fc5 & m5
                      & -> & EC0 & FC5 & D5 & MO5 & FP05 & IH5 & S3365 & BE5 & BN5 & BC5 & PR05 & KF5 & KC5 & KB5).
      subst c0'.
      destruct r5 as [w5 d5]. cbn [fst snd] in D5 |- *. subst d5.
      pose proof MO5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI5 & _).
      assert (FPR5 : fpA F RNG5) by exact (fpA_k20A F RNG RNG5 _ _ _ _ _ _ _ AOK MO5 FP05 FP).
      pose proof FPR5 as (_ & _ & FIMG5 & _).
      destruct (rih_opt_ok20A (DslBytes.s "  hdr_name"%string) (ib_name b) ltac:(cbn; lia)) as [OFN OLN].
      assert (LFN : Forall (fun l => zlength l <= 239) LN) by (unfold LN; apply Forall_app; split; [exact LFE| exact OFN]).
      assert (OB5 : d_out_bytes (A20_rihS.vnotes_dA LN d) + 239 < 2^63).
      { assert (LL : (length LN <= 3)%nat) by (unfold LN, LE, L1; rewrite !length_app; cbn [length]; lia).
        pose proof (vnotes_dA_out_bytes20A LN d LFN) as X. clear - X LL OBR. lia. }
      pose proof (ihdr_cells20A m5 _ h e n cc emax nmax cmax pad IH5) as (_ & _ & _ & IC5 & _ & _ & ICM5).
      (* ==== +0x1830: the comment buffer, then the end of report_ihdr (+0x1850) ==== *)
      set (LC := LN ++ A20_rihS.rih_optA (DslBytes.s "  hdr_comm"%string) (ib_comm b)).
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono
        with (Q := rihM20A F d c LA LBL errv m RNG (ac_sp F) AU_A20_walk2.AU20_KEEP (fun _ => True) p8
                     x8 x18 x19 x20 x21 x22 x23 x27 h e n cc emax nmax cmax pad (ib_extra b) (ib_name b) (ib_comm b) LC).
      { unfold LC. destruct (ib_comm b) as [lc|] eqn:EC; try rewrite EC in BC5.
        - pose proof BC5 as (CP & CCAP & CLEN & CF & CBY & CSHZ & C47 & CLO & CR1 & CR2 & CBLK). subst cmax.
          assert (CLEN0 : 0 <= zlength lc) by (unfold zlength; lia).
          apply A_zallocA.implMDA_prefix.
          eapply (AU_A20_walk2.au20_xb FR5 fc5 (ac_sp F) (V_A F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE 1
                    _ RNG5 m5 AU_A20_walk2.AU20_X3 AU_A20_walk2.AU20_KEEP AU_A20_walk2.AU20_KEEP AU_A20_walk2.AU20_W_comm 24 40
                    AddrAU.d_ihdr cc (zlength lc));
            [ right; reflexivity | exact (ctx2_20A F RNG5 AOK FPR5 STOP) | lia | lia
            | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG5| lia| lia]
            | clear - CP C47 CLEN0; lia | clear - CLEN CLEN0; lia | exact MI5 | exact IC5 | exact ICM5
            | intros _ | intros X; exfalso; clear - X CP; lia ].
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
          { eapply (RSITEO F RNG5 (A20_rihS.vnotes_dA LN d) s5 m5 (A20_rihS.vnotes_vmcA LN c) LA LBL errv
                     (DslBytes.s "  hdr_comm"%string) lc AU_A20_walk2.AU20_W_comm cc 0 (ac_sp F) (wz 0)).
            - exact AOK.
            - exact FPR5.
            - exact MO5.
            - exact SF0.
            - exact SF3.
            - clear - NSB. lia.
            - lia.
            - exact S1S.
            - vm_compute. reflexivity.
            - unfold zlength. cbn. lia.
            - lia.
            - vm_compute. reflexivity.
            - exact CF.
            - exact CBY.
            - exact CSHZ.
            - clear - CP. lia.
            - intros _. exact CP.
            - exact C47.
            - exact CLO.
            - exact CR1.
            - exact CR2.
            - exact OB5.
            - exact FC5. }
          intros r6 s6 RNG6 ms6 [FPLE6 PO6].
          eapply (rihM20A_step F d c LA LBL errv m RNG (ac_sp F) AU_A20_walk2.AU20_KEEP p8 x8 x18 x19 x20 x21 x22 x23 x27
                    h e n cc emax nmax (zlength lc) pad (ib_extra b) (ib_name b) (Some lc) LN
                    (report_line (DslBytes.s "  hdr_comm"%string) 0 lc) (A20_rihS.vnotes_dA LN d) s5 m5 RNG5
                    (A20_rihS.vnotes_vmcA LN c));
            [ exact AOK| lia| clear - ALO ALS AR; lia| reflexivity| reflexivity| exact RPKP
            | exact MO5| exact FP05| exact IH5| exact S3365| exact BE5| exact BN5| exact BC5| exact PR05| exact KF5
            | exact KC5| exact KB5| exact FPLE6| exact PO6].
        - cbn [A20_rihS.rih_bufA] in BC5. subst cc.
          apply A_zallocA.implMDA_retD.
          pose proof (Z.mod_pos_bound cmax (2^32) ltac:(lia)) as CMR.
          eapply (AU_A20_walk2.au20_xb FR5 fc5 (ac_sp F) (V_A F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE 1
                    _ RNG5 m5 AU_A20_walk2.AU20_X3 AU_A20_walk2.AU20_KEEP AU_A20_walk2.AU20_KEEP AU_A20_walk2.AU20_W_comm 24 40
                    AddrAU.d_ihdr 0 (cmax mod 2^32));
            [ right; reflexivity | exact (ctx2_20A F RNG5 AOK FPR5 STOP) | lia | lia
            | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG5| lia| lia]
            | lia | exact CMR | exact MI5 | exact IC5
            | exact (c4_recast20A m5 _ cmax (cmax mod 2^32) ltac:(rewrite Zmod_mod; reflexivity) ICM5)
            | intros X; exfalso; apply X; reflexivity | intros _ ].
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
          cbn [A20_rihS.rih_optA]. rewrite app_nil_r.
          unfold rihM20A.
          exists ra5, v0, v1, v2, (wz AddrAU.d_ihdr), c1', c2', (wz 0), c4', c5', c6', c7', v3, v4, v5, v6, FR5, fc5, m5.
          split; [reflexivity|]. split; [exact I|].
          split; [exact FC5|]. split; [reflexivity|]. split; [exact MO5|]. split; [exact FP05|].
          split; [exact IH5|]. split; [exact S3365|]. split; [exact BE5|]. split; [exact BN5|]. split; [reflexivity|].
          split; [exact PR05|]. split; [exact KF5|]. split; [exact KC5| exact KB5]. }
      (* ==== the end: the continuation at keep's set-up +0x1850 ==== *)
      intros r7 s7 RNG7 ms7 M7. cbv beta.
      destruct M7 as (ra7 & z0 & z1 & z2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & z3 & z4 & z5 & z6 & FR7 & fc7 & m7
                      & -> & _ & FC7 & D7 & MO7 & FP07 & IH7 & _ & BE7 & BN7 & BC7 & PR07 & KF7 & KC7 & KB7).
      destruct r7 as [w7 d7]. destruct w7. cbn [fst snd] in D7 |- *. subst d7.
      destruct (rih_opt_ok20A (DslBytes.s "  hdr_comm"%string) (ib_comm b) ltac:(cbn; lia)) as [OFC OLC].
      assert (LFC : Forall (fun l => zlength l <= 239) LC) by (unfold LC; apply Forall_app; split; [exact LFN| exact OFC]).
      assert (LLC : (length LC <= 4)%nat) by (unfold LC, LN, LE, L1; rewrite !length_app; cbn [length]; lia).
      assert (MFC : ArmKit25A.mf 4 d (A20_rihS.vnotes_dA LC d)).
      { eapply ArmKit25A.mf_mono; [exact (mf_vnotes20A LC d LFC PC)| clear - LLC; lia]. }
      assert (EL : A20_rihS.rih_linesA (d_t d) = LC).
      { unfold A20_rihS.rih_linesA. rewrite IZ. cbv zeta. fold g b. unfold LC, LN, LE, L1. rewrite <- !app_assoc.
        reflexivity. }
      assert (DIC : dinv (A20_rihS.vnotes_dA LC d)).
      { apply vnotes_dinv20A; [exact LFC| clear - OBR LLC; lia| exact DI]. }
      rewrite <- EL in MO7, MFC, DIC |- *.
      eapply KK; [exact FP07| exact FC7| exact MO7| exact PR07| exact KF7| exact KC7| exact KB7| exact MFC| exact DIC].
  Qed.
End RihA20.
