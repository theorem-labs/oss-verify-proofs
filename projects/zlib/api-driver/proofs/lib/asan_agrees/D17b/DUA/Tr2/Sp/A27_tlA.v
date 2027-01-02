(*                      (api r2         , ASan pin         , lps         ): ARM 27 [op_mutate] of the r2 ASan target_run:
   THE TAIL OF THE TOP. Port of the 11-15         D17b/DUA/Sp/A27_tlA (      ;           's e12 base) to my r2 walk.
   The model's continuation (KT27 / KJ27) and the image-free helpers are the 11-15 ones (the note's line by      
   D17b/DU/Tr2/Sp/PA_mut.mut_line: U_mutT's hand point). tailJ27 and tail27A are FITTED to the r2 statements:
     - the join A27_J (+ 0x4cb8): a2 = the kind string (A27_tailA.kstr27), a3 = mode, t2 = len, a5 = off, a7 = the
       mask, s2 = kind, s3 = the flag kf, s4 = newn, s5 = n, s6 = the copy; s7 / s9 / s10 / s11 as arm_regsA;
     - the copy's call (__asan_memcpy, from A27_zsiteA.zsite27_postA): a1 = s2 = the source, s4 = newn, s5 = n, s6 =
       the payload, s8 = lm; the frame words (r2 ascrA): 136 = l16's high byte << 8, 144 = lm + 1, 152 = off, 160 =
       newn, 168 = the mask, 176 = the kind, 248 = the mode, 424 = the op index 27, 456 = SHB;
     - the modes by the r2 a27o_s7 / a27o_j1 / A27_fillA (a27o_fpre, a27o_floop, a27o_fend: the fill picks the kind
       string itself and joins A27_J), the note / report / hput by the r2 a27o_j / a27o_n / a27o_r, the way out by
       a27o_h and A27_exA.exit27M (r2: + 0x5658 and the shared clamp).
   Rules applied by                 (port/tlA.rules) before the hand fit: H_flag dropped; U_mutT -> PA_mut; U_vnote ->
   D17b/DU/Tr2/Sp/U_vnote. The 11-15 header follows. *)
(*        (                ),             ARM 27 (op_mutate) on the ASan ORIGINAL image, over the contract set r4:
   THE TAIL OF THE TOP: from the return of the inlined dsl_zalloc's stitch (A27_zsiteA.zsite27A: the machine at
   `__asan_memcpy`'s entry, the frame word 144 stored) to the contract's clamp post.
     KT27 / KJ27: the model's continuation after dsl_dup's grant (DslZlibD.op_mutateD's last lines, with the note's
       line as U_mutT.mut_line);
     tailJ27: from target_run + 0x4f08 (the join of the three modes): the note (A_nsiteSo), the report (A_rsiteSo),
       dsl_hput (A_hsiteS), s6 = 0, the way out (A27_exA.exit27M). The copy's bytes ride across the note and the
       report by A_noteKeepA.note_keeps_heap_bytesA (hypothesis FHB, as A10_tailA has it);
     tail27A: the grant (A27_axA.ax27_grant), the frame word 144 (A8_axA.ax8A_wrW), the copy (A27_axA.ax27_mc from
       the slot's library payload: LR_BYTES at the invariant's old-arena library), then mode 0 (the flip:
       A8_axA.ax8A_wr), mode 1, mode 2 (the fill: A27_fillA's loop, A27_axA.ax27_fill), each into tailJ27.
   Section hypotheses: the laws and client ranges (the head's texts), AMC, LR_BYTES, LR_ZSTRM (the patched top's
   text), the three sites NSITE / RSITE / HPUT, FHB.
   OWED BULLETS OF THE CONTRACT SET, WRITTEN: HPUT's `sp <= ac_sp F - 32`; the copy's `sp <= ac_sp F - 32` (SPC);
   the note's and the report's premises are the set's stronger ones.
   (The 11-15 build note is dropped: this r2 edition's build is in its INDEX row.) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Printf_model Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameShA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit CalleeF6a FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD DslZlibD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ByteFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import USpVm U_u8 U_u32 H_u16 H_bounded.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require H_fill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp Require PA_mut U_vnote.   (*            U_mutT's four names (               ); r2 U_vnote *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import A8_modelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_axA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA A_zallocA A_hsiteS A_hsiteA ArmKit25A ArmKitM1A ArmReadA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_inlrdPA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASegKitA ATopKitA AFrameWA ASpKitS ASpPres A_tr_tailA A_tr_closeA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A38_kitA.                                                     
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_nsiteS A_nsiteSo A_rsiteS A_rsiteSo A_noteKeepA A_hputA A_stgFA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A27_pcA A27_tailA A27_fillA A27_zsiteA A27_exA A27_axA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_copyTA.   (*       's mf0_hput_shapeA (pf-r4 74218dbb) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA A_zinlA A_sitesA A_ksiteA ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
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
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le.
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.
#[local] Abbreviation evtF_done := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
#[local] Abbreviation zgrantA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zgrantA.
#[local] Abbreviation zgrowA_c := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.zgrowA_c.
#[local] Abbreviation mf := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.mf.
#[local] Abbreviation PA_s := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_s.
#[local] Abbreviation PA_u := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_u.
#[local] Abbreviation PA_lu := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_lu.
Local Notation wz z := (Z_to_bv 64 z).
(* the two zlength constants and DslBytes.byte, unfolded for lia (the patched DUA/Sp/A27_mutA's zlP) *)
Local Ltac zlP := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength,
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength in *.

(* ===================================================================== *)
(** ** the model's continuation after dsl_dup's grant                     *)
(* ===================================================================== *)
Section KT27.
  Local Open Scope dmd_scope.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.

  (** from the join: the note, the report, dsl_hput, DSL_OK *)
  Definition KJ27 (kf : bool) (mode hn off LN mask newn : Z) (copy' : list Z)
      : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj Z :=
    znote psa_so set_so_psa (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp.PA_mut.mut_line kf mode hn off LN mask) ;;;
    zreport psa_so set_so_psa (DslBytes.s "  out"%string) 0 copy' ;;;
    _ <- DslPrimD.dsl_hput DslZlib.Lz (@z_killD PStateA aptrA zkill_def zkill_inf) (1 + Z.b2z kf)
           (Some (obj_of_kind (1 + Z.b2z kf) copy')) newn ;;
    ret DSL_OK.

  (** from the copy: the mode's edit, then the join *)
  Definition KT27 (kf : bool) (mode hn off len mask newn : Z) (copy : list Z)
      : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj Z :=
    r <- (if mode =? 0 then
            ret (set_nthN (Z.to_N off) copy (Z.lxor (nthN (Z.to_N off) copy 0) mask), 0)
          else if mode =? 2 then
            (fb <- dsl_fill (Z.to_N (if newn - off <? len then newn - off else len)) ;;
             ret (firstn (Z.to_nat off) copy ++ fb
                  ++ skipn (Z.to_nat (off + (if newn - off <? len then newn - off else len))) copy,
                  if newn - off <? len then newn - off else len))
          else ret (copy, len)) ;;
    let '(copy', lenr) := r in
    KJ27 kf mode hn off (if mode =? 2 then lenr else 0) mask newn copy'.
End KT27.

(* ===================================================================== *)
(** ** image-free helpers (the patched DUA/Sp/A27_mutA's, their words)    *)
(* ===================================================================== *)
(** what a note keeps of the D-state *)
Lemma vnote_keep27 : forall l (d : DS),
  d_arena (A_nsiteS.vnote_dA true l d) = d_arena d /\ d_h (A_nsiteS.vnote_dA true l d) = d_h d
  /\ d_t (A_nsiteS.vnote_dA true l d) = d_t d /\ d_prog (A_nsiteS.vnote_dA true l d) = d_prog d
  /\ d_pc (A_nsiteS.vnote_dA true l d) = d_pc d /\ d_fe (A_nsiteS.vnote_dA true l d) = d_fe d
  /\ d_out_bytes (A_nsiteS.vnote_dA true l d) = d_out_bytes d + zlength l.
Proof.
  intros l d. unfold A_nsiteS.vnote_dA. cbv zeta.
  destruct (d_terse d); [repeat split; reflexivity|]. destruct (262144 <? _); repeat split; reflexivity.
Qed.

Lemma wsr_rng27 : forall RNG P n, 0 <= P -> 0 < n -> P + n <= 2 ^ 47 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng RNG P n ->
  rng RNG (shadow_of P) (Z.of_nat (nshz P n)).
Proof.
  intros RNG P n P0 N0 PH W. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng in W.
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact W| |];
    rewrite ?nshz_val by lia;
    unfold shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, SHB;
    rewrite ?Z.shiftr_div_pow2 by (Z.div_mod_to_equations; lia); change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
Qed.

(** one byte of a byte-array cell, as its own cell *)
Lemma rw_cells_CB_C1_27 : forall (m : mem) A n (bs : list byte) i b, rw_cells psegs m A [CB n bs] ->
  nth_error bs i = Some b -> rw_cells psegs m (A + Z.of_nat i) [C1 b].
Proof.
  intros m A n bs i b [[WF (H0 & H1 & HB)] (W0 & W1 & HW)] E.
  cbn [cells_wf cell_wf] in WF. destruct WF as [WL _].
  cbn [cells_bytes cbytes cells_size csize] in H1, HB, W1, HW. rewrite app_nil_r in H1, HB. rewrite Nat.add_0_r in W1, HW.
  assert (LT : (i < length bs)%nat) by (apply nth_error_Some; rewrite E; discriminate).
  split; [split|].
  - cbn [cells_wf cell_wf]. split; exact I.
  - cbn [cells_bytes cbytes app length]. split; [lia|]. split; [change (Z.of_nat (length [b])) with 1; lia|]. intros k Hk.
    assert (k = 0%nat) by (change (length [b]) with 1%nat in Hk; lia). subst k. cbn [nth_error]. rewrite Z.add_0_r. rewrite <- E. apply HB. exact LT.
  - cbn [cells_size csize]. split; [lia|]. split; [lia|]. intros j Hj.
    assert (j = 0) by lia. subst j. rewrite Z.add_0_r. apply (HW (Z.of_nat i)). lia.
Qed.

Lemma nth_error_set_nth_same27 : forall {X : Type} (l : list X) i v, (i < length l)%nat -> nth_error (set_nth i l v) i = Some v.
Proof.
  intros X l i v H. rewrite (nth_error_nth' _ v) by (rewrite length_set_nth; exact H).
  rewrite nth_set_nth_same by exact H. reflexivity.
Qed.
Lemma nth_error_set_nth_other27 : forall {X : Type} (l : list X) i j v, j <> i -> nth_error (set_nth i l v) j = nth_error l j.
Proof.
  intros X l i j v H. destruct (Nat.lt_ge_cases j (length l)) as [L|G].
  - rewrite (nth_error_nth' _ v) by (rewrite length_set_nth; exact L). rewrite (nth_error_nth' l v) by exact L.
    rewrite nth_set_nth_other by exact H. reflexivity.
  - rewrite (proj2 (nth_error_None _ _)) by (rewrite length_set_nth; exact G).
    rewrite (proj2 (nth_error_None _ _)) by exact G. reflexivity.
Qed.

Lemma firstn_In_27 : forall {X : Type} (n : nat) (l : list X) (x : X), In x (firstn n l) -> In x l.
Proof.
  intros X n. induction n as [|n IH]; intros l x H; [destruct H|].
  destruct l as [|y l]; [destruct H|]. cbn [firstn In] in H. destruct H as [<- | H]; [left; reflexivity| right; exact (IH _ _ H)].
Qed.

Lemma fillDA_eq27 : forall n (d : DS), OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.fillDA n d =
  (H_fill.fb_list (N.to_nat n) (d_rng d), sd_rng d (H_fill.fb_last (N.to_nat n) (d_rng d))).
Proof.
  intros n d. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.fillDA. rewrite H_fill.fill_bytes_post. reflexivity.
Qed.

Section Tail27A.
  Context {rc : runConstT}.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := librep.
  #[local] Abbreviation AX8 := (ax8A librep hp AI glob_shzA).
  #[local] Abbreviation HB p A t := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A t).

  Hypothesis LR_FRAMEc : forall m m' d ps LA LBL, LIB m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> LIB m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, LIB m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> LIB m d' ps LA LBL.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
    d_blocks d = d_blocks b -> LIB m b ps LA LBL -> LIB m d ps ((p, A, n) :: LA) LBL.
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrA.d___stack_chk_guard /\ AddrA.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrA.d_ofl_lock /\ (AddrA.d_stdin__buf + 0x20) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrA.img_lo /\ (AddrA.seg1_lo + 0x1000) <= snd iv.
  Hypothesis AMC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memcpy_run6aF.
  (** the library's laws (the patched top's texts): a byte payload's words; a stream payload's block *)
  Hypothesis LR_BYTES : forall m d ps LA LBL i o bs, LIB m d ps LA LBL -> (i < 16)%N ->
    h_p (nthN i (d_h d) h_empty) = Some o -> (o = DslZlib.ZO_raw bs \/ o = DslZlib.ZO_zbuf bs) ->
    h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegs m (nthN i ps 0) (to_bytes bs)
    /\ exists p A t, In (p, A, t) (lib_arenaA LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t.
  Hypothesis LR_ZSTRM : forall m d ps LA LBL i o, LIB m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
    lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arenaA LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t.
  (** the three sites, at the caller's lists *)
  Hypothesis NSITE : A_nsiteSo.note_siteAo_stmt LIB hp AI glob_shzA.
  Hypothesis RSITE : A_rsiteSo.report_siteAo_stmt LIB hp AI glob_shzA.
  Hypothesis HPUT : A_hsiteS.hput_siteA_stmt LIB hp AI glob_shzA zkill_def zkill_inf.
  (** a live heap block lies apart from the fake region (A_noteKeepA's hypothesis) *)
  Hypothesis FHB : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameShA.frame_hb_a AI.

  (* ------------------------------------------------------------------ *)
  (** *** from the join                                                   *)
  (* ------------------------------------------------------------------ *)
  Lemma tailJ27 : forall F RNG RNGj (d d4 dj : DS) sj (m m5 mj : mem) cj LA5 LBL5 (ps4 : list Z) errv
      T Xj hvj sn st h2 fsv (p : aptrA) (A newn : Z) (kf : bool) (mode hn off LN s5v mask : Z) (copy' : list Z)
      FRj fcj (x1 x5 x6 s0 x10 x11 x14 x16 x24 x28 x29 x30 x31 : word),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> cells_size fsv = 104%nat ->
    fpk (ac_L F) RNG RNGj -> fpA F RNGj ->
    AX8 F RNGj m5 d4 d4 LA5 LBL5 ps4 (ac_s1 F) (aframe_cells (ac_fr F) T Xj hvj sn st h2 fsv) 0 dj sj mj cj
      [(p, A, 16 + newn)] errv ->
    ax_424 Xj = Z.of_N 27 -> afkA F m -> presFA AI F (winVA F) m m5 -> mfA 1 d d4 ->
    d_out_bytes d + 239 * 3 < 2^63 -> 0 < zlength (d_prog d) ->
    (4 <= length (d_arena d4))%nat -> mv_arena cj = A ->
    bytes_at psegs mj (A + 16) (to_bytes copy') -> zlength copy' = newn -> 1 <= newn <= 65536 ->
    Forall (fun b => 0 <= b < 256) copy' ->
    (forall (j : N) (ob : zobj), (j < 16)%N -> h_p (nthN j (d_h d4) h_empty) = Some ob -> lib_payload (Some ob) = true ->
        ~ (A <= nthN j ps4 0 < A + (16 + newn))) ->
    (forall (j : N), (j < 16)%N -> h_p (nthN j (d_h d4) h_empty) <> None -> nthN j ps4 0 <> A + 16) ->
    0 <= mode <= 2 -> 0 <= hn < 2^64 -> 0 <= off < 2^64 -> 1 <= mask <= 255 -> 0 <= s5v < 2^64 ->
    (mode = 2 -> LN = s5v) -> (mode <> 2 -> LN = 0) ->
    frm0 fcj ->
    implMDA RNGj (KJ27 zkill_def zkill_inf kf mode hn off LN mask newn copy' dj) sj
      (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG 27%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0)
      (MS (mkR x1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 (wz s5v) s0 (wz (ac_s1 F)) x10 x11
               (wz (A27_tailA.kstr27 (Z.b2z kf))) (wz mode) x14 (wz off) x16 (wz mask)
               (wz (1 + Z.b2z kf)) (wz (Z.b2z kf)) (wz newn) (wz hn) (wz (A + 16)) (wz (shadow_of (ac_fr F)))
               x24 (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) x28 x29 x30 x31)
          FRj (wz A27_pcA.A27_J) fcj None mj (seg_rom psegs)).
  Proof.
    intros F RNG RNGj d d4 dj sj m m5 mj cj LA5 LBL5 ps4 errv T Xj hvj sn st h2 fsv p A newn kf mode hn off LN s5v mask copy'
           FRj fcj x1 x5 x6 s0 x10 x11 x14 x16 x24 x28 x29 x30 x31
           AOK ESP FSV FPK FPj AXj E424 AK PR05 MF14 OB PLP AR4 EMAj BQj ZLj NR FBj HAND1 HAND2 MR HR OR MKR S5R LN2 LN0 FCj.
    subst newn.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM & VAB
                       & SMF0 & SMF32 & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    destruct (A38_kitA.layout38A F AOK ESP) as ((LO1 & S47 & ATL & S10) & _ & VLO).
    pose proof AXj as (MOj & AFj & _ & _ & PR5j & EHj & ETj & EBj & EAj & MFj0 & DIj & PWSj & LRj & ABOj).
    cbn [app] in MOj. cbn [map app fst snd] in EAj.
    set (t := 16 + zlength copy') in *.
    assert (FSZw : Z.of_nat (cells_size (aframe_cells (ac_fr F) T Xj hvj sn st h2 fsv)) = 704)
      by (rewrite (aframe_cells_size _ _ _ _ _ _ _ _ FSV); reflexivity).
    assert (LNR : 0 <= LN < 2^64)
      by (destruct (Z.eq_dec mode 2) as [E2|E2]; [rewrite (LN2 E2); exact S5R| rewrite (LN0 E2); lia]).
    assert (ELN : (if mode =? 2 then s5v else 0) = LN)
      by (destruct (Z.eqb_spec mode 2) as [E2|E2]; [symmetry; exact (LN2 E2)| symmetry; exact (LN0 E2)]).
    set (l1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp.PA_mut.mut_line kf mode hn off LN mask).
    assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp.PA_mut.mut_line_len).
    pose proof MOj as (Vj & RELj & WFj & CHj & SCRj & HPj & _).
    fold (LBa F ((p, A, t) :: LA5) LBL5) in HPj.
    assert (PCj : d_pc dj <= d_fe dj) by (pose proof (vw_cur _ WFj) as (_ & Xc & _); exact Xc).
    assert (INQ : In (p, A, t) (ac_lb F ++ ((p, A, t) :: LA5) ++ LBL5)) by (apply in_or_app; right; left; reflexivity).
    assert (INQL : In (HB p A t) (LBa F ((p, A, t) :: LA5) LBL5))
      by (change (HB p A t) with (to_ablock (p, A, t)); apply In_LBa_l; exact INQ).
    pose proof (blkA_range AI _ _ _ F _ LBL5 mj (p, A, t) HPj INQ) as (BK & BS & BT).
    unfold ab3_addr, ab3_size in BK, BS, BT. cbn [fst snd] in BK, BS, BT.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
    assert (LTB : Z.of_nat (length (to_bytes copy')) = zlength copy') by (unfold to_bytes; rewrite length_map; reflexivity).
    (* the model frame, the meters *)
    assert (MFj : mf 1 d dj).
    { apply ATopKitA.mf_of_mfA. replace 1 with (1 + 0) by reflexivity. eapply mfA_trans; [exact MF14| exact MFj0| lia| lia]. }
    assert (OBj : d_out_bytes dj + 239 * 2 < 2^63).
    { pose proof (mfa_out_bytes _ _ _ MF14) as O1. pose proof (mfa_out_bytes _ _ _ MFj0) as O2. lia. }
    assert (PLPj : 0 < zlength (d_prog dj)) by (rewrite (mfa_prog _ _ _ MFj0), (mfa_prog _ _ _ MF14); exact PLP).
    assert (PRj : presFA AI F (winVA F) m mj) by (eapply (ASpPres.presFA_trans AI F); [exact PR05| exact PR5j]).
    assert (R1S : forall o RNGx, 0 <= o -> o + 8 <= 672 -> fpA F RNGx -> rng RNGx (ac_s1 F + o) 8).
    { intros o RNGx O1 O2 (FSTKx & _).
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTKx| unfold ARM_STACK_A in *; lia| lia]. }
    assert (SP16 : ac_s1 F mod 16 = 0) by (clear - A32 ESPn; Z.div_mod_to_equations; lia).
    (* ==== a27o_j ; the note ==== *)
    unfold KJ27.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (A27_tailA.a27o_j FRj fcj (ac_s1 F) (V_A F) _ RNGj mj mode s5v); [ exact MR | exact S5R | ].
    rewrite ELN.
    apply evtF_done.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (NSITE F RNGj dj sj mj cj ((p, A, t) :: LA5) LBL5 errv
                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zfmts.ZF_mutate_kind l1
                [PA_s (if kf then DslBytes.s "zbuf"%string else DslBytes.s "raw"%string); PA_u mode; PA_lu hn; PA_lu off;
                 PA_lu LN; PA_u mask]
                A27_pcA.A_FMT_mutate27 (ac_s1 F) []).
      - exact AOKs.
      - exact FPj.
      - exact MOj.
      - exact SMF0.
      - exact SMF3.
      - (* the note's stack room *) unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A. lia.
      - (* the set's frame-top form *) unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength. cbn [length Z.of_nat]. lia.
      - exact SP16.
      - cbn [u64s map app]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil. lia.
      - vm_compute. reflexivity.
      - cbn [A_nsiteS.args_staticA A_nsiteS.arg_staticA app].
        split; [destruct kf; vm_compute; reflexivity|].
        split; [split; [lia| rewrite unsigned_lit by lia; apply Z.mod_small; lia]|].
        split; [split; [lia| rewrite unsigned_lit by lia; reflexivity]|].
        split; [split; [lia| rewrite unsigned_lit by lia; reflexivity]|].
        split; [split; [exact LNR| rewrite unsigned_lit by exact LNR; reflexivity]|].
        split; [split; [lia| rewrite unsigned_lit by lia; apply Z.mod_small; lia]| exact I].
      - subst l1. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp.PA_mut.mut_line, DslZlib.nl.
        rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp.PA_mut.udecN_Z by lia.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zconvs.zline_mutate; try lia;
          destruct kf; unfold zlength; cbn [length DslBytes.s]; lia.
      - vm_compute. reflexivity.
      - exact LL1.
      - subst l1. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp.PA_mut.mut_line_bytes.
      - lia.
      - exact FCj. }
    cbv beta. intros [[] d16] s16 RNG16 ms16 (FPK16 & PO16).
    destruct PO16 as (n0 & n1 & n2 & o0 & o1 & o2 & o3 & o4 & o5 & o6 & o7 & n3 & n4 & n5 & n6 & FR16 & fc16 & m16 & ->
                      & FC16 & Ed16 & MO16 & PR16 & MU16 & WM16 & KP16).
    cbn [fst snd] in Ed16 |- *. subst d16.
    pose proof (vnote_keep27 l1 dj) as (K16A & K16H & K16T & K16P & P16 & F16 & O16).
    set (d16 := A_nsiteS.vnote_dA true l1 dj) in *.
    set (c16 := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_vmc 1 cj l1
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_emitted cj (zlength l1))) in *.
    assert (DI16 : dinv d16).
    { subst d16. change (A_nsiteS.vnote_dA true l1 dj)
        with (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.vnote_d true l1 dj).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.vnote_d_dinv; [lia| lia| exact DIj]. }
    assert (MF16 : mf 2 d d16).
    { replace 2 with (1 + 1) by reflexivity.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.mf_trans; [exact MFj| | lia| lia].
      subst d16. change (A_nsiteS.vnote_dA true l1 dj)
        with (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.vnote_d true l1 dj).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.vnote_d_mf; [lia| exact PCj]. }
    assert (EC16 : mv_arena c16 = mv_arena cj /\ pws c16 = pws cj)
      by (subst c16; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_vmc; destruct cj; split; reflexivity).
    destruct EC16 as (EMA16 & EPW16).
    assert (AF16 : rw_cells psegs m16 (ac_s1 F) (aframe_cells (ac_fr F) T Xj hvj sn st h2 fsv))
      by (eapply (ATopKitA.keep_cells20 mj m16 (ac_s1 F) (ac_s1 F)); [lia| lia| exact KP16| exact AFj]).
    assert (BQ16 : bytes_at psegs m16 (A + 16) (to_bytes copy')).
    { eapply (A_noteKeepA.note_keeps_heap_bytesA AI FHB F ((p, A, t) :: LA5) LBL5 RNGj (psa_m sj) mj m16 (ac_s1 F) (p, A, t));
        [ exact AOKs | lia | exact HPj | exact INQ | exact MU16
        | unfold ab3_addr; cbn [fst snd]; lia
        | unfold ab3_addr, ab3_size; cbn [fst snd]; rewrite LTB; subst t; lia
        | exact BQj ]. }
    assert (FP16 : fpA F RNG16)
      by exact (fpA_fpk_mi LIB hp AI glob_shzA F RNGj RNG16 RNGj dj sj mj cj _ LBL5 errv MOj AOKs FPK16 FPj).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FPK FPK16) as FPK0_16.
    (* ==== a27o_n ; the report ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (A27_tailA.a27o_n FR16 fc16 (ac_s1 F) (V_A F) _ RNG16 m16).
    apply evtF_done.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    pose proof MO16 as (_ & _ & _ & _ & _ & HP16 & _). fold (LBa F ((p, A, t) :: LA5) LBL5) in HP16.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ _ p A t (A + 16) (zlength copy') HP16 INQL
                ltac:(lia) ltac:(subst t; lia) ltac:(lia)) as (SHQ16 & AWQ16 & RQ16 & WSQ16).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (RSITE F RNG16 d16 s16 m16 c16 ((p, A, t) :: LA5) LBL5 errv (DslBytes.s "  out"%string) copy'
                A27_pcA.A_STR_out27 (A + 16) 0 (ac_s1 F) (wz 0)).
      - exact AOKs.
      - exact FP16.
      - exact MO16.
      - exact SMF0.
      - exact SMF3.
      - unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A. lia.
      - (* the set's frame-top form *) lia.
      - exact SP16.
      - vm_compute. reflexivity.
      - vm_compute. discriminate.
      - lia.
      - rewrite unsigned_lit by lia. reflexivity.
      - exact FBj.
      - exact BQ16.
      - intros _. exact SHQ16.
      - lia.
      - subst t. lia.
      - left. subst t. lia.
      - exact RQ16.
      - apply wsr_rng27; [lia| lia| subst t; lia| exact WSQ16].
      - lia.
      - exact FC16. }
    cbv beta. intros [[] d17] s17 RNG17 ms17 (FPK17 & PO17).
    destruct PO17 as (n0' & n1' & n2' & r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & n3' & n4' & n5' & n6' & FR17 & fc17 & m17 & ->
                      & FC17 & Ed17 & MO17 & PR17 & MU17 & WM17 & KP17).
    cbn [fst snd] in Ed17 |- *. subst d17.
    set (l2 := report_line (DslBytes.s "  out"%string) 0 copy') in *.
    assert (LL2 : 1 <= zlength l2 <= 239).
    { subst l2. apply ATopKitA.report_line_lenA. vm_compute. lia. }
    pose proof (vnote_keep27 l2 d16) as (K17A & K17H & K17T & K17P & P17 & F17 & O17).
    set (d17 := A_nsiteS.vnote_dA true l2 d16) in *.
    set (c17 := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_vmc 1 c16 l2
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_emitted c16 (zlength l2))) in *.
    assert (PC16 : d_pc d16 <= d_fe d16) by (rewrite P16, F16; exact PCj).
    assert (PC17 : d_pc d17 <= d_fe d17) by (rewrite P17, F17; exact PC16).
    assert (DI17 : dinv d17).
    { subst d17. change (A_nsiteS.vnote_dA true l2 d16)
        with (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.vnote_d true l2 d16).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.vnote_d_dinv;
        [clear - LL2; zlP; cbv delta [DslBytes.byte] in *; lia| lia| exact DI16]. }
    assert (MF17 : mf 3 d d17).
    { replace 3 with (2 + 1) by reflexivity.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.mf_trans; [exact MF16| | lia| lia].
      subst d17. change (A_nsiteS.vnote_dA true l2 d16)
        with (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.vnote_d true l2 d16).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.vnote_d_mf;
        [clear - LL2; zlP; cbv delta [DslBytes.byte] in *; lia| exact PC16]. }
    assert (EC17 : mv_arena c17 = mv_arena c16 /\ pws c17 = pws c16)
      by (subst c17; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_vmc; destruct c16; split; reflexivity).
    destruct EC17 as (EMA17 & EPW17).
    assert (AF17 : rw_cells psegs m17 (ac_s1 F) (aframe_cells (ac_fr F) T Xj hvj sn st h2 fsv))
      by (eapply (ATopKitA.keep_cells20 m16 m17 (ac_s1 F) (ac_s1 F)); [lia| lia| exact KP17| exact AF16]).
    assert (BQ17 : bytes_at psegs m17 (A + 16) (to_bytes copy')).
    { eapply (A_noteKeepA.note_keeps_heap_bytesA AI FHB F ((p, A, t) :: LA5) LBL5 RNG16 (psa_m s16) m16 m17 (ac_s1 F) (p, A, t));
        [ exact AOKs | lia | exact HP16 | exact INQ | exact MU17
        | unfold ab3_addr; cbn [fst snd]; lia
        | unfold ab3_addr, ab3_size; cbn [fst snd]; rewrite LTB; subst t; lia
        | exact BQ16 ]. }
    assert (FP17 : fpA F RNG17)
      by exact (fpA_fpk_mi LIB hp AI glob_shzA F RNG16 RNG17 RNG16 d16 s16 m16 c16 _ LBL5 errv MO16 AOKs FPK17 FP16).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FPK0_16 FPK17) as FPK0_17.
    (* ==== a27o_r ; dsl_hput: route X's          is the old-arena library of the invariant ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (A27_tailA.a27o_r FR17 fc17 (ac_s1 F) (V_A F) _ RNG17 m17).
    apply evtF_done.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    replace (wz (A + 16)) with (wz (mv_arena c17 + 16)) by (rewrite EMA17, EMA16, EMAj; reflexivity).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (HPUT F RNG17 d17 s17 m17 c17 ((p, A, t) :: LA5) LBL5 errv (1 + Z.b2z kf)
                (DslZlib.obj_of_kind (1 + Z.b2z kf) copy') copy' p t (d_arena d4) mj d4 ps4 LBL5
                (ac_s1 F) (aframe_cells (ac_fr F) T Xj hvj sn st h2 fsv)).
      - exact AOKs.
      - exact FP17.
      - exact MO17.
      - exact DI17.
      - rewrite K17P, K16P. exact PLPj.
      - exact AF17.
      - rewrite FSZw. lia.
      - (* OWED BY THE CONTRACT SET: sp <= ac_sp F - 32 *) lia.
      - exact SP16.
      - unfold ARM_STACK_A, KILL_STACK_A. lia.
      - destruct kf; unfold DslZlib.obj_of_kind, K_RAW, K_ZBUF; cbn; [right| left]; split; reflexivity.
      - exact FBj.
      - rewrite K17A, K16A. exact EAj.
      - subst t. lia.
      - rewrite EMA17, EMA16, EMAj. exact BQ17.
      - intros j ob Hj Hp Hl. rewrite EMA17, EMA16, EMAj, EPW17, EPW16, PWSj. rewrite K17H, K16H, EHj in Hp.
        exact (HAND1 j ob Hj Hp Hl).
      - exact AR4.
      - intros j Hj Hn. rewrite EMA17, EMA16, EMAj, EPW17, EPW16, PWSj. rewrite K17H, K16H, EHj in Hn.
        exact (HAND2 j Hj Hn).
      - exact LRj.
      - rewrite K17T, K16T. symmetry. exact ETj.
      - unfold A27_pcA.A27_RET_HPUT. rewrite unsigned_lit by (cbn; lia). reflexivity.
      - exact FC17. }
    cbv beta. intros [slot18 d18] s18 RNG18 ms18 (FPK18 & PO18).
    unfold A_hsiteS.hputA_postA in PO18. cbv beta iota in PO18.
    destruct PO18 as (ra18 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8 & q9 & q10 & q11 & q12 & q13 & q14 & FR18 & fc18 & m18
                      & dk & c18 & -> & FC18 & MC18 & FRC18 & PR18 & Eslot & KFR & DIK & Ed18 & DI18 & WMh).
    cbn [fst snd].
    assert (MF18 : mf 3 d d18).
    { rewrite Ed18. replace 3 with (3 + 0) by reflexivity.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.mf_trans; [exact MF17| | lia| lia].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_copyTA.mf0_hput_shapeA; [exact KFR| exact PC17]. }
    assert (FP18 : fpA F RNG18)
      by exact (fpA_fpk_mi LIB hp AI glob_shzA F RNG17 RNG18 RNG17 d17 s17 m17 c17 _ LBL5 errv MO17 AOKs FPK18 FP17).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FPK0_17 FPK18) as FPK0_18.
    (* ==== ret DSL_OK: s6 = 0 (a27o_h) and the way out ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_retD'.
    eapply (A27_tailA.a27o_h FR18 fc18 (ac_s1 F) (V_A F) _ RNG18 m18).
    eapply (A27_exA.exit27M LIB hp AI glob_shzA F RNG RNG18 d d18 s18 m m18 c18 T Xj hvj sn st h2 fsv DSL_OK 3 FR18 fc18);
      [ exact AOK | exact ESP | exact FSV | exact FPK0_18 | exact FP18 | exact MC18 | exact FRC18 | exact E424
      | exact AK
      | eapply (ASpPres.presFA_trans AI F); [exact PRj|];
        eapply (ASpPres.presFA_trans AI F); [exact PR16|];
        eapply (ASpPres.presFA_trans AI F); [exact PR17| exact PR18]
      | exact DI18 | exact MF18 | lia | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia
      | unfold DSL_OK; lia | exact FC18 ].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** *** from the copy's call                                            *)
  (* ------------------------------------------------------------------ *)
  Lemma tail27A : forall F RNG RNG4 RNG9 (d d4 d8 : DS) s4 s9 (m m5 m10 mP m11 : mem) c4 c8 LA5 LBL5 errv5
      T X3 sn st h2 fsv (p : aptrA) (A : Z) (i : N) (o : zobj) (bs : list Z)
      (kf : bool) (mode hn off len mask newn c0v c1v pv : Z) FR4 fc4
      (t0 t1 t2 s0 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> cells_size fsv = 104%nat ->
    fpk (ac_L F) RNG RNG4 -> fpA F RNG4 -> fp_le RNG4 RNG9 ->
    AX8 F RNG4 m5 d4 d4 LA5 LBL5 (pws c4) (ac_s1 F) (aframe_cells (ac_fr F) T X3 (wz hn) sn st h2 fsv) 0 d8 s4 m10 c8 []
      errv5 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_rawA AI (ac_L F) RNG9 (ac_s1 F) (V_A F) newn (ac_lo F) c8 s4 s9
      (LBa F LA5 LBL5) m10 mP p A ->
    munch [(ac_s1 F + 144, ac_s1 F + 152)] mP m11 -> wmono psegs mP m11 -> mem_inv psegs m11 ->
    rw_cells psegs m11 (ac_s1 F + 144) [C8 (wz ((c1v * 256 + c0v) mod hn + 1))] ->
    ax_424 X3 = Z.of_N 27 -> ax_248 X3 = mode -> ax_152 X3 = off -> ax_168 X3 = mask -> ax_176 X3 = 1 + Z.b2z kf ->
    afkA F m -> presFA AI F (winVA F) m m5 -> mfA 1 d d4 ->
    d_out_bytes d + 239 * 3 < 2^63 -> 0 < zlength (d_prog d) ->
    (4 <= length LA5)%nat -> (4 <= length (d_arena d4))%nat ->
    (i < 16)%N -> h_p (nthN i (d_h d4) h_empty) = Some o -> (o = DslZlib.ZO_raw bs \/ o = DslZlib.ZO_zbuf bs) ->
    pv = nthN i (pws c4) 0 -> hn = zlength bs -> hn < 2^64 -> Forall (fun b => 0 <= b < 256) bs ->
    0 <= mode <= 2 -> 1 <= newn <= 65536 -> newn <= hn ->
    0 <= off -> off <= newn -> (mode <> 1 -> off < newn) ->
    1 <= mask <= 255 -> 0 <= c0v < 256 -> 0 <= c1v < 256 -> len = (c1v * 256 + c0v) mod hn + 1 ->
    frm0 fc4 ->
    implMDA RNG9 (KT27 zkill_def zkill_inf kf mode hn off len mask newn (zfirstn newn bs) (zgrantA d8 p (16 + newn))) s9
      (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG 27%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0)
      (MS (mkR (wz A27_pcA.A27_RET_MC) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 (wz (ac_s1 F)) (wz (A + 16))
               (wz pv) (wz newn) (wz (c1v * 256)) a4 a5 a6 a7 (wz pv) (wz (Z.b2z kf)) (wz newn) (wz hn) (wz (A + 16))
               (wz (shadow_of (ac_fr F))) (wz ((c1v * 256 + c0v) mod hn)) (wz (V_A F + 576)) (wz (V_A F))
               (wz (V_A F + 192)) t3 t4 t5 t6)
          FR4 (wz AddrA.f___asan_memcpy) fc4 None m11 (seg_rom psegs)).
  Proof.
    intros F RNG RNG4 RNG9 d d4 d8 s4 s9 m m5 m10 mP m11 c4 c8 LA5 LBL5 errv5 T X3 sn st h2 fsv p A i o bs
           kf mode hn off len mask newn c0v c1v pv FR4 fc4 t0 t1 t2 s0 a4 a5 a6 a7 t3 t4 t5 t6
           AOK ESP FSV FPK4 FP4 FPLE9 AX10 RAW MU11 WM11 MI11 C144n E424 E248 E152 E168 E176 AK PR05 MF14 OB PLP L4 AR4
           Hi Ho OBo EPV EHN HN64 FBS MR NR NH O0 ON OL MKR C0R C1R ELEN FC4.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM & VAB
                       & SMF0 & SMF32 & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    destruct (A38_kitA.layout38A F AOK ESP) as ((LO1 & S47 & ATL & S10) & _ & VLO).
    unfold ARM_STACK_A in LO1.   (*           (r2): lia sees ARM_STACK_A as an atom otherwise *)
    assert (S32 : 2 ^ 32 <= ac_s1 F) by (clear - LO1 ATL AL; lia).
    set (lm := (c1v * 256 + c0v) mod hn) in *.
    assert (LMR : 0 <= lm < hn /\ lm < 65536).
    { pose proof (Z.mod_pos_bound (c1v * 256 + c0v) hn ltac:(lia)) as M1.
      pose proof (Z.mod_le (c1v * 256 + c0v) hn ltac:(lia) ltac:(lia)) as M2. subst lm. lia. }
    set (t := 16 + newn) in *.
    set (COPY := zfirstn newn bs).
    set (dP := zgrantA d8 p t). set (cP := zgrowA_c c8 A t).
    assert (LBS : Z.of_nat (length bs) = hn) by (rewrite EHN; reflexivity).
    assert (LCOPY : length COPY = Z.to_nat newn) by (subst COPY; unfold zfirstn; rewrite length_firstn; lia).
    assert (LTB : length (to_bytes COPY) = Z.to_nat newn) by (unfold to_bytes; rewrite length_map; exact LCOPY).
    assert (ZLC : zlength COPY = newn) by (unfold zlength; rewrite LCOPY; lia).
    assert (FBC : Forall (fun b => 0 <= b < 256) COPY).
    { subst COPY. unfold zfirstn. apply Forall_forall. intros x Hx. apply (proj1 (Forall_forall _ _) FBS).
      exact (firstn_In_27 _ _ _ Hx). }
    assert (FSZw : forall X', Z.of_nat (cells_size (aframe_cells (ac_fr F) T X' (wz hn) sn st h2 fsv)) = 704)
      by (intros X'; rewrite (aframe_cells_size _ _ _ _ _ _ _ _ FSV); reflexivity).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_le_r _ _ _ _ FPK4 FPLE9) as FPK9.
    assert (SP16 : ac_s1 F mod 16 = 0) by (clear - A32 ESPn; Z.div_mod_to_equations; lia).
    (* ==== 1. the grant: the invariant with the granted block as the one new block ==== *)
    assert (GR : AX8 F RNG9 m5 d4 d4 LA5 LBL5 (pws c4) (ac_s1 F) (aframe_cells (ac_fr F) T X3 (wz hn) sn st h2 fsv) 0
                   dP s9 mP cP [(p, A, t)] errv5
                 /\ rw_cells psegs mP (A + 16) [CB (Z.to_nat newn) (repeat (Z_to_bv 8 0) (Z.to_nat newn))]
                 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock_range A t
                 /\ d_live d8 + t <= 4194304
                 /\ presFA AI F (winVA F) m10 mP).
    { eapply (A27_axA.ax27_grant LIB hp AI glob_shzA) with (RNG := RNG4) (m := m10);
        first [ exact LR_FRAMEc | exact LR_VM | exact LR_ARENA | exact GS_ACI | exact ACI_FILE | exact ACI_BUF
              | exact ACI_DSLC | exact ACI_ERRNO | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV | exact ACI_SSP
              | exact ACI_BUFH | exact ACI_RSEG | exact AX10 | exact AOKs | exact FPLE9 | exact RAW | lia ]. }
    destruct GR as (AXP & BPP & BRP & LOKP & PR10P).
    pose proof AXP as (MOP & FRMP & _).
    cbn [app] in MOP.
    pose proof MOP as (_ & _ & _ & _ & _ & HPP & _). fold (LBa F ((p, A, t) :: LA5) LBL5) in HPP.
    assert (INQ : In (p, A, t) (ac_lb F ++ ((p, A, t) :: LA5) ++ LBL5)) by (apply in_or_app; right; left; reflexivity).
    pose proof (blkA_range AI _ _ _ F _ LBL5 mP (p, A, t) HPP INQ) as (BK & BS & BT).
    unfold ab3_addr, ab3_size in BK, BS, BT. cbn [fst snd] in BK, BS, BT.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
    destruct (pre_blkA AI F RNG9 s9 [(p, A, t)] LA5 LBL5 mP (p, A, t) AOKs HPP (or_introl eq_refl)) as (PB0 & PBT & PBV).
    unfold ab3_addr, ab3_size in PB0, PBT, PBV. cbn [fst snd] in PB0, PBT, PBV.
    assert (BLK : 0 < A /\ A + t <= ATOP /\ A + t + 4096 <= ac_s1 F /\ A + 16 + newn < 2 ^ 47
                  /\ (A + t <= V_A F \/ V_A F + VSIZE <= A))
      by (clear - PB0 PBT PBV BK ATL LO1 AH; subst t; unfold A_V_SIZE, VSIZE, ARM_STACK_A in *; lia).
    (* ==== 2. the frame word 144 := lm + 1 ==== *)
    set (X4 := AFrameWA.ascr_set144 X3 (lm + 1)).
    assert (AF11 : aframeA F T X4 (wz hn) sn st h2 fsv m11).
    { apply (AFrameWA.aframe_setsA F T X3 X4 (wz hn) sn st h2 fsv [(ac_s1 F + 144, ac_s1 F + 152)] mP m11
               [(18%nat, lm + 1)] FSV FRMP MU11 WM11).
      - cbn [map fst]. repeat (apply List.NoDup_cons; [cbn [In]; lia|]). apply List.NoDup_nil.
      - apply List.Forall_cons;
          [cbv beta; split; [cbn [fst]; lia| cbn [fst snd]; eapply A27_exA.rwc_eq27; [exact C144n| cbn; lia]]|].
        apply List.Forall_nil.
      - intros i0 Hi0 NI0. cbn [map fst In] in NI0. cbn [disjoint_from]. clear - Hi0 NI0. repeat split; try exact I; lia.
      - cbn [disjoint_from]. repeat split; try exact I; lia.
      - reflexivity. }
    assert (AX11 : AX8 F RNG9 m5 d4 d4 LA5 LBL5 (pws c4) (ac_s1 F) (aframe_cells (ac_fr F) T X4 (wz hn) sn st h2 fsv) 0
                     dP s9 m11 cP [(p, A, t)] errv5).
    { eapply (ax8A_wrW LIB hp AI glob_shzA) with (W := [(ac_s1 F + 144, ac_s1 F + 152)]) (S := []);
        first [ exact LR_FRAMEc | exact LR_VM | exact LR_ARENA | exact GS_ACI | exact ACI_FILE | exact ACI_BUF
              | exact AXP | exact AOKs | exact L4 | exact MU11 | exact WM11 | exact MI11 | exact AF11
              | (intros iv [])
              | (repeat (apply List.Forall_cons; [left; cbn [fst snd]; lia|]); apply List.Forall_nil)
              | (rewrite !(aframe_cells_size _ _ _ _ _ _ _ _ FSV); reflexivity) ]. }
    clear AXP MOP FRMP HPP.
    (* ==== 3. the copy: __asan_memcpy(A + 16, pv, newn) from the slot's library payload ==== *)
    pose proof AX11 as (MO11 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LR11 & _).
    destruct (LR_BYTES m11 d4 (pws c4) LA5 LBL5 i o bs LR11 Hi Ho OBo) as (_ & BYT11 & pS & AS & tS & INS & EPS & TS).
    rewrite <- EPV in BYT11, EPS.
    assert (RD11 : rdn psegs m11 (wz pv) (Z.to_nat newn) = Some (to_bytes COPY)).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_rdn psegs m11 pv (to_bytes bs) 0 (Z.to_nat newn) BYT11
                    ltac:(unfold to_bytes; rewrite length_map; lia)) as Xr.
      replace (pv + Z.of_nat 0) with pv in Xr by lia. cbn [skipn] in Xr.
      unfold to_bytes in Xr |- *. subst COPY. unfold zfirstn. rewrite firstn_map in Xr. exact Xr. }
    assert (BP11 : rw_cells psegs m11 (A + 16) [CB (Z.to_nat newn) (repeat (Z_to_bv 8 0) (Z.to_nat newn))]).
    { eapply rw_cells_transport; [exact BPP| exact MU11| exact WM11|]. cbn [disjoint_from cells_size csize].
      split; [| exact I]. rewrite Nat.add_0_r, Z2Nat.id by lia. clear - BLK NR. subst t. lia. }
    assert (INSo : In (pS, AS, tS) (ac_lb F ++ LA5 ++ LBL5))
      by (apply in_or_app; right; apply in_or_app; left; exact (In_lib_arenaA _ _ INS)).
    assert (FP9 : fpA F RNG9)
      by exact (fpA_fpk_mi LIB hp AI glob_shzA F RNG4 RNG9 RNG9 dP s9 m11 cP _ LBL5 errv5 MO11 AOKs FPLE9 FP4).
    assert (SRC1 : AS <= pv) by lia.
    assert (SRC2 : pv + newn <= AS + tS) by lia.
    assert (N0 : 0 < newn) by lia.
    assert (NT : 16 + newn <= t) by (subst t; lia).
    assert (SPA : ac_lo F + 8192 <= ac_s1 F) by lia.
    assert (SPB : ac_sp F - ARM_STACK_A + 4096 <= ac_s1 F) by (unfold ARM_STACK_A; lia).
    assert (SPC : ac_s1 F <= ac_sp F - 32) by lia.   (* OWED BY THE CONTRACT SET (as A8_axA r4's ax8A_mc) *)
    eapply (A27_axA.ax27_mc LIB hp AI glob_shzA) with (m0 := m5) (d0 := d4) (d2 := d4) (LA2 := LA5) (LBL := LBL5)
      (ps := pws c4) (K := 0) (d := dP) (c := cP) (pe := p) (ne := t) (pre0 := []) (errv := errv5) (F := F)
      (junk := repeat (Z_to_bv 8 0) (Z.to_nat newn)) (bs := to_bytes COPY) (pS := pS) (AS := AS) (tS := tS)
      (frame := aframe_cells (ac_fr F) T X4 (wz hn) sn st h2 fsv);
      try first [ exact LR_FRAMEc | exact LR_VM | exact LR_ARENA | exact GS_ACI | exact ACI_FILE | exact ACI_BUF | exact AMC
                | exact AX11 | exact AOKs | exact FP9 | exact L4 | exact N0 | exact NT | exact LTB | exact INSo
                | exact SRC1 | exact SRC2 | exact RD11 | exact BP11 | exact SPA | exact SPB | exact SPC | exact SP16 ].
    intros m12 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 AX12 _ _ BQC12.
    clear AX11 MO11 LR11 BYT11 RD11 BP11 BPP MU11 WM11 MI11 C144n AF11 PR10P AX10 RAW.
    (* ==== 4. the state at the copy's return ==== *)
    pose proof AX12 as (MO12 & FRM12 & _ & _ & _ & EH12 & ET12 & EB12 & EA12 & MF12 & DI12 & PWS12 & LR12 & ABO12).
    cbn [app] in MO12.
    pose proof MO12 as (V12 & REL12 & WF12 & _ & _ & HP12 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI12 & _).
    fold (LBa F ((p, A, t) :: LA5) LBL5) in HP12.
    assert (AF12 : aframeA F T X4 (wz hn) sn st h2 fsv m12) by exact FRM12.
    pose proof (A27_exA.aframe_lo27 F T X4 (wz hn) sn st h2 fsv m12 AF12) as FLO12.
    (*           (r2 frame words, ArmStmtA.aflo_cells): 144 = lm + 1, 152 = off (word 18, 19); 168 = the mask,
       176 = the kind (word 21, 22); 248 = the mode (31); 456 = SHB (57) *)
    assert (C144p : rw_cells psegs m12 (ac_s1 F + 144) [C8 (wz (ax_144 X4)); C8 (wz (ax_152 X4))])
      by exact (A_tr_closeA.rw_cells_takeA _ _ _ 2 (A_tr_closeA.rw_cells_skipA _ _ _ 18 FLO12)).
    change (ax_144 X4) with (lm + 1) in C144p. change (ax_152 X4) with (ax_152 X3) in C144p. rewrite E152 in C144p.
    assert (C168p : rw_cells psegs m12 (ac_s1 F + 168) [C8 (wz (ax_168 X4)); C8 (wz (ax_176 X4))])
      by exact (A_tr_closeA.rw_cells_takeA _ _ _ 2 (A_tr_closeA.rw_cells_skipA _ _ _ 21 FLO12)).
    change (ax_168 X4) with (ax_168 X3) in C168p. change (ax_176 X4) with (ax_176 X3) in C168p.
    rewrite E168, E176 in C168p.
    assert (C144s : rw_cells psegs m12 (ac_s1 F + 144) [C8 (wz (lm + 1))])
      by exact (AFrameWA.aframe_wordA F T X4 (wz hn) sn st h2 fsv m12 18%nat ltac:(lia) AF12).
    assert (C168s : rw_cells psegs m12 (ac_s1 F + 168) [C8 (wz mask)]).
    { assert (Xc : rw_cells psegs m12 (ac_s1 F + 168) [C8 (wz (ax_168 X4))])
        by exact (AFrameWA.aframe_wordA F T X4 (wz hn) sn st h2 fsv m12 21%nat ltac:(lia) AF12).
      change (ax_168 X4) with (ax_168 X3) in Xc. rewrite E168 in Xc. exact Xc. }
    assert (C248s : rw_cells psegs m12 (ac_s1 F + 248) [C8 (wz mode)]).
    { assert (Xc : rw_cells psegs m12 (ac_s1 F + 248) [C8 (wz (ax_248 X4))])
        by exact (AFrameWA.aframe_wordA F T X4 (wz hn) sn st h2 fsv m12 31%nat ltac:(lia) AF12).
      change (ax_248 X4) with (ax_248 X3) in Xc. rewrite E248 in Xc. exact Xc. }
    assert (C456s : rw_cells psegs m12 (ac_s1 F + 456) [C8 (wz SHB)])
      by exact (AFrameWA.aframe_wordA F T X4 (wz hn) sn st h2 fsv m12 57%nat ltac:(lia) AF12).
    assert (E424x : ax_424 X4 = Z.of_N 27) by exact E424.
    assert (KF01 : Z.b2z kf = 0 \/ Z.b2z kf = 1) by (destruct kf; [right| left]; reflexivity).
    pose proof FP9 as (FSTK9 & _).
    assert (R1S : forall ofs n, 0 <= ofs -> 0 <= n -> ofs + n <= 672 -> rng RNG9 (ac_s1 F + ofs) n).
    { intros ofs n O1 O2 O3.
      (*           (    speed): the floor / top facts only *)
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub;
        [exact FSTK9| clear - LO1 O1 O2 O3; lia| clear - ESPn TOP O1 O2 O3; lia]. }
    assert (INQL : In (HB p A t) (LBa F ((p, A, t) :: LA5) LBL5))
      by (change (HB p A t) with (to_ablock (p, A, t)); apply In_LBa_l; exact INQ).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ _ p A t (A + 16) newn HP12 INQL
                ltac:(lia) ltac:(subst t; lia) ltac:(lia)) as (SHQ & AWQ & RQ & WSQ).
    assert (BQ12 : bytes_at psegs m12 (A + 16) (to_bytes COPY)).
    { destruct BQC12 as [[_ BY] _]. cbn [cells_bytes cbytes] in BY. rewrite app_nil_r in BY. exact BY. }
    assert (BPC12 : rw_cells psegs m12 (A + 16) [CB (length (to_bytes COPY)) (to_bytes COPY)])
      by (rewrite LTB; exact BQC12).
    (* the handles against the new block (dsl_hput's two side conditions), at the old table and words *)
    assert (APART : forall pz Az tz, In (pz, Az, tz) (lib_arenaA LA5) -> A + t <= Az \/ Az + tz <= A).
    { intros pz Az tz INZ.
      apply (A27_axA.new_old_apart27 AI F RNG9 (psa_m s9) p A t [] LA5 LBL5 m12 pz Az tz HP12).
      apply in_or_app; right; apply in_or_app; left; exact (In_lib_arenaA _ _ INZ). }
    assert (HAND1 : forall (j : N) (ob : zobj), (j < 16)%N -> h_p (nthN j (d_h d4) h_empty) = Some ob ->
              lib_payload (Some ob) = true -> ~ (A <= nthN j (pws c4) 0 < A + t)).
    { intros j ob Hj Hp Hl.
      destruct (LR_ZSTRM m12 d4 (pws c4) LA5 LBL5 j ob LR12 Hj Hp Hl) as (pz & Az & tz & INZ & Z1 & Z2).
      pose proof (APART pz Az tz INZ) as D. clear - D Z1 Z2. lia. }
    assert (HAND2 : forall (j : N), (j < 16)%N -> h_p (nthN j (d_h d4) h_empty) <> None -> nthN j (pws c4) 0 <> A + 16).
    { intros j Hj Hn.
      destruct (h_p (nthN j (d_h d4) h_empty)) as [ob|] eqn:Hob; [| contradiction].
      destruct (lib_payload (Some ob)) eqn:Hl.
      - destruct (LR_ZSTRM m12 d4 (pws c4) LA5 LBL5 j ob LR12 Hj Hob Hl) as (pz & Az & tz & INZ & Z1 & Z2).
        pose proof (APART pz Az tz INZ) as D. subst t. clear - D Z1 Z2 NR. lia.
      - assert (OBz : exists bsz, ob = ZO_raw bsz \/ ob = ZO_zbuf bsz).
        { destruct ob as [b|b|z ds|z st0]; cbn in Hl; try discriminate; [exists b; left; reflexivity| exists b; right; reflexivity]. }
        destruct OBz as (bsz & OBz).
        destruct (LR_BYTES m12 d4 (pws c4) LA5 LBL5 j ob bsz LR12 Hj Hob OBz) as (_ & _ & pz & Az & tz & INZ & Z1 & Z2).
        pose proof (APART pz Az tz INZ) as D. unfold zlength in Z2. subst t. clear - D Z1 Z2 NR. lia. }
    assert (PLP12 : 0 < zlength (d_prog dP)) by (rewrite (mfa_prog _ _ _ MF12), (mfa_prog _ _ _ MF14); exact PLP).
    assert (MKB : 0 <= mask < 256) by lia.
    assert (PB47 : 0 <= A + 16 /\ A + 16 + off < 2 ^ 47) by (clear - BLK ON O0; lia).
    unfold KT27.
    assert (MDS : mode = 0 \/ mode = 1 \/ mode = 2) by lia.
    destruct MDS as [M0 | [M1 | M2]].
    3: { (* ======== mode 2: copy[off .. off + len') := len' fill bytes, V's rng word stored back ======== *)
      replace (mode =? 0) with false by (rewrite M2; reflexivity).
      replace (mode =? 2) with true by (rewrite M2; reflexivity).
      cbv iota.
      set (len' := if newn - off <? len then newn - off else len).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG9 _
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.fillDA (Z.to_N len')));
        [intros st0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.dsl_fill_runA|].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.fillD_prstep (Z.to_N len') dP) as PRS.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.fillD_bytes (Z.to_N len') dP) as FBY.
      rewrite fillDA_eq27, Z_N_nat in PRS, FBY |- *. cbn [fst snd] in PRS, FBY |- *.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_retD'. cbn [fst snd]. cbv beta iota.
      set (rg := d_rng dP) in *. set (kk := Z.to_nat len') in *. set (xr := H_fill.fb_last kk rg) in *.
      set (cp := firstn (Z.to_nat off) COPY ++ H_fill.fb_list kk rg ++ skipn (Z.to_nat (off + len')) COPY) in *.
      assert (OFZ : 0 <= off < newn) by (pose proof (OL ltac:(clear - M2; lia)) as OL'; clear - OL' O0; lia).
      assert (LNQ : 1 <= len' <= newn - off /\ len' = Z.min (lm + 1) (newn - off))
        by (subst len'; rewrite ELEN; destruct (Z.ltb_spec (newn - off) (lm + 1)) as [HL|HL]; clear - HL LMR OFZ; lia).
      destruct LNQ as (LNQ & EMN).
      pose proof (vw_rng _ WF12) as XR0. fold rg in XR0.
      pose proof (H_fill.fb_last_range kk rg XR0) as XR. fold xr in XR.
      assert (ERNG : mv_rng cP = rg).
      { subst rg. clear - REL12. unfold vm_rel in REL12. decompose [and] REL12. assumption. }
      assert (MC12 : MemInvAc LIB hp AI glob_shzA F RNG9 dP s9 m12 cP)
        by exact (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG9 dP s9 m12 cP)
                    (ex_intro _ _ (ex_intro _ LBL5 (ex_intro _ errv5 MO12)))).
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmReadA.rd_pre_ofA LIB hp AI glob_shzA F RNG9 dP s9 m12 cP AOKs
                  MC12 PLP12) as (WFC & _).
      destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG9 dP s9 m12 cP _ LBL5 errv5 AOKs FP9 MO12 PLP12)
        as (_ & _ & _ & _ & _ & _ & RVV & _ & FVV & _).
      assert (AM16 : amem_rng (A + 16) newn) by (clear - BLK BK NR; subst t; unfold amem_rng, SHB, HIGHMEM_LO; lia).
      pose proof (wsr_rng27 RNG9 (A + 16) newn ltac:(lia) ltac:(lia) ltac:(clear - BLK; lia) WSQ) as RSQ.
      (* the machine (r2): a27o_s7 (mode 2 -> the fill) ; a27o_fpre ; the loop ; a27o_fend (the kind string, J) *)
      eapply (A27_tailA.a27o_s7 FR4 fc4 (ac_s1 F) (V_A F) _ RNG9 m12 mode mask (A + 16) off 0 (Z.b2z kf) (Z_to_bv 8 0)
                (wz (lm + 1)) (wz (1 + Z.b2z kf)));
        [ exact S10 | exact S47 | exact MR | exact MKB | exact (proj1 PB47) | exact O0 | exact (proj2 PB47) | exact KF01
        | exact MI12 | exact C144p | exact C168p | exact C248s | exact C456s
        | exact (R1S 144 16 ltac:(lia) ltac:(lia) ltac:(lia)) | exact (R1S 168 16 ltac:(lia) ltac:(lia) ltac:(lia))
        | exact (R1S 248 8 ltac:(lia) ltac:(lia) ltac:(lia)) | exact (R1S 456 8 ltac:(lia) ltac:(lia) ltac:(lia))
        | intros Xm; exfalso; clear - Xm M2; lia | | intros Xm; exfalso; clear - Xm M2; lia
        | intros Xm; exfalso; clear - Xm M2; lia ].
      intros _ y10.
      eapply (A27_fillA.a27o_fpre FR4 fc4 (ac_s1 F) (V_A F) _ RNG9 m12 (A + 16) newn off lm mask (wz (1 + Z.b2z kf)));
        [ exact S10 | exact S47 | exact (proj1 PB47) | exact OFZ | clear - NR; lia | clear - BLK; lia
        | clear - LMR; lia | exact C144p | exact C168p | exact C456s
        | exact (R1S 144 16 ltac:(lia) ltac:(lia) ltac:(lia)) | exact (R1S 168 16 ltac:(lia) ltac:(lia) ltac:(lia))
        | exact (R1S 456 8 ltac:(lia) ltac:(lia) ltac:(lia)) | ].
      intros y10f.
      eapply (A27_fillA.a27o_floop FR4 fc4 (ac_s1 F) (V_A F) kk _ RNG9 (A + 16) off off (off + len') newn
                (Z.min (lm + 1) (newn - off)) 0 (to_bytes COPY) cP m12);
        [ exact RVV | exact V12 | exact WFC | exact MI12 | exact BPC12 | clear - BLK; lia
        | rewrite LTB, Z2Nat.id by (clear - NR; lia); clear - LNQ OFZ; lia
        | rewrite LTB, Z2Nat.id by (clear - NR; lia); lia
        | exact AM16 | clear - BLK; subst t; lia | clear - OFZ; lia | clear - LNQ; lia
        | subst kk; rewrite Z2Nat.id by (clear - LNQ; lia); clear - LNQ; lia
        | clear - EMN; lia | lia | exact SHQ | exact FVV | exact RQ | exact RSQ | ].
      intros m15 w5f w6f w7f w11f. rewrite ERNG.
      assert (FWS : (Z.to_nat off + kk <= length (to_bytes COPY))%nat)
        by (rewrite LTB; subst kk; clear - OFZ LNQ; lia).
      rewrite (A_stgFA.fillw_fbS kk off rg (to_bytes COPY) (proj1 OFZ) FWS).
      cbn beta iota. fold xr.
      intros V15 RW15 MU15 WM15 MI15.
      (* the frame words 168 / 176 ride across the loop's stores (the copy and V's rng word lie apart from the frame) *)
      assert (C168p15 : rw_cells psegs m15 (ac_s1 F + 168) [C8 (wz mask); C8 (wz (1 + Z.b2z kf))]).
      { eapply rw_cells_transport; [exact C168p| exact MU15| exact WM15|]. cbn [disjoint_from cells_size csize].
        clear - BLK VLO LO1 NR. subst t. unfold VSIZE in *. repeat split; try exact I; lia. }
      eapply (A27_fillA.a27o_fend FR4 fc4 (ac_s1 F) (V_A F) _ RNG9 m15 (Z.b2z kf) mask (wz (1 + Z.b2z kf)));
        [ exact S10 | exact S47 | exact KF01 | exact C168p15 | exact (R1S 168 16 ltac:(lia) ltac:(lia) ltac:(lia)) | ].
      intros y10j.
      apply evtF_done.
      assert (AX15 : AX8 F RNG9 m5 d4 d4 LA5 LBL5 (pws c4) (ac_s1 F) (aframe_cells (ac_fr F) T X4 (wz hn) sn st h2 fsv) 0
                       (sd_rng dP xr) s9 m15 (set_rng cP xr) [(p, A, t)] errv5).
      { eapply (A27_axA.ax27_fill LIB hp AI glob_shzA) with (m := m12) (NC := newn);
          first [ exact LR_FRAMEc | exact LR_VM | exact LR_ARENA | exact GS_ACI | exact ACI_FILE | exact ACI_BUF
                | exact AX12 | exact AOKs | exact L4 | exact MU15 | exact WM15 | exact MI15 | exact V15 | exact XR
                | exact PRS | exact NT | lia ]. }
      assert (BQ15 : bytes_at psegs m15 (A + 16) (to_bytes cp)).
      { destruct RW15 as [[_ BY] _]. cbn [cells_bytes cbytes] in BY. rewrite app_nil_r in BY.
        subst cp. unfold to_bytes in BY |- *. rewrite !map_app, <- firstn_map, <- skipn_map.
        replace (Z.to_nat (off + len')) with (Z.to_nat off + kk)%nat by (subst kk; clear - OFZ LNQ; lia). exact BY. }
      assert (ZL15 : zlength cp = newn).
      { subst cp. unfold zlength in ZLC |- *. rewrite !length_app, length_firstn, length_skipn, H_fill.fb_list_length.
        subst kk. clear - ZLC OFZ LNQ. lia. }
      assert (FB15 : Forall (fun b => 0 <= b < 256) cp).
      { subst cp. apply bytes_ok_app; [apply bytes_ok_firstn; exact FBC|].
        apply bytes_ok_app; [exact FBY| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.ByteFacts.bytes_ok_skipn; exact FBC]. }
      eapply (tailJ27 F RNG RNG9 d d4 (sd_rng dP xr) s9 m m5 m15 (set_rng cP xr) LA5 LBL5 (pws c4) errv5 T X4 (wz hn) sn st
                h2 fsv p A newn kf mode hn off len' (Z.min (lm + 1) (newn - off)) mask cp FR4 fc4);
        [ exact AOK | exact ESP | exact FSV | exact FPK9 | exact FP9 | exact AX15 | exact E424x | exact AK | exact PR05
        | exact MF14 | exact OB | exact PLP | exact AR4 | reflexivity | exact BQ15 | exact ZL15 | exact NR | exact FB15
        | exact HAND1 | exact HAND2 | exact MR | clear - NR NH HN64; lia | clear - O0 ON NR; lia | exact MKR
        | clear - LNQ EMN NR OFZ; lia | intros _; exact EMN | intros Xm; exfalso; exact (Xm M2) | exact FC4 ]. }
    1: { (* ======== mode 0: copy[off] ^= mask ======== *)
      replace (mode =? 0) with true by (rewrite M0; reflexivity).
      replace (mode =? 2) with false by (rewrite M0; reflexivity).
      cbv iota.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_retD'. cbn [fst snd]. cbv beta iota.
      assert (OFZ : 0 <= off < newn) by (pose proof (OL ltac:(clear - M0; lia)) as OL'; clear - OL' O0; lia).
      assert (OFL : (Z.to_nat off < length (to_bytes COPY))%nat) by (rewrite LTB; clear - OFZ; lia).
      destruct (nth_error (to_bytes COPY) (Z.to_nat off)) as [bx|] eqn:NB; [| apply nth_error_None in NB; lia].
      pose proof (rw_cells_CB_C1_27 m12 (A + 16) _ _ _ bx BPC12 NB) as CB1. rewrite Z2Nat.id in CB1 by lia.
      destruct (shz_read psegs m12 (A + 16) newn (A + 16 + off) ltac:(lia) ltac:(lia) ltac:(clear - BLK; lia)
                  SHQ ltac:(lia)) as (ks & RDP & AOKk).
      unfold shadow_of in RDP.
      assert (AR0 : 0 <= off /\ 0 <= A + 16 /\ A + 16 + off + 1 <= A + 16 + newn /\ A + 16 + newn <= 2^47)
        by (clear - BLK OFZ; lia).
      assert (SHK : u8ro psegs m12 (Z.shiftr (A + 16 + off) 3 + SHB) [Z_to_bv 8 ks]).
      { unfold u8ro. split; [clear - AR0; unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia|].
        split; [cbn [length]; clear - AR0; unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia|].
        intros i0 Hi0. cbn [length] in Hi0. assert (i0 = 0%nat) by lia. subst i0. cbn [nth_error].
        replace (Z.shiftr (A + 16 + off) 3 + SHB + Z.of_nat 0) with (Z.shiftr (A + 16 + off) 3 + SHB) by lia. exact RDP. }
      pose proof (wsr_rng27 RNG9 (A + 16) newn ltac:(lia) ltac:(lia) ltac:(clear - BLK; lia) WSQ) as RSQ.
      eapply (A27_tailA.a27o_s7 FR4 fc4 (ac_s1 F) (V_A F) _ RNG9 m12 mode mask (A + 16) off ks (Z.b2z kf) bx
                (wz (lm + 1)) (wz (1 + Z.b2z kf)));
        [ exact S10 | exact S47 | exact MR | exact MKB | exact (proj1 PB47) | exact O0 | exact (proj2 PB47) | exact KF01
        | exact MI12 | exact C144p | exact C168p | exact C248s | exact C456s
        | exact (R1S 144 16 ltac:(lia) ltac:(lia) ltac:(lia)) | exact (R1S 168 16 ltac:(lia) ltac:(lia) ltac:(lia))
        | exact (R1S 248 8 ltac:(lia) ltac:(lia) ltac:(lia)) | exact (R1S 456 8 ltac:(lia) ltac:(lia) ltac:(lia))
        | intros _; split; [exact CB1|]; split;
          [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RQ| lia| lia]|]; split; [exact SHK|];
          split; [| destruct AOKk as [K0'|(K1' & K2')]; [left; exact K0'| right; split; [exact K1'| exact K2']]];
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSQ| |]; clear - AR0;
          rewrite ?nshz_val by lia; unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          Z.div_mod_to_equations; lia
        | intros Xm; exfalso; clear - Xm M0; lia | intros Xm; exfalso; clear - Xm M0; lia | ].
      intros _ m15 MU15 WM15 MI15 C1' y10 y11.
      apply evtF_done.
      assert (AX15 : AX8 F RNG9 m5 d4 d4 LA5 LBL5 (pws c4) (ac_s1 F) (aframe_cells (ac_fr F) T X4 (wz hn) sn st h2 fsv) 0
                       dP s9 m15 cP [(p, A, t)] errv5).
      { eapply (ax8A_wr LIB hp AI glob_shzA) with (b := (p, A, t)) (x := A + 16 + off) (n := 1);
          first [ exact LR_FRAMEc | exact LR_VM | exact LR_ARENA | exact GS_ACI | exact ACI_FILE | exact ACI_BUF
                | exact AX12 | exact AOKs | exact L4 | exact MU15 | exact WM15 | exact MI15
                | (left; reflexivity) | (unfold ab3_addr, ab3_size; cbn [fst snd]; subst t; lia) | lia ]. }
      set (copy0 := set_nthN (Z.to_N off) COPY (Z.lxor (nthN (Z.to_N off) COPY 0) mask)) in *.
      assert (EBX : bv_unsigned bx = nthN (Z.to_N off) COPY 0).
      { unfold to_bytes in NB. rewrite nth_error_map in NB.
        destruct (nth_error COPY (Z.to_nat off)) as [z|] eqn:NZ; [| discriminate]. cbn in NB. injection NB as <-.
        rewrite nthN_nth, Z_N_nat. erewrite nth_error_nth by exact NZ.
        pose proof (proj1 (Forall_forall _ _) FBC z (nth_error_In _ _ NZ)) as ZR.
        cbv beta in ZR. rewrite Z_to_bv_unsigned, bv_wrap_small; [reflexivity| unfold bv_modulus; cbn; lia]. }
      assert (BQ15 : bytes_at psegs m15 (A + 16) (to_bytes copy0)).
      { pose proof BQ12 as (Q0 & Q1 & QB). destruct C1' as [[_ (_ & _ & HB1)] _].
        cbn [cells_bytes cbytes app] in HB1.
        split; [lia|]. split; [unfold to_bytes in *; rewrite length_map in *; subst copy0; rewrite length_set_nthN; exact Q1|].
        intros i0 Hi0. unfold to_bytes in Hi0, QB |- *. rewrite length_map in Hi0, QB. subst copy0. rewrite length_set_nthN in Hi0.
        rewrite nth_error_map, set_nthN_set_nth, Z_N_nat.
        destruct (Nat.eq_dec i0 (Z.to_nat off)) as [EI|NI].
        - subst i0. rewrite nth_error_set_nth_same27 by lia. cbn [option_map].
          specialize (HB1 0%nat (Nat.lt_0_succ _)). cbn [nth_error] in HB1.
          rewrite Z2Nat.id by lia. replace (A + 16 + off) with (A + 16 + off + Z.of_nat 0) by lia. rewrite HB1.
          rewrite EBX. reflexivity.
        - rewrite nth_error_set_nth_other27 by exact NI. rewrite <- nth_error_map. rewrite <- (QB i0 Hi0).
          unfold Mem.mrd. rewrite (MU15 (Mem.wa (A + 16 + Z.of_nat i0))); [reflexivity|].
          rewrite Mem.wa_unsigned by (clear - AR0 Hi0 LCOPY NR; lia). cbn [outside]. split; [clear - NI AR0; lia| exact I]. }
      eapply (tailJ27 F RNG RNG9 d d4 dP s9 m m5 m15 cP LA5 LBL5 (pws c4) errv5 T X4 (wz hn) sn st
                h2 fsv p A newn kf mode hn off 0 (lm + 1) mask copy0 FR4 fc4);
        [ exact AOK | exact ESP | exact FSV | exact FPK9 | exact FP9 | exact AX15 | exact E424x | exact AK | exact PR05
        | exact MF14 | exact OB | exact PLP | exact AR4 | reflexivity | exact BQ15
        | subst copy0; unfold zlength; rewrite length_set_nthN; exact ZLC | exact NR
        | subst copy0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.ByteFacts.bytes_ok_set_nthN; [exact FBC|];
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.ByteFacts.lxor_byte;
            [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.ByteFacts.bytes_ok_nthN; [exact FBC| lia]| lia]
        | exact HAND1 | exact HAND2 | exact MR | clear - NR NH HN64; lia | clear - O0 ON NR; lia | exact MKR
        | clear - LMR; lia | intros Xm; exfalso; clear - Xm M0; lia | intros _; reflexivity | exact FC4 ]. }
    (* ======== mode 1: nothing; len = lm + 1 ======== *)
    replace (mode =? 0) with false by (rewrite M1; reflexivity).
    replace (mode =? 2) with false by (rewrite M1; reflexivity).
    cbv iota.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_retD'. cbn [fst snd]. cbv beta iota.
    eapply (A27_tailA.a27o_s7 FR4 fc4 (ac_s1 F) (V_A F) _ RNG9 m12 mode mask (A + 16) off 0 (Z.b2z kf) (Z_to_bv 8 0)
              (wz (lm + 1)) (wz (1 + Z.b2z kf)));
      [ exact S10 | exact S47 | exact MR | exact MKB | exact (proj1 PB47) | exact O0 | exact (proj2 PB47) | exact KF01
      | exact MI12 | exact C144p | exact C168p | exact C248s | exact C456s
      | exact (R1S 144 16 ltac:(lia) ltac:(lia) ltac:(lia)) | exact (R1S 168 16 ltac:(lia) ltac:(lia) ltac:(lia))
      | exact (R1S 248 8 ltac:(lia) ltac:(lia) ltac:(lia)) | exact (R1S 456 8 ltac:(lia) ltac:(lia) ltac:(lia))
      | intros Xm; exfalso; clear - Xm M1; lia | intros Xm; exfalso; clear - Xm M1; lia |
      | intros Xm; exfalso; clear - Xm M1; lia ].
    intros _ y10.
    eapply (A27_tailA.a27o_j1 FR4 fc4 (ac_s1 F) (V_A F) _ RNG9 m12 (Z.b2z kf) mask (wz (lm + 1)));
      [ exact S10 | exact S47 | exact KF01 | exact C144s | exact C168s
      | exact (R1S 144 8 ltac:(lia) ltac:(lia) ltac:(lia)) | exact (R1S 168 8 ltac:(lia) ltac:(lia) ltac:(lia)) | ].
    intros y10j.
    apply evtF_done.
    eapply (tailJ27 F RNG RNG9 d d4 dP s9 m m5 m12 cP LA5 LBL5 (pws c4) errv5 T X4 (wz hn) sn st
              h2 fsv p A newn kf mode hn off 0 (lm + 1) mask COPY FR4 fc4);
      [ exact AOK | exact ESP | exact FSV | exact FPK9 | exact FP9 | exact AX12 | exact E424x | exact AK | exact PR05
      | exact MF14 | exact OB | exact PLP | exact AR4 | reflexivity | exact BQ12 | exact ZLC | exact NR | exact FBC
      | exact HAND1 | exact HAND2 | exact MR | clear - NR NH HN64; lia | clear - O0 ON NR; lia | exact MKR
      | clear - LMR; lia | intros Xm; exfalso; clear - Xm M1; lia | intros _; reflexivity | exact FC4 ].
  Qed.
End Tail27A.
