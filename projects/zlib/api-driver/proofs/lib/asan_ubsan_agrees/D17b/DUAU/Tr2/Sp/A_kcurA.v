(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 bdc7892d2247e845ab482a5dbb4ec35b *)
(*         (A_kcurS step 3-4,           ,          ): THE PROOF of        's A_kcurS.keep_cur_infA_stmt (        ) at the
   concrete library, the ASan twin of        's U A_keepC.keep_cur_inf. keep(V, K_RAW, ..) runs at the slot's header map
   (librepAH HA:        's A_ksiteC.keep_siteC,          's keep walk with the arena list and the slots in its post), and
   then the arm's clears of the z_stream's four cursors at pv:
   - ALIVE (keep's dsl_hput did not pick the slot): the slot still holds the stream at pv; LibRepAP's lu_sameA re-files
     it in place, the stream through ZiRepLawsA's cursor frame law;
   - DEAD (dsl_hput picked the slot): the slot holds keep's byte block at a word outside every block of the entry's
     arena, so no slot reads the old z_stream's block; lu_sameA re-files the slot with its own entry, kept;
   either way A_pendGLA's close rebuilds the invariant (the clears are a "call" whose write set X is the four cursor cells,
   in a library-arena block past its header) and A_refileIG's presFA_refileIGA gives the arm-level preservation.
   The cursors are words after keep, and their shadow bytes 0, because the z_stream's block is a heap block of the
   arena list after keep (AI_block: writable, its payload granules addressable).
   Section hypotheses: A_refileIG's site laws (S17), and KEEPC = keep_siteC at every header map (A_ksiteC.keep_siteC,
   with          's keep / hput laws at librepAH: LibRepAP's LIB_LAWS_AH / LR_FILE_AH). *)
(* r2 AU (         , claims               step (e),                    /       ): THE PROOF of KCUR,          's AU
   A_kcurS.keep_cur_infA_stmt at the concrete library, on the r2 asan-ubsan image. From the 11-15 Both text by the Both
   route:            +                , then                +                  RETARGET notes: the only image values are
   the three image-range premises ACI_SSP / ACI_BUFH / ACI_RSEG, written word for word as the placed AU A_ksiteA (and my
   A_ksiteC) write them. KEEPC (keep_siteC at LIBH HA) is a Section premise, as in the 11-15 text; Sp/A_ksiteC proves
   keep_siteC_stmt under the laws at the instance.                     The four z_stream field offsets from AddrAUo
   (r2 AU struct offsets; same values as 11-15),                      The AU A_kcurS has the premise sp <= ac_sp F
   (         , frame way (B)) that the Both statement has not: named SPT in keep_cur_infA's intros, not used
   (                   ). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AddrAUo.   (* r2 AU: struct offsets, as Sp/LibRepA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateCarDef.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABytes. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepLawsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepLawsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_refileIG. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_pendGLA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_ksiteC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_kcurS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(* ===================================================================== *)
(** ** a writable heap byte is a readable byte: the cursor cells as words (       's U A_keepC, at the ASan image) *)
(* ===================================================================== *)
Lemma le8_of_bytesKA : forall bs : list byte, length bs = 8%nat -> le8 (le_bytes_to_word bs) = bs.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.le8_of_bytes. Qed.

Lemma rw_cb_of_wviewKA : forall (m : mem) A (n : nat), 0 <= A -> A + Z.of_nat n <= 2^64 ->
  (A + Z.of_nat n <= AddrAU.img_lo \/ AddrAU.img_hi <= A) ->
  (forall a, A <= a < A + Z.of_nat n -> wview psegs m (wa a) <> None) -> exists bs, rw_cells psegs m A [CB n bs].
Proof.
  intros m A n H0 H1 HR W.
  assert (S : stk psegs m A (A + Z.of_nat n)).
  { split; [lia|]. split; [lia|]. intros a Ha. pose proof (W a Ha) as Wa. split; [exact Wa|].
    rewrite ref_wview_overlay in Wa by (rewrite wa_unsigned by lia; lia).
    rewrite ref_mrd_overlay by (rewrite wa_unsigned by lia; lia).
    destruct (m (wa a)) as [b|]; [exists b; reflexivity| contradiction]. }
  destruct (stk_carve psegs m A (A + Z.of_nat n) n S ltac:(lia)) as [_ (junk & RW)].
  replace (A + Z.of_nat n - Z.of_nat n) with A in RW by lia. exists junk. exact RW.
Qed.

Lemma rw_C8_of_wviewKA : forall (m : mem) A, 0 <= A -> A + 8 <= 2^64 -> (A + 8 <= AddrAU.img_lo \/ AddrAU.img_hi <= A) ->
  (forall a, A <= a < A + 8 -> wview psegs m (wa a) <> None) -> exists w, rw_cells psegs m A [C8 w].
Proof.
  intros m A H0 H1 HR W. destruct (rw_cb_of_wviewKA m A 8 H0 H1 HR W) as (bs & [[Hwf Hb] Hw]).
  exists (le_bytes_to_word bs). destruct Hwf as [HL _]. cbn in HL.
  split; [split|].
  - cbn. tauto.
  - cbn [cells_bytes cbytes] in Hb |- *. rewrite app_nil_r in Hb |- *. rewrite le8_of_bytesKA by exact HL. exact Hb.
  - cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

Lemma rw_C4_of_wviewKA : forall (m : mem) A, 0 <= A -> A + 4 <= 2^64 -> (A + 4 <= AddrAU.img_lo \/ AddrAU.img_hi <= A) ->
  (forall a, A <= a < A + 4 -> wview psegs m (wa a) <> None) -> exists w, rw_cells psegs m A [C4 w].
Proof.
  intros m A H0 H1 HR W. destruct (rw_cb_of_wviewKA m A 4 H0 H1 HR W) as (bs & [[Hwf Hb] Hw]).
  exists (le_bytes_to_word bs). destruct Hwf as [HL _]. cbn in HL.
  split; [split|].
  - cbn. tauto.
  - cbn [cells_bytes cbytes] in Hb |- *. rewrite app_nil_r in Hb |- *.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.F_fmt_fp_lib.le4_of_bytes by exact HL. exact Hb.
  - cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

(** the four cursor cells of a z_stream in the heap, writable, are words *)
Lemma curw_of_wviewKA : forall (m : mem) pv, 0 <= pv -> pv + 36 <= 2^64 -> (pv + 36 <= AddrAU.img_lo \/ AddrAU.img_hi <= pv) ->
  (forall a, cur_ivlA pv a -> wview psegs m (wa a) <> None) -> exists ni ai no ao, zs_curwA m pv ni ai no ao.
Proof.
  intros m pv H0 H1 HR W. unfold zs_curwA.
  destruct (rw_C8_of_wviewKA m (pv + AddrAUo.o_z_stream__next_in) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(intros a Ha; apply W; unfold cur_ivlA; lia)) as (ni & Rni).
  destruct (rw_C4_of_wviewKA m (pv + AddrAUo.o_z_stream__avail_in) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(intros a Ha; apply W; unfold cur_ivlA; lia)) as (ai & Rai).
  destruct (rw_C8_of_wviewKA m (pv + AddrAUo.o_z_stream__next_out) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(intros a Ha; apply W; unfold cur_ivlA; lia)) as (no & Rno).
  destruct (rw_C4_of_wviewKA m (pv + AddrAUo.o_z_stream__avail_out) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(intros a Ha; apply W; unfold cur_ivlA; lia)) as (ao & Rao).
  exists ni, ai, no, ao. auto.
Qed.

(** a field's shadow byte inside a heap block's whole granules is 0 (mmap-port's A8_axA.blk_shz_fieldA) *)
Lemma blk_shz_fieldKA : forall (m : mem) A k off,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_shadow m A k -> A mod 16 = 0 -> 0 <= A -> A + k <= 2^47 ->
  0 <= off -> 8 * (off / 8) + 8 <= k ->
  u8ro psegs m (Z.shiftr (A + off) 3 + SHB) [Z_to_bv 8 0].
Proof.
  intros m A k off SH A16 A0 AK O0 OK.
  pose proof (SH (off / 8) ltac:(apply Z.div_pos; lia) ltac:(Z.div_mod_to_equations; lia)) as E.
  replace (8 * (off / 8) + 8 <=? k) with true in E by (symmetry; apply Z.leb_le; lia).
  assert (ES : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad A + off / 8 = Z.shiftr (A + off) 3 + SHB).
  { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, SHB.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
  rewrite ES in E.
  assert (R : 0 <= Z.shiftr (A + off) 3 + SHB < 2^47).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB. Z.div_mod_to_equations. lia. }
  split; [lia|]. split; [cbn [length]; lia|].
  intros i Hi. cbn [length] in Hi. assert (i = 0%nat) by lia. subst i. cbn [nth_error].
  unfold mrd. rewrite Z.add_0_r. rewrite E. reflexivity.
Qed.

(** re-filing a list cell with what it holds changes nothing; the D-state with its own handle list is itself *)
Lemma set_nth_selfKA {A} : forall (l : list A) i d0, (i < length l)%nat -> set_nth i l (nth i l d0) = l.
Proof. intros l i d0 Hi. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.set_nth_nth_errorA. apply nth_error_nth'. exact Hi. Qed.
Lemma sd_h_selfKA : forall (d : DS), sd_h d (d_h d) = d.
Proof. intros d. destruct d; reflexivity. Qed.

Section KcurA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable RESV : list (Z * Z).
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation SD := ZdRepA.srep_defA.
  #[local] Abbreviation SI := ZiRepA.srep_infA.
  #[local] Abbreviation LIB := (librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation LIBH := (librepAH ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation LIBX := (librepAx ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  (** A_refileIG's site laws, as there (S17) *)
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrAU.d___stack_chk_guard /\ AddrAU.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrAU.d_ofl_lock /\ (addr! (AddrAU.d_stdin__buf + 0x20)) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrAU.seg0_lo /\ (addr! (AddrAU.seg0_hi + 0x1000)) <= snd iv.
  (** keep with the arena list and the slots in its post, at every header map (A_ksiteC.keep_siteC) *)
  Hypothesis KEEPC : forall HA, A_ksiteC.keep_siteC_stmt RESV (LIBH HA) hpA AI glob_shzA.

  (** the opened invariant at a header map, and back *)
  Lemma minvo_openKA : forall F RNG d s m c LA LBL errv,
    MemInvAo LIB hpA AI glob_shzA F RNG d s m c LA LBL errv -> exists HA, MemInvAo (LIBH HA) hpA AI glob_shzA F RNG d s m c LA LBL errv.
  Proof.
    intros F RNG d s m c LA LBL errv H. unfold MemInvAo in H |- *.
    repeat lazymatch type of H with _ /\ _ => let X := fresh "C" in destruct H as [X H] end.
    lazymatch goal with X : librepA _ _ _ _ _ _ _ _ _ |- _ => destruct X as [HA HX] end.
    exists HA. repeat (split; [assumption|]). assumption.
  Qed.
  Lemma minvo_closeKA : forall HA F RNG d s m c LA LBL errv,
    MemInvAo (LIBH HA) hpA AI glob_shzA F RNG d s m c LA LBL errv -> MemInvAo LIB hpA AI glob_shzA F RNG d s m c LA LBL errv.
  Proof.
    intros HA F RNG d s m c LA LBL errv H. unfold MemInvAo in H |- *.
    repeat lazymatch type of H with _ /\ _ => let X := fresh "C" in destruct H as [X H] end.
    repeat (split; [first [assumption| exists HA; assumption]|]). assumption.
  Qed.

  (** THE CLEARS: the arm stores 0 into the four cursor cells of the z_stream at pv (in block B). Slot [i] is the only
      slot that may read B: it still holds the stream at pv (alive), or holds no library payload at another word (dead).
      The invariant and the arm-level preservation follow *)
  Lemma cur_clearKA : forall F RNG (d : DS) s m m'' c LA LBL errv HA (i : nat) B pv,
    actx_siteA F -> MemInvAo (LIBH HA) hpA AI glob_shzA F RNG d s m c LA LBL errv ->
    In B (A_hsiteS.pay_arenaA LA) -> pv = ab3_addr B + 16 -> 16 + 112 <= ab3_size B -> (i < 16)%nat ->
    (forall j, (j < 16)%nat -> j <> i -> h_p (nth j (d_h d) h_empty) <> None -> nth j (pws c) 0 <> pv) ->
    ((exists z st hn, nth i (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |}
                      /\ nth i (pws c) 0 = pv)
     \/ (lib_payload (h_p (nth i (d_h d) h_empty)) = false /\ nth i (pws c) 0 <> pv)) ->
    (forall a, fp_strmA pv a -> ZtRepA.tfpA (d_t d) LA HA a -> False) ->
    munch [(pv, pv + 12); (pv + 24, pv + 36)] m m'' -> wmono psegs m m'' -> mem_inv psegs m'' ->
    zs_curwA m'' pv (wz 0) (wz 0) (wz 0) (wz 0) ->
    MemInvAo (LIBH HA) hpA AI glob_shzA F RNG d s m'' c LA LBL errv /\ presFA AI F (winVA F) m m''.
  Proof.
    intros F RNG d s m m'' c LA LBL errv HA i B pv AOK MO HB EPV HSZ HI OTH SLI NT MU WM MI'' CUR.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LX & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INBF & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof LX as ((STA & FR1) & (TR & SLOTS) & LRL & PERM & SAP & LEN4 & HL16 & PL16 & SWA & ZTI & BTA).
    pose proof LibRepFullA.rep_lawsA_full as REPL.
    pose proof REPL as (SDF & SIF & _).
    assert (BLA : In B LA) by (apply A_refileIG.pay_arena_InA; exact HB).
    assert (INB : forall b, In b (LA ++ LBL) -> In (to_ablock b) (LBa F LA LBL)).
    { intros b Hb. apply in_or_app; left. apply in_map. apply in_or_app; right. exact Hb. }
    assert (BB : forall b, In b (LA ++ LBL) ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI <= ab3_addr b /\ 0 <= ab3_size b
                 /\ ab3_addr b + ab3_size b <= ATOP).
    { intros [[p A] n] Hb.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (INB _ Hb))
        as (B0 & Bs & B1).
      cbn in B0, Bs, B1. unfold ab3_addr, ab3_size. cbn [fst snd]. lia. }
    assert (DJ : forall b1 b2, In b1 (LA ++ LBL) -> In b2 (LA ++ LBL) -> b1 <> b2 ->
                 ab3_addr b1 + ab3_size b1 <= ab3_addr b2 \/ ab3_addr b2 + ab3_size b2 <= ab3_addr b1).
    { intros [[p1 A1] n1] [[p2 A2] n2] H1 H2 NE.
      assert (NE' : to_ablock (p1, A1, n1) <> to_ablock (p2, A2, n2))
        by (intros E; apply NE; apply A_refileIG.to_ablock_injA; exact E).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (INB _ H1) (INB _ H2) NE') as D.
      unfold ab3_addr, ab3_size. cbn in D |- *. lia. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (NDL : List.NoDup (map to_ablock LA ++ map to_ablock LBL)).
    { unfold LBa in ND. apply NoDup_app_remove_r in ND. rewrite !map_app in ND.
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.nodup_app_lA _ _ ND). }
    assert (LALBL : forall b1 b2, In b1 LA -> In b2 LBL -> b1 <> b2).
    { intros b1 b2 H1 H2 ->. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.nodup_app_disjA;
        [exact NDL| apply in_map; exact H1| apply in_map; exact H2]. }
    assert (LBLI : forall b blk', bmapA (d_blocks d) LBL b = Some blk' -> In blk' LBL)
      by (intros b blk' E; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In; exact E).
    assert (PAI : forall b, In b (A_hsiteS.pay_arenaA LA) -> In b (LA ++ LBL))
      by (intros b Hb; apply in_or_app; left; apply A_refileIG.pay_arena_InA; exact Hb).
    assert (BLL : In B (LA ++ LBL)) by (apply in_or_app; left; exact BLA).
    pose proof (BB B BLL) as (B0 & Bs & B1).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0.
    (* the cursor cells lie in B's payload *)
    assert (CB : forall a, cur_ivlA pv a -> ab3_addr B + 16 <= a < ab3_addr B + ab3_size B)
      by (intros a Ha; unfold cur_ivlA in Ha; lia).
    (* outside them m'' is m *)
    assert (AG : forall a, 0 <= a < 2^64 -> ~ cur_ivlA pv a -> m'' (Mem.wa a) = m (Mem.wa a)).
    { intros a Ha0 NC. apply MU. rewrite Mem.wa_unsigned by lia. cbn [outside].
      split; [intros X; apply NC; unfold cur_ivlA; lia|]. split; [intros X; apply NC; unfold cur_ivlA; lia| exact I]. }
    (* a shadow address is no heap address *)
    assert (SHN : forall a', 0 <= a' < 2^47 -> ab3_addr B <= shadow_of a' < ab3_addr B + ab3_size B -> False).
    { intros a' Ha' R. assert (SR : SHB <= shadow_of a' < HIGHMEM_LO).
      { unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      pose proof (blkA_range AI _ _ _ F LA LBL m B HP ltac:(apply in_or_app; right; exact BLL)) as (BK & _ & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK. unfold SHB, HIGHMEM_LO in SR. lia. }
    (* an address of a block of LA ++ LBL lies below 2^47 *)
    assert (B47 : forall b a', In b (LA ++ LBL) -> ab3_addr b <= a' < ab3_addr b + ab3_size b -> 0 <= a' < 2^47).
    { intros b a' Hb Ra. pose proof (BB b Hb) as (Q0 & _ & Q1).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in Q0. lia. }
    (* the footprint of a slot j <> i misses the cursor cells *)
    assert (OFP : forall j a, (j < 16)%nat -> j <> i ->
                  slot_fpA (bmapA (d_blocks d) LBL) (nth j (pws c) 0) (nth j (d_h d) h_empty) a -> ~ cur_ivlA pv a).
    { intros j a Hj NEj Hs C. pose proof (CB a C) as Ca.
      assert (OCCj : h_p (nth j (d_h d) h_empty) <> None) by (intros E; unfold slot_fpA in Hs; rewrite E in Hs; exact Hs).
      pose proof (OTH j Hj NEj OCCj) as NPV.
      pose proof (SLOTS j Hj) as SRj. unfold slot_repA in SRj. destruct SRj as (_ & _ & SRj). unfold slot_fpA in Hs.
      destruct (h_p (nth j (d_h d) h_empty)) as [[bs|bs|zj dsj|zj stj]|] eqn:EJ; try contradiction.
      - destruct SRj as (_ & _ & (bj & Hbj & Ej & Hnj)).
        assert (NE : bj <> B) by (intros ->; apply NPV; lia).
        destruct (DJ bj B (PAI bj Hbj) BLL NE) as [D|D]; unfold zlength in *; lia.
      - destruct SRj as (_ & _ & (bj & Hbj & Ej & Hnj)).
        assert (NE : bj <> B) by (intros ->; apply NPV; lia).
        destruct (DJ bj B (PAI bj Hbj) BLL NE) as [D|D]; unfold zlength in *; lia.
      - destruct SRj as ((bj & Hbj & Ej & Hnj) & _).
        destruct Hs as [[Hs|(b' & blk' & Hb' & E' & Hr')]|(a' & HA' & ->)].
        + assert (NE : bj <> B) by (intros ->; apply NPV; lia).
          destruct (DJ bj B (PAI bj Hbj) BLL NE) as [D|D]; unfold fp_strmA in Hs; lia.
        + pose proof (LBLI _ _ E') as IL.
          destruct (DJ B blk' BLL (in_or_app _ _ _ (or_intror IL)) (LALBL B blk' BLA IL)) as [D|D]; lia.
        + destruct HA' as [Hs|(b' & blk' & Hb' & E' & Hr')].
          * apply (SHN a'); [apply (B47 bj a' (PAI bj Hbj)); unfold fp_strmA in Hs; lia| lia].
          * apply (SHN a'); [apply (B47 blk' a' (in_or_app _ _ _ (or_intror (LBLI _ _ E'))) Hr')| lia].
      - destruct SRj as ((bj & Hbj & Ej & Hnj) & _).
        destruct Hs as [[Hs|(b' & blk' & Hb' & E' & Hr')]|(a' & HA' & ->)].
        + assert (NE : bj <> B) by (intros ->; apply NPV; lia).
          destruct (DJ bj B (PAI bj Hbj) BLL NE) as [D|D]; unfold fp_strmA in Hs; lia.
        + pose proof (LBLI _ _ E') as IL.
          destruct (DJ B blk' BLL (in_or_app _ _ _ (or_intror IL)) (LALBL B blk' BLA IL)) as [D|D]; lia.
        + destruct HA' as [Hs|(b' & blk' & Hb' & E' & Hr')].
          * apply (SHN a'); [apply (B47 bj a' (PAI bj Hbj)); unfold fp_strmA in Hs; lia| lia].
          * apply (SHN a'); [apply (B47 blk' a' (in_or_app _ _ _ (or_intror (LBLI _ _ E'))) Hr')| lia]. }
    (* what lu_sameA keeps *)
    assert (KO : keepsA m m'' (fun a => statics_rngA a \/ ZtRepA.tfpA (d_t d) LA HA a
                  \/ (exists j, (j < 16)%nat /\ j <> i
                                /\ slot_fpA (bmapA (d_blocks d) LBL) (nth j (pws c) 0) (nth j (d_h d) h_empty) a))).
    { intros a Ha0 Ha. split; [| apply WM]. apply AG; [exact Ha0|]. intros C. pose proof (CB a C) as Ca.
      destruct Ha as [Hs|[Ht|(j & Hj & NEj & Hf)]].
      - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.statics_rngA_dslc a Hs) as R.
        unfold A_DSLC_LO, A_DSLC_HI in R. lia.
      - apply (NT a); [unfold fp_strmA; unfold cur_ivlA in C; lia| exact Ht].
      - exact (OFP j a Hj NEj Hf C). }
    (* slot i at m'' *)
    set (e := nth i (d_h d) h_empty) in *. set (pvi := nth i (pws c) 0) in *.
    assert (SRI : slot_repA SD SI m'' (bmapA (d_blocks d) LBL) HA LA pvi e).
    { pose proof (SLOTS i HI) as SRi. fold e pvi in SRi.
      destruct SLI as [(z & st & hn & Ee & Ew)|(NLP & NPV)].
      - unfold slot_repA in SRi |- *. rewrite Ee in SRi |- *. cbn [h_kind h_p h_n kind_ofA] in SRi |- *.
        destruct SRi as (K & HPV & IA & SR). split; [exact K|]. split; [exact HPV|]. split; [exact IA|].
        rewrite Ew in SR |- *.
        apply (ZiRepLawsA.srep_infA_cur_frame m m'' _ HA pv z st SR); [| exists (wz 0), (wz 0), (wz 0), (wz 0); exact CUR].
        intros a Ha0 Ha. split; [| apply WM]. apply AG; [exact Ha0|].
        destruct Ha as [[Hs NC]|[(b' & blk' & Hb' & E' & Hr')|(a' & HA' & ->)]].
        + exact NC.
        + intros C. pose proof (CB a C) as Ca. pose proof (LBLI _ _ E') as IL.
          destruct (DJ B blk' BLL (in_or_app _ _ _ (or_intror IL)) (LALBL B blk' BLA IL)) as [D|D]; lia.
        + intros C. pose proof (CB _ C) as Ca.
          destruct HA' as [Hs|(b' & blk' & Hb' & E' & Hr')].
          * apply (SHN a'); [apply (B47 B a' BLL); unfold fp_strmA in Hs; lia| lia].
          * apply (SHN a'); [apply (B47 blk' a' (in_or_app _ _ _ (or_intror (LBLI _ _ E'))) Hr')| lia].
      - apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.slot_repA_frame SD SI SDF SIF m m'' _ HA LA pvi e SRi).
        intros a Ha0 Ha. split; [| apply WM]. apply AG; [exact Ha0|]. intros C. pose proof (CB a C) as Ca.
        unfold slot_repA in SRi. destruct SRi as (_ & _ & SRi). unfold slot_fpA in Ha.
        destruct (h_p e) as [[bs|bs|z ds|z st]|] eqn:EE; try contradiction; try discriminate NLP.
        + destruct SRi as (_ & _ & (bj & Hbj & Ej & Hnj)).
          assert (NE : bj <> B) by (intros ->; apply NPV; lia).
          destruct (DJ bj B (PAI bj Hbj) BLL NE) as [D|D]; unfold zlength in *; lia.
        + destruct SRi as (_ & _ & (bj & Hbj & Ej & Hnj)).
          assert (NE : bj <> B) by (intros ->; apply NPV; lia).
          destruct (DJ bj B (PAI bj Hbj) BLL NE) as [D|D]; unfold zlength in *; lia. }
    (* the library at m'': slot i re-filed with its own entry and word (LibRepAP.lu_sameA) *)
    assert (LX'' : LIBX m'' d (pws c) LA LBL HA).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.LU_SAME_A_ok SD SI ZtRepA.trepA ZtRepA.tfpA REPL
                    m m'' d (pws c) LA LBL HA i e pvi LX HI (Permutation_refl _) KO SRI) as LS.
      assert (ZOK : zt_slot_okA (d_t d) e).
      { destruct SLI as [(z & st & hn & Ee & Ew)|(NLP & NPV)].
        - rewrite Ee. apply (A_refileIG.zt_slot_ok_refileIA d e z st z st hn ZTI); [| exact ltac:(rewrite Ee; reflexivity)| exact (fun x => x)| right; reflexivity].
          subst e. apply nth_In. rewrite HL16. exact HI.
        - unfold zt_slot_okA. destruct (h_p e) as [[bs|bs|z ds|z st]|]; try exact I; discriminate NLP. }
      assert (BTN : bytes_tfp_newA (ZtRepA.tfpA (d_t d) LA HA) pvi e).
      { unfold bytes_tfp_newA. destruct (h_p e) as [[bs|bs|z ds|z st]|] eqn:EE; try exact I.
        - intros a Ha Ht. exact (BTA i a bs HI (or_introl EE) Ha Ht).
        - intros a Ha Ht. exact (BTA i a bs HI (or_intror EE) Ha Ht). }
      specialize (LS (fun LP a FS TF => SAP i a HI LP FS TF)).
      specialize (LS (fun Oi j Hj NEj Oj => SWA j i Hj HI NEj Oj Oi)).
      specialize (LS ZOK BTN).
      rewrite (set_nth_selfKA (d_h d) i h_empty) in LS by (rewrite HL16; exact HI).
      rewrite (set_nth_selfKA (pws c) i 0) in LS by (rewrite PL16; exact HI).
      rewrite sd_h_selfKA in LS. exact LS. }
    (* the heap and the rest of the machine at m'' *)
    assert (HP'' : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m'').
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HP| exact MU| exact WM|].
      assert (INBB : In (to_ablock B) (LBa F LA LBL)) by exact (INB B BLL).
      destruct B as [[pB AB] kB]. unfold ab3_addr, ab3_size in *. cbn [fst snd] in *.
      constructor; [| constructor; [| constructor]]; cbn [fst snd]; right; left; exists (to_ablock (pB, AB, kB));
        (split; [exact INBB| cbn; lia]). }
    assert (AEF'' : aef_cells psegs PAEF_BLOCK PAEF_EXT m'' d).
    { destruct AEF as (Q1 & Q2 & Q3 & (rest & QL & Q4)). unfold PAEF_BLOCK, PAEF_EXT in *.
      split; [| split; [| split]].
      - eapply rw_cells_transport; [exact Q1| exact MU| exact WM|]. cbn [disjoint_from cells_size csize]; repeat split; lia.
      - eapply rw_cells_transport; [exact Q2| exact MU| exact WM|]. cbn [disjoint_from cells_size csize]; repeat split; lia.
      - eapply rw_cells_transport; [exact Q3| exact MU| exact WM|]. cbn [disjoint_from cells_size csize]; repeat split; lia.
      - exists rest. split; [exact QL|]. eapply rw_cells_transport; [exact Q4| exact MU| exact WM|].
        cbn [disjoint_from cells_size csize]; repeat split; lia. }
    assert (RT'' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m'').
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.rt_cellsA_munch; [exact RTC| exact MU| exact WM|].
      intros x Hx. cbn [outside]. split; [lia| split; [lia| exact I]]. }
    assert (ST'' : stk psegs m'' (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact STK| exact MU| exact WM|]. cbn [disjoint_from]. repeat split; lia. }
    (* the invariant: A_pendGLA's close, X = the cursor cells *)
    assert (MO'' : MemInvAo (LIBH HA) hpA AI glob_shzA F RNG d s m'' c LA ([] ++ LBL) errv).
    { eapply (A_pendGLA.minvc_close_callLA (LIBH HA) hpA AI glob_shzA GS_FRAME ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC
                ACI_AUXV ACI_FILE ACI_BUF ACI_SSP ACI_BUFH ACI_RSEG (LIBH HA) F RNG RNG d d s s m m'' c LA LBL [] errv
                (ac_sp F) (cur_ivlA pv)).
      - exact AOK.
      - exact MO.
      - unfold ARM_STACK_A in ALS. lia.
      - lia.
      - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_refl.
      - intros a Ha0 _ NC. split; [exact (AG a Ha0 NC)| apply WM].
      - intros a C. left. exists B. split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.pay_arenaA_sub; exact HB|].
        exact (CB a C).
      - cbn [app]. exact HP''.
      - reflexivity.
      - exact AEF''.
      - exact MI''.
      - exact RT''.
      - exact ST''.
      - exact REL.
      - exact WF.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - cbn [app]. exact LX''. }
    cbn [app] in MO''.
    split; [exact MO''|].
    (* the arm-level preservation: X = the cursor cells, in B *)
    apply (A_refileIG.presFA_refileIGA AI F RNG s LA LBL LBL (ac_sp F) m m'' (ac_L F) RNG (psa_m s) (cur_ivlA pv)
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA A_refileIG.yok_hookA AOK HP);
      [unfold ARM_STACK_A in ALS; lia| lia| | exact HP''|].
    - intros a Ha0 _ NX. split; [| apply WM]. apply AG; [exact Ha0|]. intros C. apply NX. left. exact C.
    - intros a C. exists B. split; [exact BLL|]. pose proof (CB a C). lia.
  Qed.

  (** THE THEOREM:        's A_kcurS statement at the concrete library. keep at the slot's header map (KEEPC), then the
      cursors (a heap block of the arena list after keep: AI_block's writable payload and its shadow granules) and the
      clears (cur_clearKA, alive or dead by keep's slot facts; the tables' footprint at the grown arena list is the old
      one's: d_t is unchanged and TREP_ARENA_A) *)
  Theorem keep_cur_infA : A_kcurS.keep_cur_infA_stmt RESV LIB hpA AI glob_shzA.
  Proof.
    unfold A_kcurS.keep_cur_infA_stmt.
    intros F RNG d s m c LA LBL errv kind bs psrc bsrc sp frame slot z ist hn pv
           x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK FPA MO DI PRG PCFE RSV FRM FSZ SPT SP16 SPLO KIND FB BL63 PBS INS BS1 BS2 RA2 FRM0 SLT NTH PWSL.
    destruct (minvo_openKA F RNG d s m c LA LBL errv MO) as (HA & MOH).
    rewrite nthN_nth in NTH. rewrite nthN_nth in PWSL.
    set (i := N.to_nat slot) in *.
    assert (HI : (i < 16)%nat) by (subst i; lia).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    (* the stream's block B, at the header map *)
    pose proof MOH as (_ & _ & _ & _ & _ & _ & LX & _).
    pose proof LX as ((_ & _) & (TR & SLOTS) & _ & _ & SAP & LEN4 & HL16 & PL16 & SWA & _ & _).
    pose proof (SLOTS i HI) as SRi. unfold slot_repA in SRi. rewrite NTH in SRi. cbn [h_p] in SRi.
    destruct SRi as (_ & _ & ((B & HB & EPV & HSZ) & _)).
    rewrite PWSL in EPV.
    assert (BLA : In B LA) by (apply A_refileIG.pay_arena_InA; exact HB).
    (* keep, at HA *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { exact (KEEPC HA F RNG d s m c LA LBL errv kind bs psrc bsrc sp frame
               x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
               AOK FPA MOH DI PRG PCFE RSV FRM FSZ SP16 SPLO KIND FB BL63 PBS INS BS1 BS2 RA2 FRM0). }
    cbv beta. intros [u d''] s' RNG' ms' [FPLE PO]. split; [exact FPLE|].
    unfold A_ksiteC.keepC_postA in PO. cbn [snd] in PO.
    destruct PO as (ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & c'
                    & EMS & FRM0' & (LA' & LBL' & errv' & MO' & LAE) & RWF & PRES & DI' & MF & WMV & DT & SL').
    unfold A_kcurS.keep_curA_postA. cbn [snd].
    exists ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m', c'.
    split; [exact EMS|]. split; [exact FRM0'|].
    split; [exists LA', LBL', errv'; exact (minvo_closeKA HA F RNG' d'' s' m' c' LA' LBL' errv' MO')|].
    split; [exact RWF|]. split; [exact PRES|]. split; [exact DI'|]. split; [exact MF|]. split; [exact WMV|].
    (* B after keep: still a payload block of the arena list, a heap block of the allocator's list *)
    assert (BLA' : In B LA') by (destruct LAE as [-> | (blk & ->)]; [exact BLA| right; exact BLA]).
    assert (HB' : In B (A_hsiteS.pay_arenaA LA')).
    { destruct LAE as [-> | (blk & ->)]; [exact HB|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.pay_arenaA_cons_in; [lia| exact HB]. }
    pose proof MO' as (_ & _ & _ & _ & _ & HP' & _).
    destruct B as [[pB AB] nB].
    unfold ab3_addr, ab3_size in EPV, HSZ. cbn [fst snd] in EPV, HSZ.
    assert (INB' : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pB) AB nB)
                      (map to_ablock (ac_lb F ++ LA' ++ LBL') ++ ac_fk F)).
    { apply in_or_app; left. apply in_map_iff. exists (pB, AB, nB). split; [reflexivity|].
      apply in_or_app; right. apply in_or_app; left. exact BLA'. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pB AB nB HP' INB')
      as (NB & (ABK & N0 & ATP & A16) & RB' & RBS' & SHD & WRA & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk_lin _ _ ABK) as (AL0 & AL1 & AL2 & AL3).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in AL0.
    (* (G1) the cursors are words at m' *)
    split.
    { apply curw_of_wviewKA; [lia| lia| lia|].
      intros a Ha. destruct WRA as (_ & _ & WRA). replace a with (AB + (a - AB)) by lia.
      apply WRA. unfold cur_ivlA in Ha. lia. }
    (* (G2) their shadow bytes are 0 *)
    split.
    { intros k Hk. replace (pv + 8 * k) with (AB + (16 + 8 * k)) by lia.
      apply (blk_shz_fieldKA m' AB nB (16 + 8 * k) SHD A16); [lia| lia| lia| Z.div_mod_to_equations; lia]. }
    (* (G2') the z_stream and its shadow at RNG' (AI_block at the heap after keep: B is still listed) *)
    split.
    { split.
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RB'| lia| lia].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RBS'| |];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, SHB;
          rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - EPV HSZ A16 N0; Z.div_mod_to_equations; lia. }
    (* (G3) the clears *)
    intros m'' MU WM MI'' CUR.
    assert (SLN : forall j, (j < 16)%nat ->
              (nth j (d_h d'') h_empty = nth j (d_h d) h_empty /\ nth j (pws c') 0 = nth j (pws c) 0)
              \/ (lib_payload (h_p (nth j (d_h d'') h_empty)) = false
                  /\ forall b, In b LA -> ~ (ab3_addr b <= nth j (pws c') 0 < ab3_addr b + ab3_size b))).
    { intros j Hj. pose proof (SL' (N.of_nat j) ltac:(lia)) as Q. repeat rewrite nthN_nth in Q. rewrite Nat2N.id in Q. exact Q. }
    assert (OI : h_p (nth i (d_h d) h_empty) <> None) by (rewrite NTH; intros X; discriminate X).
    assert (OTH : forall j, (j < 16)%nat -> j <> i -> h_p (nth j (d_h d'') h_empty) <> None -> nth j (pws c') 0 <> pv).
    { intros j Hj NEj Oj. destruct (SLN j Hj) as [(Eh & Ew)|(_ & NBj)].
      - rewrite Ew, <- PWSL. apply (SWA j i Hj HI NEj); [rewrite <- Eh; exact Oj| exact OI].
      - intros E. apply (NBj (pB, AB, nB) BLA). unfold ab3_addr, ab3_size. cbn [fst snd]. rewrite E. lia. }
    assert (SLI : (exists z0 st0 hn0, nth i (d_h d'') h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z0 st0); h_n := hn0 |}
                                      /\ nth i (pws c') 0 = pv)
                  \/ (lib_payload (h_p (nth i (d_h d'') h_empty)) = false /\ nth i (pws c') 0 <> pv)).
    { destruct (SLN i HI) as [(Eh & Ew)|(NLP & NBi)].
      - left. exists z, ist, hn. rewrite Eh, Ew. split; [exact NTH| exact PWSL].
      - right. split; [exact NLP|]. intros E. apply (NBi (pB, AB, nB) BLA). unfold ab3_addr, ab3_size. cbn [fst snd].
        rewrite E. lia. }
    assert (NT : forall a, fp_strmA pv a -> ZtRepA.tfpA (d_t d'') LA' HA a -> False).
    { intros a Fa Ta. rewrite DT in Ta.
      assert (Ta0 : ZtRepA.tfpA (d_t d) LA HA a).
      { destruct LAE as [-> | (blk & ->)]; [exact Ta|].
        exact (proj2 (ZtRepLawsA.trepA_arena m (d_t d) LA HA blk TR ltac:(lia)) a Ta). }
      apply (SAP i a HI); [rewrite NTH; reflexivity| rewrite PWSL; exact Fa| exact Ta0]. }
    destruct (cur_clearKA F RNG' d'' s' m' m'' c' LA' LBL' errv' HA i (pB, AB, nB) pv AOK MO' HB' EPV HSZ HI
                OTH SLI NT MU WM MI'' CUR) as (MO'' & PR'').
    split; [exists LA', LBL', errv'; exact (minvo_closeKA HA F RNG' d'' s' m'' c' LA' LBL' errv' MO'')|].
    intros a Ha HC. destruct (PRES a Ha HC) as [E1 W1]. destruct (PR'' a Ha HC) as [E2 W2].
    split; [rewrite E2; exact E1| intros X; apply W2, W1, X].
  Qed.
End KcurA.
