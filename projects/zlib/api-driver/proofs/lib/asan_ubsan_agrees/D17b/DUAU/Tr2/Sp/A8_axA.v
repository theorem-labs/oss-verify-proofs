(*            (shared C5               , rules                ):                          ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(*                      (                   ;            's approval        of the phase-1 statements, SegUA02 draft
   86a35e12): D17b/DUAU/Tr2/Sp/A8_axA.v, PHASE 1 = the KIT PART of the 11-15 Both/DUA/Sp/A8_axA.v through ax8A_u8c, for the
   r2 INLINED arms (ArmStmtA r4). CHANGES against the port_r2 copy:
   - ax8A: ONE field, presFA AI F (winVA F) m0 m -> presFA AI F (winArmA F) m0 m (inline arms write the locals band and the
     scratch words, inside winArmA); NEW presFA_armA_of_VA (winVA inside winArmA), which the ax8A_* proofs compose with;
   - the callee contracts are the proved r2 sites: Sites.dsl_flag_specA_r2_proof (over Sites.dsl_u8_specA_r2_proof) for
     11-15 A_flagW.dsl_flag_specA, Sites.dsl_u8_specA_r2_proof / Sites.dsl_u8_specA_r2 (dsl_u8_postA, A_DSL_U8F) for
     A_u8FW.dsl_u8_specA / A_u8F;
   - LEFT OUT: ax8A_u32 (no AU A_u32W yet) and everything after ax8A_u8c (ax8A_take .. a8A_zbA: arm 8's allocation steps and
     its out-of-line walk, re-done on the AU_A08 row); a later phase ADDS the allocation lemmas without changing these;
   - the Section hypotheses ACI_SSP / ACI_BUFH / ACI_RSEG (11-15 literal addresses) are dropped (no phase-1 proof reads them);
     the 17b hand-edition header of the 11-15 text is dropped (it describes the walk part only).
   nkeepA / nkeep_* / librep_frameN come from the AU A8_lemA (d54601df), as in 11-15. *)
(*                             (      ): over                                                             7 border Require(s) re-pointed at the twin's D17b/ texts, 8 line(s) changed; nothing else differs *)
(* b6 DRAFT, UNBUILT: both twin of                 (template md5         ); made by                         *)
(* reloc14 41d924cdc2927c11d9b2c4cc0a857017 *)
(* mmap-port (ASan arm 8 [def_header], r0 DRAFT           ): the allocation phase's invariant [ax8A] (U's A8_lem.ax8)
   and its steps: a VM read call ([ax8A_flag]: dsl_flag through A_flag.dsl_flag_specA, the model's flagD by
   ArmKit25A.flag_sim; the invariant re-closed by A_csiteA.minvo_close_csA, the old arena's librep carried by
   A8_lemA.librep_frameN). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpVm. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp Require Import H_flagP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_u16. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_take. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_stage.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A8_lemA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import A8_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_flag. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_csiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmReadA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmKit25A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_flag_specA_r2 dsl_flag_specA_r2_proof dsl_u8_specA_r2 dsl_u8_specA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.
(*           A8_axA edition 2 (additive): imports the phase-2 lemmas need *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_u32_specA_r2 dsl_u32_specA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_flag. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_csiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_csiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmReadA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmKit25A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmKitM2A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_sitesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_sitesAW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_ksiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import AFpkTacA.   (*         release path *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_csiteAC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_u8_specA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_u8_specA_r2_proof.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Local Notation wz z := (Z_to_bv 64 z).

(** mfA composes *)
Lemma mfA_trans : forall k1 k2 (d0 d1 d2 : DS), mfA k1 d0 d1 -> mfA k2 d1 d2 -> 0 <= k1 -> 0 <= k2 -> mfA (k1 + k2) d0 d2.
Proof.
  intros k1 k2 d0 d1 d2 M1 M2 K1 K2.
  destruct M1 as [? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? (n1 & O1) (a1 & R1) ?].
  destruct M2 as [? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? (n2 & O2) (a2 & R2) ?].
  constructor; try congruence; try lia.
  - exists (n2 ++ n1). rewrite O2, O1, app_assoc. reflexivity.
  - exists (a2 ++ a1). rewrite R2, R1, app_assoc. reflexivity.
Qed.

(** a flag read: the pc moves forward inside the frame, bits / nbits change, nothing else mfA sees *)
Lemma mfA_flagD : forall (d : DS), d_pc d <= d_fe d -> mfA 0 d (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d)).
Proof.
  intros d LE. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD_mf d LE) as M. destruct M.
  constructor; assumption.
Qed.

(** a cursor step: nothing mfA sees but the pc *)
Lemma mfA_prstep : forall (d d1 : DS), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.prstep d d1 -> d_pc d <= d_fe d ->
  mfA 0 d d1.
Proof.
  intros d d1 (pc & r & -> & B & R) LE. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia.
  all: exists []; reflexivity.
Qed.

(** a grant: one arena block more, nothing else mfA sees *)
Lemma mfA_zgrant : forall (d : DS) p t, d_pc d <= d_fe d ->
  mfA 0 d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA d p t).
Proof.
  intros d p t LE. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA.
  destruct d; cbn in *. constructor; cbn; try reflexivity; try lia.
  - exists []. reflexivity.
  - exists [(p, t)]. reflexivity.
Qed.

Section A8AX.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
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
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  (** dsl_zalloc's zeroing; the client image ranges A_sitesA and PenvKeepA read *)
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  (** dsl_cstr's copy (A_csiteA) *)
  Hypothesis AMC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memcpy_run6aF.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.

  (** NEW (AU r2,          ): winVA lies inside winArmA, so a call's preservation (over winVA) is an arm-level one *)
  Lemma presFA_armA_of_VA : forall F m m', presFA AI F (winVA F) m m' -> presFA AI F (winArmA F) m m'.
  Proof.
    intros F m m' H. unfold presFA in *. intros a Ha HC. apply H; [exact Ha|]. unfold aclientA in *.
    destruct HC as [(H1 & H2)|[H3|[(b & Hb & Hr & H4)|[H5|(a' & Ha' & H6 & H7)]]]].
    - left. split; [exact H1| intros Wa; apply H2; unfold winArmA; left; exact Wa].
    - right; left; exact H3.
    - right; right; left. exists b. split; [exact Hb|]. split; [exact Hr| intros Wa; apply H4; unfold winArmA; left; exact Wa].
    - right; right; right; left; exact H5.
    - right; right; right; right. exists a'. split; [exact Ha'|].
      split; [intros Wa; apply H6; unfold winArmA; left; exact Wa| exact H7].
  Qed.

  (** the allocation phase's invariant (U's ax8): the opened invariant over the grown arena [pre ++ LA2]; the arm's
      frame cells at sp; the arm-level preservation from the arm's entry [m0]; the tables, handles and block ids as at
      [d2]; the arena grown by [pre]'s blocks; the model frame from [d0]; the librep over the old arena *)
  Definition ax8A (F : actxA) (RNG : footprint) (m0 : mem) (d0 d2 : DS) (LA2 LBL : list ablk3) (ps : list Z) (sp : Z)
      (frame : list cell) (K : Z) (d : DS) (s : PStateA) (m : mem) (c : vmc) (pre : list ablk3) (errv : word) : Prop :=
    MemInvAo librep hp AI glob_shzA F RNG d s m c (pre ++ LA2) LBL errv
    /\ rw_cells psegs m sp frame /\ sp + Z.of_nat (cells_size frame) = ac_sp F /\ ac_lo F + 4096 <= sp
    /\ presFA AI F (winArmA F) m0 m
    /\ d_h d = d_h d2 /\ d_t d = d_t d2 /\ d_blocks d = d_blocks d2
    /\ d_arena d = map (fun b : ablk3 => (fst (fst b), snd b)) pre ++ d_arena d2
    /\ mfA K d0 d /\ dinv d /\ pws c = ps
    /\ librep m d2 ps LA2 LBL /\ arena_blocks_ofA d2 LA2.

  (** the new blocks lie in the heap below ATOP, apart from V *)
  Lemma pre_blkA : forall F RNG s pre LA2 LBL m b, actx_siteA F ->
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F (pre ++ LA2) LBL) m -> In b pre ->
    0 <= ab3_addr b /\ ab3_addr b + ab3_size b <= ATOP
    /\ (ab3_addr b + ab3_size b <= V_A F \/ V_A F + A_V_SIZE <= ab3_addr b).
  Proof.
    intros F RNG s pre LA2 LBL m b AOK HP Hb.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    assert (Hb' : In b (ac_lb F ++ (pre ++ LA2) ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact Hb).
    pose proof (blkA_range AI _ _ _ F (pre ++ LA2) LBL m b HP Hb') as (R1 & R2 & R3).
    destruct VFK as (cf & INF & VSZ). destruct b as [[pb' Ab'] kb'].
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                  (In_LBa_l _ _ _ _ Hb') (In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as D.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in R1.
    unfold ab3_addr, ab3_size in *. cbn in D, R1, R2, R3 |- *. unfold V_A, A_V_OFF, A_V_SIZE in *. lia.
  Qed.

  (** a read step (V's cells, the stack at or above ac_lo) keeps the new blocks *)
  Lemma nkeep_rdA : forall F RNG s pre LA2 LBL m m' W, actx_siteA F ->
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F (pre ++ LA2) LBL) m -> munch W m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => (V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE) \/ ATOP <= fst iv) W ->
    nkeepA pre m m'.
  Proof.
    intros F RNG s pre LA2 LBL m m' W AOK HP MU WM FW.
    apply (nkeep_munchA pre W m m' MU WM). intros b Hb.
    destruct (pre_blkA F RNG s pre LA2 LBL m b AOK HP Hb) as (B0 & BT & BV).
    pose proof (@ATOP_hi rc) as AH.
    split; [exact B0|]. split; [lia|].
    clear - FW BT BV. induction FW as [|[lo hi] W' Hiv FW' IH]; cbn [disjoint_from]; [exact I|].
    split; [cbn [fst snd] in Hiv; lia| exact IH].
  Qed.

  (** a new block's heap facts (AMalloc_iface.AI_block): its range, footprint and shadow *)
  Lemma pre_infoA : forall F RNG s pre LA2 LBL m p A k,
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F (pre ++ LA2) LBL) m -> In (p, A, k) pre ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_range A k
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG A k
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad A)
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen (k + 7))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_shadow m A k.
  Proof.
    intros F RNG s pre LA2 LBL m p A k HP Hb.
    assert (IN : In (to_ablock (p, A, k)) (LBa F (pre ++ LA2) LBL)).
    { apply In_LBa_l. apply in_or_app. right. apply in_or_app. left. apply in_or_app. left. exact Hb. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A k HP IN)
      as (_ & BR & R1 & R2 & SH & _).
    split; [exact BR|]. split; [exact R1|]. split; [exact R2| exact SH].
  Qed.

  (** a field's shadow byte inside a block's whole granules: 0 *)
  Lemma blk_shz_fieldA : forall (m : mem) A k off,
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

  (** the header block (A, 96) among the arm's new blocks: the facts the field walks read *)
  Lemma hdr_factsA : forall F RNG s pre LA2 LBL m p A,
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F (pre ++ LA2) LBL) m -> In (p, A, 96) pre ->
    0 < A + 16 /\ A + 96 <= ATOP /\ A mod 16 = 0
    /\ (Z.shiftr (A + 16) 3 + SHB + 10 <= A + 16 \/ A + 16 + 80 <= Z.shiftr (A + 16) 3 + SHB)
    /\ (forall off n, 0 <= off -> 0 <= n -> off + n <= 80 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (A + 16 + off) n)
    /\ (forall off, 0 <= off < 80 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (Z.shiftr (A + 16 + off) 3 + SHB) 1)
    /\ (forall off, 0 <= off < 80 -> u8ro psegs m (Z.shiftr (A + 16 + off) 3 + SHB) [Z_to_bv 8 0]).
  Proof.
    intros F RNG s pre LA2 LBL m p A HP Hb.
    destruct (pre_infoA F RNG s pre LA2 LBL m p A 96 HP Hb) as (BR & R1 & R2 & SH).
    pose proof BR as (BK & B0 & BT & B16).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    split; [lia|]. split; [lia|]. split; [exact B16|].
    split.
    { unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    split.
    { intros off n O0 N0 ON. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact R1| lia| lia]. }
    split.
    { intros off O. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact R2| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, SHB;
        rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    intros off O. replace (A + 16 + off) with (A + (16 + off)) by lia.
    apply (blk_shz_fieldA m A 96 (16 + off) SH B16); [lia| lia| lia| Z.div_mod_to_equations; lia].
  Qed.

  (** the newest new block is apart from the older ones *)
  Lemma pre_apartA : forall F RNG s b1 pre LA2 LBL m b2,
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F ((b1 :: pre) ++ LA2) LBL) m -> In b2 pre ->
    ab3_addr b1 + ab3_size b1 <= ab3_addr b2 \/ ab3_addr b2 + ab3_size b2 <= ab3_addr b1.
  Proof.
    intros F RNG s b1 pre LA2 LBL m b2 HP Hb.
    assert (NEb : to_ablock b2 <> to_ablock b1).
    { intros E.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
      unfold LBa in ND. apply NoDup_app_remove_r in ND. rewrite map_app in ND. apply NoDup_app_remove_l in ND.
      cbn [app map] in ND. apply List.NoDup_cons_iff in ND. destruct ND as [NI' _].
      apply NI'. rewrite <- E. apply in_map. apply in_or_app. left. apply in_or_app. left. exact Hb. }
    assert (IN1 : In (to_ablock b1) (LBa F ((b1 :: pre) ++ LA2) LBL)).
    { apply In_LBa_l. apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
    assert (IN2 : In (to_ablock b2) (LBa F ((b1 :: pre) ++ LA2) LBL)).
    { apply In_LBa_l. apply in_or_app. right. apply in_or_app. left. right. apply in_or_app. left. exact Hb. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN2 IN1 NEb) as D.
    destruct b1 as [[p1 A1] k1], b2 as [[p2 A2] k2]. unfold ab3_addr, ab3_size. cbn in D |- *. lia.
  Qed.

  (** what one step of the allocation phase keeps, for the arm's own cells: the new blocks (the header's fields, the
      extra buffer) and the client view outside V (the arm's locals in its fake frame and their shadow) *)
  Definition kstepA (F : actxA) (pre : list ablk3) (m m' : mem) : Prop :=
    nkeepA pre m m' /\ presFA AI F (winVA F) m m'.

  (** the new blocks other than [b0] (the header) keep their bytes: what a header store keeps of the buffers *)
  Definition nkeepXA (pre : list ablk3) (b0 : ablk3) (m m' : mem) : Prop :=
    forall a, (exists b, In b pre /\ b <> b0 /\ ab3_addr b <= a < ab3_addr b + ab3_size b) ->
      m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None).

  Lemma nkeepX_ofA : forall pre b0 m m', nkeepA pre m m' -> nkeepXA pre b0 m m'.
  Proof. intros pre b0 m m' K a (b & Hb & _ & Hr). apply K. exists b. split; [exact Hb| exact Hr]. Qed.

  Lemma nkeepX_transA : forall pre b0 m1 m2 m3, nkeepXA pre b0 m1 m2 -> nkeepXA pre b0 m2 m3 -> nkeepXA pre b0 m1 m3.
  Proof.
    intros pre b0 m1 m2 m3 K1 K2 a Ha. destruct (K1 a Ha) as [E1 W1]. destruct (K2 a Ha) as [E2 W2].
    split; [rewrite E2; exact E1| intros X; exact (W2 (W1 X))].
  Qed.

  Lemma nkeepX_subA : forall pre pre' b0 m m', (forall b, In b pre' -> In b pre) -> nkeepXA pre b0 m m' -> nkeepXA pre' b0 m m'.
  Proof. intros pre pre' b0 m m' SUB K a (b & Hb & NE & Hr). apply K. exists b. auto. Qed.

  (** two distinct new blocks are apart *)
  Lemma pre_distinctA : forall F RNG s pre LA2 LBL m b1 b2,
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F (pre ++ LA2) LBL) m -> In b1 pre -> In b2 pre -> b1 <> b2 ->
    ab3_addr b1 + ab3_size b1 <= ab3_addr b2 \/ ab3_addr b2 + ab3_size b2 <= ab3_addr b1.
  Proof.
    intros F RNG s pre LA2 LBL m [[p1 A1] k1] [[p2 A2] k2] HP H1 H2 NE.
    assert (IN1 : In (to_ablock (p1, A1, k1)) (LBa F (pre ++ LA2) LBL)).
    { apply In_LBa_l. apply in_or_app. right. apply in_or_app. left. apply in_or_app. left. exact H1. }
    assert (IN2 : In (to_ablock (p2, A2, k2)) (LBa F (pre ++ LA2) LBL)).
    { apply In_LBa_l. apply in_or_app. right. apply in_or_app. left. apply in_or_app. left. exact H2. }
    assert (NE' : to_ablock (p1, A1, k1) <> to_ablock (p2, A2, k2)).
    { intros E. apply NE. cbn in E. injection E as E1 E2 E3. subst. reflexivity. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN1 IN2 NE') as D.
    unfold ab3_addr, ab3_size. cbn in D |- *. lia.
  Qed.

  (** cells inside one of the other new blocks ride through *)
  Lemma nkeepX_rw_cellsA : forall pre b0 m m' b A cs, nkeepXA pre b0 m m' -> In b pre -> b <> b0 ->
    ab3_addr b <= A -> A + Z.of_nat (cells_size cs) <= ab3_addr b + ab3_size b ->
    rw_cells psegs m A cs -> rw_cells psegs m' A cs.
  Proof.
    intros pre b0 m m' b A cs K Hb NE L U RC. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|].
    intros x Hx. destruct (K x ltac:(exists b; split; [exact Hb| split; [exact NE| lia]])) as [E W].
    split; [unfold mrd; rewrite E; reflexivity| exact W].
  Qed.

  (** a dsl_flag call at the invariant (the arm at sp, the callee's frame below it; both: the callee's window is
      (sp - 64, sp), its frame 48 + dsl_u8's 16, A_flagW.dsl_flag_specA) *)
  Lemma ax8A_flag : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s m c pre errv
      {B} (k : bool -> MD PStateA aptrA zt zobj B) Q (FR : bvmap 5 word) (fc : bv 32)
      (ra x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    ax8A F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv ->
    actx_siteA F -> fpA F RNG -> 0 < zlength (d_prog d) -> 0 <= K ->
    ac_lo F + 4096 + 64 <= sp ->
    (forall (m' : mem) (x1' x5' x11' x12' x13' x14' x15' x16' x17' : word),
       ax8A F RNG m0 d0 d2 LA2 LBL ps sp frame K (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d)) s m'
         (flag_vmc c (to_bytes (d_prog d))) pre errv ->
       kstepA F pre m m' ->
       implMDA RNG (k (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d))
                      (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d))) s Q
         (MS (mkR x1' (wz sp) (wz (ac_gp F)) (wz RATP_A) x5' x6 x7 x8 x9
                  (wz (Z.b2z (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d))))
                  x11' x12' x13' x14' x15' x16' x17' x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             FR (ret_pc ra) fc None m' (seg_rom psegs))) ->
    implMDA RNG (bindD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_flag k d) s Q
      (MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_flag.A_DSL_FLAG) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv B k Q FR fc
           ra x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           AX AOK FP PLP K0 SPLO KC.
    pose proof AX as (MO & FRM & FSZ & SPL4 & PR0 & EH & ET & EB & EA & MF & DI & PWS & LR2 & ABO2).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F (pre ++ LA2) LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in *.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB.
    assert (VT : V_A F + VSIZE <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FKk.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKk.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKk.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    destruct (stk_split psegs m (ac_lo F) sp (ac_sp F) STK ltac:(lia)) as [STL _].
    assert (MC0 : MemInvAc librep hp AI glob_shzA F RNG d s m c)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d s m c)); exists (pre ++ LA2), LBL, errv; exact MO0).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmReadA.rd_pre_ofA librep hp AI glob_shzA F RNG d s m c AOK MC0 PLP)
      as (WFC & PRE & PB & SHB0 & SZV0 & SZP0 & RV0 & RP0 & VIM0 & PL0).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EBT & ENB).
    pose proof (blkA_range AI _ _ _ F (pre ++ LA2) LBL m (ac_buf F) HP (in_or_app _ _ _ (or_introl INB))) as (BK & BS & BT).
    destruct (ac_buf F) as [[pb Ab] nb] eqn:EBUF.
    unfold ab3_addr, ab3_size in BK, BS, BT, IB1, IB3. cbn [fst snd] in BK, BS, BT, IB1, IB3.
    assert (INBL : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
                     (LBa F (pre ++ LA2) LBL)).
    { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
        with (to_ablock (pb, Ab, nb)). apply In_LBa_l. apply in_or_app. left. exact INB. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.blk_rng_subA AI _ _ _ _ _ pb Ab nb (mv_prog c) (mv_prog_len c) HP INBL)
      as RPG.
    rewrite E1, E2 in RPG. unfold zlength in *.
    assert (FOK : flag_ok c) by (unfold flag_ok; rewrite EBT, ENB; split; [exact (vw_bits _ WF)| exact (vw_nbits _ WF)]).
    (* ==== the model ==== *)
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_flag
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD);
      [intros st0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.dsl_flag_run|].
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flag_sim hp (ac_pay F) (ac_cfg F) d c REL WF)
      as (FVAL & REL1 & WF1 & K1).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD_dinv d DI) as DI1.
    pose proof (mfA_flagD d ltac:(rewrite <- E3, <- E5; pose proof (vw_cur _ WF) as (_ & X & _); rewrite E3, E5; exact X)) as MF1.
    destruct K1 as (KP & KC' & KF & KH & KT & KA & KB & KS & KN & _).
    (* ==== the machine: dsl_flag (A_flagW.dsl_flag_specA) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply ((OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_flag_specA_r2_proof.dsl_flag_specA_r2_proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof) RNG sp (V_A F) c (to_bytes (d_prog d)) (ac_lo F) m FR fc);
        [ exact V | exact PB | exact MI | exact PRE | exact FOK | exact STL | lia | lia
        | right; unfold VSIZE in *; lia | rewrite E1, E2; lia | exact PL0 | exact SHB0 | exact SZV0 | exact SZP0
        | exact RV0 | exact RP0 | exact VIM0
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
        | exact FIMG | exact FV | exact FVS
        | rewrite E1, E2; apply RPG; lia | rewrite E1, E2; apply RPG; lia ]. }
    intros ms' POST.
    destruct POST as (x1' & x5' & x11' & x12' & x13' & x14' & x15' & x16' & x17' & m' & -> & MU & WM & MI' & V' & PB' & ST'
                      & SHB' & SZV' & SZP').
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    rewrite <- FVAL. apply KC.
    2: { split.
         - eapply nkeep_rdA; [exact AOK| exact HP| exact MU| exact WM|].
           repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd];
             first [left; unfold VSIZE, A_V_SIZE in *; lia| right; lia].
         - eapply presF_armA with (S := []); [exact HP| exact AOK| exact MU| exact WM| | intros iv []].
           apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|]. apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|].
           apply warmA_cons_stk; [lia| lia|]. apply warmA_nil. }
    (* ==== the invariant at the new state ==== *)
    set (c1 := flag_vmc c (to_bytes (d_prog d))) in *.
    set (W0 := [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584); (sp - 64, sp)]) in MU.
    assert (WA : warmA F W0 []).
    { subst W0. apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|]. apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|].
      apply warmA_cons_stk; [lia| lia|]. apply warmA_nil. }
    assert (SI : scr_ivsA (pre ++ LA2) []) by (intros iv []).
    assert (NI : nb_ivsA pre []) by (intros iv []).
    assert (VBLK : forall b, In b (ac_lb F ++ (pre ++ LA2) ++ LBL) ->
                   ab3_addr b + ab3_size b <= V_A F \/ V_A F + A_V_SIZE <= ab3_addr b).
    { intros b Hb. destruct VFK as (cf & INF & VSZ). destruct b as [[pb' Ab'] kb'].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (In_LBa_l _ _ _ _ Hb) (In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as D.
      unfold ab3_addr, ab3_size. cbn in D |- *. unfold V_A, A_V_OFF, A_V_SIZE in *. lia. }
    assert (FRM' : rw_cells psegs m' sp frame).
    { eapply rw_cells_transport; [exact FRM| exact MU| exact WM|]. subst W0. cbn [disjoint_from].
      unfold VSIZE in *. repeat split; lia. }
    assert (STF' : stk psegs m' (ac_lo F) (ac_sp F)).
    { pose proof (stk_release psegs m' (ac_lo F) sp frame ST' FRM' ltac:(lia)) as X. rewrite FSZ in X. exact X. }
    assert (SO' : stdout_file m' (psa_so s)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU| exact WM| |];
        subst W0; cbn [disjoint_from]; repeat split; lia. }
    assert (SZS' : stk_shz0 psegs m' (ac_sp F) 131072).
    { unfold stk_shz0, shz0, u8ro in *. eapply bytes_at_transport; [exact SZ0| exact MU|]. rewrite repeat_length.
      rewrite nshz_val by lia. rewrite shadow_of_div. subst W0. cbn [disjoint_from].
      unfold amem_rng, VSIZE, SHB, HIGHMEM_LO in *. clear - RV0 ALO ALS AL AH AB47 AAB SPLO. Z.div_mod_to_equations.
      repeat split; lia. }
    assert (SCR' : scratch_okA m' (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d)) (pre ++ LA2)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
        [exact SCR| exact KT| exact MU| exact WM| | | | |]; try (subst W0; cbn [disjoint_from]; repeat split; lia).
      intros b Hb. assert (Hb' : In b (ac_lb F ++ (pre ++ LA2) ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (VBLK b Hb') as VB. pose proof (blkA_range AI _ _ _ F (pre ++ LA2) LBL m b HP Hb') as (R1 & R2 & R3).
      subst W0. cbn [disjoint_from]. unfold A_V_SIZE in *. repeat split; lia. }
    assert (MO' : MemInvAo librep hp AI glob_shzA F RNG (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d)) s m' c1
                    (pre ++ LA2) LBL errv).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_csiteA.minvo_close_csA
        with (d := d) (m := m) (W := W0) (S := []) (c := c);
        try eassumption; try reflexivity. }
    split; [exact MO'|]. split; [exact FRM'|]. split; [exact FSZ|]. split; [exact SPL4|].
    split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR0|]. apply presFA_armA_of_VA.
             eapply presF_armA; eassumption. }
    split; [rewrite KH; exact EH|]. split; [rewrite KT; exact ET|]. split; [rewrite KB; exact EB|].
    split; [rewrite KA; exact EA|].
    split; [replace K with (K + 0) by lia; eapply mfA_trans; [exact MF| exact MF1| lia| lia]|].
    split; [exact DI1|]. split; [exact PWS|].
    split.
    { eapply librep_frameN with (W := W0) (S := []) (pre := pre); try eassumption. }
    exact ABO2.
  Qed.

  (** the close of a dsl_u8 at the invariant; the model's u8DA (U's u8D) by A_hsiteA.u8_simA *)
  (* both (       ): the close after a dsl_u8 CALL (A_u8FW.dsl_u8_specA at the arm's sp): its writes are V's pc word
     AND the callee's 16 bytes below sp, and its post keeps the stack up to sp (ASan: the inlined read, V's word only) *)
  Lemma ax8A_u8_close : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s m m' c pre errv,
    ax8A F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actx_siteA F -> 0 <= K ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F + 4096 + 16 <= sp ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc c)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F) sp ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F + 16, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F + 24); (sp - 16, sp)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' ->
    fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_val c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d))
    /\ ax8A F RNG m0 d0 d2 LA2 LBL ps sp frame K (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d)) s m'
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc c)) pre errv
    /\ kstepA F pre m m'.
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m m' c pre errv AX AOK K0 SPLO V' MI' ST' MU WM.
    pose proof AX as (MO & FRM & FSZ & SPL4 & PR0 & EH & ET & EB & EA & MF & DI & PWS & LR2 & ABO2).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F (pre ++ LA2) LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in *.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB.
    assert (VT : V_A F + VSIZE <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FKk.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKk.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKk.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    pose proof (vw_cur _ WF) as (_ & PCFE & _).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    (* ==== the model ==== *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.u8_simA hp (ac_pay F) (ac_cfg F) d c REL WF)
      as (UVAL & REL1 & WF1 & K1).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.u8D_prstep d) as PS1.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.prstep_dinv d _ PS1 PCFE DI) as DI1.
    pose proof (mfA_prstep d _ PS1 PCFE) as MF1.
    destruct K1 as (KP & KC' & KF & KH & KT & KA & KB & KS & KN & _).
    split; [exact UVAL|].
    set (c1 := set_pc c (u8_pc c)) in *.
    set (d1 := snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d)) in *.
    (* both: V's pc word and the dsl_u8 call's 16 bytes below sp *)
    set (W0 := [(V_A F + 16, V_A F + 24); (sp - 16, sp)]) in MU.
    assert (WA : warmA F W0 []).
    { subst W0. apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|].
      apply warmA_cons_stk; [lia| lia|]. apply warmA_nil. }
    assert (SI : scr_ivsA (pre ++ LA2) []) by (intros iv []).
    assert (NI : nb_ivsA pre []) by (intros iv []).
    assert (VBLK : forall b, In b (ac_lb F ++ (pre ++ LA2) ++ LBL) ->
                   ab3_addr b + ab3_size b <= V_A F \/ V_A F + A_V_SIZE <= ab3_addr b).
    { intros b Hb. destruct VFK as (cf & INF & VSZ). destruct b as [[pb' Ab'] kb'].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (In_LBa_l _ _ _ _ Hb) (In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as D.
      unfold ab3_addr, ab3_size. cbn in D |- *. unfold V_A, A_V_OFF, A_V_SIZE in *. lia. }
    assert (FRM' : rw_cells psegs m' sp frame).
    { eapply rw_cells_transport; [exact FRM| exact MU| exact WM|]. subst W0. cbn [disjoint_from].
      unfold VSIZE in *. repeat split; lia. }
    (* both: the stack up to sp is dsl_u8's post (ST'); above it, the arm's frame (as A8_axA.ax8A_flag) *)
    assert (STF' : stk psegs m' (ac_lo F) (ac_sp F)).
    { pose proof (stk_release psegs m' (ac_lo F) sp frame ST' FRM' ltac:(lia)) as X. rewrite FSZ in X. exact X. }
    assert (SO' : stdout_file m' (psa_so s)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU| exact WM| |];
        subst W0; cbn [disjoint_from]; unfold VSIZE in *; repeat split; lia. }
    assert (SZS' : stk_shz0 psegs m' (ac_sp F) 131072).
    { unfold stk_shz0, shz0, u8ro in *. eapply bytes_at_transport; [exact SZ0| exact MU|]. rewrite repeat_length.
      rewrite nshz_val by lia. rewrite shadow_of_div. subst W0. cbn [disjoint_from].
      unfold amem_rng, VSIZE, A_V_SIZE, SHB, HIGHMEM_LO in *. clear - RV ALO ALS AL AH AB47 AAB VT SPLO. Z.div_mod_to_equations.
      repeat split; lia. }
    assert (SCR' : scratch_okA m' d1 (pre ++ LA2)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
        [exact SCR| exact KT| exact MU| exact WM| | | | |]; try (subst W0; cbn [disjoint_from]; unfold VSIZE in *; repeat split; lia).
      intros b Hb. assert (Hb' : In b (ac_lb F ++ (pre ++ LA2) ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (VBLK b Hb') as VB. pose proof (blkA_range AI _ _ _ F (pre ++ LA2) LBL m b HP Hb') as (R1 & R2 & R3).
      subst W0. cbn [disjoint_from]. unfold A_V_SIZE in *. repeat split; lia. }
    assert (MO' : MemInvAo librep hp AI glob_shzA F RNG d1 s m' c1 (pre ++ LA2) LBL errv).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_csiteA.minvo_close_csA
        with (d := d) (m := m) (W := W0) (S := []) (c := c);
        try eassumption; try reflexivity. }
    split.
    - split; [exact MO'|]. split; [exact FRM'|]. split; [exact FSZ|]. split; [exact SPL4|].
      split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR0|]. apply presFA_armA_of_VA.
               eapply presF_armA; eassumption. }
      split; [rewrite KH; exact EH|]. split; [rewrite KT; exact ET|]. split; [rewrite KB; exact EB|].
      split; [rewrite KA; exact EA|].
      split; [replace K with (K + 0) by lia; eapply mfA_trans; [exact MF| exact MF1| lia| lia]|].
      split; [exact DI1|]. split; [exact PWS|].
      split.
      { eapply librep_frameN with (W := W0) (S := []) (pre := pre); try eassumption. }
      exact ABO2.
    - split; [| eapply presF_armA; eassumption].
      eapply nkeep_rdA; [exact AOK| exact HP| exact MU| exact WM|].
      subst W0. repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd];
        first [left; unfold VSIZE, A_V_SIZE in *; lia| right; lia].
  Qed.

  (** both (       ): ONE dsl_u8 CALL at the invariant (A_u8FW.dsl_u8_specA at the arm's sp, any ra), read as
      dsl_choice n (0 < n): ASan's ax8A_u8a / ax8A_u8b were arm 8's two inlined reads; on both they are calls
      (A8_segA edition 2) and so is every arm's dsl_u8. The continuation is at ra's return, a0 = the byte. *)
  Lemma ax8A_u8c : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s m c pre errv (n : N)
      {B} (k : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj B) Q (FR : bvmap 5 word) (fc : bv 32)
      (ra x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    ax8A F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actx_siteA F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.fpA F RNG -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d) -> 0 <= K -> (0 < n)%N ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F + 4096 + 16 <= sp ->
    (forall (m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) (x1' x11' x12' x13' x14' x15' : word),
       ax8A F RNG m0 d0 d2 LA2 LBL ps sp frame K (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d)) s m'
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc c)) pre errv ->
       kstepA F pre m m' ->
       fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_val c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d)) ->
       implMDA RNG (k (Z.to_N (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d)) mod n)%N
                      (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d))) s Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1' (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_val c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d)))) x11' x12' x13' x14' x15' x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc ra) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice n) k d) s Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F)) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2.A_DSL_U8F) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv n B k Q FR fc
           ra x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           AX AOK FP PLP K0 NP SPLO KC.
    pose proof AX as (MO & FRM & FSZ & SPL4 & PR0 & EH & ET & EB & EA & MF & DI & PWS & LR2 & ABO2).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F (pre ++ LA2) LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in *.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB.
    assert (VT : V_A F + VSIZE <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FKk.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKk.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKk.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    destruct (stk_split psegs m (ac_lo F) sp (ac_sp F) STK ltac:(lia)) as [STL _].
    assert (MC0 : MemInvAc librep hp AI glob_shzA F RNG d s m c)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d s m c)); exists (pre ++ LA2), LBL, errv; exact MO0).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmReadA.rd_pre_ofA librep hp AI glob_shzA F RNG d s m c AOK MC0 PLP)
      as (WFC & PRE & PB & SHB0 & SZV0 & SZP0 & RV0 & RP0 & VIM0 & PL0).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (blkA_range AI _ _ _ F (pre ++ LA2) LBL m (ac_buf F) HP (in_or_app _ _ _ (or_introl INB))) as (BK & BS & BT).
    destruct (ac_buf F) as [[pb Ab] nb] eqn:EBUF.
    unfold ab3_addr, ab3_size in BK, BS, BT, IB1, IB3. cbn [fst snd] in BK, BS, BT, IB1, IB3.
    assert (INBL : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
                     (LBa F (pre ++ LA2) LBL)).
    { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
        with (to_ablock (pb, Ab, nb)). apply In_LBa_l. apply in_or_app. left. exact INB. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.blk_rng_subA AI _ _ _ _ _ pb Ab nb (mv_prog c) (mv_prog_len c) HP INBL)
      as RPG.
    rewrite E1, E2 in RPG. unfold zlength in *.
    (* ==== the model: dsl_choice n = u8DA, mod n ==== *)
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice n)
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA n));
      [intros st0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.dsl_choice_runA|].
    assert (ECH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA n d
                  = ((Z.to_N (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d)) mod n)%N,
                     snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d))).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA.
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d).
      replace (n =? 0)%N with false by (symmetry; apply N.eqb_neq; lia). reflexivity. }
    rewrite ECH. cbn [fst snd].
    (* ==== the machine: dsl_u8 (A_u8FW.dsl_u8_specA) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof RNG sp (V_A F) c (to_bytes (d_prog d)) (ac_lo F) m FR fc);
        [ exact V | exact PB | exact MI | exact PRE | exact STL | lia | lia
        | right; unfold VSIZE in *; lia | rewrite E1, E2; lia | exact PL0 | exact SHB0 | exact SZV0
        | exact SZP0 | exact RV0 | exact RP0 | exact VIM0
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
        | exact FIMG | exact FV | exact FVS
        | rewrite E1, E2; apply RPG; lia | rewrite E1, E2; apply RPG; lia ]. }
    intros ms' POST. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2.dsl_u8_postA in POST.
    destruct POST as (x1' & x11' & x12' & x13' & x14' & x15' & m' & -> & MU & WM & MI' & V' & PB' & ST' & _).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
    destruct (ax8A_u8_close F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m m' c pre errv AX AOK K0 SPLO V' MI' ST' MU WM)
      as (UV & AX' & KS).
    eapply KC; [exact AX'| exact KS| exact UV].
  Qed.

  (* ====           A8_axA EDITION 2 (additive;                   ,                 ): arm 8's frame-free
     allocation-phase steps of the 11-15 Both/DUA/Sp/A8_axA.v, after ax8A_u8c; the lemmas above are 0c256358's,
     word for word ==== *)

  (* edition 2: the AU-only client-range laws the phase-2 calls need (A_ksiteA.penvA_m_zkeepA: ACI_SSP;
     A_csiteAC.cstr_siteA: LAWS). ONE hypothesis LAWS (                   form, as A_csiteAC), its AU-only fields
     bound by Lets. Declared after 0c256358's lemmas: none of them uses it, so their Section arguments and order
     are unchanged. *)
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Let ACI_SSP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_ssp _ _ LAWS.
  Let ACI_BUFH := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_bufh _ _ LAWS.
  Let ACI_RSEG := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_rseg _ _ LAWS.

  (** a dsl_u32 call at the invariant *)
  Lemma ax8A_u32 : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s m c pre errv
      {B} (k : Z -> MD PStateA aptrA zt zobj B) Q (FR : bvmap 5 word) (fc : bv 32)
      (ra x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    ax8A F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv ->
    actx_siteA F -> fpA F RNG -> 0 < zlength (d_prog d) -> 0 <= K ->
    ac_lo F + 4096 + 48 <= sp ->
    (forall (m' : mem) (x1' x11' x12' x13' x14' x15' x16' x17' : word),
       ax8A F RNG m0 d0 d2 LA2 LBL ps sp frame K (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.u32f d)) s m'
         (set_pc c (u32_pc c (to_bytes (d_prog d)))) pre errv ->
       kstepA F pre m m' ->
       0 <= fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.u32f d) < 2^32 ->
       implMDA RNG (k (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.u32f d))
                      (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.u32f d))) s Q
         (MS (mkR x1' (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9
                  (wz (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.u32f d)))
                  x11' x12' x13' x14' x15' x16' x17' x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             FR (ret_pc ra) fc None m' (seg_rom psegs))) ->
    implMDA RNG (bindD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u32 k d) s Q
      (MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_u32.A_DSL_U32) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv B k Q FR fc
           ra x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           AX AOK FP PLP K0 SPLO KC.
    pose proof AX as (MO & FRM & FSZ & SPL4 & PR0 & EH & ET & EB & EA & MF & DI & PWS & LR2 & ABO2).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F (pre ++ LA2) LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in *.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB.
    assert (VT : V_A F + VSIZE <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FKk.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKk.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKk.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    destruct (stk_split psegs m (ac_lo F) sp (ac_sp F) STK ltac:(lia)) as [STL _].
    assert (MC0 : MemInvAc librep hp AI glob_shzA F RNG d s m c)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d s m c)); exists (pre ++ LA2), LBL, errv; exact MO0).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmReadA.rd_pre_ofA librep hp AI glob_shzA F RNG d s m c AOK MC0 PLP)
      as (WFC & PRE & PB & SHB0 & SZV0 & SZP0 & RV0 & RP0 & VIM0 & PL0).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (blkA_range AI _ _ _ F (pre ++ LA2) LBL m (ac_buf F) HP (in_or_app _ _ _ (or_introl INB))) as (BK & BS & BT).
    destruct (ac_buf F) as [[pb Ab] nb] eqn:EBUF.
    unfold ab3_addr, ab3_size in BK, BS, BT, IB1, IB3. cbn [fst snd] in BK, BS, BT, IB1, IB3.
    assert (INBL : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
                     (LBa F (pre ++ LA2) LBL)).
    { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
        with (to_ablock (pb, Ab, nb)). apply In_LBa_l. apply in_or_app. left. exact INB. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.blk_rng_subA AI _ _ _ _ _ pb Ab nb (mv_prog c) (mv_prog_len c) HP INBL)
      as RPG.
    rewrite E1, E2 in RPG. unfold zlength in *.
    (* ==== the model ==== *)
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u32
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.u32f);
      [intros st0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.dsl_u32_eval|].
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.u32_simA hp (ac_pay F) (ac_cfg F) d c REL WF)
      as (UVAL & REL1 & WF1 & K1 & PS1 & UR).
    pose proof (vw_cur _ WF) as (_ & PCFE & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.prstep_dinv d _ PS1 PCFE DI) as DI1.
    pose proof (mfA_prstep d _ PS1 PCFE) as MF1.
    destruct K1 as (KP & KC' & KF & KH & KT & KA & KB & KS & KN & _).
    (* ==== the machine: dsl_u32 (11-15 A_u32W.dsl_u32_specA = Sites.dsl_u32_specA_r2_proof) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply ((OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u32_specA_r2_proof.dsl_u32_specA_r2_proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof) RNG sp (V_A F) c (to_bytes (d_prog d)) (ac_lo F) m FR fc);
        [ exact V | exact PB | exact MI | exact PRE | exact STL | lia | lia
        | right; unfold VSIZE in *; lia | rewrite E1, E2; lia | exact PL0 | exact SHB0 | exact SZV0 | exact SZP0
        | exact RV0 | exact RP0 | exact VIM0
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
        | exact FIMG | exact FV | exact FVS
        | rewrite E1, E2; apply RPG; lia | rewrite E1, E2; apply RPG; lia ]. }
    intros ms' POST.
    destruct POST as (x1' & x11' & x12' & x13' & x14' & x15' & x16' & x17' & m' & -> & MU & WM & MI' & V' & PB' & ST'
                      & SHB' & SZV' & SZP').
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    rewrite <- UVAL. apply KC; [| | exact UR].
    2: { split.
         - eapply nkeep_rdA; [exact AOK| exact HP| exact MU| exact WM|].
           repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd];
             first [left; unfold VSIZE, A_V_SIZE in *; lia| right; lia].
         - eapply presF_armA with (S := []); [exact HP| exact AOK| exact MU| exact WM| | intros iv []].
           apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|].
           apply warmA_cons_stk; [lia| lia|]. apply warmA_nil. }
    (* ==== the invariant at the new state ==== *)
    set (c1 := set_pc c (u32_pc c (to_bytes (d_prog d)))) in *.
    set (W0 := [(V_A F + 16, V_A F + 24); (sp - 48, sp)]) in MU.
    assert (WA : warmA F W0 []).
    { subst W0. apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|].
      apply warmA_cons_stk; [lia| lia|]. apply warmA_nil. }
    assert (SI : scr_ivsA (pre ++ LA2) []) by (intros iv []).
    assert (NI : nb_ivsA pre []) by (intros iv []).
    assert (VBLK : forall b, In b (ac_lb F ++ (pre ++ LA2) ++ LBL) ->
                   ab3_addr b + ab3_size b <= V_A F \/ V_A F + A_V_SIZE <= ab3_addr b).
    { intros b Hb. destruct VFK as (cf & INF & VSZ). destruct b as [[pb' Ab'] kb'].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (In_LBa_l _ _ _ _ Hb) (In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as D.
      unfold ab3_addr, ab3_size. cbn in D |- *. unfold V_A, A_V_OFF, A_V_SIZE in *. lia. }
    assert (FRM' : rw_cells psegs m' sp frame).
    { eapply rw_cells_transport; [exact FRM| exact MU| exact WM|]. subst W0. cbn [disjoint_from].
      unfold VSIZE in *. repeat split; lia. }
    assert (STF' : stk psegs m' (ac_lo F) (ac_sp F)).
    { pose proof (stk_release psegs m' (ac_lo F) sp frame ST' FRM' ltac:(lia)) as X. rewrite FSZ in X. exact X. }
    assert (SO' : stdout_file m' (psa_so s)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU| exact WM| |];
        subst W0; cbn [disjoint_from]; repeat split; lia. }
    assert (SZS' : stk_shz0 psegs m' (ac_sp F) 131072).
    { unfold stk_shz0, shz0, u8ro in *. eapply bytes_at_transport; [exact SZ0| exact MU|]. rewrite repeat_length.
      rewrite nshz_val by lia. rewrite shadow_of_div. subst W0. cbn [disjoint_from].
      unfold amem_rng, VSIZE, SHB, HIGHMEM_LO in *. clear - RV0 ALO ALS AL AH AB47 AAB SPLO. Z.div_mod_to_equations.
      repeat split; lia. }
    assert (SCR' : scratch_okA m' (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.u32f d)) (pre ++ LA2)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
        [exact SCR| exact KT| exact MU| exact WM| | | | |]; try (subst W0; cbn [disjoint_from]; repeat split; lia).
      intros b Hb. assert (Hb' : In b (ac_lb F ++ (pre ++ LA2) ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (VBLK b Hb') as VB. pose proof (blkA_range AI _ _ _ F (pre ++ LA2) LBL m b HP Hb') as (R1 & R2 & R3).
      subst W0. cbn [disjoint_from]. unfold A_V_SIZE in *. repeat split; lia. }
    assert (MO' : MemInvAo librep hp AI glob_shzA F RNG (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.u32f d)) s m' c1
                    (pre ++ LA2) LBL errv).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_csiteA.minvo_close_csA
        with (d := d) (m := m) (W := W0) (S := []) (c := c);
        try eassumption; try reflexivity. }
    split; [exact MO'|]. split; [exact FRM'|]. split; [exact FSZ|]. split; [exact SPL4|].
    split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR0|]. apply presFA_armA_of_VA.
             eapply presF_armA; eassumption. }
    split; [rewrite KH; exact EH|]. split; [rewrite KT; exact ET|]. split; [rewrite KB; exact EB|].
    split; [rewrite KA; exact EA|].
    split; [replace K with (K + 0) by lia; eapply mfA_trans; [exact MF| exact MF1| lia| lia]|].
    split; [exact DI1|]. split; [exact PWS|].
    split.
    { eapply librep_frameN with (W := W0) (S := []) (pre := pre); try eassumption. }
    exact ABO2.
  Qed.

  (** a dsl_take(V, 256, &len) call at the invariant, the length cell in the arm's own frame at sp + off
      (A_take.dsl_take_specA; the model's takeDA by ArmKitM1A.take_sim): the frame's cell holds len after *)
  Lemma ax8A_take : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps sp flo jw fhi off K (d : DS) s m c pre errv
      {B} (k : list Z -> MD PStateA aptrA zt zobj B) Q (FR : bvmap 5 word) (fc : bv 32)
      (ra x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    ax8A F RNG m0 d0 d2 LA2 LBL ps sp (flo ++ C8 jw :: fhi) K d s m c pre errv ->
    Z.of_nat (cells_size flo) = off -> (sp + off) mod 8 = 0 ->
    actx_siteA F -> fpA F RNG -> 0 < zlength (d_prog d) -> 0 <= K ->
    ac_lo F + 4096 + 64 <= sp -> ac_sp F - ARM_STACK_A <= sp ->
    (forall (m' : mem) (x1' x11' x12' x13' x14' x15' x16' x17' : word),
       ax8A F RNG m0 d0 d2 LA2 LBL ps sp (flo ++ C8 (wz (take_w c (to_bytes (d_prog d)) 256)) :: fhi) K
         (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.takeDA 256 d)) s m'
         (take_vmc c (to_bytes (d_prog d)) 256) pre errv ->
       kstepA F pre m m' ->
       to_bytes (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.takeDA 256 d))
         = fst (take_src c (to_bytes (d_prog d)) 256) ->
       implMDA RNG (k (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.takeDA 256 d))
                      (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.takeDA 256 d))) s Q
         (MS (mkR x1' (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9
                  (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_take.take_ptrA c (to_bytes (d_prog d))))
                  x11' x12' x13' x14' x15' x16' x17' x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             FR (ret_pc ra) fc None m' (seg_rom psegs))) ->
    implMDA RNG (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_take DslZlib.Lz 256) k d) s Q
      (MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) (wz 256) (wz (sp + off)) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_take.A_DSL_TAKE) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps sp flo jw fhi off K d s m c pre errv B k Q FR fc
           ra x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           AX EOFF OAL AOK FP PLP K0 SPLO SPW KC.
    pose proof AX as (MO & FRM & FSZ & SPL4 & PR0 & EH & ET & EB & EA & MF & DI & PWS & LR2 & ABO2).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F (pre ++ LA2) LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in *.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size_app in FSZ, FRB. cbn [cells_size csize] in FSZ, FRB.
    assert (VT : V_A F + VSIZE <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FKk.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKk.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKk.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    destruct (stk_split psegs m (ac_lo F) sp (ac_sp F) STK ltac:(lia)) as [STL _].
    assert (MC0 : MemInvAc librep hp AI glob_shzA F RNG d s m c)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d s m c)); exists (pre ++ LA2), LBL, errv; exact MO0).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmReadA.rd_pre_ofA librep hp AI glob_shzA F RNG d s m c AOK MC0 PLP)
      as (WFC & PRE & PB & SHB0 & SZV0 & SZP0 & RV0 & RP0 & VIM0 & PL0).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (blkA_range AI _ _ _ F (pre ++ LA2) LBL m (ac_buf F) HP (in_or_app _ _ _ (or_introl INB))) as (BK & BS & BT).
    destruct (ac_buf F) as [[pb Ab] nb] eqn:EBUF.
    unfold ab3_addr, ab3_size in BK, BS, BT, IB1, IB3. cbn [fst snd] in BK, BS, BT, IB1, IB3.
    assert (INBL : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
                     (LBa F (pre ++ LA2) LBL)).
    { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
        with (to_ablock (pb, Ab, nb)). apply In_LBa_l. apply in_or_app. left. exact INB. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.blk_rng_subA AI _ _ _ _ _ pb Ab nb (mv_prog c) (mv_prog_len c) HP INBL)
      as RPG.
    rewrite E1, E2 in RPG. unfold zlength in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
    (* the length cell and its shadow *)
    pose proof (cells_getA m sp flo (C8 jw) fhi FRM) as OC. rewrite EOFF in OC.
    assert (SZO : shz0 psegs m (sp + off) 8).
    { unfold stk_shz0 in SZ0.
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m (ac_sp F - 131072) 131072); [lia| lia| lia| lia| lia| exact SZ0]. }
    (* ==== the model: dsl_take's run ==== *)
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_take DslZlib.Lz 256)
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.takeDA 256));
      [intros st0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.dsl_take_runA|].
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.take_sim hp (ac_pay F) (ac_cfg F) 256 d c REL WF ltac:(lia))
      as (TB & REL1 & WF1 & K1).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.takeD_prstep 256 d) as PS1.
    change (Z.of_N 256) with 256 in TB, REL1. unfold take_src in REL1. cbn [snd] in REL1.
    pose proof (vw_cur _ WF) as (_ & PCFE & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.prstep_dinv d _ PS1 PCFE DI) as DI1.
    pose proof (mfA_prstep d _ PS1 PCFE) as MF1.
    destruct K1 as (KP & KC' & KF & KH & KT & KA & KB & KS & KN & _).
    (* ==== the machine: dsl_take (A_take.dsl_take_specA) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_take.dsl_take_specA RNG sp (V_A F) (sp + off) c (to_bytes (d_prog d)) 256
                (ac_lo F) jw m FR fc);
        [ exact V | exact PB | exact MI | exact PRE | lia | exact OC | exact OAL
        | right; unfold VSIZE in *; lia | right; lia | right; rewrite E1, E2; lia | exact STL | lia | lia
        | right; unfold VSIZE in *; lia | rewrite E1, E2; lia | exact PL0 | exact SHB0 | exact SZV0 | exact SZP0 | exact SZO
        | exact RV0 | exact RP0 | unfold amem_rng, HIGHMEM_LO; right; lia | exact VIM0 | lia
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
        | exact FIMG | exact FV | exact FVS
        | rewrite E1, E2; apply RPG; lia | rewrite E1, E2; apply RPG; lia
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub;
            [exact FSTKS| rewrite !shadow_of_div; unfold SHB; clear - ALS SPLO ALO EOFF; Z.div_mod_to_equations; lia
            | rewrite !shadow_of_div; unfold SHB; clear - TOP FRB FSZ EOFF; Z.div_mod_to_equations; lia] ]. }
    intros ms' POST.
    destruct POST as (x1' & x11' & x12' & x13' & x14' & x15' & x16' & x17' & m' & -> & MU & WM & MI' & V' & PB' & ST'
                      & OC' & SHB' & SZV' & SZP' & SZO').
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    set (c1 := take_vmc c (to_bytes (d_prog d)) 256) in *.
    set (len := take_w c (to_bytes (d_prog d)) 256) in *.
    set (W0 := [(V_A F + 16, V_A F + 24); (sp + off, sp + off + 8); (sp - 64, sp)]) in MU.
    (* the new frame *)
    assert (FRM' : rw_cells psegs m' sp (flo ++ C8 (wz len) :: fhi)).
    { eapply cells_putWA; [exact FRM| exact MU| exact WM| | | rewrite EOFF; exact OC'| reflexivity];
        rewrite EOFF; subst W0; cbn [disjoint_from csize]; unfold VSIZE in *; repeat split; lia. }
    assert (STF' : stk psegs m' (ac_lo F) (ac_sp F)).
    { pose proof (stk_release psegs m' (ac_lo F) sp _ ST' FRM' ltac:(lia)) as X.
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size_app in X. cbn [cells_size csize] in X.
      replace (sp + Z.of_nat (cells_size flo + S (S (S (S (S (S (S (S (cells_size fhi))))))))))
        with (ac_sp F) in X by lia. exact X. }
    assert (WA : warmA F W0 []).
    { subst W0. apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|]. apply warmA_cons_stk; [lia| lia|].
      apply warmA_cons_stk; [lia| lia|]. apply warmA_nil. }
    assert (SI : scr_ivsA (pre ++ LA2) []) by (intros iv []).
    assert (NI : nb_ivsA pre []) by (intros iv []).
    assert (VBLK : forall b, In b (ac_lb F ++ (pre ++ LA2) ++ LBL) ->
                   ab3_addr b + ab3_size b <= V_A F \/ V_A F + A_V_SIZE <= ab3_addr b).
    { intros b Hb. destruct VFK as (cf & INF & VSZ). destruct b as [[pb' Ab'] kb'].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (In_LBa_l _ _ _ _ Hb) (In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as D.
      unfold ab3_addr, ab3_size. cbn in D |- *. unfold V_A, A_V_OFF, A_V_SIZE in *. lia. }
    assert (SO' : stdout_file m' (psa_so s)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU| exact WM| |];
        subst W0; cbn [disjoint_from]; unfold VSIZE in *; repeat split; lia. }
    assert (SZS' : stk_shz0 psegs m' (ac_sp F) 131072).
    { unfold stk_shz0, shz0, u8ro in *. eapply bytes_at_transport; [exact SZ0| exact MU|]. rewrite repeat_length.
      rewrite nshz_val by lia. rewrite shadow_of_div. subst W0. cbn [disjoint_from].
      unfold amem_rng, VSIZE, A_V_SIZE, SHB, HIGHMEM_LO in *. clear - RV ALO ALS AL AH AB47 AAB SPLO VT FSZ FRB EOFF.
      Z.div_mod_to_equations. repeat split; lia. }
    assert (SCR' : scratch_okA m' (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.takeDA 256 d)) (pre ++ LA2)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
        [exact SCR| exact KT| exact MU| exact WM| | | | |]; try (subst W0; cbn [disjoint_from]; unfold VSIZE in *; repeat split; lia).
      intros b Hb. assert (Hb' : In b (ac_lb F ++ (pre ++ LA2) ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (VBLK b Hb') as VB. pose proof (blkA_range AI _ _ _ F (pre ++ LA2) LBL m b HP Hb') as (R1 & R2 & R3).
      subst W0. cbn [disjoint_from]. unfold A_V_SIZE in *. repeat split; lia. }
    assert (MO' : MemInvAo librep hp AI glob_shzA F RNG (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.takeDA 256 d)) s m' c1
                    (pre ++ LA2) LBL errv).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_csiteA.minvo_close_csA
        with (d := d) (m := m) (W := W0) (S := []) (c := c);
        try eassumption; try reflexivity. }
    apply KC.
    - split; [exact MO'|]. split; [exact FRM'|].
      split; [rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size_app; cbn [cells_size csize]; lia|].
      split; [exact SPL4|].
      split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR0|]. apply presFA_armA_of_VA.
               eapply presF_armA; eassumption. }
      split; [rewrite KH; exact EH|]. split; [rewrite KT; exact ET|]. split; [rewrite KB; exact EB|].
      split; [rewrite KA; exact EA|].
      split; [replace K with (K + 0) by lia; eapply mfA_trans; [exact MF| exact MF1| lia| lia]|].
      split; [exact DI1|]. split; [exact PWS|].
      split.
      { eapply librep_frameN with (W := W0) (S := []) (pre := pre); try eassumption. }
      exact ABO2.
    - split; [| eapply presF_armA; eassumption].
      eapply nkeep_rdA; [exact AOK| exact HP| exact MU| exact WM|].
      subst W0. repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd];
        first [left; unfold VSIZE, A_V_SIZE in *; lia| right; lia].
    - exact TB.
  Qed.

  (** __asan_memcpy(e, src, len) at the invariant (D6A/CalleeF6a.asan_memcpy_run6aF), from the program in the input
      buffer into the payload of the newest of the arm's blocks (the extra buffer): the payload holds the bytes after; the
      older new blocks and the client view are kept *)
  Lemma ax8A_mc : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s m c pe Ae ne pre0 errv
      {A'} (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M PStateA A') Q (FR : bvmap 5 word) (fc : bv 32) (src len : Z) (junk bs : list byte)
      (ra x3 x4 t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    ax8A F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c ((pe, Ae, ne) :: pre0) errv ->
    actx_siteA F -> fpA F RNG -> (4 <= length LA2)%nat ->
    0 < len -> 16 + len <= ne -> length bs = Z.to_nat len ->
    ab3_addr (ac_buf F) <= src -> src + len <= ab3_addr (ac_buf F) + ab3_size (ac_buf F) ->
    rdn psegs m (wz src) (Z.to_nat len) = Some bs ->
    rw_cells psegs m (Ae + 16) [CB (Z.to_nat len) junk] ->
    ac_lo F + 8192 <= sp -> ac_sp F - ARM_STACK_A + 4096 <= sp -> sp mod 16 = 0 ->
    (forall (m' : mem) (u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word),
       ax8A F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m' c ((pe, Ae, ne) :: pre0) errv ->
       nkeepA pre0 m m' -> presFA AI F (winVA F) m m' ->
       rw_cells psegs m' (Ae + 16) [CB (Z.to_nat len) bs] ->
       implMDA RNG X s Q (MS (mkR ra (wz sp) x3 x4 u0 u1 u2 s0 s1 (wz (Ae + 16)) b1 b2 b3 b4 b5 b6 b7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6) FR (ret_pc ra) fc None m' (seg_rom psegs))) ->
    implMDA RNG X s Q
      (MS (mkR ra (wz sp) x3 x4 t0 t1 t2 s0 s1 (wz (Ae + 16)) (wz src) (wz len) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAU.f___asan_memcpy) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pe Ae ne pre0 errv A' X Q FR fc src len junk bs
           ra x3 x4 t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           AX AOK FP L4 L0 LN LB SR1 SR2 RD JC SPLO SPW SP16 KC.
    pose proof AX as (MO & FRM & FSZ & SPL4 & PR0 & EH & ET & EB & EA & MF & DI & PWS & LR2 & ABO2).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F (((pe, Ae, ne) :: pre0) ++ LA2) LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in *.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB.
    pose proof RTC as RTC'.
    (* the two blocks: the input buffer and the extra buffer *)
    pose proof (blkA_range AI _ _ _ F _ LBL m (ac_buf F) HP (in_or_app _ _ _ (or_introl INB))) as (BK & BS & BT).
    destruct (ac_buf F) as [[pb Ab] nb] eqn:EBUF.
    unfold ab3_addr, ab3_size in BK, BS, BT, SR1, SR2. cbn [fst snd] in BK, BS, BT, SR1, SR2.
    assert (INBL : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
                     (LBa F (((pe, Ae, ne) :: pre0) ++ LA2) LBL)).
    { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
        with (to_ablock (pb, Ab, nb)). apply In_LBa_l. apply in_or_app. left. exact INB. }
    assert (INE : In (pe, Ae, ne) (((pe, Ae, ne) :: pre0) ++ LA2)) by (left; reflexivity).
    assert (INEL : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pe) Ae ne)
                     (LBa F (((pe, Ae, ne) :: pre0) ++ LA2) LBL)).
    { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pe) Ae ne)
        with (to_ablock (pe, Ae, ne)). apply In_LBa_l. apply in_or_app. right. apply in_or_app. left. exact INE. }
    destruct (pre_blkA F RNG s ((pe, Ae, ne) :: pre0) LA2 LBL m (pe, Ae, ne) AOK HP (or_introl eq_refl)) as (EB0 & EBT & EBV).
    unfold ab3_addr, ab3_size in EB0, EBT, EBV. cbn [fst snd] in EB0, EBT, EBV.
    pose proof (blkA_range AI _ _ _ F _ LBL m (pe, Ae, ne) HP
                  ltac:(apply in_or_app; right; apply in_or_app; left; exact INE)) as (EK & ES & ET').
    unfold ab3_addr, ab3_size in EK, ES, ET'. cbn [fst snd] in EK, ES, ET'.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK, EK.
    (* the two blocks are apart *)
    assert (DPE : Ae + ne <= Ab \/ Ab + nb <= Ae).
    { assert (NE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pe) Ae ne
                   <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb) Ab nb).
      { intros E. injection E as <- <- <-.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
        unfold LBa in ND. apply NoDup_app_remove_r in ND. rewrite map_app in ND.
        apply (nodup_app_apartA _ _ (to_ablock (pe, Ae, ne)) ND).
        - apply in_map. exact INB.
        - apply in_map. apply in_or_app. left. exact INE. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INEL INBL NE) as D.
      cbn in D. lia. }
    (* ==== __asan_memcpy's premises ==== *)
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ _ pb Ab nb src len HP INBL
                ltac:(lia) ltac:(lia) ltac:(lia)) as (SHP & AWP & RP & WSP).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ _ pe Ae ne (Ae + 16) len HP INEL
                ltac:(lia) ltac:(lia) ltac:(lia)) as (SHQ & AWQ & RQ & WSQ).
    assert (MAPQ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m (Ae + 16) len).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.cells_mapped m (Ae + 16) _ JC ltac:(lia)) as XQ.
      cbn [cells_size csize] in XQ. rewrite Nat.add_0_r, Z2Nat.id in XQ by lia. intros x Hx. apply XQ. lia. }
    destruct (stk_split psegs m (ac_lo F) sp (ac_sp F) STK ltac:(lia)) as [STL _].
    assert (MAPS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m (sp - 4096) 4096)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.stk_mapped; [exact STL| lia| lia| lia]).
    assert (SZW : stk_shz0 psegs m sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK).
    { unfold stk_shz0 in SZ0 |- *. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m (ac_sp F - 131072) 131072);
        [lia| lia| lia| lia| lia| exact SZ0]. }
    assert (USP : bv_unsigned (wz sp) = sp) by (change (wz sp) with (Mem.wa sp); apply Mem.wa_unsigned; lia).
    (* ==== the call ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (AMC RNG ra (wz sp) x3 x4 t0 t1 t2 s0 s1 (wz (Ae + 16)) (wz src) (wz len) a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m (Ae + 16) src (Z.to_nat len) bs).
      all: rewrite ?USP, ?Z2Nat.id by lia.
      (* the call's premises, one sentence each (    ; the original single dispatch was 2.05 s u) *)
      1: exact RD.
      1: lia.
      1: lia.
      1: lia.
      1: lia.
      1: lia.
      1: exact MAPQ.
      1: intros _; split; [exact SHP| split; [exact SHQ| split; [exact AWP| exact AWQ]]].
      1: exact RTC.
      1: exact MI.
      1: unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK, HIGHMEM_LO; lia.
      1: lia.
      1: exact SZW.
      1: unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; exact MAPS.
      1: unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; lia.
      1: unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; lia.
      1: reflexivity.
      1: reflexivity.
      1: reflexivity.
      1: exact FIMG.
      1: unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia].
      1: exact RP.
      1: exact RQ.
      1: intros _; split; [exact WSP| exact WSQ]. }
    intros ms' POST.
    destruct POST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m4 & -> & AG4 & SZ4 & GR4 & MI4).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    rewrite USP in AG4, SZ4.
    (* ==== what the copy changed: the payload, and the stack window below sp with its shadow ==== *)
    assert (WB4 : forall x : word, ~ (Ae + 16 <= bv_unsigned x < Ae + 16 + len) ->
                  ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges
                      (stk_out sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK) (bv_unsigned x) ->
                  m4 x = m x).
    { intros x H1 H2. rewrite (AG4 x H2).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.wbytes_inside;
        [lia| rewrite LB, Z2Nat.id by lia; lia| rewrite LB, Z2Nat.id by lia; exact H1]. }
    assert (OUTS : forall a, ~ (sp - 4096 <= a < sp) ->
              ~ (shadow_of (sp - 4096) <= a < shadow_of (sp - 4096) + Z.of_nat (nshz (sp - 4096) 4096)) ->
              ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges
                  (stk_out sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK) a).
    { intros a H1 H2. unfold stk_out, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges]. intros [HH|[HH|[]]]; lia. }
    pose proof SZW as SZWu. pose proof SZ4 as SZ4u.
    unfold stk_shz0, shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in SZWu, SZ4u.
    assert (SHL4 : AddrAU.img_hi <= shadow_of (sp - 4096)).
    { unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (E4 : forall a, 0 <= a < 2^64 -> ~ (Ae + 16 <= a < Ae + 16 + len) -> ~ (sp - 4096 <= a < sp) ->
              m4 (wa a) = m (wa a)).
    { intros a Ha NQ NS.
      destruct (Z_lt_le_dec a (shadow_of (sp - 4096))) as [L2|L2];
        [| destruct (Z_lt_le_dec a (shadow_of (sp - 4096) + Z.of_nat (nshz (sp - 4096) 4096))) as [L3|L3]].
      - apply WB4; rewrite wa_unsigned by lia; [exact NQ| apply OUTS; lia].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zero_window_eq; [exact SZWu| exact SZ4u| lia| exact SHL4| lia].
      - apply WB4; rewrite wa_unsigned by lia; [exact NQ| apply OUTS; lia]. }
    assert (NSH : Z.of_nat (nshz (sp - 4096) 4096) <= 513).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    assert (SHB4 : shadow_of (ac_lo F + 4096) <= shadow_of (sp - 4096)
                   /\ shadow_of (sp - 4096) + Z.of_nat (nshz (sp - 4096) 4096) <= shadow_of (ac_sp F)
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS <= shadow_of (sp - 4096)
                   /\ shadow_of (ac_sp F) <= HIGHMEM_LO).
    { pose proof (nshz_val (sp - 4096) 4096 ltac:(lia) ltac:(lia)) as NV. rewrite NV in *.
      rewrite !shadow_of_div. unfold SHB, HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS. clear - SPLO SPW SP16 ALO ALS AL AH AB47 AAB FRB FSZ.
      Z.div_mod_to_equations. lia. }
    unfold HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in SHB4.
    set (W4 := [(Ae + 16, Ae + 16 + len); (sp - 4096, sp);
                (shadow_of (sp - 4096), shadow_of (sp - 4096) + Z.of_nat (nshz (sp - 4096) 4096))]).
    assert (MU4 : munch W4 m m4).
    { intros x Hx. unfold W4 in Hx. cbn [outside] in Hx. destruct Hx as (H1 & H2 & H3 & _).
      apply WB4; [lia| apply OUTS; lia]. }
    assert (WM4 : wmono psegs m m4) by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.wmono_grow psegs _ _ GR4).
    assert (WA : warmA F W4 [(Ae + 16, Ae + 16 + len)]).
    { unfold W4. constructor; [right; right; right; right; right; left; reflexivity|].
      constructor; [left; cbn [fst snd]; lia|]. constructor; [right; left; cbn [fst snd]; lia| constructor]. }
    assert (NI : nb_ivsA ((pe, Ae, ne) :: pre0) [(Ae + 16, Ae + 16 + len)]).
    { intros iv [<-|[]]. exists (pe, Ae, ne). split; [left; reflexivity|]. unfold ab3_addr, ab3_size. cbn. lia. }
    assert (STK4 : stk psegs m4 (ac_lo F) (ac_sp F)).
    { eapply stk_transport; [exact STK| exact MU4| exact WM4|]. intros x Hx.
      destruct (Z_lt_le_dec x (sp - 4096)) as [X1|X1]; [| destruct (Z_lt_le_dec x sp) as [X2|X2]].
      - left. unfold W4. cbn [outside]. repeat split; try exact I; lia.
      - right. assert (NN : m4 (wa x) <> None).
        { apply GR4. apply MAPS. rewrite wa_unsigned by lia. lia. }
        destruct (m4 (wa x)) as [b|]; [exists b; reflexivity| contradiction].
      - left. unfold W4. cbn [outside]. repeat split; try exact I; lia. }
    assert (SO4 : stdout_file m4 (psa_so s)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU4| exact WM4| |];
        unfold W4; cbn [disjoint_from]; repeat split; lia. }
    assert (SZ04 : stk_shz0 psegs m4 (ac_sp F) 131072).
    { unfold stk_shz0, shz0, u8ro in SZ0 |- *.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact SZ0|]. intros i Hi.
      rewrite repeat_length in Hi. unfold Mem.mrd.
      pose proof (nshz_val (ac_sp F - 131072) 131072 ltac:(lia) ltac:(lia)) as NV.
      assert (Hi' : Z.of_nat i < Z.of_nat (nshz (ac_sp F - 131072) 131072)) by lia.
      rewrite NV in Hi'. rewrite shadow_of_div in *.
      rewrite E4; [reflexivity| | |]; unfold SHB, HIGHMEM_LO in *; clear - Hi' SPLO SPW SP16 ALO ALS AL AH AB47 AAB FRB FSZ EK ET' LN L0;
        Z.div_mod_to_equations; lia. }
    assert (V4 : VAT psegs m4 (V_A F) c).
    { unfold VAT in V |- *. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_keepWA.rw_cells_agreeK; [exact V|].
      intros a Ha. rewrite vcells_size in Ha.
      destruct VFK as (cf & INF & VSZ).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    INEL (In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as DV. cbn in DV.
      pose proof (FKA _ INF) as FKk.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKk.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKk.
      apply E4; unfold VSIZE, A_V_SIZE, V_A, A_V_OFF in *; lia. }
    assert (SCR4 : scratch_okA m4 d (((pe, Ae, ne) :: pre0) ++ LA2))
      by (eapply scratch_okA_frameN with (W := W4) (S := [(Ae + 16, Ae + 16 + len)]); eassumption).
    destruct (minvo_close_nbA librep hp AI glob_shzA LR_FRAME LR_VM LR_ARENA GS_FRAME ACI_FILE ACI_BUF
                F RNG d d2 s m m4 W4 [(Ae + 16, Ae + 16 + len)] c ((pe, Ae, ne) :: pre0) LA2 LBL errv MO0 AOK MU4 WM4 WA NI
                MI4 STK4 SO4 SZ04 SCR4 V4 ltac:(rewrite PWS; exact LR2) ABO2 EH ET EB EA) as [MO4 LR24].
    assert (PR4 : presFA AI F (winVA F) m m4) by (eapply presF_N with (S := [(Ae + 16, Ae + 16 + len)]); eassumption).
    (* ==== the copied bytes ==== *)
    assert (BW4 : bytes_at psegs m4 (Ae + 16) bs).
    { assert (BW : bytes_at psegs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (wz (Ae + 16)) bs) (Ae + 16) bs).
      { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.bytes_at_of_rdnK _ (length bs));
          [| lia| rewrite LB, Z2Nat.id by lia; lia].
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.SeqExec.rdn_wbytes_hit.
        change (wz (Ae + 16)) with (Mem.wa (Ae + 16)). rewrite Mem.wa_unsigned by lia. rewrite LB, Z2Nat.id by lia. lia. }
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.bytes_at_agree; [exact BW| exact AG4|].
      intros i Hi. rewrite LB in Hi. apply OUTS; lia. }
    assert (BQ4 : rw_cells psegs m4 (Ae + 16) [CB (Z.to_nat len) bs])
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_csiteA.rw_cells_CB_setC; [exact JC| exact LB| exact WM4| exact BW4]).
    (* ==== the older new blocks are kept ==== *)
    assert (NK : nkeepA pre0 m m4).
    { apply (nkeep_munchA pre0 W4 m m4 MU4 WM4). intros b Hb.
      destruct (pre_blkA F RNG s ((pe, Ae, ne) :: pre0) LA2 LBL m b AOK HP (or_intror Hb)) as (Bb0 & BbT & _).
      assert (NEb : to_ablock b <> to_ablock (pe, Ae, ne)).
      { intros E.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
        unfold LBa in ND. apply NoDup_app_remove_r in ND. rewrite map_app in ND. apply NoDup_app_remove_l in ND.
        cbn [app map] in ND. inversion ND as [|y l NI' _]; subst.
        apply NI'. rewrite <- E. apply in_map. apply in_or_app. left. apply in_or_app. left. exact Hb. }
      assert (INb : In (to_ablock b) (LBa F (((pe, Ae, ne) :: pre0) ++ LA2) LBL)).
      { apply In_LBa_l. apply in_or_app. right. apply in_or_app. left. right. apply in_or_app. left. exact Hb. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INb INEL NEb) as Db.
      assert (HbL : In b (ac_lb F ++ (((pe, Ae, ne) :: pre0) ++ LA2) ++ LBL))
        by (apply in_or_app; right; apply in_or_app; left; right; apply in_or_app; left; exact Hb).
      pose proof (blkA_range AI _ _ _ F _ LBL m b HP HbL) as (R1 & R2 & R3).
      destruct b as [[pb' Ab'] kb']. unfold ab3_addr, ab3_size in *. cbn in Db, R1, R2, R3, Bb0, BbT |- *.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in R1.
      split; [lia|]. split; [lia|]. unfold W4. cbn [disjoint_from]. repeat split; try exact I; lia. }
    (* ==== the invariant at m4 ==== *)
    eapply KC; [| exact NK| exact PR4| exact BQ4].
    split; [exact MO4|].
    split. { eapply rw_cells_transport; [exact FRM| exact MU4| exact WM4|]. unfold W4. cbn [disjoint_from].
             repeat split; try exact I; lia. }
    split; [exact FSZ|]. split; [exact SPL4|].
    split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR0| apply presFA_armA_of_VA; exact PR4]. }
    split; [exact EH|]. split; [exact ET|]. split; [exact EB|]. split; [exact EA|].
    split; [exact MF|]. split; [exact DI|]. split; [exact PWS|].
    split; [rewrite <- PWS; exact LR24| exact ABO2].
  Qed.

  (** a store into the payload of one of the arm's new blocks (a header field, the extra buffer's bytes) *)
  Lemma ax8A_wr : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s m m' c pre errv b x n,
    ax8A F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv -> actx_siteA F -> (4 <= length LA2)%nat ->
    In b pre -> ab3_addr b + 16 <= x -> x + n <= ab3_addr b + ab3_size b -> 0 <= n ->
    munch [(x, x + n)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    ax8A F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m' c pre errv.
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m m' c pre errv b x n AX AOK L4 Hb B1 B2 N0 MU WM MI'.
    pose proof AX as (MO & FRM & FSZ & SPL4 & PR0 & EH & ET & EB & EA & MF & DI & PWS & LR2 & ABO2).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F (pre ++ LA2) LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in *.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB.
    assert (HbL : In b (ac_lb F ++ (pre ++ LA2) ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact Hb).
    pose proof (blkA_range AI _ _ _ F (pre ++ LA2) LBL m b HP HbL) as (R1 & R2 & R3).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in R1.
    assert (VB : ab3_addr b + ab3_size b <= V_A F \/ V_A F + A_V_SIZE <= ab3_addr b).
    { destruct VFK as (cf & INF & VSZ). destruct b as [[pb' Ab'] kb'].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (In_LBa_l _ _ _ _ HbL) (In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as D.
      unfold ab3_addr, ab3_size. cbn in D |- *. unfold V_A, A_V_OFF, A_V_SIZE in *. lia. }
    set (W := [(x, x + n)]) in MU.
    assert (WA : warmA F W [(x, x + n)]).
    { subst W. constructor; [right; right; right; right; right; left; reflexivity| constructor]. }
    assert (NI : nb_ivsA pre [(x, x + n)]).
    { intros iv [<-|[]]. exists b. split; [exact Hb|]. cbn [fst snd]. lia. }
    assert (STK' : stk psegs m' (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact STK| exact MU| exact WM|]. subst W. cbn [disjoint_from]. split; [lia| exact I]. }
    assert (SO' : stdout_file m' (psa_so s)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU| exact WM| |];
        subst W; cbn [disjoint_from]; split; try exact I; lia. }
    assert (SZ' : stk_shz0 psegs m' (ac_sp F) 131072).
    { unfold stk_shz0, shz0, u8ro in *. eapply bytes_at_transport; [exact SZ0| exact MU|]. rewrite repeat_length.
      rewrite nshz_val by lia. rewrite shadow_of_div. subst W. cbn [disjoint_from].
      unfold SHB, HIGHMEM_LO in *. clear - R1 R3 B1 B2 N0 ALO ALS AL AH AB47 AAB. Z.div_mod_to_equations.
      split; [lia| exact I]. }
    assert (SCR' : scratch_okA m' d (pre ++ LA2))
      by (eapply scratch_okA_frameN with (W := W) (S := [(x, x + n)]); eassumption).
    assert (V' : VAT psegs m' (V_A F) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size. subst W.
      cbn [disjoint_from]. unfold VSIZE, A_V_SIZE in *. split; [lia| exact I]. }
    destruct (minvo_close_nbA librep hp AI glob_shzA LR_FRAME LR_VM LR_ARENA GS_FRAME ACI_FILE ACI_BUF
                F RNG d d2 s m m' W [(x, x + n)] c pre LA2 LBL errv MO0 AOK MU WM WA NI MI' STK' SO' SZ' SCR' V'
                ltac:(rewrite PWS; exact LR2) ABO2 EH ET EB EA) as [MO' LR2'].
    split; [exact MO'|].
    split. { eapply rw_cells_transport; [exact FRM| exact MU| exact WM|]. subst W. cbn [disjoint_from]. split; [lia| exact I]. }
    split; [exact FSZ|]. split; [exact SPL4|].
    split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR0|]. apply presFA_armA_of_VA.
             eapply presF_N with (S := [(x, x + n)]); eassumption. }
    split; [exact EH|]. split; [exact ET|]. split; [exact EB|]. split; [exact EA|].
    split; [exact MF|]. split; [exact DI|]. split; [exact PWS|].
    split; [rewrite <- PWS; exact LR2'| exact ABO2].
  Qed.

  Lemma disjoint_from_ForallA : forall W a n, Forall (fun iv : Z * Z => a + n <= fst iv \/ snd iv <= a) W -> disjoint_from W a n.
  Proof. induction 1 as [|[lo hi] W' H _ IH]; cbn [disjoint_from]; [exact I| split; [cbn in H; lia| exact IH]]. Qed.

  (** stores into the arm's own frame (its locals at sp) and the payloads of its new blocks, in one step: the frame
      becomes [frame'] (same size), the rest of the invariant re-closed as in ax8A_wr *)
  Lemma ax8A_wrW : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame frame' K (d : DS) s m m' c pre errv W S,
    ax8A F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv -> actx_siteA F -> (4 <= length LA2)%nat ->
    munch W m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    Forall (fun iv : Z * Z => (sp <= fst iv /\ snd iv <= ac_sp F) \/ In iv S) W -> nb_ivsA pre S ->
    rw_cells psegs m' sp frame' -> cells_size frame' = cells_size frame ->
    ax8A F RNG m0 d0 d2 LA2 LBL ps sp frame' K d s m' c pre errv.
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps sp frame frame' K d s m m' c pre errv W S AX AOK L4 MU WM MI' FW NI FRM' ESZ.
    pose proof AX as (MO & FRM & FSZ & SPL4 & PR0 & EH & ET & EB & EA & MF & DI & PWS & LR2 & ABO2).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F (pre ++ LA2) LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in *.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB.
    (* every piece: in the frame, or in a new block's payload (below ATOP, apart from V) *)
    assert (PC : forall iv, In iv W ->
                 (sp <= fst iv /\ snd iv <= ac_sp F)
                 \/ (AddrAU.img_hi <= fst iv \/ HIGHMEM_LO <= fst iv) /\ fst iv <= snd iv /\ snd iv <= ATOP
                    /\ (snd iv <= V_A F \/ V_A F + A_V_SIZE <= fst iv)
                    /\ (snd iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS \/ HIGHMEM_LO <= fst iv)).
    { unfold HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS. intros iv Hiv. destruct (proj1 (Forall_forall _ W) FW iv Hiv) as [Hf|IS]; [left; exact Hf| right].
      destruct (NI iv IS) as (b & Hb & B1 & B2 & B3).
      destruct (pre_blkA F RNG s pre LA2 LBL m b AOK HP Hb) as (_ & BT & BV).
      assert (HbL : In b (ac_lb F ++ (pre ++ LA2) ++ LBL))
        by (apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact Hb).
      pose proof (blkA_range AI _ _ _ F (pre ++ LA2) LBL m b HP HbL) as (R1 & R2 & R3).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in R1.
      lia. }
    unfold HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in PC.
    assert (DJ : forall a n, (forall lo hi, sp <= lo -> hi <= ac_sp F -> a + n <= lo \/ hi <= a) ->
                 (forall lo hi, (AddrAU.img_hi <= lo \/ HIGHMEM_LO <= lo) -> lo <= hi -> hi <= ATOP ->
                    (hi <= V_A F \/ V_A F + A_V_SIZE <= lo) -> (hi <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS \/ HIGHMEM_LO <= lo) ->
                    a + n <= lo \/ hi <= a) ->
                 disjoint_from W a n).
    { unfold HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS. intros a n D1 D2. apply disjoint_from_ForallA. apply Forall_forall. intros [lo hi] Hiv.
      destruct (PC _ Hiv) as [(L & H)|(L & LH & H & HV & HK)]; cbn [fst snd] in *; [apply D1| apply D2]; assumption. }
    unfold HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in DJ.
    assert (WA : warmA F W S).
    { apply Forall_forall. intros iv Hiv. destruct (proj1 (Forall_forall _ W) FW iv Hiv) as [(L & H)|IS].
      - left. lia.
      - right; right; right; right; right. exact IS. }
    destruct (stk_split psegs m (ac_lo F) sp (ac_sp F) STK ltac:(lia)) as [STL _].
    assert (STL' : stk psegs m' (ac_lo F) sp).
    { eapply stk_transport_disjoint; [exact STL| exact MU| exact WM|]. apply DJ; intros; lia. }
    assert (STK' : stk psegs m' (ac_lo F) (ac_sp F)).
    { pose proof (stk_release psegs m' (ac_lo F) sp frame' STL' FRM' ltac:(lia)) as X. rewrite ESZ, FSZ in X. exact X. }
    assert (SO' : stdout_file m' (psa_so s)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU| exact WM| |];
        apply DJ; intros; lia. }
    assert (SZ' : stk_shz0 psegs m' (ac_sp F) 131072).
    { unfold stk_shz0, shz0, u8ro in *. eapply bytes_at_transport; [exact SZ0| exact MU|]. rewrite repeat_length.
      rewrite nshz_val by lia. rewrite shadow_of_div. apply DJ.
      - intros lo hi L H. unfold SHB, HIGHMEM_LO in *. clear - L H ALO ALS AL AH AB47 AAB SPL4.
        Z.div_mod_to_equations. lia.
      - intros lo hi L LH H HV HK. unfold SHB, HIGHMEM_LO in *. clear - L LH H HK ALO ALS AL AH AB47 AAB.
        Z.div_mod_to_equations. lia. }
    assert (SCR' : scratch_okA m' d (pre ++ LA2))
      by (eapply scratch_okA_frameN with (W := W) (S := S); eassumption).
    assert (V' : VAT psegs m' (V_A F) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size.
      apply DJ; intros; unfold VSIZE, A_V_SIZE in *; [| lia].
      destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FKk.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKk.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKk.
      unfold V_A, A_V_OFF, A_V_SIZE in *. lia. }
    destruct (minvo_close_nbA librep hp AI glob_shzA LR_FRAME LR_VM LR_ARENA GS_FRAME ACI_FILE ACI_BUF
                F RNG d d2 s m m' W S c pre LA2 LBL errv MO0 AOK MU WM WA NI MI' STK' SO' SZ' SCR' V'
                ltac:(rewrite PWS; exact LR2) ABO2 EH ET EB EA) as [MO' LR2'].
    split; [exact MO'|].
    split; [exact FRM'|].
    split; [rewrite ESZ; exact FSZ|]. split; [exact SPL4|].
    split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR0|]. apply presFA_armA_of_VA.
             eapply presF_N with (S := S); eassumption. }
    split; [exact EH|]. split; [exact ET|]. split; [exact EB|]. split; [exact EA|].
    split; [exact MF|]. split; [exact DI|]. split; [exact PWS|].
    split; [rewrite <- PWS; exact LR2'| exact ABO2].
  Qed.

  (** the old arena's librep across an allocator call that leaves the client view at sp (A_sitesA.librep_keepA, at a
      sub-arena of the heap's list) *)
  Lemma librep_keep_oldA : forall F RNG s pre LA2 LBL sp m m' RNG' st' LB' d ps,
    actx_siteA F -> AHEAPa (ac_L F) RNG (psa_m s) (LBa F (pre ++ LA2) LBL) m -> ac_lo F <= sp ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zpresA AI (LBa F (pre ++ LA2) LBL) sp (V_A F) m m' ->
    AHEAPa (ac_L F) RNG' st' LB' m' -> incl (LBa F (pre ++ LA2) LBL) LB' ->
    librep m d ps LA2 LBL -> arena_blocks_ofA d LA2 -> librep m' d ps LA2 LBL.
  Proof.
    intros F RNG s pre LA2 LBL sp m m' RNG' st' LB' d ps AOK HP SPL ZP HP' INC LR ABO.
    apply (LR_FRAME m m' d ps LA2 LBL LR); [| exact ABO].
    assert (INL : forall b, In b (ac_lb F ++ LA2 ++ LBL) -> In b (ac_lb F ++ (pre ++ LA2) ++ LBL)).
    { intros b Hb. apply in_app_or in Hb. apply in_or_app. destruct Hb as [X|X]; [left; exact X| right].
      apply in_app_or in X. apply in_or_app. destruct X as [X|X]; [left; apply in_or_app; right; exact X| right; exact X]. }
    intros a Ha HA.
    destruct HA as [(b & Hb & Hr)|[(b & Hb & Hr)|[Hd|(a' & Ha' & ->)]]].
    - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.zraw_blk AI F RNG s (pre ++ LA2) LBL sp m m' AOK HP ZP b a
               (INL _ (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror Hb))))) Hr).
    - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.zraw_blk AI F RNG s (pre ++ LA2) LBL sp m m' AOK HP ZP b a
               (INL _ (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl (In_lib_arenaA _ _ Hb)))))) Hr).
    - destruct ACI_DSLC as (iv & IN & L0 & H0).
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.zraw_aci with (m := m) (m' := m') (sp := sp);
        try eassumption; lia.
    - assert (HB : exists b, In b (ac_lb F ++ (pre ++ LA2) ++ LBL) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b).
      { destruct Ha' as [(b & Hb & Hr)|(b & Hb & Hr)]; exists b; split; try exact Hr; apply INL;
          apply in_or_app; right; apply in_or_app; [right; exact Hb| left; apply In_lib_arenaA; exact Hb]. }
      destruct HB as ([[p A] k] & Hb & Hr). unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
      assert (IN : In (to_ablock (p, A, k)) (LBa F (pre ++ LA2) LBL)) by (apply in_or_app; left; apply in_map; exact Hb).
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A k a'
                  HP IN HP' (INC _ IN) Hr) as [E W].
      split; [exact E| intros _; exact W].
  Qed.

  (** a dsl_zalloc call at the invariant (A_sitesAW.zalloc_siteA): granted, the block heads [pre] *)
  Lemma ax8A_za : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s m c pre errv (n : Z)
      {B} (k : bool -> MD PStateA aptrA zt zobj B) Q (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    ax8A F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv ->
    actx_siteA F -> fpA F RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    0 <= n <= 65536 -> 0 <= K ->
    ac_sp F - ARM_STACK_A + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.ZALLOC_STACK_A <= sp -> sp mod 16 = 0 ->
    (forall (ok : bool) (d' : DS) (s' : PStateA) RNG' (m' : mem) (c' : vmc) (pre' : list ablk3)
            (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' ->
       ax8A F RNG' m0 d0 d2 LA2 LBL ps sp frame K d' s' m' c' pre' errv ->
       kstepA F pre m m' ->
       match ok with
       | false => d' = d /\ a0 = wz 0 /\ pre' = pre
       | true => exists (p : aptrA) (A : Z),
           d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA d p (16 + n) /\ a0 = wz (A + 16)
           /\ pre' = (p, A, 16 + n) :: pre
           /\ rw_cells psegs m' (A + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]
           /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_range A (16 + n)
       end ->
       implMDA RNG' (k ok d') s' Q
         (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR (ret_pc x1) fc None m' (seg_rom psegs))) ->
    implMDA RNG (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz (Z.to_N n)) k d) s Q
      (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) (wz n) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.A_DSL_ZALLOC) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv n B k Q FR fc
           x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           AX AOK FP RSV NR K0 SPLO SP16 KC.
    pose proof AX as (MO & FRM & FSZ & SPL4 & PR0 & EH & ET & EB & EA & MF & DI & PWS & LR2 & ABO2).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & (PENm & PENr)).
    fold (LBa F (pre ++ LA2) LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.ZALLOC_STACK_A,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK in *.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB.
    destruct (stk_split psegs m (ac_lo F) sp (ac_sp F) STK ltac:(lia)) as [STL _].
    pose proof (vw_cur _ WF) as (_ & PCFE & _).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesAW.zalloc_siteA RESV librep hp AI glob_shzA);
        try eassumption;
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.ZALLOC_STACK_A,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK in *;
        try lia; try (clear - SP16; Z.div_mod_to_equations; lia).
      unfold stk_shz0 in SZ0 |- *.
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m (ac_sp F - 131072) 131072);
        [lia| lia| lia| lia| lia| exact SZ0]. }
    cbv beta. intros [ok d'] s' RNG' ms' [FPLE PO].
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & ZC & VH' & CASE).
    pose proof ZC as (MI' & ST' & ERR' & AUX' & SOE' & AEF' & SO' & PAY' & CFG' & UP' & RT' & SZ' & SW' & SZV' & GS'
                      & FRK' & PR' & ZP').
    (* the heap at m' holds every block of the start *)
    assert (HPM : exists LB', AHEAPa (ac_L F) RNG' (psa_m s') LB' m' /\ incl (LBa F (pre ++ LA2) LBL) LB').
    { destruct ok.
      - destruct CASE as (p0 & A0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & HEAP' & _).
        exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p0) A0 (16 + n) :: LBa F (pre ++ LA2) LBL).
        split; [| intros x Hx; right; exact Hx].
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_perm AI); [| exact HEAP'].
        exact (LBa_cons_permA F (p0, A0, 16 + n) (pre ++ LA2) LBL).
      - destruct CASE as (_ & _ & _ & _ & _ & HEAP' & _). eexists. split; [exact HEAP'| intros x Hx; exact Hx]. }
    destruct HPM as (LB' & HP'' & INC).
    assert (LR2' : librep m' d2 ps LA2 LBL).
    { eapply librep_keep_oldA; [exact AOK| exact HP| | exact ZP'| exact HP''| exact INC| exact LR2| exact ABO2]. lia. }
    assert (FRM' : rw_cells psegs m' sp frame) by (apply (FRK' _ _ FRM); lia).
    assert (PR0' : presFA AI F (winArmA F) m0 m')
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR0| apply presFA_armA_of_VA; exact PR']).
    assert (PENm' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_m m')
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.penvA_m_zkeepA with (m := m) (m' := m'); eassumption).
    assert (PENr' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_rng RNG')
      by (eapply penvA_rng_mono; [exact FPLE| exact PENr]).
    (* the arm's new blocks are old blocks of the heap: kept *)
    assert (NK : nkeepA pre m m').
    { intros a (b & Hb & Hr).
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.zraw_blk AI F RNG s (pre ++ LA2) LBL sp m m' AOK HP ZP' b a
               (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl (in_or_app _ _ _ (or_introl Hb)))))) Hr). }
    destruct ok.
    - (* granted *)
      destruct CASE as (p & A & -> & -> & BR & LOK & V' & REL' & WF' & CH' & SCR' & HP' & LR' & BP' & RA' & RSA').
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.zgrantA_fields d p (16 + n)) as (EA' & EH' & ET' & EB' & EP' & EC' & EL').
      eapply KC; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le _ _ _ FPLE)| | exact (conj NK PR')|].
      2: { exists p, A. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact BP'| exact BR]. }
      assert (LRn : librep m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA d p (16 + n)) ps
                      (((p, A, 16 + n) :: pre) ++ LA2) LBL).
      { eapply lib_of_oldA with (d2 := d2); try eassumption.
        all: first [rewrite EH'; exact EH| rewrite ET'; exact ET| rewrite EB'; exact EB| rewrite EA', EA; reflexivity]. }
      split.
      { refine (conj V' (conj REL' (conj WF' (conj CH' (conj SCR' (conj HP' (conj _ (conj AEF' (conj SO'
                 (conj _ (conj _ (conj IB1 (conj _ (conj _ (conj ERR' (conj UP' (conj MI' (conj ST'
                 (conj AUX' (conj RT' (conj SZ' (conj SW' (conj SZV' (conj GS' (conj VH' (conj PENm' PENr')))))))))))))))))))))))))).
        - rewrite <- PWS in LRn. exact LRn.
        - rewrite EP'. exact PAY'.
        - rewrite EC'. exact CFG'.
        - rewrite EC'. exact IB2.
        - rewrite EP'. exact IB3. }
      split; [exact FRM'|]. split; [exact FSZ|]. split; [exact SPL4|]. split; [exact PR0'|].
      split; [rewrite EH'; exact EH|]. split; [rewrite ET'; exact ET|]. split; [rewrite EB'; exact EB|].
      split; [rewrite EA', EA; reflexivity|].
      split; [replace K with (K + 0) by lia; eapply mfA_trans; [exact MF| apply mfA_zgrant; exact PCFE| lia| lia]|].
      split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.zgrantA_dinv; [exact DI| lia| exact LOK]|].
      split; [exact PWS|].
      split; [exact LR2'| exact ABO2].
    - (* refused *)
      destruct CASE as (-> & -> & V' & CH' & SCR' & HP' & LR').
      eapply KC; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le _ _ _ FPLE)| | exact (conj NK PR')| split; [reflexivity| split; reflexivity]].
      split.
      { refine (conj V' (conj REL (conj WF (conj CH' (conj SCR' (conj HP' (conj LR' (conj AEF' (conj SO'
                 (conj PAY' (conj CFG' (conj IB1 (conj IB2 (conj IB3 (conj ERR' (conj UP' (conj MI' (conj ST'
                 (conj AUX' (conj RT' (conj SZ' (conj SW' (conj SZV' (conj GS' (conj VH' (conj PENm' PENr')))))))))))))))))))))))))). }
      split; [exact FRM'|]. split; [exact FSZ|]. split; [exact SPL4|]. split; [exact PR0'|].
      split; [exact EH|]. split; [exact ET|]. split; [exact EB|]. split; [exact EA|].
      split; [exact MF|]. split; [exact DI|]. split; [exact PWS|].
      split; [exact LR2'| exact ABO2].
  Qed.

  (** a dsl_cstr call at the invariant (A_csiteAC.cstr_siteA r2): the string's block, when there is one, heads [pre];
      the old arena's librep is framed by the site's keep, which covers the grown arena's library footprint *)
  Lemma ax8A_cs : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s m c pre errv
      {B} (k : option (list Z) -> MD PStateA aptrA zt zobj B) Q (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    ax8A F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv ->
    actx_siteA F -> fpA F RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    0 < zlength (d_prog d) -> d_pc d <= d_fe d -> 0 <= K ->
    ac_sp F - ARM_STACK_A + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_csiteS.CSTR_STACK_A <= sp -> sp mod 16 = 0 ->
    bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
    (forall (res : option (list Z)) (d' : DS) (s' : PStateA) RNG' (m' : mem) (c' : vmc) (pre' : list ablk3)
            (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' -> frm0 fc' ->
       ax8A F RNG' m0 d0 d2 LA2 LBL ps sp frame K d' s' m' c' pre' errv ->
       kstepA F pre m m' ->
       match res with
       | None => a0 = wz 0 /\ pre' = pre
       | Some l => exists (p : aptrA) (A : Z),
           pre' = (p, A, 16 + zlength l) :: pre /\ a0 = wz (A + 16)
           /\ rw_cells psegs m' (A + 16) [CB (length l) (to_bytes l)]
           /\ Forall (fun v => 0 <= v < 256) l /\ In 0 l /\ zlength l <= 129
       end ->
       implMDA RNG' (k res d') s' Q
         (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (ret_pc x1) fc' None m' (seg_rom psegs))) ->
    implMDA RNG (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_csiteS.cstrA RESV) k d) s Q
      (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_csiteS.A_CSTR) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv B k Q FR fc
           x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           AX AOK FP RSV NP PCFE K0 SPLO SP16 X1E FC0 KC.
    pose proof AX as (MO & FRM & FSZ & SPL4 & PR0 & EH & ET & EB & EA & MF & DI & PWS & LR2 & ABO2).
    assert (CS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_csiteS.cstr_siteA_stmt RESV librep hp AI glob_shzA)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_csiteAC.cstr_siteA; eassumption).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply CS; eassumption. }
    cbv beta. intros [res d'] s' RNG' ms' [FPLE PO].
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & c' & LA'
                    & -> & FC' & MO' & FRM' & PR' & DI' & MF' & EH' & ET' & EB' & EMV & KEEP & RES).
    (* the old arena's librep, framed by the site's keep *)
    assert (LR2' : librep m' d2 ps LA2 LBL).
    { apply (LR_FRAME m m' d2 ps LA2 LBL LR2); [| exact ABO2].
      intros a Ha HA. apply KEEP; [exact Ha|].
      destruct HA as [Hb|[Hb|[Hd|(a' & Ha' & Ea)]]].
      - left. apply in_ablk3_old_libA. left. exact Hb.
      - left. apply in_ablk3_old_libA. right. exact Hb.
      - right. left. exact Hd.
      - right. right. exists a'. split; [apply in_ablk3_old_libA; exact Ha'| exact Ea]. }
    assert (PR0' : presFA AI F (winArmA F) m0 m')
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR0| apply presFA_armA_of_VA; exact PR']).
    assert (MF0 : mfA K d0 d') by (replace K with (K + 0) by lia; eapply mfA_trans; [exact MF| exact MF'| lia| lia]).
    assert (PWS' : pws c' = ps) by (rewrite <- PWS; unfold pws; rewrite EMV; reflexivity).
    (* the arm's new blocks are blocks of the entry arena: kept *)
    assert (NK : nkeepA pre m m').
    { pose proof MO as (_ & _ & _ & _ & _ & HPc & _).
      intros a (b & Hb & Hr). destruct (pre_blkA F RNG s pre LA2 LBL m b AOK HPc Hb) as (B0 & BT & _).
      pose proof (@ATOP_hi rc) as AH.
      apply KEEP; [lia|]. left. exists b. split; [| exact Hr].
      apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact Hb. }
    destruct res as [l|].
    - (* a string *)
      destruct RES as (p & A & -> & -> & EA' & BYT).
      eapply KC with (c' := c') (pre' := (p, A, 16 + zlength l) :: pre); [exact FPLE| exact FC'| | exact (conj NK PR')|].
      2: { exists p, A. split; [reflexivity|]. split; [reflexivity| exact BYT]. }
      split; [exact MO'|]. split; [exact FRM'|]. split; [exact FSZ|]. split; [exact SPL4|]. split; [exact PR0'|].
      split; [rewrite EH'; exact EH|]. split; [rewrite ET'; exact ET|]. split; [rewrite EB'; exact EB|].
      split; [rewrite EA', EA; reflexivity|].
      split; [exact MF0|]. split; [exact DI'|]. split; [exact PWS'|].
      split; [exact LR2'| exact ABO2].
    - (* none *)
      destruct RES as (-> & -> & EA').
      eapply KC with (c' := c') (pre' := pre); [exact FPLE| exact FC'| | exact (conj NK PR')| split; reflexivity].
      split; [exact MO'|]. split; [exact FRM'|]. split; [exact FSZ|]. split; [exact SPL4|]. split; [exact PR0'|].
      split; [rewrite EH'; exact EH|]. split; [rewrite ET'; exact ET|]. split; [rewrite EB'; exact EB|].
      split; [rewrite EA', EA; reflexivity|].
      split; [exact MF0|]. split; [exact DI'|]. split; [exact PWS'|].
      split; [exact LR2'| exact ABO2].
  Qed.

  (* ===================================================================== *)
  (** ** The body after the header's grant (U's A8_body), piece by piece   *)
  (* ===================================================================== *)
  (** one header field read out of the header's cells *)
  Lemma hdr_getA : forall m A (cpre : list cell) cl cpost off,
    rw_cells psegs m (A + 16) (cpre ++ cl :: cpost) -> Z.of_nat (cells_size cpre) = off -> rw_cells psegs m (A + 16 + off) [cl].
  Proof. intros m A cpre cl cpost off H E. rewrite <- E. exact (cells_getA m (A + 16) cpre cl cpost H). Qed.

  (** one header field's store (U's A8_hput.blk_put): the invariant re-closed (ax8A_wr) and the header's cells updated *)
  Lemma hdr_putA : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s m m' c p A pre0 errv
      (cpre : list cell) cl cl' cpost off n,
    ax8A F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c ((p, A, 96) :: pre0) errv -> actx_siteA F -> (4 <= length LA2)%nat ->
    rw_cells psegs m (A + 16) (cpre ++ cl :: cpost) -> Z.of_nat (cells_size (cpre ++ cl :: cpost)) = 80 ->
    Z.of_nat (cells_size cpre) = off -> Z.of_nat (csize cl) = n -> csize cl' = csize cl ->
    munch [(A + 16 + off, A + 16 + off + n)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    rw_cells psegs m' (A + 16 + off) [cl'] ->
    ax8A F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m' c ((p, A, 96) :: pre0) errv
    /\ rw_cells psegs m' (A + 16) (cpre ++ cl' :: cpost).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m m' c p A pre0 errv cpre cl cl' cpost off n
           AX AOK L4 HC SZ EO EN ES MU WM MI' C'.
    assert (SZ' : off + n <= 80).
    { rewrite <- SZ, <- EO, <- EN. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size_app. cbn [cells_size]. lia. }
    assert (O0 : 0 <= off) by lia. assert (N0 : 0 <= n) by lia.
    split.
    - eapply (ax8A_wr F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m m' c _ errv (p, A, 96) (A + 16 + off) n);
        [exact AX| exact AOK| exact L4| left; reflexivity| unfold ab3_addr; cbn; lia| unfold ab3_addr, ab3_size; cbn; lia
        | exact N0| exact MU| exact WM| exact MI'].
    - eapply cells_putA; [exact HC| | exact WM| | exact ES].
      + rewrite EO, EN. exact MU.
      + rewrite EO. exact C'.
  Qed.

  (** the same with the header anywhere among the new blocks *)
  Lemma hdr_putIA : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s m m' c p A pre errv
      (cpre : list cell) cl cl' cpost off n,
    ax8A F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv -> In (p, A, 96) pre -> actx_siteA F ->
    (4 <= length LA2)%nat ->
    rw_cells psegs m (A + 16) (cpre ++ cl :: cpost) -> Z.of_nat (cells_size (cpre ++ cl :: cpost)) = 80 ->
    Z.of_nat (cells_size cpre) = off -> Z.of_nat (csize cl) = n -> csize cl' = csize cl ->
    munch [(A + 16 + off, A + 16 + off + n)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    rw_cells psegs m' (A + 16 + off) [cl'] ->
    ax8A F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m' c pre errv
    /\ rw_cells psegs m' (A + 16) (cpre ++ cl' :: cpost).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m m' c p A pre errv cpre cl cl' cpost off n
           AX INH AOK L4 HC SZ EO EN ES MU WM MI' C'.
    assert (SZ' : off + n <= 80).
    { rewrite <- SZ, <- EO, <- EN. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size_app. cbn [cells_size]. lia. }
    assert (O0 : 0 <= off) by lia. assert (N0 : 0 <= n) by lia.
    split.
    - eapply (ax8A_wr F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m m' c _ errv (p, A, 96) (A + 16 + off) n);
        [exact AX| exact AOK| exact L4| exact INH| unfold ab3_addr; cbn; lia| unfold ab3_addr, ab3_size; cbn; lia
        | exact N0| exact MU| exact WM| exact MI'].
    - eapply cells_putA; [exact HC| | exact WM| | exact ES].
      + rewrite EO, EN. exact MU.
      + rewrite EO. exact C'.
  Qed.

  (** the program bytes taken by dsl_take(V, 256, &len) *)
  Lemma take_factsA : forall F RNG (d : DS) s m c LA LBL errv,
    MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
    let P := to_bytes (d_prog d) in
    to_bytes (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.takeDA 256 d)) = fst (take_src c P 256) ->
    0 <= take_w c P 256 <= 256
    /\ length (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.takeDA 256 d)) = Z.to_nat (take_w c P 256)
    /\ (0 < take_w c P 256 ->
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_take.take_ptrA c P = ac_pay F + u16_pc c P
        /\ 0 <= u16_pc c P /\ u16_pc c P + take_w c P 256 <= zlength (d_prog d)
        /\ rdn psegs m (wz (ac_pay F + u16_pc c P)) (Z.to_nat (take_w c P 256))
           = Some (to_bytes (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.takeDA 256 d)))).
  Proof.
    intros F RNG d s m c LA LBL errv MO P TB.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & _).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (vw_cur _ WF) as (CU1 & CU2 & CU3).
    pose proof (take_w_range c P 256 ltac:(lia) ltac:(rewrite E3, E5; exact CU2)) as (LW0 & LW1 & LW2).
    assert (PC1 : mv_pc c <= u16_pc c P <= mv_frame_end c).
    { unfold u16_pc. pose proof (u16_bounds (mv_frame_end c) P (mv_pc c) ltac:(rewrite E3, E5; lia)) as [_ UB]. exact UB. }
    assert (LP : length P = length (d_prog d)) by (subst P; unfold to_bytes; apply length_map).
    assert (LL : length (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.takeDA 256 d)) = Z.to_nat (take_w c P 256)).
    { assert (LT : length (to_bytes (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.takeDA 256 d)))
                   = length (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.takeDA 256 d)))
        by (unfold to_bytes; apply length_map).
      pose proof (f_equal (@length _) TB) as TL. unfold take_src in TL. cbn [fst] in TL.
      rewrite LT, length_firstn, length_skipn, LP in TL. rewrite TL.
      cbv beta delta [ZIface.zlength Prelim.zlength] in *. lia. }
    split; [lia|]. split; [exact LL|].
    intros LPOS.
    assert (TPC : u16_pc c P < mv_frame_end c).
    { destruct (Z.ltb_spec (u16_pc c P) (mv_frame_end c)) as [H|H]; [exact H|]. exfalso.
      assert (TW : take_w c P 256 = take_w c P 256) by reflexivity. unfold take_w in TW at 1. cbv zeta in TW.
      rewrite (proj2 (Z.ltb_ge _ _) H) in TW. lia. }
    assert (TP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_take.take_ptrA c P = ac_pay F + u16_pc c P).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_take.take_ptrA. cbv zeta.
      rewrite (proj2 (Z.ltb_lt _ _) TPC). rewrite E1. reflexivity. }
    split; [exact TP|]. split; [lia|].
    split; [rewrite E5 in TPC, LW1; cbv beta delta [ZIface.zlength Prelim.zlength] in *; lia|].
    pose proof (Mem.bytes_at_rdn psegs m (ac_pay F) P (Z.to_nat (u16_pc c P)) (Z.to_nat (take_w c P 256)) PAY
                  ltac:(rewrite LP; rewrite E5 in TPC, LW1; cbv beta delta [ZIface.zlength Prelim.zlength] in *; lia)) as RD.
    rewrite Z2Nat.id in RD by lia. rewrite TB. unfold take_src. cbn [fst]. exact RD.
  Qed.

  (** one optional buffer of the header: none (pointer 0), or one block the arm granted, holding the bytes *)
  Definition obufA (q : list ablk3) (o : option (list Z)) (a : Z) (m : mem) : Prop :=
    match o with
    | None => q = [] /\ a = 0
    | Some l => exists (pb : aptrA) (Ab : Z), q = [(pb, Ab, 16 + zlength l)] /\ a = Ab + 16
                /\ rw_cells psegs m (Ab + 16) [CB (length l) (to_bytes l)]
                /\ Forall (fun v => 0 <= v < 256) l /\ zlength l <= 256
    end.

  (** the arm's new blocks at H: the comment's, the name's and the extra's (each when granted), then the header's *)
  Definition a8A_bufsA (pre : list ablk3) (hb : ablk3) (m : mem) (ex nm cm : option (list Z)) (exa nma cma : Z) : Prop :=
    exists qe qn qc, pre = qc ++ qn ++ qe ++ [hb] /\ obufA qe ex exa m /\ obufA qn nm nma m /\ obufA qc cm cma m.

  Lemma obufA_keepA : forall pre hb q o a m m', (forall b, In b q -> In b pre /\ b <> hb) -> nkeepXA pre hb m m' ->
    obufA q o a m -> obufA q o a m'.
  Proof.
    intros pre hb q [l|] a m m' SUB K OB; [| exact OB].
    destruct OB as (pb & Ab & -> & -> & RC & BY & LN). exists pb, Ab. split; [reflexivity|]. split; [reflexivity|].
    split; [| split; [exact BY| exact LN]].
    destruct (SUB _ (or_introl eq_refl)) as [Hin NE].
    eapply nkeepX_rw_cellsA; [exact K| exact Hin| exact NE| unfold ab3_addr; cbn; lia| | exact RC].
    unfold ab3_addr, ab3_size. cbn [fst snd cells_size csize]. unfold zlength. lia.
  Qed.

  (** a new block before the header block is not the header block *)
  Lemma pre_last_neA : forall F RNG s q b0 LA2 LBL m b,
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F ((q ++ [b0]) ++ LA2) LBL) m -> In b q -> b <> b0.
  Proof.
    intros F RNG s q b0 LA2 LBL m b HP Hb E. subst b.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    unfold LBa in ND. apply NoDup_app_remove_r in ND. rewrite map_app in ND. apply NoDup_app_remove_l in ND.
    rewrite map_app in ND. apply NoDup_app_remove_r in ND. rewrite map_app in ND. apply NoDup_app_remove_r in ND.
    rewrite map_app in ND. cbn [map] in ND.
    exact (nodup_app_apartA _ _ _ ND (in_map _ _ _ Hb) (or_introl eq_refl)).
  Qed.

End A8AX.
