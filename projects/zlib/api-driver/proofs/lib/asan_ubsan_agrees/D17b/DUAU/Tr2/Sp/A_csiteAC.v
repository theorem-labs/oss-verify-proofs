(*                      (                  ;            's rulings       ,       ): D17b/DUAU/Tr2/Sp/A_csiteAC.v, the CSTR
   PART of the 11-15 Both/DUA/Sp/A_csiteA.v (dsl_cstr's site proof: Theorem cstr_siteA, with mfA_csC, to_bytes_byte_ofC,
   cstr_factsA). The head part (rw_cells_CB_setC, minvo_close_csA) is          's D17b/DUAU/Tr2/Sp/A_csiteA.v (        ),
   Required here and bound by two Lets; the statement is D17b/DUAU/Tr2/Sp/A_csiteS (         ,         ). Ported with the
   shared C5                (port_r2            , retarget_r2            ); the three hand-relabelled hypotheses
   (ACI_SSP, ACI_BUFH, ACI_RSEG) carry RETARGET notes. The proof text is the 11-15 text. *)
(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(*                             (      ): over                                                               5 border Require(s) re-pointed at the twin's D17b/ texts, 1 line(s) changed; nothing else differs *)
(* g-residue (               ),           ;                        (a copy of       's s3g_twin         , with Require join / split and the body's whole paths): the both twin of                   (md5         ): rule 2; joined Require statements at template l.33-34; split partly twinned statements (DUA: Both:DAImg StdioFilesA RTlsA | shared:ModelA | Both:ShadowA StackA ShadowWrA LayoutA); body whole paths to twinned texts given `Both.`: AsanW.ABase 39, AsanW.AFpZone 3, AsanW.AMalloc_iface 13, D6A.Callee6a 6, D6A.CalleeF6a 2, D6A.ImplA 1, D6A.ImplAKit 1, D6A.RtCellsHeapA 1, DUA.Sp.A_cstrWA 9, DUA.Sp.A_hsiteA 9, DUA.Sp.A_keepWA 5, DUA.Sp.A_ksiteA 13, DUA.Sp.A_sitesA 12, DUA.Sp.A_take 4, DUA.Sp.A_zallocA 18, DUA.Sp.ArmKit25A 2, DUA.Sp.ArmKitM1A 5, DUA.Sp.ArmReadA 1, DUA.Sp.RelroLawsA 2, DUA.Sp.ShadowKitA 8; `        ` -> `        ` at l.125; `        ` -> `        ` at l.126; `        ` -> `        ` at l.126; `       ` -> `       ` at l.528. *)
(* reloc14 4b07679edcb9b03cb1ebbf05bfbc0e25 *)
(* mmap-port (ASan arm 8, r0           ): the proof of A_csiteS.cstr_siteA_stmt (                  FITS), the dsl_cstr
   site. A_ksiteA.keep_siteA is the template (keep is likewise dsl_zalloc + __asan_memcpy):
   - dsl_cstr's prologue (A_cstrWA.csA_enter), then dsl_take(V, 128, &len) at sp - 48 (A_take.dsl_take_specA; the model's
     takeDA by ArmKitM1A.take_sim), then A_cstrWA.csA_mid at dsl_zalloc(V, len + 1)'s entry;
   - the opened invariant at the take's D-state and memory ([minvo_close_csA]: A_minvA.minvc_close_armA's proof with the
     witnesses kept);
   - dsl_zalloc through A_sitesA.zalloc_siteA at sp - 48; refused: A_cstrWA.csA_null; granted: A_cstrWA.csA_copy (no copy
     for the empty string, else __asan_memcpy into the fresh block) and the grown invariant, as keep_siteA's granted
     branch. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpVm. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_u16. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_take. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_stage.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_csiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_sitesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_keepWA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_ksiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_take. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_cstrWA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmReadA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmKit25A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmKitM1A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_sitesAW.   (* the split-by-name walk text of A_sitesA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
Import ListNotations.
Open Scope Z_scope.
(*           speed (    ): arith_goal succeeds only on an arithmetic goal (a guard before a blanket `try lia`) *)
Local Ltac arith_goal := lazymatch goal with
  | |- _ <= _ => idtac | |- _ < _ => idtac | |- @eq Z _ _ => idtac | |- _ /\ _ => idtac | |- _ \/ _ => idtac | |- ~ _ => idtac
  end.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Local Notation wz z := (Z_to_bv 64 z).

(** the model frame of dsl_cstr: the take moves d_pc inside the frame; the grant adds one arena block *)
Lemma mfA_csC : forall (d d1 : DS), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.prstep d d1 -> d_pc d <= d_fe d ->
  mfA 0 d d1 /\ (forall p t, mfA 0 d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA d1 p t)).
Proof.
  intros d d1 (pc & r & -> & B & R) LE.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA.
  destruct d; cbn in *. split; [| intros p t]; constructor; cbn; try reflexivity; try lia.
  all: first [ exists []; reflexivity | exists [(p, t)]; reflexivity ].
Qed.

(** the model's byte masking (DslPrimD.byte_of) is invisible at the byte level *)
Lemma to_bytes_byte_ofC : forall xs, to_bytes (map byte_of xs) = to_bytes xs.
Proof.
  intros xs. unfold to_bytes. rewrite map_map. apply map_ext. intros x. unfold byte_of.
  apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (Z.of_N 8) with 8.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_mod. lia.
Qed.

(** r4: the returned string's shape (bytes, its NUL, at most 129 long) *)
Lemma cstr_factsA : forall lit, (length lit <= 128)%nat ->
  Forall (fun v => 0 <= v < 256) (map byte_of lit ++ repeatN 1 0) /\ In 0 (map byte_of lit ++ repeatN 1 0)
  /\ zlength (map byte_of lit ++ repeatN 1 0) <= 129.
Proof.
  intros lit HL. split; [| split].
  - apply Forall_app. split; [apply map_byte_of_bytes|]. rewrite repeatN_repeat. cbn. constructor; [lia| constructor].
  - apply in_or_app. right. rewrite repeatN_repeat. cbn. left. reflexivity.
  - unfold zlength. rewrite length_app, length_map, repeatN_repeat, repeat_length. cbn [N.to_nat Pos.to_nat]. lia.
Qed.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_csiteA.   (* the head part (         ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2.   (* LAWS (                  ) *)

Section CsiteAC.
  Context {rc : runConstT}.

  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  (** the runtime contracts: __asan_memset (dsl_zalloc's zeroing), __asan_memcpy (dsl_cstr's copy) *)
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Hypothesis AMC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memcpy_run6aF.
  (** the library representation's laws (A_ksiteA's texts) *)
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
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  (* RETARGET (                  ): the three image-placed CI hypotheses of 11-15 (ACI_SSP: the stack guard cell,
     ACI_BUFH: the ofl lock to the stdin buffer, ACI_RSEG: segment 0; 11-15 literals) are NOT restated: ONE hypothesis, the AU laws site
     Sites.AsanLawsA_r2 (edition 2,         ), whose fields al_aci_ssp / al_aci_bufh / al_aci_rseg are their canonical AU forms
     ([d___stack_chk_guard, +8), [d_ofl_lock, d_stdin__buf + 0x20), [seg0_lo, seg0_hi + 0x1000)); the 11-15 names are bound
     to the fields, so the proof text is unchanged *)
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Let ACI_SSP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_ssp _ _ LAWS.
  Let ACI_BUFH := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_bufh _ _ LAWS.
  Let ACI_RSEG := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_rseg _ _ LAWS.
  (*                     these six are LAWS' fields too (word for word the 11-15 hypotheses), not separate hypotheses *)
  Let GS_FRAME := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_gs_frame _ _ LAWS.
  Let ACI_DSLC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_dslc _ _ LAWS.
  Let ACI_ERRNO := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_errno _ _ LAWS.
  Let ACI_AUXV := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_auxv _ _ LAWS.
  Let ACI_FILE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_file _ _ LAWS.
  Let ACI_BUF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_buf _ _ LAWS.

  (* the head part's lemmas (         's A_csiteA, closed over the Section variables / hypotheses they use) *)
  Let rw_cells_CB_setC := @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_csiteA.rw_cells_CB_setC.   (* no rc: unused *)
  Let minvo_close_csA := @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_csiteA.minvo_close_csA rc librep hp AI glob_shzA
    LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF.

  Theorem cstr_siteA : cstr_siteA_stmt RESV librep hp AI glob_shzA.
  Proof.
    unfold cstr_siteA_stmt.
    intros F RNG d s m c LA LBL errv sp frame
           x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK FP MO DI PLP PCFE RSV FRM FSZ SP16 SPLO RA2 FRM0.
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A, CSTR_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.ZALLOC_STACK_A,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK in *.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB.
    (* V lies in target_run's fake frame, below ATOP *)
    assert (VT : V_A F + VSIZE <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    (* the stack below the arm's frame, and its footprint *)
    destruct (stk_split psegs m (ac_lo F) sp (ac_sp F) STK ltac:(lia)) as [STL _].
    assert (FSTKk : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ac_lo F) (sp - ac_lo F))
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]).
    (* the VM-read premises (ArmReadA) *)
    assert (MC0 : MemInvAc librep hp AI glob_shzA F RNG d s m c)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d s m c)); exists LA, LBL, errv; exact MO0).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmReadA.rd_pre_ofA librep hp AI glob_shzA F RNG d s m c AOK MC0 PLP)
      as (WFC & PRE & PB & SHB0 & SZV0 & SZP0 & RV0 & RP0 & VIM0 & PL0).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    (* the program: in the input buffer, a heap block below ATOP *)
    pose proof (blkA_range AI _ _ _ F LA LBL m (ac_buf F) HP (in_or_app _ _ _ (or_introl INB))) as (BK & BS & BT).
    destruct (ac_buf F) as [[pb Ab] nb] eqn:EBUF.
    unfold ab3_addr, ab3_size in BK, BS, BT, IB1, IB3. cbn [fst snd] in BK, BS, BT, IB1, IB3.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
    assert (INBL : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
                     (LBa F LA LBL)).
    { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
        with (to_ablock (pb, Ab, nb)). apply In_LBa_l. apply in_or_app. left. exact INB. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.blk_rng_subA AI _ _ _ _ _ pb Ab nb (mv_prog c) (mv_prog_len c) HP INBL)
      as RPG.
    rewrite E1, E2 in RPG. unfold zlength in *.
    (* ==== the model: dsl_take's run ==== *)
    unfold cstrA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_cstr.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_take DslZlib.Lz 128)
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.takeDA 128));
      [intros st0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.dsl_take_runA|].
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.take_sim hp (ac_pay F) (ac_cfg F) 128 d c REL WF ltac:(lia))
      as (TB & REL1 & WF1 & K1).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.takeD_prstep 128 d) as PS1.
    set (P := to_bytes (d_prog d)) in *.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.takeDA 128 d) as [lit d1] eqn:ETK.
    cbn [fst snd] in TB, REL1, WF1, K1, PS1 |- *. change (Z.of_N 128) with 128 in TB, REL1.
    unfold take_src in TB, REL1. cbn [fst snd] in TB, REL1.
    (* ==== the machine: dsl_cstr's prologue ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_cstrWA.csA_enter RNG x1 (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9
              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (V_A F) (ac_lo F));
      try (unfold zu64; lia); try lia; try exact FSTKk; [exact STL| exact MI|].
    intros m1 j jl MU1 WM1 MI1 ST1 CF1.
    (* ---- the facts at m1 (the prologue wrote [sp - 48, sp) only) ---- *)
    assert (BLW : forall A0 n0, A0 + n0 <= sp - 48 -> disjoint_from [(sp - 48, sp)] A0 n0)
      by (intros A0 n0 H; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.below_disjK; lia).
    assert (SHL : forall a n0, 0 <= a -> a + n0 <= 2 ^ 47 -> 0 <= n0 ->
                  shadow_of a + Z.of_nat (nshz a n0) + 1 <= sp - 48).
    { intros a n0 H1 H2 H3. rewrite shadow_of_div. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). unfold SHB, HIGHMEM_LO in *. Z.div_mod_to_equations. lia. }
    assert (V1 : VAT psegs m1 (V_A F) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1|]. rewrite vcells_size. apply BLW.
      unfold VSIZE in *. lia. }
    assert (PB1 : u8ro psegs m1 (mv_prog c) P).
    { unfold u8ro in *. eapply bytes_at_transport; [exact PB| exact MU1|]. apply BLW. subst P. unfold to_bytes.
      rewrite length_map. rewrite E1. lia. }
    assert (SHB1 : shbase_ok psegs m1).
    { destruct SHB0 as [S1 S2]. split; (eapply rw_cells_transport; [eassumption| exact MU1| exact WM1|]); apply BLW;
        cbn [cells_size csize]; unfold A_SHGOT, A_SHVAR in *; lia. }
    assert (SZV1 : shz0 psegs m1 (V_A F) VSIZE).
    { unfold shz0, u8ro in *. eapply bytes_at_transport; [exact SZV0| exact MU1|]. rewrite repeat_length. apply BLW.
      pose proof (SHL (V_A F) VSIZE ltac:(unfold V_A, A_V_OFF, VSIZE in *; lia) ltac:(unfold V_A, A_V_OFF, VSIZE in *; lia)
                    ltac:(unfold VSIZE; lia)). lia. }
    assert (SZP1 : shz psegs m1 (mv_prog c) (mv_prog_len c)).
    { destruct SZP0 as (r & RL & U). exists r. split; [exact RL|]. unfold u8ro in *.
      eapply bytes_at_transport; [exact U| exact MU1|]. unfold shz_bytes. rewrite length_app, repeat_length.
      cbn [length]. apply BLW. rewrite E1, E2 in *. pose proof (SHL (ac_pay F) (Z.of_nat (length (d_prog d))) ltac:(lia) ltac:(lia) ltac:(lia)).
      unfold zlength in *. lia. }
    assert (SZS1 : stk_shz0 psegs m1 (ac_sp F) 131072).
    { unfold stk_shz0, shz0, u8ro in *. eapply bytes_at_transport; [exact SZ0| exact MU1|]. rewrite repeat_length.
      apply BLW. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.stk_sh_belowK (ac_sp F) (ac_lo F)
                               ltac:(lia) ltac:(lia) ltac:(lia)). lia. }
    assert (SZO1 : shz0 psegs m1 (sp + -40) 8).
    { unfold stk_shz0 in SZS1.
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m1 (ac_sp F - 131072) 131072);
        [lia| lia| lia| lia| lia| exact SZS1]. }
    assert (OA1 : rw_cells psegs m1 (sp + -40) [C8 jl]).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_cstrWA.csA_frame in CF1.
      apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m1 (sp + -48) [CB 8 j] _)) in CF1.
      destruct CF1 as [_ CF1]. cbn [cells_size csize] in CF1.
      apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m1 _ [C8 jl] _)) in CF1.
      destruct CF1 as [CF1 _]. replace (sp + -48 + Z.of_nat 8) with (sp + -40) in CF1 by lia. exact CF1. }
    (* ==== dsl_take(V, 128, &len) at sp - 48 (A_take.dsl_take_specA) ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_take.dsl_take_specA RNG (sp + -48) (V_A F) (sp + -40) c P 128
                (ac_lo F) jl m1 FR fc);
        [ exact V1 | exact PB1 | exact MI1 | exact PRE | lia | exact OA1 | clear - SP16; Z.div_mod_to_equations; lia
        | right; unfold VSIZE in *; lia | right; lia | right; rewrite E1, E2; lia | exact ST1 | lia | lia
        | right; unfold VSIZE in *; lia | rewrite E1, E2; lia | exact PL0 | exact SHB1 | exact SZV1 | exact SZP1 | exact SZO1
        | exact RV0 | exact RP0 | unfold amem_rng, HIGHMEM_LO; right; lia | exact VIM0 | lia
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
        | exact FIMG | exact FV | exact FVS
        | rewrite E1, E2; apply RPG; lia | rewrite E1, E2; apply RPG; lia
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub;
            [exact FSTKS| rewrite !shadow_of_div; unfold SHB; clear - ALS SPLO; Z.div_mod_to_equations; lia
            | rewrite !shadow_of_div; unfold SHB; clear - TOP FRB FSZ; Z.div_mod_to_equations; lia] ]. }
    intros ms' POST.
    destruct POST as (y1 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & OC2
                      & SHB2 & SZV2 & SZP2 & SZO2).
    pose proof (take_w_range c P 128 ltac:(lia) ltac:(rewrite E3, E5; exact PCFE)) as (LW0 & LW1 & LW2).
    set (len := take_w c P 128) in *.
    (* ---- the frame cells at m2: the take wrote the length cell, its own frame below sp - 48 and V's pc ---- *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_cstrWA.csA_frame in CF1.
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m1 (sp + -48) [CB 8 j] _)) in CF1.
    destruct CF1 as [CFa CF1]. cbn [cells_size csize] in CF1.
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m1 _ [C8 jl] _)) in CF1.
    destruct CF1 as [_ CFc]. cbn [cells_size csize] in CFc.
    replace (sp + -48 + Z.of_nat 8 + Z.of_nat 8) with (sp + -32) in CFc by lia.
    assert (CF2 : rw_cells psegs m2 (sp + -48) [CB 8 j; C8 (wz len); C8 x18; C8 x9; C8 x8; C8 x1]).
    { apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m2 (sp + -48) [CB 8 j] _)).
      split; [eapply rw_cells_transport; [exact CFa| exact MU2| exact WM2|
              cbn [disjoint_from cells_size csize Nat.add]; unfold VSIZE in *; repeat split; lia]|].
      cbn [cells_size csize]. replace (sp + -48 + Z.of_nat 8) with (sp + -40) by lia.
      apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m2 (sp + -40) [C8 _] _)).
      split; [exact OC2|]. cbn [cells_size csize]. replace (sp + -40 + Z.of_nat 8) with (sp + -32) by lia.
      eapply rw_cells_transport; [exact CFc| exact MU2| exact WM2|
        cbn [disjoint_from cells_size csize Nat.add]; unfold VSIZE in *; repeat split; lia]. }
    (* ==== back from dsl_take: at dsl_zalloc(V, len + 1)'s entry (A_cstrWA.csA_mid) ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_cstrWA.csA_mid
      with (sp := sp) (vA := V_A F) (lo := ac_lo F) (j := j) (len := len);
      try (unfold zu64; lia); try lia; try exact FSTKk; try exact CF2.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    (* ==== the opened invariant at the take's D-state and memory (minvo_close_csA) ==== *)
    set (c1 := take_vmc c P 128) in *.
    set (W := [(sp + -112, sp); (V_A F + 16, V_A F + 24)]).
    assert (MU : munch W m m2).
    { eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]];
        intros x Hx; subst W; cbn [outside] in Hx |- *; destruct Hx as (H1 & H2 & _); repeat split; try exact I; lia. }
    assert (WM : wmono psegs m m2) by (eapply wmono_trans; eassumption).
    assert (WA : warmA F W []).
    { subst W. apply warmA_cons_stk; [lia| lia|]. apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|]. apply warmA_nil. }
    assert (SI : scr_ivsA LA []) by (intros iv []).
    (* the heap blocks of the list are apart from V (in target_run's fake frame) *)
    assert (VBLK : forall b, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b + ab3_size b <= V_A F \/ V_A F + A_V_SIZE <= ab3_addr b).
    { intros b Hb. destruct VFK as (cf & INF & VSZ).
      destruct b as [[pb' Ab'] kb'].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (In_LBa_l _ _ _ _ Hb) (In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as D.
      unfold ab3_addr, ab3_size. cbn in D |- *. unfold V_A, A_V_OFF, A_V_SIZE in *. lia. }
    assert (FRM2 : rw_cells psegs m2 sp frame).
    { eapply rw_cells_transport; [exact FRM| exact MU| exact WM|]. subst W. cbn [disjoint_from].
      unfold VSIZE in *. repeat split; lia. }
    assert (STF2 : stk psegs m2 (ac_lo F) (ac_sp F)).
    { pose proof (stk_release psegs m2 (ac_lo F) (sp + -48) _ ST2 CF2 ltac:(lia)) as X.
      cbn [cells_size csize Nat.add] in X. replace (sp + -48 + Z.of_nat 48) with sp in X by lia.
      pose proof (stk_release psegs m2 (ac_lo F) sp frame X FRM2 ltac:(lia)) as Y. rewrite FSZ in Y. exact Y. }
    assert (SO2 : stdout_file m2 (psa_so s)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU| exact WM| |];
        subst W; cbn [disjoint_from]; repeat split; lia. }
    assert (SZS2 : stk_shz0 psegs m2 (ac_sp F) 131072).
    { unfold stk_shz0, shz0, u8ro in *. eapply bytes_at_transport; [exact SZS1| exact MU2|]. rewrite repeat_length.
      rewrite nshz_val by lia. rewrite shadow_of_div. cbn [disjoint_from].
      unfold amem_rng, VSIZE, SHB, HIGHMEM_LO in *. clear - RV0 ALO ALS AL AH AB47 AAB SPLO. Z.div_mod_to_equations.
      repeat split; lia. }
    destruct K1 as (KP & KC & KF & KH & KT & KA & KB & KS & KN & _).
    assert (SCR2 : scratch_okA m2 d1 LA).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
        [exact SCR| exact KT| exact MU| exact WM| | | | |]; try (subst W; cbn [disjoint_from]; repeat split; lia).
      intros b Hb. assert (Hb' : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (VBLK b Hb') as VB. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_belowK AI F RNG m s LA LBL b HP Hb') as BB.
      subst W. cbn [disjoint_from]. unfold A_V_SIZE in *. repeat split; lia. }
    assert (MO2 : MemInvAo librep hp AI glob_shzA F RNG d1 s m2 c1 LA LBL errv).
    { eapply (minvo_close_csA F RNG d d1 s s m m2 W [] c c1 LA LBL errv MO0 AOK MU WM WA SI MI2 STF2 SO2 eq_refl SZS2 SCR2
                V2 REL1 WF1); try reflexivity; assumption. }
    assert (PR02 : presFA AI F (winVA F) m m2) by (eapply presF_armA; eassumption).
    (* ---- the taken slice's length ---- *)
    pose proof (vw_cur _ WF) as (CU1 & CU2 & CU3).
    assert (PC1 : mv_pc c <= u16_pc c P <= mv_frame_end c).
    { unfold u16_pc. pose proof (u16_bounds (mv_frame_end c) P (mv_pc c) ltac:(rewrite E3, E5; lia)) as [_ UB]. exact UB. }
    assert (LL : length lit = Z.to_nat len).
    { assert (LP : length P = length (d_prog d)) by (subst P; unfold to_bytes; apply length_map).
      assert (LT : length (to_bytes lit) = length lit) by (unfold to_bytes; apply length_map).
      pose proof (f_equal (@length _) TB) as TL. rewrite LT, length_firstn, length_skipn, LP in TL. rewrite TL.
      cbv beta delta [ZIface.zlength Prelim.zlength] in *. lia. }
    assert (LENF : lengthN lit = Z.to_N len) by (rewrite lengthN_length, LL; lia).
    (* ==== the model: dsl_dup's guards are false (len <= 128), then dsl_zalloc(len + 1) ==== *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_dup. change (DSL_BUF_MAX DslZlib.Lz) with 65536%N. cbv zeta.
    rewrite LENF.
    replace (65536 <? Z.to_N len)%N with false by (symmetry; apply N.ltb_ge; lia).
    replace (65536 <? Z.to_N len + 1)%N with false by (symmetry; apply N.ltb_ge; lia).
    change (65536 <? 1)%N with false. cbn [orb].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    replace (Z.to_N len + 1)%N with (Z.to_N (len + 1)) by lia.
    change (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_cstrWA.A_CS_ZALLOC')
      with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.A_DSL_ZALLOC).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesAW.zalloc_siteA RESV librep hp AI glob_shzA);
        try eassumption;
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.ZALLOC_STACK_A,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK in *;
        try lia; try (clear - SP16; Z.div_mod_to_equations; lia).
      unfold stk_shz0 in SZS2 |- *.
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m2 (ac_sp F - 131072) 131072);
        [lia| lia| lia| lia| lia| exact SZS2]. }
    cbv beta. intros [ok d2] s2 RNG2 ms2 [FPLE2 PO].
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m3 & -> & ZC & VH3 & CASE).
    pose proof ZC as (MI3 & ST3 & ERR3 & AUX3 & SOE3 & AEF3 & SO3 & PAY3 & CFG3 & UP3 & RT3 & SZ3 & SW3 & SZV3 & GS3
                      & FRK3 & PR23 & ZP23).
    rewrite (ret_pc_even OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_cstrWA.A_CS_RET_ZALLOC)
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_cstrWA.A_CS_RET_ZALLOC; cbn; lia).
    (* ---- what both outcomes keep ---- *)
    pose proof MO2 as (V2' & _ & _ & _ & _ & HP2 & _ & _ & _ & _ & _ & IB21 & IB22 & IB23 & _ & _ & _ & _ & _ & _ & _ & _
                       & _ & _ & _ & (PEN2m & PEN2r)).
    assert (FRM3 : rw_cells psegs m3 sp frame) by (apply (FRK3 _ _ FRM2); lia).
    assert (CF3 : rw_cells psegs m3 (sp + -48) [CB 8 j; C8 (wz len); C8 x18; C8 x9; C8 x8; C8 x1])
      by (apply (FRK3 _ _ CF2); cbn [cells_size csize Nat.add]; lia).
    destruct (stk_split psegs m3 (ac_lo F) (sp + -48) (ac_sp F) ST3 ltac:(lia)) as [ST3lo _].
    assert (FSTK2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG2 (ac_lo F) (sp - ac_lo F))
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact FPLE2| exact FSTKk]).
    assert (PR03 : presFA AI F (winVA F) m m3)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR02| exact PR23]).
    (* r1: the library footprint at the entry (the blocks of the list, dsl.c's statics, the blocks' shadow) keeps its
       bytes and its writability *)
    set (LFP := fun a => in_ablk3 (ac_lb F ++ LA ++ LBL) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
                         \/ (exists a', in_ablk3 (ac_lb F ++ LA ++ LBL) a' /\ a = shadow_of a')).
    assert (KB02 : forall a, 0 <= a < 2^64 -> LFP a ->
                   m2 (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m2 (wa a) <> None)).
    { intros a Ha LF. split; [| apply WM]. apply MU. rewrite wa_unsigned by lia. subst W. cbn [outside].
      destruct LF as [(b & Hb & Hr)|[HD|(a' & (b & Hb & Hr) & ->)]].
      - pose proof (VBLK b Hb) as VB.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_belowK AI F RNG m s LA LBL b HP Hb) as BB.
        unfold A_V_SIZE in *. repeat split; try exact I; lia.
      - unfold A_DSLC_LO, A_DSLC_HI in *. unfold VSIZE in *. repeat split; try exact I; lia.
      - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_belowK AI F RNG m s LA LBL b HP Hb) as BB.
        pose proof (blkA_range AI _ _ _ F LA LBL m b HP Hb) as (R1 & R2 & R3).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in R1.
        rewrite shadow_of_div. unfold amem_rng, VSIZE, SHB, HIGHMEM_LO in *.
        clear - Hr R1 R3 BB RV0 ALO ALS SPLO AL AH. Z.div_mod_to_equations. repeat split; try exact I; lia. }
    (* the heap at m3 holds every block of the start (both outcomes) *)
    assert (HPM : exists LB', AHEAPa (ac_L F) RNG2 (psa_m s2) LB' m3 /\ incl (LBa F LA LBL) LB').
    { destruct ok.
      - destruct CASE as (p0 & A0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & HEAP' & _).
        exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p0) A0 (16 + (len + 1)) :: LBa F LA LBL).
        split; [| intros x Hx; right; exact Hx].
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_perm AI); [| exact HEAP'].
        unfold LBa. rewrite !map_app. cbn [map to_ablock fst snd]. rewrite <- !app_assoc.
        apply Permutation_sym. apply Permutation_middle.
      - destruct CASE as (_ & _ & _ & _ & _ & HEAP' & _). eexists. split; [exact HEAP'| intros x Hx; exact Hx]. }
    assert (KB03 : forall a, 0 <= a < 2^64 -> LFP a ->
                   m3 (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m3 (wa a) <> None)).
    { intros a Ha LF. destruct (KB02 a Ha LF) as [E1' W1'].
      assert (K23 : m3 (wa a) = m2 (wa a) /\ (wview psegs m2 (wa a) <> None -> wview psegs m3 (wa a) <> None)).
      { destruct LF as [(b & Hb & Hr)|[HD|(a' & (b & Hb & Hr) & ->)]].
        - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.zraw_blk AI F RNG s LA LBL (sp + -48) m2 m3
                   AOK HP2 ZP23 b a Hb Hr).
        - destruct ACI_DSLC as (iv & IN & L0 & H0).
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.zraw_aci with (m := m2) (m' := m3) (sp := sp + -48);
            try eassumption; lia.
        - destruct HPM as (LB' & HP3' & INC). destruct b as [[p0 A0] k0]. unfold ab3_addr, ab3_size in Hr.
          cbn [fst snd] in Hr.
          assert (IN : In (to_ablock (p0, A0, k0)) (LBa F LA LBL)) by (apply in_or_app; left; apply in_map; exact Hb).
          destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p0 A0 k0 a'
                      HP2 IN HP3' (INC _ IN) Hr) as [E W'].
          split; [exact E| intros _; exact W']. }
      destruct K23 as [E2' W2']. split; [congruence| auto]. }
    pose proof (mfA_csC d d1 PS1 PCFE) as (MF1 & MFG).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.prstep_dinv d d1 PS1 PCFE DI) as DI1.
    destruct ok; cbn [fst snd].
    2: { (* ======== refused: dsl_cstr returns NULL ======== *)
      destruct CASE as (-> & -> & V3 & CH3 & SCR3 & HP3 & LR3).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_cstrWA.csA_null
        with (sp := sp) (vA := V_A F) (lo := ac_lo F) (j := j) (len := len);
        try (unfold zu64; lia); try lia; try exact FSTK2; try exact ST3lo; try exact CF3; try exact MI3.
      intros m' -> _. cbv beta. split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le _ _ _ FPLE2)|].
      eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR, fc, m3, c1, LA.
      split; [reflexivity|]. split; [exact FRM0|].
      split.
      { refine (conj V3 (conj REL1 (conj WF1 (conj CH3 (conj SCR3 (conj HP3 (conj LR3 (conj AEF3 (conj SO3
                 (conj PAY3 (conj CFG3 (conj IB21 (conj IB22 (conj IB23 (conj ERR3 (conj UP3 (conj MI3 (conj ST3
                 (conj AUX3 (conj RT3 (conj SZ3 (conj SW3 (conj SZV3 (conj GS3 (conj VH3 _))))))))))))))))))))))))).
        split.
        - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.penvA_m_zkeepA; eassumption.
        - eapply penvA_rng_mono; [exact FPLE2| exact PEN2r]. }
      split; [exact FRM3|]. split; [exact PR03|]. split; [exact DI1|]. split; [exact MF1|].
      split; [exact KH|]. split; [exact KT|]. split; [exact KB|]. split; [reflexivity|].
      split; [exact KB03|]. split; [reflexivity| split; [reflexivity| exact KA]]. }
    (* ======== granted: the block at A, its payload at A + 16 ======== *)
    destruct CASE as (pq & A & -> & -> & BR & LOK & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & LR3 & BP3 & RA1 & RSA1).
    pose proof BR as (BA1 & BA2 & BA3 & BA4).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BA1.
    set (t := 16 + (len + 1)) in *.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.zgrantA_fields d1 pq t) as (EA & EH & ET & EB & EP & EC & EL).
    assert (DI2 : dinv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA d1 pq t))
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.zgrantA_dinv; [exact DI1| lia| exact LOK]).
    set (l := map byte_of lit ++ repeatN 1 0) in *.
    assert (Ll : length l = Z.to_nat (len + 1)).
    { subst l. rewrite length_app, length_map, repeatN_repeat. change (N.to_nat 1) with 1%nat. cbn [repeat length].
      rewrite LL. lia. }
    assert (ZLl : t = 16 + zlength l) by (unfold zlength; rewrite Ll; subst t; lia).
    (* ---- the granted block against the list (keep_siteA's facts) ---- *)
    assert (HP3h : AHEAPa (ac_L F) RNG2 (psa_m s2)
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pq) A t :: LBa F LA LBL) m3).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_perm AI); [| exact HP3].
      unfold LBa. rewrite !map_app. cbn [map to_ablock fst snd]. rewrite <- !app_assoc.
      apply Permutation_sym. apply Permutation_middle. }
    assert (FRA : forall b, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b + ab3_size b <= A \/ A + t <= ab3_addr b).
    { intros b Hb.
      assert (NE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pq) A t <> to_ablock b).
      { intros E. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP3h) as ND.
        inversion ND as [|x l0 NI ND']; subst. apply NI. rewrite E. apply in_or_app; left. apply in_map. exact Hb. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP3h
                    (or_introl eq_refl) (or_intror (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ Hb)))) NE) as D.
      destruct b as [[pb' Ab'] kb']. unfold ab3_addr, ab3_size. cbn in D |- *. lia. }
    assert (VLO : V_A F + A_V_SIZE <= A \/ A + t <= V_A F).
    { destruct VFK as (cf & INF & VSZ).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP3h
                    (or_introl eq_refl) (or_intror (In_LBa_fk _ _ _ _ INF)) ltac:(discriminate)) as D.
      cbn in D. unfold V_A, A_V_OFF, A_V_SIZE in *. lia. }
    assert (INBL3 : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pq) A t :: LBa F LA LBL))
      by (right; exact INBL).
    pose proof (FRA (pb, Ab, nb) (in_or_app _ _ _ (or_introl INB))) as APART. unfold ab3_addr, ab3_size in APART.
    cbn [fst snd] in APART.
    assert (LP : length P = length (d_prog d)) by (subst P; unfold to_bytes; apply length_map).
    (* the program at m3: the input buffer is a block of the list, which the allocator kept *)
    assert (PB3 : bytes_at psegs m3 (ac_pay F) P).
    { unfold u8ro in PB2. rewrite E1 in PB2. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact PB2|].
      intros i Hi. rewrite LP in Hi.
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.zraw_blk AI F RNG s LA LBL (sp + -48) m2 m3
                  AOK HP2 ZP23 (pb, Ab, nb) (ac_pay F + Z.of_nat i) (in_or_app _ _ _ (or_introl INB))
                  ltac:(unfold ab3_addr, ab3_size; cbn [fst snd]; first [ solve [ clear - Hi IB1 IB2 IB3; cbv beta delta [ZIface.zlength Prelim.zlength] in *; lia ] | (cbv beta delta [ZIface.zlength Prelim.zlength] in *; lia) ]))
        as [E _].
      unfold Mem.mrd. rewrite E. reflexivity. }
    (* RETARGET (         ): the 11-15 image span literal (img_lo, img_hi - img_lo of 11-15) -> the AU names, as fpA states it *)
    assert (FIMG2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo))
      by (exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le _ _ _ _ FPLE2 FIMG)).
    assert (SZW3 : stk_shz0 psegs m3 (sp + -48) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK).
    { unfold stk_shz0, ARM_STACK_A in SZ3 |- *. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m3 (ac_sp F - 131072) 131072);
        [| | | | | exact SZ3].
      - first [ solve [ clear - SPLO FSZ FRB ALS A32 SP16; lia ] | lia ].
      - first [ solve [ clear - SPLO FSZ FRB ALS A32 SP16; lia ] | lia ].
      - first [ solve [ clear - SPLO FSZ FRB ALS A32 SP16; lia ] | lia ].
      - first [ solve [ clear - SPLO FSZ FRB ALS A32 SP16; lia ] | lia ].
      - first [ solve [ clear - SPLO FSZ FRB ALS A32 SP16; lia ] | lia ]. }
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_cstrWA.csA_copy
      with (sp := sp) (vA := V_A F) (lo := ac_lo F) (j := j) (len := len) (q := A + 16)
           (p := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_take.take_ptrA c P) (bs := to_bytes lit).
    all: try (try unfold zu64; arith_goal; first [ solve [ clear - BA1 BA3 LW0 LW2 AH SPLO ALS ALO FSZ FRB AAB AB47 TOP; try subst t; lia ] | lia ]).
    all: try exact FSTK2.
    all: try exact AMC.
    all: try exact ST3lo.
    all: try exact CF3.
    all: try exact MI3.
    all: try (arith_goal; first [ solve [ clear - BA1 BA3 LW0 LW2 AH SPLO ALS ALO FSZ FRB AAB AB47 TOP; subst t; lia ] | (subst t; lia) ]).
    - (* ---- the empty string: no copy ---- *)
      intros L0 m' -> _. cbv beta. split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le _ _ _ FPLE2)|].
      eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR, fc, m3,
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.zgrowA_c c1 A t), ((pq, A, t) :: LA).
      split; [reflexivity|]. split; [exact FRM0|].
      split.
      { refine (conj V3 (conj REL3 (conj WF3 (conj CH3 (conj SCR3 (conj HP3 (conj _ (conj AEF3 (conj SO3
                 (conj _ (conj _ (conj IB21 (conj _ (conj _ (conj ERR3 (conj UP3 (conj MI3 (conj ST3
                 (conj AUX3 (conj RT3 (conj SZ3 (conj SW3 (conj SZV3 (conj GS3 (conj VH3 _))))))))))))))))))))))))).
        - exact (LR_ARENA m3 _ (pws c1) LA LBL d1 pq A t EA EH ET EB LR3).
        - rewrite EP. exact PAY3.
        - rewrite EC. exact CFG3.
        - rewrite EC. exact IB22.
        - rewrite EP. exact IB23.
        - split.
          + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.penvA_m_zkeepA; eassumption.
          + eapply penvA_rng_mono; [exact FPLE2| exact PEN2r]. }
      split; [exact FRM3|]. split; [exact PR03|]. split; [exact DI2|]. split; [exact (MFG pq t)|].
      split; [rewrite EH; exact KH|]. split; [rewrite ET; exact KT|]. split; [rewrite EB; exact KB|].
      split; [reflexivity|].
      split; [exact KB03|].
      exists pq, A. split; [rewrite <- ZLl; reflexivity|]. split; [reflexivity|].
      split; [rewrite EA, KA, <- ZLl; reflexivity|].
      split; [| apply cstr_factsA; lia].
      assert (Elit : lit = []) by (destruct lit; [reflexivity| cbn in LL; lia]).
      subst l. rewrite Elit. rewrite L0 in BP3. exact BP3.
    - (* ---- __asan_memcpy's premises: the source is the taken slice of the program ---- *)
      intros L1.
      assert (TPC : u16_pc c P < mv_frame_end c).
      { destruct (Z.ltb_spec (u16_pc c P) (mv_frame_end c)) as [H|H]; [exact H|]. exfalso.
        assert (TW : len = take_w c P 128) by reflexivity. unfold take_w in TW. cbv zeta in TW.
        rewrite (proj2 (Z.ltb_ge _ _) H) in TW. lia. }
      assert (TP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_take.take_ptrA c P = ac_pay F + u16_pc c P).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_take.take_ptrA. cbv zeta.
        rewrite (proj2 (Z.ltb_lt _ _) TPC). rewrite E1. reflexivity. }
      rewrite TP.
      pose proof (Mem.bytes_at_rdn psegs m3 (ac_pay F) P (Z.to_nat (u16_pc c P)) (Z.to_nat len) PB3
                    ltac:(rewrite LP; first [ solve [ clear - LW0 LW1 E5 CU3 PC1 E3 CU1 TPC; rewrite ?E5 in *; cbv beta delta [ZIface.zlength Prelim.zlength] in *; lia ] | (cbv beta delta [ZIface.zlength Prelim.zlength] in *; lia) ])) as RD.
      rewrite Z2Nat.id in RD by (first [ solve [ clear - PC1 E3 CU1; lia ] | lia ]). rewrite <- TB in RD.
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ _ pb Ab nb (ac_pay F + u16_pc c P) len
                  HP3h INBL3 ltac:(first [ solve [ clear - IB1 IB2 PC1 E3 CU1; lia ] | lia ]) ltac:(first [ solve [ clear - TPC LW1 E5 CU3 IB1 IB2 IB3 PC1 E3 CU1; rewrite E5 in TPC, LW1; cbv beta delta [ZIface.zlength Prelim.zlength] in *; lia ] | (rewrite E5 in TPC, LW1; cbv beta delta [ZIface.zlength Prelim.zlength] in *; lia) ])
                  ltac:(first [ solve [ clear - L1; lia ] | lia ]))
        as (SHP & AWP & RP & WSP).
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ _ pq A t (A + 16) len
                  HP3h (or_introl eq_refl) ltac:(first [ solve [ clear - L1; lia ] | lia ]) ltac:(first [ solve [ clear - L1 LW0; subst t; lia ] | (subst t; lia) ]) ltac:(first [ solve [ clear - L1; lia ] | lia ]))
        as (SHQ & AWQ & RQ & WSQ).
      assert (MAPQ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m3 (A + 16) len).
      { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.cells_mapped m3 (A + 16) _ BP3 ltac:(lia)) as X.
        cbn [cells_size csize] in X. rewrite Nat.add_0_r, Z2Nat.id in X by lia. intros x Hx. apply X. lia. }
      refine (conj RD (conj _ (conj _ (conj _ (conj MAPQ (conj SHP (conj SHQ (conj AWP (conj AWQ (conj RT3 (conj _
              (conj _ (conj _ (conj SZW3 (conj _ (conj _ (conj FIMG2 (conj RP (conj RQ (conj WSP WSQ)))))))))))))))))))).
      all: try (arith_goal; solve [ clear - IB1 IB2 IB3 BK BS BT PC1 E2 E3 E5 CU1 CU2 CU3 LW0 LW1 LW2 TPC APART BA1 BA2 BA3 BA4 SPLO SP16 ALS ALO AL AH AAB AB47 TOP FSZ FRB VIM VT A32 PLP LP L1; rewrite ?E5 in *; cbv beta delta [ZIface.zlength Prelim.zlength] in *;
                       unfold HIGHMEM_LO in *; try subst t; lia ]).
      all: rewrite ?E5 in *; cbv beta delta [ZIface.zlength Prelim.zlength] in *; unfold HIGHMEM_LO in *; try lia.
    - (* ---- after the copy: the grown invariant at m4 ---- *)
      intros L1 m4 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 AG4 SZ4 GR4 MI4 ST4.
      cbv beta. split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le _ _ _ FPLE2)|].
      assert (LTB : length (to_bytes lit) = Z.to_nat len) by (unfold to_bytes; rewrite length_map; exact LL).
      (* what the copy changed: the granted block's payload, and the stack window below sp - 48 with its shadow *)
      assert (WB4 : forall x : word, ~ (A + 16 <= bv_unsigned x < A + 16 + len) ->
                ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges
                    (stk_out (sp + -48) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK) (bv_unsigned x) ->
                m4 x = m3 x).
      { intros x H1 H2. rewrite (AG4 x H2).
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.wbytes_inside;
          [first [ solve [ clear - BA1 BA3 LW0 AH; try subst t; lia ] | lia ]| rewrite LTB, Z2Nat.id by (first [ solve [ clear - LW0; lia ] | lia ]); first [ solve [ clear - BA1 BA3 LW0 AH; try subst t; lia ] | lia ]| rewrite LTB, Z2Nat.id by (first [ solve [ clear - LW0; lia ] | lia ]); exact H1]. }
      assert (OUTS : forall a, ~ (sp - 4144 <= a < sp - 48) ->
                ~ (shadow_of (sp - 4144) <= a < shadow_of (sp - 4144) + Z.of_nat (nshz (sp - 4144) 4096)) ->
                ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges
                    (stk_out (sp + -48) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK) a).
      { intros a H1 H2. unfold stk_out, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
        replace (sp + -48 - 4096) with (sp - 4144) by lia. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges].
        intros [HH|[HH|[]]]; lia. }
      pose proof SZW3 as SZW3u. pose proof SZ4 as SZ4u.
      unfold stk_shz0, shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in SZW3u, SZ4u.
      replace (sp + -48 - 4096) with (sp - 4144) in SZW3u, SZ4u by lia.
      assert (SHL4 : AddrAU.img_hi <= shadow_of (sp - 4144)).
      { unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
      assert (E34 : forall a, 0 <= a < 2^64 -> ~ (A + 16 <= a < A + 16 + len) -> ~ (sp - 4144 <= a < sp - 48) ->
                m4 (wa a) = m3 (wa a)).
      { intros a Ha NQ NS.
        destruct (Z_lt_le_dec a (shadow_of (sp - 4144))) as [L2|L2];
          [| destruct (Z_lt_le_dec a (shadow_of (sp - 4144) + Z.of_nat (nshz (sp - 4144) 4096))) as [L3|L3]].
        - apply WB4; rewrite wa_unsigned by lia; [exact NQ| apply OUTS; lia].
        - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zero_window_eq; [exact SZW3u| exact SZ4u| lia| exact SHL4| lia].
        - apply WB4; rewrite wa_unsigned by lia; [exact NQ| apply OUTS; lia]. }
      (* the copy keeps the old list's client view at sp - 48 *)
      assert (ZP34 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zpresA AI (LBa F LA LBL) (sp + -48) (V_A F) m3 m4).
      { intros a Ha HC NV. split; [| intros WV; apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.wmono_grow psegs _ _ GR4); exact WV].
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.client_lo AI _ _ _ _ _ (sp + -48) a HP2 HC) as CL.
        apply E34; [exact Ha| |first [ solve [ clear - CL NV Ha BA1 BA3 LW0 SPLO ALS ALO AL AH; try subst t; lia ] | lia ]].
        intros HB'. eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.blk_not_client AI _ _ _ _ _ pq A t
                              (sp + -48) a HP3h); [first [ solve [ clear - HB' LW0; subst t; lia ] | (subst t; lia) ]| first [ solve [ clear - HB' CL Ha LW0 BA1 BA3 SPLO ALS ALO AL AH; try subst t; lia ] | lia ]| exact HC]. }
      assert (ZP24 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zpresA AI (LBa F LA LBL) (sp + -48) (V_A F) m2 m4).
      { intros a Ha HC NV. destruct (ZP23 a Ha HC NV) as [E1' W1']. destruct (ZP34 a Ha HC NV) as [E2' W2'].
        split; [congruence| auto]. }
      (* the heap at m4: the copy wrote client ranges of the grown list only *)
      set (W4 := [(A + 16, A + 16 + len); (sp - 4144, sp - 48);
                  (shadow_of (sp - 4144), shadow_of (sp - 4144) + Z.of_nat (nshz (sp - 4144) 4096))]).
      assert (MU34 : munch W4 m3 m4).
      { intros x Hx. unfold W4 in Hx. cbn [outside] in Hx. destruct Hx as (H1 & H2 & H3 & _).
        apply WB4; [lia| apply OUTS; lia]. }
      assert (HP4 : AHEAPa (ac_L F) RNG2 (psa_m s2)
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pq) A t :: LBa F LA LBL) m4).
      { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m3 m4 W4 HP3h MU34
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.wmono_grow psegs _ _ GR4) _).
        unfold W4. constructor; [| constructor; [| constructor; [| constructor]]]; cbn [fst snd];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_app_range.
        - right; left. eexists. split; [left; reflexivity| cbn; subst t; lia].
        - left; left. first [ solve [ clear - SPLO ALS ALO AL AH FSZ FRB TOP AAB AB47; lia ] | lia ].
        - right; right; left.
          unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF;
            rewrite ?Z2Nat.id by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia);
            rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
      (* V's shadow is no write of the copy *)
      assert (SZV4 : shz0 psegs m4 (V_A F) VSIZE).
      { pose proof SZV3 as X. unfold A_V_SIZE in X. unfold shz0, u8ro in X |- *.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact X|]. intros i Hi.
        rewrite repeat_length in Hi.
        pose proof (nshz_val (V_A F) VSIZE ltac:(unfold V_A, A_V_OFF in *; lia) ltac:(unfold VSIZE; lia)) as NV.
        unfold Mem.mrd. rewrite E34; [reflexivity| | |];
          first [ solve [ clear - Hi NV VIM VT VLO VAB RV SHL4 BA1 BA3 LW0 SPLO ALS ALO AL AH; try subst t; unfold shadow_of, SHB in *; rewrite Z.shiftr_div_pow2 in * by (unfold V_A, A_V_OFF in *; lia); change (2 ^ 3) with 8 in *; unfold VSIZE in *; Z.div_mod_to_equations; lia ]
                | (unfold shadow_of, SHB in *; rewrite Z.shiftr_div_pow2 in * by (unfold V_A, A_V_OFF in *; lia); change (2 ^ 3) with 8 in *; unfold VSIZE in *; Z.div_mod_to_equations; lia) ]. }
      assert (ST4s : stk psegs m4 (ac_lo F) (sp + -48))
        by (exact (proj1 (stk_split psegs m4 (ac_lo F) (sp + -48) sp ST4 ltac:(lia)))).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HP3 HP4 RT3) as RT4.
      (* ==== the opened invariant's keeps from m2 to m4 (A_sitesA.zkeep_minvA) ==== *)
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.zkeep_minvA librep hp AI glob_shzA LR_FRAME GS_FRAME
                  ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF
                  F RNG RNG2 d1 s s2 m2 m4 c1 LA LBL errv (sp + -48) _ AOK MO2 ltac:(first [ solve [ clear - SPLO ALS ALO FSZ FRB TOP; lia ] | lia ]) ltac:(first [ solve [ clear - SPLO ALS ALO FSZ FRB TOP; lia ] | lia ]) FPLE2 MI4 ST4s SOE3 RT4
                  SZV4 ZP24 HP4 (fun x Hx => or_intror Hx))
        as (COM4 & VH4 & CH4o & SCR4o & LR4o).
      pose proof COM4 as (MI4' & STK4 & ERR4 & AUX4 & SOE4 & AEF4 & SO4 & PAY4 & CFG4 & UP4 & RT4' & SZ04 & SW4 & SZV4'
                          & GS4 & FRK4 & PR24 & ZP24').
      (* ==== the grown invariant at m4: the granted block heads the arena ==== *)
      set (c3 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.zgrowA_c c1 A t) in *.
      assert (EAR3 : mv_arena c3 = A) by reflexivity.
      assert (PWS3 : pws c3 = pws c1) by reflexivity.
      assert (V4 : VAT psegs m4 (V_A F) c3).
      { unfold VAT in V3 |- *. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_keepWA.rw_cells_agreeK; [exact V3|].
        intros a Ha. rewrite vcells_size in Ha. apply E34; first [ solve [ clear - Ha VIM VT VLO VAB RV BA1 BA3 LW0 SPLO ALS ALO AL AH; unfold VSIZE, A_V_SIZE, V_A, A_V_OFF in *; try subst t; lia ] | (unfold VSIZE, A_V_SIZE, V_A, A_V_OFF in *; lia) ]. }
      assert (CH4 : arena_chain psegs m4 (mv_arena c3) (d_arena (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA d1 pq t))
                      ((pq, A, t) :: LA)).
      { rewrite EAR3. rewrite EA in CH3 |- *. cbn [arena_chain] in CH3 |- *.
        destruct CH3 as (Q1 & Q2 & Q3 & AP & TR & next & RC & CHt).
        repeat (split; [first [reflexivity| assumption]|]). exists next. split.
        - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_keepWA.rw_cells_agreeK; [exact RC|]. intros a Ha.
          cbn [cells_size csize Nat.add] in Ha. apply E34; first [ solve [ clear - Ha BA1 BA3 LW0 SPLO ALS ALO AL AH; try subst t; lia ] | lia ].
        - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.arena_chain_keepA; [| exact CHt].
          intros b A0 cs Hb B1 B2 RCb. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_keepWA.rw_cells_agreeK; [exact RCb|].
          intros a Ha. assert (Hb' : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
          pose proof (FRA b Hb') as Fb. pose proof (blkA_range AI _ _ _ F LA LBL m b HP Hb') as (R1 & R2 & R3).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in R1.
          apply E34; subst t; first [ solve [ clear - Ha B1 B2 Fb R1 R3 LW0 SPLO ALS ALO AL AH; lia ] | lia ]. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.scratch_okA_grow m4 d1
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA d1 pq t) LA (pq, A, t) SCR4o ET) as SCR4.
      assert (HP4g : AHEAPa (ac_L F) RNG2 (psa_m s2) (LBa F ((pq, A, t) :: LA) LBL) m4).
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_perm AI); [| exact HP4].
        unfold LBa. rewrite !map_app. cbn [map to_ablock fst snd]. rewrite <- !app_assoc. apply Permutation_middle. }
      assert (LR4 : librep m4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA d1 pq t) (pws c3) ((pq, A, t) :: LA) LBL).
      { rewrite PWS3. exact (LR_ARENA m4 _ (pws c1) LA LBL d1 pq A t EA EH ET EB LR4o). }
      (* ==== the string and its NUL in the block's payload ==== *)
      assert (BW4 : bytes_at psegs m4 (A + 16) (to_bytes lit)).
      { assert (BW : bytes_at psegs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m3 (wz (A + 16)) (to_bytes lit))
                       (A + 16) (to_bytes lit)).
        { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.bytes_at_of_rdnK _ (length (to_bytes lit)));
            [| lia| rewrite LTB, Z2Nat.id by lia; lia].
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.SeqExec.rdn_wbytes_hit.
          change (wz (A + 16)) with (Mem.wa (A + 16)). rewrite Mem.wa_unsigned by lia. rewrite LTB, Z2Nat.id by lia. lia. }
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.bytes_at_agree; [exact BW| exact AG4|].
        intros i Hi. rewrite LTB in Hi. apply OUTS; [lia|].
        unfold shadow_of, SHB, nshz, HIGHMEM_LO in *. rewrite ?Z2Nat.id by (rewrite !Z.shiftr_div_pow2 by lia;
          change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
        rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
      assert (BQ4 : rw_cells psegs m4 (A + 16) [CB (length l) (to_bytes l)]).
      { replace (Z.to_nat (len + 1)) with (Z.to_nat len + 1)%nat in BP3 by (first [ solve [ clear - LW0; lia ] | lia ]). rewrite repeat_app in BP3.
        assert (BP3' : rw_cells psegs m3 (A + 16) ([CB (Z.to_nat len) (repeat (Z_to_bv 8 0) (Z.to_nat len))]
                                                  ++ [CB 1 (repeat (Z_to_bv 8 0) 1)])).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.InitMem.rw_cells_recast; [exact BP3| | |].
          - cbn. split; [apply repeat_length| split; [reflexivity| exact I]].
          - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
          - cbn [app cells_size csize]. lia. }
        apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m3 (A + 16) _ _)) in BP3'.
        destruct BP3' as [BPa BPb]. cbn [cells_size csize] in BPb. rewrite Nat.add_0_r in BPb.
        assert (BPa4 : rw_cells psegs m4 (A + 16) [CB (Z.to_nat len) (to_bytes lit)])
          by (eapply rw_cells_CB_setC; [exact BPa| exact LTB|
                apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.wmono_grow psegs _ _ GR4)| exact BW4]).
        assert (BPb4 : rw_cells psegs m4 (A + 16 + Z.of_nat (Z.to_nat len)) [CB 1 (repeat (Z_to_bv 8 0) 1)]).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_keepWA.rw_cells_agreeK; [exact BPb|]. intros a Ha.
          cbn [cells_size csize Nat.add] in Ha. apply E34; first [ solve [ clear - Ha BA1 BA3 LW0 SPLO ALS ALO AL AH; try subst t; lia ] | lia ]. }
        assert (BC : rw_cells psegs m4 (A + 16) ([CB (Z.to_nat len) (to_bytes lit)] ++ [CB 1 (repeat (Z_to_bv 8 0) 1)])).
        { apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m4 (A + 16) _ _)).
          split; [exact BPa4|]. cbn [cells_size csize]. rewrite Nat.add_0_r. exact BPb4. }
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.InitMem.rw_cells_recast; [exact BC| | |].
        - cbn. split; [unfold to_bytes; rewrite length_map; reflexivity| exact I].
        - subst l. cbn [app cells_bytes cbytes]. rewrite !app_nil_r. unfold to_bytes at 1. rewrite map_app.
          fold (to_bytes (map byte_of lit)). rewrite to_bytes_byte_ofC. rewrite repeatN_repeat. reflexivity.
        - cbn [app cells_size csize]. rewrite Ll. first [ solve [ clear - Ll LW0; lia ] | lia ]. }
      (* ==== the post ==== *)
      eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR, fc, m4, c3, ((pq, A, t) :: LA).
      split; [reflexivity|]. split; [exact FRM0|].
      split.
      { refine (conj V4 (conj REL3 (conj WF3 (conj CH4 (conj SCR4 (conj HP4g (conj LR4 (conj AEF4 (conj SO4
                 (conj _ (conj _ (conj IB21 (conj _ (conj _ (conj ERR4 (conj UP4 (conj MI4 (conj STK4
                 (conj AUX4 (conj RT4' (conj SZ04 (conj SW4 (conj SZV4' (conj GS4 (conj VH4 _))))))))))))))))))))))))).
        - rewrite EP. exact PAY4.
        - rewrite EC. exact CFG4.
        - rewrite EC. exact IB22.
        - rewrite EP. exact IB23.
        - split.
          + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.penvA_m_zkeepA with (m := m2) (m' := m4); eassumption.
          + eapply penvA_rng_mono; [exact FPLE2| exact PEN2r]. }
      split.
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_keepWA.rw_cells_agreeK; [exact FRM3|]. intros a Ha. apply E34; first [ solve [ clear - Ha FSZ FRB AAB AB47 BA1 BA3 LW0 SPLO ALS ALO AL AH; try subst t; lia ] | lia ]. }
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR02| exact PR24]|].
      split; [exact DI2|]. split; [exact (MFG pq t)|].
      split; [rewrite EH; exact KH|]. split; [rewrite ET; exact KT|]. split; [rewrite EB; exact KB|].
      split; [reflexivity|].
      split.
      { intros a Ha LF. destruct (KB03 a Ha LF) as [E1' W1'].
        split; [| intros WV; apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.wmono_grow psegs _ _ GR4);
                  exact (W1' WV)].
        assert (LFO : ~ (A + 16 <= a < A + 16 + len) /\ ~ (sp - 4144 <= a < sp - 48)).
        { subst t. destruct LF as [(b & Hb & Hr)|[HD|(a' & (b & Hb & Hr) & ->)]].
          - pose proof (FRA b Hb) as Fb.
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_belowK AI F RNG m s LA LBL b HP Hb) as BB.
            clear - Hr Fb BB ALO ALS SPLO. split; lia.
          - unfold A_DSLC_LO, A_DSLC_HI in HD. clear - HD BA1 ALO ALS SPLO AL. split; lia.
          - pose proof (blkA_range AI _ _ _ F LA LBL m b HP Hb) as (R1 & R2 & R3).
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_belowK AI F RNG m s LA LBL b HP Hb) as BB.
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in R1.
            rewrite shadow_of_div. unfold SHB, HIGHMEM_LO in *.
            clear - Hr R1 BB BA1 ALO ALS SPLO AL AH. Z.div_mod_to_equations. split; lia. }
        destruct LFO as [LF1 LF2]. rewrite E34; [exact E1'| exact Ha| exact LF1| exact LF2]. }
      exists pq, A. split; [rewrite <- ZLl; reflexivity|]. split; [reflexivity|].
      split; [rewrite EA, KA, <- ZLl; reflexivity|]. split; [exact BQ4|].
      apply cstr_factsA. lia.
  Qed.
End CsiteAC.
