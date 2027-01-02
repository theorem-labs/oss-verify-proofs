(*                      (              writer;                    /        /       ; TOP PATH: I3's FS_KI -> ASpMachI3's KI_I): D17b/DUAU/Tr2/Zi/ZiKillA2.v =
   11-15 BOTH ROUTE (                         ; the relabel of the DUA r2 text wrote the ASan frame form aieA_frame .. x22, against the placed AU              's `CB 8 jk` form): port_r4 +             + retarget_r5 +             (                  bundle) of the unreplayed Both text                                                                   md5                                  (replay guard:   , 5 patterns). PER-FUNCTION DIS COMPARE AU r2 pin twin vs the 11-15 Both asan-ubsan build (                                    ): inflateEnd EQUAL up to addresses (536 bytes, 134 instructions; the 1 differing instruction reads the .got slot of __asan_shadow_memory_dynamic_address on both), fa_zfree_hook EQUAL; fa_zalloc_hook differs but is not walked here. The stream's zalloc / zfree VALUES: the AU new_stream stores fa_zalloc_hook+0 (new_stream+0x48..+0x5c) and fa_zfree_hook+0 (new_stream+0x74..+0x84), each gated by the fa_ready byte, i.e. AddrAU.f_fa_zalloc_hook / AddrAU.f_fa_zfree_hook. Literal scans (                    against the 11-15 Both AddrA): no complement, no LAYOUT literal. retarget_r5: the 3 client ranges it left as REVIEW (11-15 literals) are written word for word as the placed AU             l.62-64 (ACI_SSP AddrAU.d___stack_chk_guard; ACI_BUFH [AddrAU.d_ofl_lock, addr! (AddrAU.d_stdin__buf + 0x20)); ACI_RSEG [AddrAU.seg0_lo, AddrAU.seg0_hi + 0x1000)), with `Require Import AddrEval` before the ArmStmtA import. Its kill_inf_A states the r2 A form A_killXS.kill_stmtAx srep_defA srep_infA trepA tfpA hpA AI glob_shzA A_hclearA.A_INFLATE_END (ZArmsD.zkillD_inf (amallocD RESV) afreeD z st) pv F i d, word for word the DUA r2 ZiKillA2's (AU paths), for ASpMachI3's KI slot. One proof-only     edit (2.34 s u): the rw_cells_keepA side goal computes its cells size by vm_compute instead of cbn. *)
(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* the both twin of                   (template md5                                 ): Requires and qualified names of ASan-bound texts moved under Both (          's seat B). Numbers of the both image in two Section hypotheses, as the laid                            states them (its l.100-101): ACI_SSP          ->         ; ACI_BUFH          /          ->          /         . ACI_RSEG is the template's (the same there, l.102). *)
(* reloc14 ada8b2ecb76eda87afa556c581a894a3 *)
(* pc-inflate (ASan inflate, inflateEnd's kill, THE TOP,           ): KILL_INF on ASan, the twin of
   DU/Zi/ZiKillU.kill_inf_U, in             's form for deflateEnd (DUA/Zd/ZdKillA5 / ZdKillA6, whose generic kit I
   reuse: ZdKillA1's D-state facts, ZdKillA2.lrx_frame_fineA, ZdKillA3.kill_keepsA, ZdKillA4.presF_killA /
   kill_stmtA47, ZdKillCloseA.minvc_close_killA): inflateEnd entered from dsl_hclear's tail jump, at the concrete
   ZiRepA.srep_infA and any srep_defA / trepA / tfpA with their laws (rep_lawsA), in the x form (A_killXS.kill_stmtAx).
   The chain: MemInvKcA opened at slot i's stream (ZiKillA1.ki_entryA) -> the walk (ZiEndA3.iend_walkA_ok, layer 1) ->
   the D-state after the frees (LU_KILL_A at the entry memory, the fine frame to the exit memory) -> the invariant after
   the call (minvc_close_killA) -> the kill post's keeps. kill_inf_A47 is stated at ZdKillA4.kill_stmtA47, which is
   ArmStmtA r18's text (H39), so kill_inf_A is one `exact`. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2 ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRepA ArmSpecA ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_sitesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpKitTD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_killXS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iendStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import ZiEndA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import ZiEndA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import ZiKillA1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdKillCloseA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdKillA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdKillA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdKillA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdKillA4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (*            addr! of ACI_BUFH *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
Local Notation wz z := (Z_to_bv 64 z).

Section KillTop.
  Context {rc : runConstT}.
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable RESV : list (Z * Z).
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation srep_infA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA.

  (** the representation laws (the composition's rep_lawsA) and A_sitesA's heap-interface laws, as there *)
  Hypothesis RL : rep_lawsA srep_defA srep_infA trepA tfpA.
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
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
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrAU.seg0_lo /\ (AddrAU.seg0_hi + 0x1000) <= snd iv.

  #[local] Abbreviation LIBAt := (A_killXS.librepAtA srep_defA srep_infA trepA tfpA).

  Definition kill_stmtAx47i (entry : Z) (act : DS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M PStateA (unit * DS)) (pv : Z) (F : actxA) (i : N) (d : DS)
      : Prop :=
    forall LA HA, kill_stmtA47 (LIBAt LA HA) hpA AI glob_shzA entry act pv F i d.

  Theorem kill_inf_A47 : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
    kill_stmtAx47i A_hclearA.A_INFLATE_END (ZArmsD.zkillD_inf (amallocD RESV) afreeD z st) pv F i d.
  Proof.
    intros F d i z st pv SLOT LA0 HA0. unfold kill_stmtA47.
    intros RNG s ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m c LA LBL
           AOK FP MK DI SPR SP16 Hgp Htp Hra Ha0 Hfc.
    pose proof RL as (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT).
    destruct (minvo_hclrA _ hpA AI glob_shzA F RNG i pv d s m c LA LBL MK) as (errv & MO & (ELA & LX)).
    subst LA0.
    pose proof MO as (V & REL & WFh & CH & SCR & HP & _ & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN).
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof AOK as (A32 & ALO4 & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & U2 & U1 & VR & VIM & VAB & ATR).
    assert (SPV : 0 <= bv_unsigned sp < 2 ^ 64) by (unfold ARM_STACK_A, KILL_STACK_A in *; lia).
    (* ---- slot i ---- *)
    pose proof LX as LX0.
    destruct LX0 as (STc & (TR & SL) & LBr & PM & AP & HL & H16 & P16 & DW & ZI & BT).
    rewrite nthN_nth in SLOT.
    assert (Hni : (N.to_nat i < 16)%nat).
    { destruct (Nat.lt_ge_cases (N.to_nat i) 16) as [L|G]; [exact L|]. rewrite nth_overflow in SLOT by lia. discriminate SLOT. }
    rewrite length_set_nthN in P16.
    assert (PSI : nth (N.to_nat i) (set_nthN i (pws c) pv) 0 = pv)
      by (rewrite set_nthN_set_nth; apply nth_set_nth_same; lia).
    pose proof (SL (N.to_nat i) Hni) as SRi. rewrite PSI in SRi. destruct SRi as (_ & HPV & SRm). rewrite SLOT in SRm.
    destruct SRm as [IAR SRI].
    destruct (ki_entryA m (d_blocks d) LBL HA0 pv z st SRI) as (kS & W & BS & SSZ & WIN & ZS & CS0 & CW & MR & CHK & PV8).
    destruct IAR as (bz & INZp & EPV & SZB).
    pose proof (pay_LA LA bz INZp) as INZ.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP
                  (In_LBa_l F LA LBL bz ltac:(apply in_or_app; right; apply in_or_app; left; exact INZ))) as (BZ0 & _ & BZT).
    cbn in BZ0, BZT. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BZ0.
    (* ---- the ids freed: slot i's, distinct ---- *)
    assert (NDB : List.NoDup (map fst (d_blocks d))) by exact (proj2 (di_ids _ DI)).
    assert (NDS : List.NoDup (flat_map (fun e => obj_blksA (h_p e)) (d_h d)))
      by (change (List.NoDup (slots_blksA (d_h d))); eapply Permutation_NoDup; [exact PM| exact NDB]).
    pose proof (nodup_flat_map_nthA (fun e => obj_blksA (h_p e)) (d_h d) (N.to_nat i) h_empty ltac:(lia) NDS) as NDi.
    cbv beta in NDi. rewrite SLOT in NDi. cbv beta iota delta [obj_blksA inf_blksA] in NDi.
    assert (PERM : Permutation (ie_freesA st) (obj_blksA (h_p (nth (N.to_nat i) (d_h d) h_empty)))).
    { rewrite SLOT. cbv beta iota delta [obj_blksA inf_blksA ie_freesA].
      change (is_self_blk st :: oblkA (is_window_blk st)) with ([is_self_blk st] ++ oblkA (is_window_blk st)).
      apply Permutation_app_comm. }
    assert (NDF : List.NoDup (ie_freesA st)).
    { eapply Permutation_NoDup; [apply Permutation_sym; exact PERM|]. rewrite SLOT. cbv beta iota delta [obj_blksA inf_blksA].
      exact NDi. }
    (* ---- the walk's premises ---- *)
    assert (HA1 : AHEAPa (ac_L F) RNG (psa_m s) (map to_ablock ((ac_lb F ++ LA) ++ LBL) ++ ac_fk F) m)
      by (rewrite <- app_assoc; exact HP).
    assert (LR1 : lbl_relA (d_blocks (hclr i d)) LBL) by (rewrite d_blocks_hclrA; exact LBr).
    assert (NDB1 : List.NoDup (map fst (d_blocks (hclr i d)))) by (rewrite d_blocks_hclrA; exact NDB).
    assert (ST1 : stk psegs m (ac_lo F) (bv_unsigned sp))
      by exact (proj1 (stk_split psegs m (ac_lo F) (bv_unsigned sp) (ac_sp F) STK ltac:(unfold ARM_STACK_A, KILL_STACK_A in *; lia))).
    assert (LOS1 : ac_lo F + 64 + 8192 <= bv_unsigned sp)   (* + AFREE_STACK *)
      by (unfold ARM_STACK_A, KILL_STACK_A in *; lia).
    assert (STOP1 : bv_unsigned sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F)) by lia.
    assert (TW : In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; A_IE_RA_W]
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U (ac_L F))).
    { apply atraces_inA; [exact ATR| unfold ATRACES_A, A_IE_RA_W; repeat (first [left; reflexivity| right])]. }
    assert (TS : In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; A_IE_RA_S]
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U (ac_L F))).
    { apply atraces_inA; [exact ATR| unfold ATRACES_A, A_IE_RA_S; repeat (first [left; reflexivity| right])]. }
    assert (BS1 : bmapA (d_blocks (hclr i d)) LBL (is_self_blk st) = Some kS) by (rewrite d_blocks_hclrA; exact BS).
    assert (WIN1 : match is_window_blk st with
                   | Some iW => exists kW, bmapA (d_blocks (hclr i d)) LBL iW = Some kW /\ W = ab3_addr kW + 32
                                           /\ iW <> is_self_blk st
                   | None => W = 0
                   end).
    { unfold ie_freesA in NDF. destruct (is_window_blk st) as [iW|]; [| exact WIN].
      destruct WIN as (kW & BW & EWa). exists kW. rewrite d_blocks_hclrA. split; [exact BW|]. split; [exact EWa|].
      cbn [oblkA app] in NDF. apply NoDup_cons_iff in NDF as [NI _]. intros E. apply NI. left. symmetry. exact E. }
    assert (INZ1 : In bz (ac_lb F ++ LA)) by (apply in_or_app; right; exact INZ).
    assert (Z1 : ab3_addr bz <= pv) by lia.
    assert (Z2 : pv + 112 <= ab3_addr bz + ab3_size bz) by lia.
    pose proof (iend_walkA_ok AI RESV (ac_L F) RNG (hclr i d) s (ac_lb F ++ LA) LBL (ac_fk F) m
                  ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
                  (bv_unsigned sp) (ac_lo F) st z pv 0 (is_mode st) W bz kS
                  HA1 LR1 NDB1 MI ST1 RT ALO4 LOS1 SP16 STOP1 (proj1 FP) (proj1 (proj2 (proj2 FP))) TW TS
                  INZ1 Z1 Z2 PV8 ltac:(lia) BS1 SSZ WIN1 ZS CS0 CW MR CHK) as WK.
    rewrite Z_to_bv_bv_unsigned in WK. subst tp a0.
    (* ---- the model: zliftD's inflateEnd, then ret tt ---- *)
    unfold ZArmsD.zkillD_inf.
    eapply A_hookF.implMDA_bindD; [exact WK|].
    intros zr d5 sT5 RNG5 ms5 PW. cbv beta in PW.
    apply A_zallocA.implMDA_retD. apply ExecF.evtF_done.
    destruct PW as (LE & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
                    & EMS & EZR & ED5 & HA' & SOE & MI' & ST' & RT' & ZS' & KP).
    cbn [snd] in ED5. subst ms5.
    rewrite d_blocks_hclrA in HA', KP.
    assert (HP' : AHEAPa (ac_L F) RNG5 (psa_m sT5) (LBa F LA (lremsA (ie_freesA st) (d_blocks d) LBL)) m')
      by (unfold LBa; rewrite <- app_assoc in HA'; exact HA').
    assert (ZP : forall a, 0 <= a < 2^64 ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI
                   (LBa F LA (lremsA (ie_freesA st) (d_blocks d) LBL)) (bv_unsigned sp) a ->
                 ~ (pv + 56 <= a < pv + 64) ->
                 m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)).
    { intros a Ha HC NX. apply KP; [exact Ha| unfold LBa in HC; rewrite <- app_assoc; exact HC| exact NX]. }
    assert (INCL : incl (lremsA (ie_freesA st) (d_blocks d) LBL) LBL).
    { intros x Hx. revert Hx. generalize (d_blocks d) LBL x. generalize (ie_freesA st) as FF.
      induction FF as [|b F' IH]; intros bl L y Hy; cbn [lremsA] in Hy; [exact Hy|].
      exact (ZdEndA4.lremA_incl b bl L y (IH _ _ _ Hy)). }
    (* ---- the representation after the kill ---- *)
    pose proof (LibRepAP.LU_KILL_A_ok srep_defA srep_infA trepA tfpA RL m d (set_nthN i (pws c) pv) LA LBL HA0 (N.to_nat i)
                  (ie_freesA st) LX Hni NDB PERM) as LK.
    assert (EPWS : set_nth (N.to_nat i) (set_nthN i (pws c) pv) 0 = pws c)
      by exact (pws_slot0A hpA (ac_pay F) (ac_cfg F) d c i pv REL ltac:(intros w Hw; exact Hw) ltac:(lia)).
    rewrite EPWS in LK.
    pose proof (kill_keepsA srep_defA srep_infA trepA tfpA AI TFP ACI_DSLC F RNG RNG5 (psa_m s) (psa_m sT5) m m' LA LBL
                  (lremsA (ie_freesA st) (d_blocks d) LBL) (bv_unsigned sp) d (set_nthN i (pws c) pv) HA0
                  (N.to_nat i) (ie_freesA st) pv bz (fun a => pv + 56 <= a < pv + 64)
                  HP HP' INCL ZP ltac:(intros a Xa; cbv beta in Xa; lia) INZ EPV Z2 LX Hni ltac:(rewrite SLOT; reflexivity) PSI)
      as KEEPS.
    rewrite EPWS in KEEPS.
    pose proof (lrx_frame_fineA srep_defA srep_infA trepA tfpA SDF SIF TRF m m' _ (pws c) LA _ HA0 LK KEEPS) as LK'.
    rewrite N2Nat.id in LK'.
    assert (ED5' : d5 = sd_blocks (hclr i d) (bremsA (ie_freesA st) (d_blocks d)))
      by (rewrite ED5, d_blocks_hclrA; reflexivity).
    assert (AEFd : aef_cells psegs PAEF_BLOCK PAEF_EXT m (sd_blocks (hclr i d) (bremsA (ie_freesA st) (d_blocks d))))
      by (destruct d; exact AEF).
    (* ---- the kill post ---- *)
    split; [exact LE|].
    exists t0', t1', t2', (wz Z_OK), a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR, fc, m'.
    split; [reflexivity|]. split; [exact Hfc|].
    split.
    { (* MemInvAc: the close for a call that drops library blocks *)
      exists LA, (lremsA (ie_freesA st) (d_blocks d) LBL), errv. cbn [snd].
      eapply (minvc_close_killA (fun _ _ _ _ _ => True) hpA AI glob_shzA GS_ACI ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC
                ACI_AUXV ACI_FILE ACI_BUF ACI_SSP ACI_BUFH ACI_RSEG (LIBAt LA HA0) F RNG RNG5 (hclr i d) d5 s sT5 m m' c
                LA LBL (lremsA (ie_freesA st) (d_blocks d) LBL) errv (bv_unsigned sp)
                (fun a => pv + 56 <= a < pv + 64));
        [exact AOK| exact MO| lia| lia| exact LE| exact ZP| | exact HP'| exact SOE| | exact MI'| exact RT'| exact ST'
        | | | | | | | ].
      - intros a Xa. cbv beta in Xa. left. exists bz.
        split; [exact (LibRepAP.pay_arenaA_sub LA bz INZp)| unfold ab3_addr, ab3_size in *; lia].
      - (*            client image data, kept *)
        rewrite ED5'. destruct ACI_DSLC as (iv & IN & Lv & Hv).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI.
        assert (KA : forall x, 0 <= x < 2 ^ 64 -> A_DSLC_LO <= x < A_DSLC_HI -> m' (Mem.wa x) = m (Mem.wa x)).
        { intros x Hx0 Hx. apply (ZP x Hx0); [right; left; exists iv; split; [exact IN| lia]|].
          unfold A_DSLC_LO, A_DSLC_HI, ab3_addr in *. lia. }
        destruct AEFd as (AE1 & AE2 & AE3 & (rest & RL' & AE4)).
        unfold PAEF_BLOCK, PAEF_EXT in *.
        split; [eapply LibRepAP.rw_cells_keepA; [exact AE1|]; intros x Hx0 Hx; apply (KA x Hx0); cbn in Hx; unfold A_DSLC_LO, A_DSLC_HI; lia|].
        split; [eapply LibRepAP.rw_cells_keepA; [exact AE2|]; intros x Hx0 Hx; apply (KA x Hx0); cbn in Hx; unfold A_DSLC_LO, A_DSLC_HI; lia|].
        split; [eapply LibRepAP.rw_cells_keepA; [exact AE3|]; intros x Hx0 Hx; apply (KA x Hx0); cbn in Hx; unfold A_DSLC_LO, A_DSLC_HI; lia|].
        exists rest. split; [exact RL'|].
        eapply LibRepAP.rw_cells_keepA; [exact AE4|]. intros x Hx0 Hx. apply (KA x Hx0).
        (*           (   , proof only): the cells size by vm_compute, not cbn (2.34 s) *)
        match type of Hx with context [Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size ?cs)] =>
          let s := eval vm_compute in (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs)) in
          change (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs)) with s in Hx end. unfold A_DSLC_LO, A_DSLC_HI. lia.
      - rewrite ED5'. apply vm_rel_sd_blocksA. exact REL.
      - rewrite ED5'. apply vm_wf_sd_blocksA. exact WFh.
      - rewrite ED5'. destruct d; reflexivity.
      - rewrite ED5'. destruct d; reflexivity.
      - rewrite ED5'. destruct d; reflexivity.
      - rewrite ED5'. destruct d; reflexivity.
      - split; [reflexivity|]. rewrite ED5'. exact LK'. }
    split.
    { exact (presF_killA AI F RNG RNG5 (psa_m s) (psa_m sT5) LA LBL (lremsA (ie_freesA st) (d_blocks d) LBL)
               (bv_unsigned sp) m m' (fun a => pv + 56 <= a < pv + 64)
               AOK HP HP' ltac:(lia) ltac:(lia) ZP
               ltac:(intros a Xa; cbv beta in Xa; exists bz; split; [exact INZ| unfold ab3_addr, ab3_size in *; lia])). }
    split.
    { intros a (b & Hb & Hr) NX.
      assert (INb : In (to_ablock b) (LBa F LA (lremsA (ie_freesA st) (d_blocks d) LBL)))
        by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP' INb) as (B0 & _ & BT').
      cbn in B0, BT'. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0.
      apply (ZP a); [unfold ab3_addr, ab3_size in Hr; lia| right; right; left; exists (to_ablock b); split; [exact INb| destruct b as [[??]?]; exact Hr]|].
      intros Xa. apply NX. lia. }
    split.
    { intros a Ha. apply (ZP a); [lia| left; lia|]. intros Xa. unfold ab3_addr, ab3_size in *. lia. }
    split; [rewrite ED5; exact (dinv_killA d i (ie_freesA st) DI)|].
    split; [rewrite ED5; apply kill_frameA|].
    intros a Ha (b & Hb & Hr) W0.
    assert (INb : In (to_ablock b) (LBa F LA (lremsA (ie_freesA st) (d_blocks d) LBL)))
      by (apply In_LBa_l; rewrite app_assoc; apply in_or_app; left; exact Hb).
    destruct (Z_lt_le_dec a (pv + 56)) as [L1|L1]; [| destruct (Z_lt_le_dec a (pv + 64)) as [L2|L2]].
    - apply (proj2 (ZP a Ha ltac:(right; right; left; exists (to_ablock b); split; [exact INb| destruct b as [[??]?]; exact Hr]) ltac:(lia)) W0).
    - destruct ZS' as [_ (W1 & W2 & Wx)].
      replace a with (pv + 56 + (a - (pv + 56))) by ring. apply Wx. cbn [cells_size csize Nat.add]. lia.
    - apply (proj2 (ZP a Ha ltac:(right; right; left; exists (to_ablock b); split; [exact INb| destruct b as [[??]?]; exact Hr]) ltac:(lia)) W0).
  Qed.

  (** KILL_INF in A_killXS's x form at ArmStmtA r18 (H39), whose kill_stmtA is kill_stmtA47's text *)
  Theorem kill_inf_A : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
    A_killXS.kill_stmtAx srep_defA srep_infA trepA tfpA hpA AI glob_shzA A_hclearA.A_INFLATE_END
      (ZArmsD.zkillD_inf (amallocD RESV) afreeD z st) pv F i d.
  Proof. intros F d i z st pv SLOT. exact (kill_inf_A47 F d i z st pv SLOT). Qed.
End KillTop.
