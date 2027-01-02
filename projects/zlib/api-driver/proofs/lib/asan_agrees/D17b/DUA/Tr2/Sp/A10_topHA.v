(*              r2 EDITION (          ; row A_A10 helper; owner               ;           's split       ):           's
   e12 relabel base         , over the r2 walk (front Sp/A10_segA          = W1 A10_segA1          + W2 A10_segA2         ).
   CHANGED STATEMENT (r2 register roles; V in s10, stream in s3, as W2 states them):
   - hset10o_closeA, OLD (e12, 11-15 roles): the state at A10_LOOP and at A10_T had the stream pv in s2 (mkR position 18)
     and V in s11 (position 27); the continuation quantified a0 / a3 / a5 (y10 y13 y15); binders x19 and x26.
     NEW (r2): pv in s3 (position 19) and V in s10 (position 26), as A10_segA2.hset_loop10o / a10o_found; the
     continuation quantifies a3 / a4 / a5 (y13 y14 y15) and carries a0 = x10; binders x18 and x27. Nothing else changes.
   The comments below are the e12 text's. *)
(*        (G2 piece 4): ARM 10 [def_push] OF THE ORIGINAL ASan IMAGE, THE TOP's INLINED dsl_hset (the slot of s gets
   n | DEF_USED) after deflate's re-file, with the opened invariant closed at the new n. SPECULATIVE AND UNREAD.
   THIS IS THE PATCHED                                (      ; the mover's twin                               )
   WITH FOUR THINGS CHANGED AND NOTHING ELSE: (1) the walks are the original's: A10_segA.hset_loop10o and
   A10_segA.a10o_found (sp = s1; their register file; no shadow premise: FVS is gone from the statement);
   (2) A8_segA.hset_findA is       's ASegKitA.hset_findA; (3) A8_tailA.lr_frame_full is       's
   A_libfullA.lr_frame_full; (4) the context's opening is the contract r3's actx_siteA (sixteen conjuncts).
   The lines between are the twin's, spliced by line range. No admitted proof, no axiom, no parameter. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA ZtRepA ZtLawsA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZArmsDef2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA ArmKit25A ArmFrameA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA A_hsiteA A_refileS A_hputLA ArmReadA ArmKitM2A A_libfullA ASegKitA A10_segA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation FKBa c F' := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake c) F'
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c)).

(** the scan finds no slot only if no slot from [t] holds (K_DEF, pv) (A4_hsetA.hset_find4A_none at A8_segA's scan) *)
Lemma hset_find10_none : forall hs c t pv i n, ASegKitA.hset_findA hs t c pv = None -> 0 <= t -> t <= i < t + Z.of_nat c ->
  nth_error hs (Z.to_nat i) = Some (3, pv, n) -> False.
Proof.
  intros hs c. induction c as [|c IH]; intros t pv i n H T0 R E; [lia|].
  cbn [ASegKitA.hset_findA] in H.
  destruct (Z.eq_dec i t) as [->|NE].
  - rewrite E in H. rewrite !Z.eqb_refl in H. cbn in H. discriminate H.
  - destruct (nth_error hs (Z.to_nat t)) as [[[k p] n']|] eqn:Et.
    + destruct ((k =? 3) && (p =? pv))%bool; [discriminate H|].
      exact (IH (t + 1) pv i n H ltac:(lia) ltac:(lia) E).
    + apply nth_error_None in Et. assert (Hi : nth_error hs (Z.to_nat i) <> None) by congruence.
      apply nth_error_Some in Hi. lia.
Qed.

Lemma ZN_nat10h : forall n, Z.to_nat (Z.of_N n) = N.to_nat n.
Proof. intros n. rewrite <- Z_N_nat, N2Z.id. reflexivity. Qed.

(** re-filing a slot twice is re-filing it once with the second entry *)
Lemma refile_dA_twice10 : forall (d : DS) slot z ds n z' ds' n',
  A_refileS.refile_dA (A_refileS.refile_dA d slot z ds n) slot z' ds' n' = A_refileS.refile_dA d slot z' ds' n'.
Proof.
  intros d slot z ds n z' ds' n'. unfold A_refileS.refile_dA. rewrite A_hsiteA.d_h_sd_hA, A_hsiteA.set_nthN_twiceA.
  destruct d; reflexivity.
Qed.


Section Hset10A.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation LIBX := (LibRepA.librepAx ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation hp := LibRepA.hpA.
  #[local] Abbreviation LR_FRAMEc := A_libfullA.lr_frame_full.
  (** the image ranges the close reads (A4A's) *)
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  (** the inlined dsl_hset from its scan at t = 0 (A10_LOOP, the end of a10o_s6) to the tail A10_T, the split
      invariant closed at n | DEF_USED *)
  Lemma hset10o_closeA : forall (F : actxA) (FR : bvmap 5 word) (fc : bv 32) (S1 : Z) (RNG : footprint) (d : DS)
      (s : PStateA) (m : mem) (c : vmc) (LA LBL : list ablk3) (errv : word) (HA : Z -> option Z) (slot : N) (z : zstrm)
      (ds : deflate_state) (hn pv : Z) (Q : machine_state -> Prop)
      (x1 x3 x4 x5 x6 x7 x8 x10 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    actx_siteA F ->
    MemInvAo (fun m0 (_ : DS) ps0 LA0 LBL0 => LIB m0 (A_refileS.refile_dA d slot z ds (Z.lor hn 256)) ps0 LA0 LBL0)
      hp AI glob_shzA F RNG d s m c LA LBL errv ->
    LIBX m (A_refileS.refile_dA d slot z ds (Z.lor hn 256)) (pws c) LA LBL HA ->
    dinv d -> 0 < zlength (d_prog d) ->
    V_A F + VSIZE <= ac_lo F ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (V_A F) VSIZE ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    nthN slot (pws c) 0 = pv -> 0 <= hn < 2^64 -> 0 <= pv < 2^64 ->
    (forall (m' : mem) (c' : vmc),
       MemInvAc LIB hp AI glob_shzA F RNG (A_refileS.refile_dA d slot z ds (Z.lor hn 256)) s m' c' ->
       dinv (A_refileS.refile_dA d slot z ds (Z.lor hn 256)) -> pws c' = pws c ->
       munch [(V_A F + 24 * Z.of_N slot + 208, V_A F + 24 * Z.of_N slot + 216)] m m' -> wmono psegs m m' ->
       mem_inv psegs m' -> presFA AI F (winVA F) m m' ->
       forall y13 y14 y15 : word,
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF psegs RNG Q
         (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz (Z.lor hn 256)) (wz (V_A F + 24 * Z.of_N slot + 208)) y13
                  y14 y15 x16 x17
                  x18 (wz pv) x20 x21 x22 x23 x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
             FR (wz A10_segA.A10_T) fc None m' (seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF psegs RNG Q
      (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz (Z.lor hn 256)) (wz (V_A F + 24 * 0 + 208)) (wz (16 - 0))
               x14 x15 x16 x17
               x18 (wz pv) x20 x21 x22 x23 x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz A10_segA.A10_LOOP) fc None m (seg_rom psegs)).
  Proof.
    intros F FR fc S1 RNG d s m c LA LBL errv HA slot z ds hn pv Q x1 x3 x4 x5 x6 x7 x8 x10 x14 x15 x16 x17 x18 x20 x21
           x22 x23 x24 x25 x27 x28 x29 x30 x31 AOK MOn LXn DI PLP VLO FV SLT NTH PWSL HNR PVR K.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    destruct VFK as (cf & INF & VSZ).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof MOn as (V & REL & WF & CH & SCR & HP & _ & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RT & SZS & SW & SZV & GS & VH & PEN).
    fold (LBa F LA LBL) in HP.
    set (LIBn := fun m0 (_ : DS) ps0 LA0 LBL0 => LIB m0 (A_refileS.refile_dA d slot z ds (Z.lor hn 256)) ps0 LA0 LBL0).
    assert (MC : MemInvAc LIBn hp AI glob_shzA F RNG d s m c)
      by (apply (proj2 (MemInvAc_iff LIBn hp AI glob_shzA F RNG d s m c)); exists LA, LBL, errv; exact MOn).
    destruct (ArmReadA.rd_pre_ofA LIBn hp AI glob_shzA F RNG d s m c AOK MC PLP) as (WFC & _ & _ & _ & SZV' & _).
    assert (VA8 : V_A F mod 8 = 0) by (unfold V_A, A_V_OFF; clear - FR32; Z.div_mod_to_equations; lia).
    assert (NR' : 0 <= Z.lor hn 256 < 2^64) by exact (ZArmsDef2.lor_DEF_USED_u64 hn HNR).
    pose proof LXn as (_ & (_ & SLOTS) & _ & _ & _ & _ & HL & _ & SWA & _).
    pose proof (vw_h_len _ (di_wf _ DI)) as HLd.
    assert (NTHn : nthN slot (d_h (A_refileS.refile_dA d slot z ds (Z.lor hn 256))) h_empty
                   = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := Z.lor hn 256 |}).
    { unfold A_refileS.refile_dA. rewrite A_hsiteA.d_h_sd_hA. apply A_hsiteA.nthN_set_nthN_sameA. rewrite HLd. lia. }
    (* ---- the slot's representation and its VM record (K_DEF, pv, hn) ---- *)
    pose proof (SLOTS (N.to_nat slot) ltac:(lia)) as SR0.
    rewrite <- !nthN_nth in SR0. rewrite NTHn, PWSL in SR0.
    unfold slot_repA in SR0. cbn [h_p h_kind h_n] in SR0.
    destruct SR0 as (_ & HPv & _ & _).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                       & _ & HSR & _ & _).
    assert (LC : length (mv_h c) = 16%nat) by (rewrite <- (hs_rel_length _ _ _ HSR); exact (vw_h_len _ WF)).
    assert (NE : nth_error (mv_h c) (N.to_nat slot) = Some (3, pv, hn)).
    { assert (HR0 : h_rel hp (nth (N.to_nat slot) (d_h d) h_empty) (nth (N.to_nat slot) (mv_h c) hzero))
        by (apply hs_rel_nth; [exact HSR| lia]).
      rewrite <- nthN_nth, NTH in HR0.
      destruct (nth (N.to_nat slot) (mv_h c) hzero) as [[k p] n] eqn:EC.
      assert (EC' : nth_error (mv_h c) (N.to_nat slot) = Some (k, p, n))
        by (rewrite (nth_error_nth' _ hzero) by lia; rewrite EC; reflexivity).
      cbn in HR0. destruct HR0 as (Ek & _ & _ & En).
      assert (EN : nth_error (pws c) (N.to_nat slot) = Some p) by (unfold pws; rewrite nth_error_map, EC'; reflexivity).
      assert (EP : p = pv) by (rewrite <- PWSL, nthN_nth; symmetry; apply nth_error_nth; exact EN).
      rewrite EC'. subst p n k. reflexivity. }
    (* ---- the scan ---- *)
    assert (V0 : 0 <= V_A F).
    { pose proof (FKA _ INF) as FKk.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKk.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKk.
      unfold V_A, A_V_OFF. lia. }
    assert (VH47 : V_A F + 648 <= 2 ^ 47) by (unfold VSIZE, ARM_STACK_A in *; lia).
    eapply (A10_segA.hset_loop10o FR fc S1 (V_A F) 16 Q RNG 0 pv (Z.lor hn 256) c m);
      [ exact V | exact WFC | exact V0 | exact VH47 | exact FV | lia | reflexivity | lia | exact PVR | | ].
    { intros HN. exfalso.
      exact (hset_find10_none _ 16 0 pv (Z.of_N slot) hn HN ltac:(lia) ltac:(lia) ltac:(rewrite ZN_nat10h; exact NE)). }
    intros slot' y14 y15 HS.
    destruct (ASegKitA.hset_findA_some _ _ _ _ _ HS) as (S0 & S16 & n' & NE').
    assert (ES : slot' = Z.of_N slot).
    { destruct (Z.eq_dec slot' (Z.of_N slot)) as [E0|NEQ]; [exact E0| exfalso].
      pose proof (A_hsiteA.hs_rel_nth_errorA hp _ _ _ _ _ _ HSR NE') as (EK' & HP' & _ & _).
      assert (EJ : nth (Z.to_nat slot') (d_h (A_refileS.refile_dA d slot z ds (Z.lor hn 256))) h_empty
                   = nth (Z.to_nat slot') (d_h d) h_empty).
      { unfold A_refileS.refile_dA. rewrite A_hsiteA.d_h_sd_hA.
        replace (Z.to_nat slot') with (N.to_nat (Z.to_N slot')) by lia. rewrite <- !nthN_nth.
        apply A_hsiteA.nthN_set_nthN_otherA. lia. }
      apply (SWA (Z.to_nat slot') (N.to_nat slot) ltac:(lia) ltac:(lia) ltac:(lia)).
      - intros E0. pose proof (SLOTS (Z.to_nat slot') ltac:(lia)) as SRj. unfold slot_repA in SRj.
        destruct SRj as (KJ & _). rewrite E0 in KJ. cbn [kind_ofA] in KJ. rewrite EJ in KJ.
        lia.
      - rewrite <- nthN_nth, NTHn. discriminate.
      - assert (E1 : nth_error (pws c) (Z.to_nat slot') = Some pv) by (unfold pws; rewrite nth_error_map, NE'; reflexivity).
        assert (E2 : nth_error (pws c) (N.to_nat slot) = Some pv) by (unfold pws; rewrite nth_error_map, NE; reflexivity).
        rewrite (nth_error_nth _ _ _ E1), (nth_error_nth _ _ _ E2).
        reflexivity. }
    subst slot'.
    (* ---- the slot found: its n := n | DEF_USED ---- *)
    eapply (A10_segA.a10o_found FR fc S1 (V_A F) Q RNG m (Z.of_N slot) pv hn (Z.lor hn 256) c);
      [ exact V | exact WFC | exact V0 | exact VH47 | exact MI | exact FV | lia
      | rewrite ZN_nat10h; exact NE | exact NR' | ].
    intros m' MU WM MI' V'.
    rewrite ZN_nat10h in V'.
    set (c' := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_h c (set_nth (N.to_nat slot) (mv_h c) (3, pv, Z.lor hn 256))) in *.
    set (d' := A_refileS.refile_dA d slot z ds (Z.lor hn 256)) in *.
    set (W := [(V_A F + 24 * Z.of_N slot + 208, V_A F + 24 * Z.of_N slot + 216)]) in MU.
    assert (WA : warmA F W []).
    { subst W. apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|]. apply warmA_nil. }
    assert (DW : forall A0 n0, A0 + n0 <= V_A F + 24 * Z.of_N slot + 208 \/ V_A F + 24 * Z.of_N slot + 216 <= A0 ->
                               disjoint_from W A0 n0)
      by (intros A0 n0 H; subst W; cbn [disjoint_from]; split; [lia| exact I]).
    assert (VBLK : forall b, In b (ac_lb F ++ LA ++ LBL) ->
                     ab3_addr b + ab3_size b <= V_A F \/ V_A F + A_V_SIZE <= ab3_addr b).
    { intros b Hb.
      assert (IB : In (to_ablock b) (LBa F LA LBL)) by (apply In_LBa_l; exact Hb).
      assert (IV : In (FKBa cf (ac_fr F)) (LBa F LA LBL)) by (apply In_LBa_fk; exact INF).
      assert (NEb : to_ablock b <> FKBa cf (ac_fr F)) by (destruct b as [[p0 A0] k0]; discriminate).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IB IV NEb)
        as D.
      destruct b as [[p0 A0] k0].
      cbn [to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size]
        in D.
      unfold ab3_addr, ab3_size, V_A in *. cbn [fst snd] in *. unfold A_V_OFF, A_V_SIZE in *. clear - D VSZ. lia. }
    assert (STK' : stk psegs m' (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact STK| exact MU| exact WM|]. apply DW. right. clear - VLO ALS SLT.
      unfold VSIZE, ARM_STACK_A in *. lia. }
    assert (SO' : stdout_file m' (psa_so s)).
    { eapply (A_hsiteA.stdout_file_munchA W m m'); [exact SO| exact MU| exact WM| |]; apply DW; left;
        clear - VIM; lia. }
    assert (SZ' : stk_shz0 psegs m' (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0, shz0, u8ro in SZS |- *.
      eapply bytes_at_transport; [exact SZS| exact MU|].
      rewrite repeat_length, nshz_val by (unfold ARM_STACK_A in *; lia).
      apply DW. rewrite shadow_of_div. unfold amem_rng, SHB, HIGHMEM_LO, ARM_STACK_A, A_V_SIZE, VSIZE in *.
      clear - AL AH ALO ALS AAB AB47 RV VIM SLT VLO. Z.div_mod_to_equations. lia. }
    assert (SCR' : scratch_okA m' d' LA).
    { eapply (A_hsiteA.scratch_okA_munchA W m m' _ d' LA); [exact SCR| reflexivity| exact MU| exact WM| | | | |].
      1-4: apply DW; left; clear - VIM; lia.
      intros bq Hbq. pose proof (VBLK bq ltac:(apply in_or_app; right; apply in_or_app; left; exact Hbq)) as VB.
      apply DW. unfold A_V_SIZE in VB. clear - VB SLT. lia. }
    assert (DI' : dinv d').
    { subst d'. unfold A_refileS.refile_dA.
      apply ArmKitM2A.hstore_dinv; [exact DI| reflexivity| unfold K_DEF; lia| exact NR']. }
    assert (REL' : vm_rel hp (ac_pay F) (ac_cfg F) d' c').
    { pose proof REL as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18
                         & r19 & r20 & r21 & r22 & r23 & r24 & r25 & r26 & HSR' & r28 & r29).
      subst d' c'. unfold A_refileS.refile_dA. unfold vm_rel. cbn -[zlength set_nthN set_nth].
      repeat (split; [assumption|]). split; [| split; assumption].
      rewrite set_nthN_set_nth.
      apply A_hsiteA.hs_rel_putA; [exact HSR'| first [rewrite LC; lia| rewrite <- (hs_rel_length _ _ _ HSR'); lia]|].
      cbn. split; [reflexivity|]. split; [exact HPv|]. split; [lia| reflexivity]. }
    assert (PWS' : pws c' = pws c).
    { subst c'. rewrite A_hsiteA.pws_set_hA, A_hsiteA.map_set_nthA. cbn [fst snd].
      apply A_hsiteA.set_nth_nth_errorA. rewrite nth_error_map, NE. reflexivity. }
    assert (MC' : MemInvAc LIB hp AI glob_shzA F RNG d' s m' c').
    { apply (A_hputLA.minv_closeG hp AI glob_shzA GS_ACI ACI_FILE ACI_BUF _ LIB LR_FRAMEc
               F RNG _ d' s m m' W c c' LA LBL errv MOn AOK MU WM WA MI' STK' SO' SZ' SCR' V' REL' (di_wf _ DI'));
        [ exists HA; rewrite PWS'; exact LXn | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
        | reflexivity ]. }
    pose proof (A_minvA.presF_armA AI F RNG s LA LBL m m' W [] HP AOK MU WM WA (fun iv H => match H with end)) as PR.
    exact (K m' c' MC' DI' PWS' MU WM MI' PR (wz (16 - Z.of_N slot)) y14 y15).
  Qed.
End Hset10A.
