(*                         (                        ,                        REFILE_H, the AU PROOF of
   A_refileIS.refile_infHA_stmt (        ), a hypothesis of          's igethdr site proof): D17b/DUAU/Tr2/Sp/A_refileIH.v
   =               of the placed green ASan                              (md5         , 0 replay lines; walk-free: no walk,
   no REVIEW-DIFF line), with the AU canonical spellings of the placed AU A_refileIG / A_refileIF / A_pendGLA (c45d5ad5):
   ACI_BUFH's bound = addr! (AddrAU.d_stdin__buf + 0x20), ACI_RSEG's range = [AddrAU.seg0_lo, AddrAU.seg0_hi + 0x1000).
   Its import A_refileIA is relabelled in the same claim. Same names and statements otherwise. The ASan header
   (           ,              ):           's relabel_a1 + repath_a1 of the 11-15         D17b/DUA/Sp/A_refileIH.v, hand
   rows as              's A_refileOA (475b9511) and A_pendGA. *)
(* reloc14 4349621de68f8e1da0df91e1c3594d41 *)
(*        (ASan refile_inf (H), the proof of        's A_refileIS.refile_infHA_stmt r3;           ,           arm 18):
   RE-FILING A K_INF SLOT at a new header id after inflateGetHeader.        's A_refileIA.refile_infSA ((S)) with two
   changes, as the statement's r2 / r3 notes say:
   - the frame: the call may also write the header's done field [hpd + 72, hpd + 76), with the value it had
     (rw_cells before and after), above the image (r3). There both memories read the same bytes and no segment answers
     a read, so the raw bytes agree (done_sameIH): the frame over the stream's footprint alone follows, and (S)'s
     argument applies word for word;
   - the slot condition at the table is the premise ZOK, in place of (S)'s CAR / header-id derivation
     (A_refileIA.zt_slot_ok_refileIA). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteS A_hsiteA A_sitesA A_pendGA LibRepAP A_refileS A_refileIS A_refileIA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_pendGLA ArmKitM2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

(** a 4-byte cell holding the same word before and after, above the image: its raw bytes agree and stay writable *)
Lemma done_sameIH : forall (m m' : mem) hpd (dn : word) a,
  rw_cells psegs m (hpd + 72) [C4 dn] -> rw_cells psegs m' (hpd + 72) [C4 dn] -> AddrAU.img_hi <= hpd ->
  hpd + 72 <= a -> a < hpd + 76 ->
  m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None).
Proof.
  intros m m' hpd dn a ((WF & (A0 & A1 & B)) & _) ((WF' & (_ & _ & B')) & (_ & _ & W')) HI L1 L2.
  rewrite (Cells.cells_bytes_length _ WF) in A1, B. rewrite (Cells.cells_bytes_length _ WF') in B'.
  cbn [Cells.cells_size Cells.csize] in A1, W'.
  set (i := Z.to_nat (a - (hpd + 72))).
  assert (Hi : (i < Cells.cells_size [C4 dn])%nat) by (cbn [Cells.cells_size Cells.csize]; unfold i; lia).
  assert (Ea : hpd + 72 + Z.of_nat i = a) by (unfold i; lia).
  specialize (B i Hi). specialize (B' i Hi). rewrite Ea in B, B'.
  assert (SR : seg_rom psegs (Mem.wa a) = None).
  { apply ref_seg_rom_none. rewrite Mem.wa_unsigned by lia. right. lia. }
  unfold Mem.mrd in B, B'. rewrite SR in B, B'.
  split.
  - destruct (m (Mem.wa a)) as [b|], (m' (Mem.wa a)) as [b'|]; congruence.
  - intros _. specialize (W' (a - (hpd + 72)) ltac:(lia)). replace (hpd + 72 + (a - (hpd + 72))) with a in W' by lia.
    exact W'.
Qed.

Section RefileIH.
  Context {rc : runConstT}.
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIBX := (librepAx srep_defA srep_infA trepA tfpA).
  Hypothesis TFP : TREP_FP_A trepA tfpA.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Variable hp : option zobj -> Z -> Prop.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation LIB := (librepA srep_defA srep_infA trepA tfpA).
  Hypothesis REPL : rep_lawsA srep_defA srep_infA trepA tfpA.
  Hypothesis HPI : forall z st z' st' pv, hp (Some (ZO_inf z st)) pv -> hp (Some (ZO_inf z' st')) pv.
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrAU.d___stack_chk_guard /\ AddrAU.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrAU.d_ofl_lock /\ (addr! (AddrAU.d_stdin__buf + 0x20)) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrAU.seg0_lo /\ (AddrAU.seg0_hi + 0x1000) <= snd iv.

  Theorem refile_infHA : A_refileIS.refile_infHA_stmt srep_defA srep_infA trepA tfpA hp AI glob_shzA.
  Proof.
    unfold A_refileIS.refile_infHA_stmt.
    intros F RNG d s m m' c LA LBL errv HA slot z z' st st' hn pv sp hpd dn AOK MO LX DI SLT NTH PWS SPL SPS ZPH
           DN1 DN2 HIH HP' AEF' MI' RT' ST' SR' EBLK ZOK.
    (* the frame over the stream's footprint alone: the done field is written with its old value, above the image *)
    assert (ZP : forall a, 0 <= a < 2^64 ->
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a ->
                   ~ A_refileIS.strm_XIA (bmapA (d_blocks d) LBL) pv st a ->
                   m' (Mem.wa a) = m (Mem.wa a)
                   /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)).
    { intros a Ha CL NX.
      destruct (Z_le_dec (hpd + 72) a) as [L1|L1]; [destruct (Z_lt_dec a (hpd + 76)) as [L2|L2]|].
      - exact (done_sameIH m m' hpd dn a DN1 DN2 HIH L1 L2).
      - apply ZPH; [exact Ha| exact CL|]. intros [X|X]; [exact (NX X)| unfold A_refileIS.hdone_XA in X; lia].
      - apply ZPH; [exact Ha| exact CL|]. intros [X|X]; [exact (NX X)| unfold A_refileIS.hdone_XA in X; lia]. }
    clear ZPH DN1 DN2.
    (* from here, A_refileIA.refile_infSA's proof, with ZOK for the slot condition *)
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & _).
    fold (LBa F LA LBL) in HP.
    set (i := N.to_nat slot).
    assert (HI : (i < 16)%nat) by (unfold i; lia).
    assert (NTHi : nth i (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |})
      by (unfold i; rewrite <- nthN_nth; exact NTH).
    assert (PWi : nth i (pws c) 0 = pv) by (unfold i; rewrite <- nthN_nth; exact PWS).
    assert (EI : h_p (nth i (d_h d) h_empty) = Some (ZO_inf z st)) by (rewrite NTHi; reflexivity).
    pose proof (proj2 (di_ids _ DI)) as NDB.
    pose proof (A_refileIA.refile_agreeIA srep_defA srep_infA trepA tfpA AI TFP ACI_DSLC F RNG s LA LBL sp m m' d (pws c)
                  HA (ac_L F) RNG (psa_m s) (LBa F LA LBL) i pv z st AOK HP SPL ZP HP' (incl_refl _) LX NDB HI EI PWi)
      as AG.
    pose proof LX as ((STA & FR1) & (TR & SLOTS) & LRL & PERM & SAP & LEN4 & HL16 & PL16 & SWA & ZTI & BTA).
    pose proof (SLOTS i HI) as SRi. unfold slot_repA in SRi. rewrite NTHi in SRi. cbn [h_kind h_p h_n kind_ofA] in SRi.
    destruct SRi as (_ & HPV & ILA & _).
    set (eN := {| h_kind := K_INF; h_p := Some (ZO_inf z' st'); h_n := hn |}).
    assert (LX' : librepAx srep_defA srep_infA trepA tfpA m' (sd_h d (set_nth i (d_h d) eN)) (set_nth i (pws c) pv)
                    LA LBL HA).
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.LU_SAME_A_ok srep_defA srep_infA trepA tfpA REPL
               m m' d (pws c) LA LBL HA i eN pv LX HI).
      - rewrite EI. unfold eN. cbn [h_p obj_blksA]. rewrite EBLK. apply Permutation_refl.
      - exact AG.
      - unfold slot_repA, eN. cbn [h_kind h_p h_n kind_ofA]. split; [reflexivity|].
        split; [rewrite <- PWi; exact HPV|]. split; [rewrite <- PWi; exact ILA| exact SR'].
      - intros _ a FS TF. apply (SAP i a HI); [rewrite EI; reflexivity| rewrite PWi; exact FS| exact TF].
      - intros _ j Hj NE Oj. rewrite <- PWi. apply (SWA j i Hj HI NE Oj). rewrite EI. discriminate.
      - exact ZOK.
      - unfold bytes_tfp_newA, eN. cbn [h_p]. exact I. }
    assert (EDN : sd_h d (set_nth i (d_h d) eN) = A_refileIS.refile_iA d slot z' st' hn)
      by (unfold A_refileIS.refile_iA, eN, i; rewrite set_nthN_set_nth; reflexivity).
    assert (EPS : set_nth i (pws c) pv = pws c).
    { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.set_nth_nth_errorA. rewrite <- PWi.
      apply nth_error_nth'. rewrite PL16. exact HI. }
    rewrite EDN, EPS in LX'.
    set (dV := A_refileIS.refile_iA d slot z' st' hn).
    assert (HNR : 0 <= hn < 2^64).
    { pose proof (vw_h _ WF) as HW. rewrite Forall_forall in HW.
      assert (IN : In (nth i (d_h d) h_empty) (d_h d)) by (apply nth_In; rewrite (vw_h_len _ WF); exact HI).
      pose proof (HW _ IN) as X. rewrite NTHi in X. unfold h_wf in X. cbn in X. tauto. }
    assert (DIV : dinv dV).
    { unfold dV, A_refileIS.refile_iA.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.hstore_dinv; [exact DI| reflexivity| unfold K_INF; lia| exact HNR]. }
    assert (RELV : vm_rel hp (ac_pay F) (ac_cfg F) dV c).
    { pose proof REL as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18
                         & r19 & r20 & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
      unfold dV, A_refileIS.refile_iA. unfold vm_rel. cbn -[zlength set_nthN].
      repeat (split; [assumption|]). split; [| split; assumption].
      rewrite set_nthN_set_nth. fold i.
      assert (LC : length (mv_h c) = 16%nat) by (rewrite <- (hs_rel_length _ _ _ HSR); exact (vw_h_len _ WF)).
      assert (HR0 : h_rel hp (nth i (d_h d) h_empty) (nth i (mv_h c) hzero)) by (apply hs_rel_nth; [exact HSR| lia]).
      destruct (nth i (mv_h c) hzero) as [[k p] n] eqn:EC.
      rewrite NTHi in HR0. cbn in HR0. destruct HR0 as (Ek & Hp & Pr & En).
      rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.set_nth_nth_errorA (mv_h c) i (k, p, n))
        by (rewrite <- EC; apply nth_error_nth'; lia).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.hs_rel_putA; [exact HSR| lia|].
      cbn. split; [exact Ek|]. split; [exact (HPI _ _ _ _ _ Hp)|]. split; [lia| exact En]. }
    destruct ILA as (bi & Hbi & Epi & Hni). rewrite PWi in Epi.
    assert (XOK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_pendGLA.call_X_okLA LA LBL
                    (A_refileIS.strm_XIA (bmapA (d_blocks d) LBL) pv st)).
    { intros a [Hs|(b' & blk' & Hb' & E' & Hr')].
      - left. exists bi. split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.pay_arenaA_sub; exact Hbi|].
        unfold fp_strmA in Hs. lia.
      - right; right. exists blk'.
        split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In; exact E'| exact Hr']. }
    assert (XIN : forall a, A_refileIS.strm_XIA (bmapA (d_blocks d) LBL) pv st a ->
                  exists b, In b (LA ++ LBL) /\ ab3_addr b <= a < ab3_addr b + ab3_size b).
    { intros a [Hs|(b' & blk' & Hb' & E' & Hr')].
      - exists bi. split; [apply in_or_app; left; apply A_refileIA.pay_arena_InA; exact Hbi|].
        unfold fp_strmA in Hs. lia.
      - exists blk'. split; [| exact Hr']. apply in_or_app; right.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In; exact E'. }
    assert (MOV : MemInvAo (fun m0 (_ : DS) ps0 LA0 LBL0 => LIB m0 dV ps0 LA0 LBL0)
                    hp AI glob_shzA F RNG dV s m' c LA ([] ++ LBL) errv).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_pendGLA.minvc_close_callLA LIB hp AI glob_shzA GS_ACI ACI_DSLC
                ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF ACI_SSP ACI_BUFH ACI_RSEG
                (fun m0 (_ : DS) ps0 LA0 LBL0 => LIB m0 dV ps0 LA0 LBL0)
                F RNG RNG d dV s s m m' c LA LBL [] errv sp (A_refileIS.strm_XIA (bmapA (d_blocks d) LBL) pv st)).
      - exact AOK.
      - exact MO.
      - exact SPL.
      - exact SPS.
      - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_refl.
      - exact ZP.
      - exact XOK.
      - exact HP'.
      - reflexivity.
      - exact AEF'.
      - exact MI'.
      - exact RT'.
      - exact ST'.
      - exact RELV.
      - exact (di_wf _ DIV).
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - exists HA. exact LX'. }
    split; [exact MOV|].
    split; [exact (A_refileIA.presFA_refileIA AI F RNG s LA LBL sp m m' (ac_L F) RNG (psa_m s) _ AOK HP SPL SPS ZP HP'
                     XIN)|].
    split; [exact DIV| exact LX'].
  Qed.
End RefileIH.
