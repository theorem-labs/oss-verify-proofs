(*                      (           item 1,                                    ; for                ): the PROOF of the DU site
                                            (         , md5         ) at the DU representation, in       's form:
     forall srep_def srep_inf trep tfp, <the 11-15 laws by name> -> ZI : ZiStmtDU.zi_libDU srep_inf ->
       inflatePrime_siteP_r2_stmt (LibRepP.librepP srep_def srep_inf trep tfp) LibRepP.hpP   (DU Tr2/LibRepP,          )
   Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.inflatePrime_siteP_r2_proof (   ,    ). It is          's plain proof
                                               (md5             ; 11-15 D17b/DP/Sp/P_primeO.v l.332-465) retargeted by          
                             Changes ONLY: the image / vocabulary imports (D17b/DU: AddrU, DUImg, DU RMalloc*, DU StdioFiles,
   DU RDriver_kit / RDriver_iface, DU RMalloc_ifaceP, DU Tr2/{PSpFrame, ArmStmtP, LibRepP}, D17b/DU/Sp/USpPres, DU Tr2/Sp
   {ZiStmtDU (      ,         ), PA_fr_lib, PA_lib, PA_minv, PA_model, PA_hnO, PA_supd}, the DU site); ZI : zi_libDP -> zi_libDU
   (    b: the zlib contract stays a premise; field zi_prime, the plain inflatePrime_stmtP shape with ZI_STACK_U); ZI_STACK_P ->
   ZI_STACK_U; pactx_ok with 6 names (no            C1 conjunct on DU); the constant-band step over the three UBSan bands
   (DU PA_hnO.pconsts_rpresO). Every other line is          's. *)
(*           for        (claim                          ;       's word of                  ),         R3.4,      the PROOF of
                                         (         , md5         ) at the concrete representation, in       's form:
     forall srep_def srep_inf trep tfp, <the 11-15 laws by name> -> ZI : ZiStmtDP.zi_libDP srep_inf ->
       inflatePrime_siteP_r2_stmt (LibRepP.librepP srep_def srep_inf trep tfp) LibRepP.hpP.
   Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites.inflatePrime_siteP_r2_proof (   ).
   Route: the 11-15 D17b/DP/Sp/P_primeO.v l.332-465 (Section Arm19O, prime_O: the slot's stream from LibRepP.lux_slot_rep, the
   call through ZI's zi_prime, the other slots and the tables apart (lux_apart_blks / lux_apart_strm, pl_img), the re-file by
   LibRepP.lu_same, the invariant closed by PA_supd.minvc_close_supd and the frame by PA_supd.presP_supd), word for word with
   the 11-15 names, at the site's (d, c, m) in place of the arm's (d4, c4, m4). r2 changes: the Tr2 vocabulary
   (D17b/DP/Tr2/{PSpFrame, ArmStmtP, LibRepP}, Tr2/Sp/{ZiStmtDP, PA_fr_lib, PA_lib, PA_minv, PA_hnO, PA_supd}); pactx_ok has 7
   conjuncts (           C1); PA_hnO.pconsts_rpresO takes the band (184 bytes at P_BAND_OFF) and the prime word (8 at
   P_PRIME_OFF) (   ). Three facts the 11-15 arm had from want_inf come from the site's premises instead: the stream word's
   range (LibRepP.slot_rep's hpP conjunct), h_n's range (vm_wf's vw_h), dinv d (the site's premise).
   Small pure lemmas restated here under their 11-15 names (RULING    ): hs_rel_same_pO, slot_fp_dom_pO (P_primeO.v:80, 162),
   ikp / iprime_ikp / iprime_rq (D17b/DslSpec/ZArmsInf1.v:30, 95, 44), hstore_dinv (D17b/DslSpec/ArmGrowP.v:38): their
   modules are not built in       (       round l0a: not image-free). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require InflateCarrier.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_pieces.   (* zlength_nonneg', as 11-15 P_primeO.v:30 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU Require ZtKeepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU Require ZtKeepQ.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslZlibD SpinePure LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZiStmtDU PA_fr_lib PA_lib PA_minv PA_model PA_hnO PA_supd.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import inflatePrime_siteP_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** small pure lemmas (RULING    , each under its 11-15 name)           *)
(* ===================================================================== *)
(** (11-15 D17b/DslSpec/ZArmsInf1.v:30) *)
Definition ikp (s : inflate_state) : N * option N * Z * Z := (is_self_blk s, is_window_blk s, is_mode s, is_wbits s).

(** (11-15 D17b/DslSpec/ZArmsInf1.v:95) *)
Lemma iprime_ikp : forall s bits value s' rc, InflateApi2.inflatePrime_m s bits value = (s', rc) -> ikp s' = ikp s.
Proof.
  intros s bits value s' rc E. unfold InflateApi2.inflatePrime_m in E.
  destruct (Inflate.inflateStateCheck s); [injection E as <- _; reflexivity|].
  destruct (bits =? 0); [injection E as <- _; reflexivity|].
  destruct (bits <? 0); [injection E as <- _; reflexivity|].
  destruct (_ || _); injection E as <- _; reflexivity.
Qed.

(** (11-15 D17b/DslSpec/ZArmsInf1.v:44) *)
Lemma iprime_rq : forall s bits value s' rc, InflateApi2.inflatePrime_m s bits value = (s', rc) -> OIdef.rqk s' = OIdef.rqk s.
Proof.
  intros s bits value s' rc E. unfold InflateApi2.inflatePrime_m in E.
  destruct (Inflate.inflateStateCheck s); [injection E as <- _; reflexivity|].
  destruct (bits =? 0); [injection E as <- _; reflexivity|].
  destruct (bits <? 0); [injection E as <- _; reflexivity|].
  destruct (_ || _); injection E as <- _; reflexivity.
Qed.

(** (11-15 D17b/DslSpec/ArmGrowP.v:38) *)
Lemma hstore_dinv : forall (d : DS) i kind (o' : zobj) n',
  dinv d -> lib_payload (Some o') = true -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
  dinv (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o'; h_n := n' |})).
Proof.
  intros d i kind o' n' D Hl Hk Hn'. pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
  apply dinv_set_h; [exact D| rewrite length_set_nthN; exact Hlen| | |].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (vw_h _ (di_wf _ D))| cbn; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_h0 _ D)| cbn; intros; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_bytes _ D)| intros bs [E|E]; injection E as E2; subst o'; discriminate Hl].
Qed.

(** (11-15 D17b/DP/Sp/P_primeO.v:80, U_prime.hs_rel_same) *)
Lemma hs_rel_same_pO : forall (hp : option DslZlib.zobj -> Z -> Prop) hs cs i e e',
  hs_rel hp hs cs -> (i < length hs)%nat -> nth i hs h_empty = e ->
  h_kind e' = h_kind e -> h_n e' = h_n e -> (forall pv, hp (h_p e) pv -> hp (h_p e') pv) ->
  hs_rel hp (set_nth i hs e') cs.
Proof.
  induction hs as [|x hs IH]; intros [|y cs] [|i] e e' R Hi E EK EN EP; cbn in R, Hi |- *; try contradiction; try lia.
  - destruct R as [R1 R']. subst e. split; [| exact R']. destruct y as [[k p] n]. cbn in R1 |- *. rewrite EK, EN. intuition auto.
  - destruct R as [R1 R']. split; [exact R1|]. eapply IH; eauto. lia.
Qed.

Section IPrimeSiteProof.
  Context {rc : runConstT}.
  (** M2's representation predicates and their laws (11-15 P_primeO.v:127-141, LibRepP's Section, verbatim) *)
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlib.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  (** M2's inflate entry points (11-15 P_primeO.v:151) *)
  Hypothesis ZI : zi_libDU srep_inf.
  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).
  #[local] Abbreviation LIBX := (librepPx srep_def srep_inf trep tfp).
  #[local] Abbreviation MINVC := (MemInvPc (librepP srep_def srep_inf trep tfp) hpP).
  Let LUX_APART_BLKS := lux_apart_blks srep_def srep_inf trep tfp trep_fp.
  Let LUX_APART_STRM := lux_apart_strm srep_def srep_inf trep tfp.

  (** (11-15 P_primeO.v:162) a slot's footprint lies in the library's domain *)
  Lemma slot_fp_dom_pO : forall m (d : DS) ps LA LBL HA j a,
    LIBX m d ps LA LBL HA -> (j < 16)%nat -> slot_fp (bmap (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a ->
    (exists b, In b LBL /\ blk_addr b <= a < blk_addr b + blk_size b) \/ (exists b, In b (lib_arena LA) /\ blk_addr b + 16 <= a < blk_addr b + blk_size b).
  Proof.
    intros m d ps LA LBL HA j a LRX Hj FP. pose proof (LibRepP.lux_slot_rep LRX) as SL. pose proof (SL j Hj) as (_ & _ & SR). unfold slot_fp in FP.
    destruct (h_p (nth j (d_h d) h_empty)) as [[bs|bs|z ds|z ist]|]; [| | | | destruct FP].
    - destruct SR as (_ & _ & blk & Hb & E & SZ). right. exists blk. split; [exact (LibRepP.pay_arena_sub _ _ Hb)|]. pose proof (zlength_nonneg' bs). cbv beta delta [ZIface.zlength Prelim.zlength] in *. lia.
    - destruct SR as (_ & _ & blk & Hb & E & SZ). right. exists blk. split; [exact (LibRepP.pay_arena_sub _ _ Hb)|]. pose proof (zlength_nonneg' bs). cbv beta delta [ZIface.zlength Prelim.zlength] in *. lia.
    - destruct SR as [(blk & Hb & E & SZ) _]. destruct FP as [FP|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      + right. exists blk. split; [exact (LibRepP.pay_arena_sub _ _ Hb)|]. unfold fp_strm in FP. change (Z.of_N SIZEOF_z_stream) with 112 in *. lia.
      + left. exists blk0. split; [eapply bmap_In; exact Hblk0| exact R0].
    - destruct SR as [(blk & Hb & E & SZ) _]. destruct FP as [FP|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      + right. exists blk. split; [exact (LibRepP.pay_arena_sub _ _ Hb)|]. unfold fp_strm in FP. change (Z.of_N SIZEOF_z_stream) with 112 in *. lia.
      + left. exists blk0. split; [eapply bmap_In; exact Hblk0| exact R0].
  Qed.

  Theorem inflatePrime_siteP_r2_proof : inflatePrime_siteP_r2_stmt LIB hpP.
  Proof.
    unfold inflatePrime_siteP_r2_stmt.
    intros F d4 st2 m4 c4 slot hnv z ist bits value x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           x28 x29 x30 x31 FR2 fc2 AOK MC4 DI4 SLT NTH BTR VR' RA FRM2.
    unfold wz in *.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof MC4 as (LA4 & LBL4 & errv4 & V4'' & REL4' & WF4' & BAND4' & CH4 & SCR4 & HP4 & LR4 & AEF4 & SO4 & PAY4 & CFG4 & IB14 & IB24 & IB34 & ERR4 & UP4 & UR4 & MEMI4 & ST4' & AUX4).
    pose proof LR4 as [HA4 LRX4].
    pose proof (LibRepP.lux_trep LRX4) as TR4. pose proof (LibRepP.lux_slot_rep LRX4) as SL4.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    rewrite nthN_nth in NTH. rewrite nthN_nth.
    set (pv := nth (N.to_nat slot) (pws c4) 0) in *.
    assert (NTH4 : nth (N.to_nat slot) (d_h d4) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}) by exact NTH.
    pose proof (SL4 (N.to_nat slot) SLT') as SR4. unfold slot_rep in SR4.
    rewrite NTH4 in SR4. fold pv in SR4. cbn [h_kind h_p kind_of] in SR4.
    destruct SR4 as (_ & PVP & ILA & SREP4). cbn [hpP] in PVP.
    destruct ILA as (sblk & INsblk & EPV & SBSZ).
    assert (INsblkL : In sblk (ac_lb F ++ LA4 ++ LBL4)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact (LibRepP.pay_arena_sub _ _ INsblk)).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 INsblkL) as (QB1 & QB2 & QB3 & QB4 & QB5).
    assert (HNR : 0 <= hnv < 2^64).
    { pose proof (vw_h _ WF4') as HF. rewrite Forall_forall in HF.
      assert (IN : In {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |} (d_h d4)).
      { rewrite <- NTH4. apply nth_In. rewrite (vw_h_len _ WF4'). exact SLT'. }
      destruct (HF _ IN) as [_ X]. exact X. }
    set (L4 := bmap (d_blocks d4) LBL4) in *.
    destruct (InflateApi2.inflatePrime_m ist bits value) as [ist' rcv] eqn:EPR.
    set (e' := {| h_kind := K_INF; h_p := Some (ZO_inf z ist'); h_n := hnv |}) in *.
    set (d5 := sd_h d4 (set_nthN slot (d_h d4) e')) in *.
    (* ==== inflatePrime (M2's statement, callee level, sp = SPF) ==== *)
    eapply evt_cut.
    { eapply ((zi_prime _ ZI) st2 (ac_lb F ++ LA4 ++ LBL4) L4 HA4 m4 FR2 fc2 errv4) with (lo := ac_lo F) (ab := ac_ab F) (z := z) (ist := ist);
        [| exact BTR| exact VR'].
      unfold zi_pure_pre. rewrite !unsigned_lit by (clear -ALO CE AL AH AAB AB47; lia).
      split; [exact SREP4|]. split; [exact HP4|]. split; [exact ERR4|]. split; [exact AUX4|]. split; [exact MEMI4|]. split; [exact ST4'|].
      split; [exact CE|]. split; [unfold ZI_STACK_U; clear -ALO; lia|]. split; [clear -AAB; lia|]. split; [exact AB47|].
      split; [clear -A16; Z.div_mod_to_equations; lia|]. split; [reflexivity|]. split; [exact RA|]. split; [exact FRM2|].
      split; [exact (proj1 PVP)|]. split; [rewrite EPV; clear -QB2; Z.div_mod_to_equations; lia|].
      split; [right; right; exists sblk; split; [exact INsblkL| rewrite EPV; change ZSTRM_SIZE' with 112; change (Z.of_N SIZEOF_z_stream) with 112 in SBSZ; lia]|].
      intros b0 blk Hb0 Hblk. apply in_or_app. right. apply in_or_app. right. eapply bmap_In. exact Hblk. }
    cbv beta. intros ms5 PO5. rewrite EPR in PO5.
    destruct PO5 as [RC5 (u0' & u1' & u2' & p1' & p2' & p3' & p4' & p5' & p6' & p7' & u3' & u4' & u5' & u6' & fc5 & m5 & errv5 & -> & FRM5 & HP5 & ERR5 & AUX5 & MI5 & ST5 & PR5 & SREP5)].
    rewrite unsigned_lit in ST5, PR5 by (clear -ALO CE AL AH AAB AB47; lia).
    pose proof (proj2 (di_ids _ DI4)) as ND4.
    (* the footprint against everything else of the library *)
    assert (XDOM : libdom LA4 LBL4 (X_state L4 ist)).
    { intros a (b0 & blk0 & Hb0 & Hblk0 & R0). left. exists blk0. split; [eapply bmap_In; exact Hblk0| exact R0]. }
    assert (PR5w : rpres (ac_lb F ++ LA4 ++ LBL4) (ac_sp F) (lupX (ac_lo F) (ac_sp F) (X_state L4 ist)) m4 m5).
    { eapply rpres_weaken; [exact PR5| lia| intros b0 Hb0; exact Hb0| intros a Xa; right; exact Xa]. }
    assert (XFP : forall a, X_state L4 ist a -> fp_blks L4 (obj_blks (h_p (nth (N.to_nat slot) (d_h d4) h_empty))) a).
    { intros a Xa. rewrite NTH4. cbn [h_p obj_blks]. exact Xa. }
    assert (AG : forall a, (PDSL_STATICS <= a < PDSL_STATICS + 40) \/ tfp (d_t d4) LA4 HA4 a
                      \/ (exists j, (j < 16)%nat /\ j <> N.to_nat slot /\ slot_fp L4 (nth j (pws c4) 0) (nth j (d_h d4) h_empty) a) ->
                 m5 (wa a) = m4 (wa a)).
    { intros a Ha.
      assert (J0 : exists j0, (j0 < 16)%nat /\ j0 <> N.to_nat slot) by (destruct (Nat.eq_dec (N.to_nat slot) 0); [exists 1%nat| exists 0%nat]; lia).
      destruct J0 as (j0 & Hj0 & NE0).
      assert (NX : ~ X_state L4 ist a).
      { intros Xa. pose proof (XFP a Xa) as Fb.
        destruct Ha as [Ha|[Ha|(j & Hj & NE & FPj)]].
        - destruct (LUX_APART_BLKS m4 d4 (pws c4) LA4 LBL4 HA4 st2 (ac_lb F) (N.to_nat slot) j0 a LRX4 HP4 ND4 SLT' Hj0 (not_eq_sym NE0) Fb) as (_ & NS & _).
          apply NS. unfold PDSL_STATICS in *. lia.
        - destruct (LUX_APART_BLKS m4 d4 (pws c4) LA4 LBL4 HA4 st2 (ac_lb F) (N.to_nat slot) j0 a LRX4 HP4 ND4 SLT' Hj0 (not_eq_sym NE0) Fb) as (_ & _ & NT).
          exact (NT Ha).
        - destruct (LUX_APART_BLKS m4 d4 (pws c4) LA4 LBL4 HA4 st2 (ac_lb F) (N.to_nat slot) j a LRX4 HP4 ND4 SLT' Hj (not_eq_sym NE) Fb) as (NJ & _ & _).
          exact (NJ FPj). }
      destruct Ha as [Ha|[Ha|(j & Hj & NE & FPj)]].
      - apply (pl_img (ac_lo F) (ac_sp F) _ st2 (ac_lb F) LA4 LBL4 m4 m5 HP4 XDOM CE ltac:(lia) PR5w); unfold PDSL_STATICS in Ha;
          unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia.
      - destruct (trep_fp _ _ _ _ _ TR4 Ha) as [IH|(b0 & Hb0 & R0)].
        + unfold ihdr_range, PDSL_STATICS in IH.
          apply (pl_img (ac_lo F) (ac_sp F) _ st2 (ac_lb F) LA4 LBL4 m4 m5 HP4 XDOM CE ltac:(lia) PR5w); unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia.
        + assert (Hb0L : In b0 (ac_lb F ++ LA4 ++ LBL4)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb0).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 Hb0L) as (R1 & _ & _ & R4 & _).
          apply PR5; [lia| right; right; exists b0; split; [exact Hb0L| exact R0]| exact NX].
      - destruct (slot_fp_dom_pO m4 d4 (pws c4) LA4 LBL4 HA4 j a LRX4 Hj FPj) as [(b0 & Hb0 & R0)|(b0 & Hb0 & R0)].
        + assert (Hb0L : In b0 (ac_lb F ++ LA4 ++ LBL4)) by (apply in_or_app; right; apply in_or_app; right; exact Hb0).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 Hb0L) as (R1 & _ & _ & R4 & _).
          apply PR5; [lia| right; right; exists b0; split; [exact Hb0L| exact R0]| exact NX].
        + assert (Hb0L : In b0 (ac_lb F ++ LA4 ++ LBL4)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb0).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 Hb0L) as (R1 & _ & _ & R4 & _).
          apply PR5; [lia| right; right; exists b0; split; [exact Hb0L| lia]| exact NX]. }
    (* the model's blocks do not move: inflatePrime keeps the state's ids *)
    pose proof (iprime_ikp _ _ _ _ _ EPR) as IK. unfold ikp in IK.
    assert (EBL : inf_blks ist' = inf_blks ist) by (unfold inf_blks; congruence).
    (* re-file the slot: librepPx at m5 for d5 *)
    assert (LRX5 : LIBX m5 d5 (pws c4) LA4 LBL4 HA4).
    { pose proof (lu_same srep_def srep_inf trep srep_def_frame srep_inf_frame srep_def_map srep_inf_map tfp trep_frame
                    m4 m5 d4 (pws c4) LA4 LBL4 HA4 (N.to_nat slot) e' pv LRX4 SLT') as LS.
      assert (PERM : Permutation (obj_blks (h_p (nth (N.to_nat slot) (d_h d4) h_empty))) (obj_blks (h_p e'))).
      { rewrite NTH4. unfold e'. cbn [h_p obj_blks]. rewrite EBL. apply Permutation_refl. }
      specialize (LS PERM AG).
      assert (LPS : length (pws c4) = 16%nat) by (exact (LibRepP.lux_ps16 LRX4)).
      rewrite (set_nth_nth_error (pws c4) (N.to_nat slot) pv) in LS by (apply nth_error_nth'; rewrite LPS; exact SLT').
      unfold d5. rewrite set_nthN_set_nth. apply LS.
      - unfold e'. unfold slot_rep. cbn [h_kind h_p h_n kind_of hpP]. split; [reflexivity|]. split; [exact PVP|]. split; [| exact SREP5].
        exists sblk. split; [exact INsblk|]. split; [exact EPV| exact SBSZ].
      - intros _ a FS TF. refine (proj1 (proj2 (LUX_APART_STRM m4 d4 (pws c4) LA4 LBL4 HA4 st2 (ac_lb F) (N.to_nat slot) a LRX4 HP4 ND4 SLT' _ _)) TF).
        + rewrite NTH4. reflexivity.
        + exact FS.
      - (* rev4 (LUX_WORDS_P): the slot keeps its word *)
        intros _. apply (lux_words_same srep_def srep_inf trep tfp m4 d4 (pws c4) LA4 LBL4 HA4 (N.to_nat slot) LRX4 SLT').
        rewrite NTH4. cbn [h_p]. discriminate.
      - (* P revision 3: ztinv; inflatePrime keeps the header id *)
        eapply zt_slot_ok_inf_keep;
          [exact (lux_slot_ok srep_def srep_inf trep tfp m4 d4 (pws c4) LA4 LBL4 HA4 (N.to_nat slot) LRX4 SLT')
          | rewrite NTH4; reflexivity| unfold e'; reflexivity| left; exact (ZtKeepU.iprime_head _ _ _ _ _ EPR)
          | exact (InflateCarrier.car_prime _ _ _ _ _ EPR)
          | exact (OIdef.CARq_rqk _ _ (iprime_rq _ _ _ _ _ EPR))
          | exact (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.ZtKeepQ.iprime_carw _ _ _ _ _ EPR)].
      - LibRepP.btn.
      - unfold e'; exact I. }
    (* the new D-state keeps the invariants *)
    assert (DI5 : dinv d5) by (unfold d5, e'; apply hstore_dinv; [exact DI4| reflexivity| unfold K_INF; lia| exact HNR]).
    assert (WF5 : vm_wf d5) by exact (di_wf _ DI5).
    assert (REL5 : vm_rel hpP (ac_pay F) (ac_cfg F) d5 c4).
    { pose proof REL4' as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19 & r20 & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
      unfold d5. unfold vm_rel. cbn -[zlength hpP set_nthN].
      repeat (split; [assumption|]). split; [| split; assumption].
      rewrite set_nthN_set_nth. eapply hs_rel_same_pO; [exact HSR| rewrite (vw_h_len _ WF4'); exact SLT'| exact NTH4| reflexivity| reflexivity| intros pv0 Hp; exact Hp]. }
    (* V and the constant band at m5 (inflatePrime writes the heap only) *)
    assert (V5 : VAT psegs m5 (ac_sp F + P_V_OFF) c4).
    { unfold VAT in *. eapply rpres_rw_cells; [exact PR5| exact V4''| left; unfold P_V_OFF; lia|].
      intros a Ha Xa. destruct (xl_heap _ st2 (ac_lb F) LA4 LBL4 m4 HP4 XDOM a Xa) as [X1 X2].
      rewrite vcells_size in Ha. unfold VSIZE, P_V_OFF in Ha. clear -Ha X1 CE ALO. lia. }
    assert (BAND5 : PCONSTS_any F m5).
    { (*            the DU pconsts_rpresO takes the three UBSan bands C / A / B *)
      eapply pconsts_rpresO; [exact BAND4'| exact PR5| unfold P_BANDC_OFF; lia| | |].
      - intros a Ha Xa. destruct (xl_heap _ st2 (ac_lb F) LA4 LBL4 m4 HP4 XDOM a Xa) as [X1 X2]. unfold P_BANDC_OFF in Ha. clear -Ha X1 CE ALO. lia.
      - intros a Ha Xa. destruct (xl_heap _ st2 (ac_lb F) LA4 LBL4 m4 HP4 XDOM a Xa) as [X1 X2]. unfold P_BAND_OFF in Ha. clear -Ha X1 CE ALO. lia.
      - intros a Ha Xa. destruct (xl_heap _ st2 (ac_lb F) LA4 LBL4 m4 HP4 XDOM a Xa) as [X1 X2]. unfold P_BANDB_OFF in Ha. clear -Ha X1 CE ALO. lia. }
    assert (MC5 : MINVC F d5 st2 m5 c4).
    { eapply (minvc_close_supd LIB hpP F d4 d5 st2 m4 m5 _ c4 c4 LA4 LBL4 errv5);
        [ exact V4'' | exact REL4' | exact WF4' | exact CH4 | exact SCR4 | exact HP4 | exact AEF4 | exact PAY4 | exact CFG4 | exact IB14 | exact IB24 | exact IB34
        | exact UP4 | exact UR4 | exact SO4 | exact AOK | exact PR5w | exact XDOM | exact MI5 | exact ST5 | exact HP5 | exact ERR5 | exact AUX5
        | exists HA4; exact LRX5 | exact V5 | exact REL5 | exact WF5 | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
        | exact BAND5 ]. }
    assert (PR45 : presP F (winVP F) m4 m5) by exact (presP_supd F st2 LA4 LBL4 _ m4 m5 HP4 AOK PR5w XDOM).
    (* ==== the site's post ==== *)
    apply evt_done.
    exists u0', u1', u2', p1', p2', p3', p4', p5', p6', p7', u3', u4', u5', u6', FR2, fc5, m5.
    split; [reflexivity|]. split; [exact FRM5|]. split; [exact RC5|]. split; [exact MC5| exact PR45].
  Qed.
End IPrimeSiteProof.
