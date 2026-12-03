(*                             (claim                        ;    ,    ):                                , the UBSan (DU) twin of
            's D17b/DP/Tr2/Sp/P_dhdrO_refile.v (        ; the r2 port of 11-15 w2 D17b/DP/Sp/P_dhdrO_refile.v, refile_def_out_zG),
   for the proof of                                      Same module and lemma names (   ). The text is the plain twin's word for
   word except (             , counted replacements): the UBSan image and vocabulary (D17b/DU/AddrU, DUImg, DU RMalloc* /
   StdioFiles / RDriver_iface / RMalloc_ifaceP, D17b/DU/Tr2/{PSpFrame, ArmStmtP, LibRepP}, D17b/DU/Sp/USpPres for PSpPres, the
   DU Tr2/Sp twins ZdStmtDU / ZdStmt2DU (      ), PA_fr_lib, PA_lib, PA_minv, PA_model, PA_supd, PA_supdS (                  ),
   PA_refileOG (            1fff5004)); AddrP.img_lo / img_hi -> AddrU's; pactx_ok keeps 6 conjuncts on UBSan (           C1
   is plain only); the UBSan constant band has THREE parts, so DU PA_minv.pconsts_transport takes three disjointness facts
   (bands C, A, B at P_BANDC_OFF / P_BAND_OFF / P_BANDB_OFF), closed by the same tactic; and the plain premise
   ZdRdiBlkDefU.dsk_blk ds' (the new slot's deflate block invariant, read on plain by LibRepP.lux_slot_blk) is DROPPED: on
   UBSan LibRepP.slot_blk is True (DU Tr2/LibRepP.v l.736-748, which states no lux_slot_blk), so its one use, the
   slot_blk premise of lu_replace, is closed by I. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU Require ZtInvU.   (* the DEF part: def_hdr_ok, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2.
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZdStmtDU ZdStmt2DU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_lib. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_minv. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_model. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_supd. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_supdS.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen.   (* LAST; r2: ArmGrowP's two exports (ArmGrowP is not built on r2; its
   hstore_dinv is restated below by RULING    ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_refileOG.   (* the G helpers, hstore_dinv *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section RefileZO.
  Context {rc : runConstT}.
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
  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).
  #[local] Abbreviation LIBX := (librepPx srep_def srep_inf trep tfp).
  #[local] Abbreviation MINVC := (MemInvPc (librepP srep_def srep_inf trep tfp) hpP).
  #[local] Abbreviation LUX_APART_BLKS := (lux_apart_blks srep_def srep_inf trep tfp trep_fp).
  #[local] Abbreviation LUX_APART_STRM := (lux_apart_strm srep_def srep_inf trep tfp).

  (** THE RE-FILE with the new slot's agreement with the table as a premise (PA_refileOG.refile_def_out_n0G's text) *)
  Theorem refile_def_out_zG : forall (F : actxP) (d : DS) (st : PState) (m m' : mem) (c : vmc) (LA LBL : list block) (HA : Z -> option Z) (errv : word)
      (slot : N) (z z' : zstrm) (ds ds' : deflate_state) (hn hnL pv : Z) (W O : list (Z * Z)) (sp : Z) (frame : list cell),
    pactx_ok F ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hpP (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> LIBX m d (pws c) LA LBL HA ->
    allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> rauxv_ok m (ac_ab F) ->
    dinv d ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} -> nthN slot (pws c) 0 = pv ->
    (* the call: its write set inside the slot's own footprint and the output intervals *)
    incl W (strm_ivls (bmap (d_blocks d) LBL) pv ds ++ O) ->
    Forall (fun iv : Z * Z => exists b, In b (scr_tail LA) /\ blk_addr b + 16 <= fst iv /\ snd iv <= blk_addr b + blk_size b) O ->
    (* the call's sp, and the caller's frame cells from sp up to SPF (an inlined arm: sp = ac_sp F, frame = []) *)
    ac_lo F <= sp -> rw_cells psegs m sp frame -> sp + Z.of_nat (cells_size frame) = ac_sp F ->
    munch (W ++ [(ac_lo F, sp)]) m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' (ac_lo F) sp ->
    srep_def m' (bmap (d_blocks d) LBL) HA pv z' ds' -> def_blks ds' = def_blks ds ->
    zt_slot_ok (d_t d) {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := hnL |} ->   (* the one change: the new slot agrees with the table *)
    scratch_ok m' d LA ->
    PCONSTS_any F m ->
    let d' := sd_h d (set_nthN slot (d_h d) {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := hn |}) in
    let dN := sd_h d (set_nthN slot (d_h d) {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := hnL |}) in
    MemInvPc (fun m0 (_ : DS) ps0 LA0 LBL0 => LIB m0 dN ps0 LA0 LBL0) hpP F d' st m' c
    /\ rw_cells psegs m' sp frame /\ presP F (winVP F) m m' /\ dinv d'
    /\ LIBX m' dN (pws c) LA LBL HA.
  Proof using srep_def_frame srep_inf_frame srep_def_map srep_inf_map trep_frame trep_fp.
    intros F d st m m' c LA LBL HA errv slot z z' ds ds' hn hnL pv W O sp frame AOK V REL WF CH SCR HP LRX ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX DI
           SLT NTH PWSL INC OSC LOSP FR FSZ MU0 WM MI' ST' SREP' EBLK ZOK SCR' BAND d' dN.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    assert (SPLE : sp <= ac_sp F) by (clear -FSZ; lia).
    set (L := bmap (d_blocks d) LBL) in *.
    assert (MU : munch ((strm_ivls L pv ds ++ O) ++ [(ac_lo F, sp)]) m m').
    { eapply munch_weaken; [| exact MU0]. intros x Ox.
      assert (G : forall W1 W2, incl W1 W2 -> outside W2 x -> outside W1 x).
      { intros W1 W2 I12 O2. induction W1 as [|[l h] W1 IH]; cbn; [exact I|].
        assert (Oi : forall iv, In iv W2 -> fst iv <= x < snd iv -> False).
        { clear -O2. induction W2 as [|[l2 h2] W2 IH2]; intros iv Hiv Hr; [destruct Hiv|]. cbn in O2. destruct O2 as [N2 O2].
          destruct Hiv as [<-|Hiv]; [cbn in Hr; lia| exact (IH2 O2 iv Hiv Hr)]. }
        split; [intros Rr; exact (Oi (l, h) (I12 _ (or_introl eq_refl)) ltac:(cbn; lia))|].
        apply IH. intros iv Hiv. apply I12. right. exact Hiv. }
      apply outside_appG.
      - apply (G W (strm_ivls L pv ds ++ O) INC). eapply (G (strm_ivls L pv ds ++ O) ((strm_ivls L pv ds ++ O) ++ [(ac_lo F, sp)])); [| exact Ox].
        intros iv Hiv. apply in_or_app. left. exact Hiv.
      - eapply (G [(ac_lo F, sp)] ((strm_ivls L pv ds ++ O) ++ [(ac_lo F, sp)])); [| exact Ox].
        intros iv Hiv. apply in_or_app. right. exact Hiv. }
    clear MU0 INC.
    (* the slot *)
    rewrite nthN_nth in NTH. rewrite nthN_nth in PWSL.
    pose proof (LibRepP.lux_statics LRX) as STC. pose proof (LibRepP.lux_trep LRX) as TR. pose proof (LibRepP.lux_slot_rep LRX) as SL. pose proof (LibRepP.lux_lbl_rel LRX) as LBR.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    pose proof (SL (N.to_nat slot) SLT') as SR. unfold slot_rep in SR.
    rewrite NTH, PWSL in SR. cbn [h_kind h_p kind_of] in SR.
    destruct SR as (_ & PVP & ILA & SREP).
    destruct ILA as (sblk & INsblk & EPV & SBSZ). change (Z.of_N SIZEOF_z_stream) with 112 in SBSZ.
    assert (INsblkL : In sblk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact (LibRepP.pay_arena_sub _ _ INsblk)).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INsblkL) as (SB1 & SB2 & SB3 & SB4 & SB5).
    pose proof (proj2 (di_ids _ DI)) as ND.
    assert (OCC : h_p (nth (N.to_nat slot) (d_h d) h_empty) <> None) by (rewrite NTH; discriminate).
    (* the written intervals lie in heap blocks *)
    assert (OIV : Forall (fun iv : Z * Z => exists B, In B (ac_lb F ++ LA ++ LBL) /\ blk_addr B <= fst iv /\ snd iv <= blk_addr B + blk_size B) O).
    { eapply Forall_impl; [| exact OSC]. intros iv (B & HB & B1 & B2). exists B.
      split; [apply in_or_app; right; apply in_or_app; left; apply In_scr_tail; exact HB| lia]. }
    assert (SIV : Forall (fun iv : Z * Z => exists B, In B (ac_lb F ++ LA ++ LBL) /\ blk_addr B <= fst iv /\ snd iv <= blk_addr B + blk_size B)
                    (strm_ivls L pv ds ++ O)).
    { apply Forall_app. split; [| exact OIV]. unfold strm_ivls. constructor.
      - exists sblk. split; [exact INsblkL|]. cbn [fst snd]. unfold ZSTRM_SIZE. lia.
      - apply blk_ivls_forallG. intros b blk Hb E. exists blk.
        split; [apply in_or_app; right; apply in_or_app; right; eapply bmap_In; exact E| cbn [fst snd]; lia]. }
    assert (SIVR : Forall (fun iv : Z * Z => 0 <= fst iv /\ snd iv <= ATOP /\ (snd iv <= AddrU.img_lo \/ AddrU.img_hi <= fst iv)) (strm_ivls L pv ds ++ O)).
    { eapply Forall_impl; [| exact SIV]. intros [l h] (B & HB & B1 & B2). cbn [fst snd] in *.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HB) as (R1 & _ & R3 & R4 & R5). lia. }
    set (XL := fun a => fp_strm pv a \/ fp_blks L (def_blks ds) a \/ (exists iv, In iv O /\ fst iv <= a < snd iv)).
    assert (XDOM : libdomS LA LBL XL).
    { intros a [Fs|[(b0 & blk0 & Hb0 & Hblk0 & R0)|(iv & Hiv & Ra)]].
      - right. left. exists sblk. split; [exact (LibRepP.pay_arena_sub _ _ INsblk)|]. unfold fp_strm in Fs. change (Z.of_N SIZEOF_z_stream) with 112 in Fs. lia.
      - left. exists blk0. split; [eapply bmap_In; exact Hblk0| exact R0].
      - right. right. pose proof (proj1 (Forall_forall _ _) OSC iv Hiv) as (B & HB & B1 & B2). exists B. split; [exact HB| lia]. }
    assert (WX : Forall (fun iv : Z * Z => (forall a, fst iv <= a < snd iv -> lupX (ac_lo F) (ac_sp F) XL a) \/ (ac_lo F <= fst iv /\ snd iv <= ac_sp F))
                   (strm_ivls L pv ds ++ O)).
    { apply Forall_app. split.
      - unfold strm_ivls. constructor.
        + left. intros a Ra. right. left. unfold fp_strm. unfold ZSTRM_SIZE in Ra. change (Z.of_N SIZEOF_z_stream) with 112. cbn [fst snd] in Ra. lia.
        + apply blk_ivls_forallG. intros b blk Hb E. left. intros a Ra. right. right. left. exists b, blk. split; [exact Hb| split; [exact E| cbn [fst snd] in Ra; lia]].
      - apply Forall_forall. intros iv Hiv. left. intros a Ra. right. right. right. exists iv. split; [exact Hiv| exact Ra]. }
    assert (WD5 : Forall (fun iv : Z * Z => (0 <= fst iv /\ snd iv <= ATOP /\ (snd iv <= AddrU.img_lo \/ AddrU.img_hi <= fst iv))
                              \/ (ac_lo F <= fst iv /\ snd iv <= sp))
                   ((strm_ivls L pv ds ++ O) ++ [(ac_lo F, sp)])).
    { apply Forall_app. split; [eapply Forall_impl; [| exact SIVR]; intros iv X; left; exact X| constructor; [right; cbn; lia| constructor]]. }
    (* the transports *)
    assert (FR' : rw_cells psegs m' sp frame).
    { eapply rw_cells_transport; [exact FR| exact MU| exact WM|]. apply disjoint_of_forallG.
      eapply Forall_impl; [| exact WD5]. intros [l h] X. cbn [fst snd] in *. lia. }
    assert (V' : VAT psegs m' (ac_sp F + P_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size. apply disjoint_of_forallG.
      eapply Forall_impl; [| exact WD5]. intros [l h] X. cbn [fst snd] in *. unfold VSIZE, P_V_OFF. lia. }
    unfold P_V_OFF in V'.
    assert (BAND' : PCONSTS_any F m').
    { (* r2 UBSan: three disjointness facts, the bands C, A, B (DU PA_minv.pconsts_transport) *)
      apply (pconsts_transport F m m' _ BAND MU WM); (apply disjoint_of_forallG;
        eapply Forall_impl; [| exact WD5]; intros [l h] X; cbn [fst snd] in *; unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; lia). }
    assert (STF' : stk psegs m' (ac_lo F) (ac_sp F)).
    { pose proof (stk_release psegs m' (ac_lo F) sp _ ST' FR' ltac:(lia)) as X. rewrite FSZ in X. exact X. }
    assert (HP' : RHEAP st (ac_lb F ++ LA ++ LBL) m').
    { eapply (RMalloc_ifaceP.RHEAP_frame_proof st _ m m' _ HP MU WM). apply Forall_app. split.
      - eapply Forall_impl; [| exact SIV]. intros iv (B & HB & B1 & B2). right. right. exists B. split; [exact HB| lia].
      - constructor; [left; cbn; lia| constructor]. }
    assert (ERR' : rw_cells psegs m' RERRNO [C4 errv]).
    { eapply rw_cells_transport; [exact ERR| exact MU| exact WM|]. apply disjoint_of_forallG.
      eapply Forall_impl; [| exact WD5]. intros [l h] X. cbn [fst snd cells_size csize Nat.add] in *. unfold RERRNO. lia. }
    assert (AUX' : rauxv_ok m' (ac_ab F)).
    { eapply (rauxv_ok_frame m m' (ac_ab F) _ AUX MU WM). eapply Forall_impl; [| exact WD5]. intros [l h] X. cbn [fst snd] in *.
      unfold RAUXV_CELL. lia. }
    assert (PR : rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) (lupX (ac_lo F) (ac_sp F) XL) m m').
    { eapply (rpres_of_munch st _ (ac_sp F) (ac_lo F) _ _ m m' HP MU WM); [| exact CE| clear -AL CE; lia].
      apply Forall_app. split; [exact WX| constructor; [right; cbn; lia| constructor]]. }
    assert (PRP : presP F (winVP F) m m') by (eapply (presP_supdS F st LA LBL XL m m'); [exact HP| exact AOK| exact PR| exact XDOM]).
    (* the slot re-filed: memory outside its own footprint and the output is unchanged *)
    assert (AG : forall a, (PDSL_STATICS <= a < PDSL_STATICS + 40) \/ tfp (d_t d) LA HA a
                  \/ (exists j, (j < 16)%nat /\ j <> N.to_nat slot /\ slot_fp L (nth j (pws c) 0) (nth j (d_h d) h_empty) a) ->
                  m' (wa a) = m (wa a)).
    { intros a Ha.
      assert (WHERE : (PDSL_STATICS <= a < PDSL_STATICS + 48) \/ ihdr_range a
                      \/ (exists b0, (In b0 LBL \/ In b0 (lib_arena LA)) /\ blk_addr b0 <= a < blk_addr b0 + blk_size b0)).
      { destruct Ha as [Ha|[Ha|(j & Hj & NE & FPj)]].
        - left. lia.
        - destruct (trep_fp _ _ _ _ _ TR Ha) as [IH|(b0 & Hb0 & R0)]; [right; left; exact IH| right; right; exists b0; split; [right; exact Hb0| exact R0]].
        - destruct (slot_fp_domG srep_def srep_inf trep tfp m d (pws c) LA LBL HA j a LRX Hj FPj) as [(b0 & Hb0 & R0)|(b0 & Hb0 & R0)].
          + right. right. exists b0. split; [left; exact Hb0| exact R0].
          + right. right. exists b0. split; [right; exact Hb0| lia]. }
      assert (ALOW : 0 <= a < ATOP).
      { destruct WHERE as [W1|[W1|(b0 & Hb0 & R0)]].
        - unfold PDSL_STATICS in W1. clear -W1 AL. lia.
        - unfold ihdr_range, PDSL_STATICS in W1. clear -W1 AL. lia.
        - assert (Hb0L : In b0 (ac_lb F ++ LA ++ LBL)).
          { destruct Hb0 as [X|X]; [apply in_or_app; right; apply in_or_app; right; exact X| apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact X]. }
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb0L) as (R1 & _ & _ & R4 & _). clear -R0 R1 R4. lia. }
      assert (NOUT : forall iv, In iv O -> ~ (fst iv <= a < snd iv)).
      { intros iv Hiv Ra. pose proof (proj1 (Forall_forall _ _) OSC iv Hiv) as (B & HB & B1 & B2).
        assert (HBL : In B (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_scr_tail; exact HB).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HBL) as (R1 & _ & R3 & R4 & R5).
        destruct WHERE as [W1|[W1|(b0 & Hb0 & R0)]].
        - unfold PDSL_STATICS in W1. clear -W1 R3 R5 Ra B1 B2. lia.
        - unfold ihdr_range, PDSL_STATICS in W1. clear -W1 R3 R5 Ra B1 B2. lia.
        - exact (scr_blk_apartG st (ac_lb F) LA LBL m B b0 a HP HB Hb0 R0 ltac:(lia)). }
      apply MU. rewrite wa_unsigned by (clear -ALOW AH; lia). apply outside_appG; [apply outside_appG|].
      - apply outside_strm_ivlsG.
        + intros Fs.
          assert (Fs' : fp_strm (nth (N.to_nat slot) (pws c) 0) a) by (rewrite PWSL; exact Fs).
          destruct (LUX_APART_STRM m d (pws c) LA LBL HA st (ac_lb F) (N.to_nat slot) a LRX HP ND SLT' ltac:(rewrite NTH; reflexivity) Fs')
            as (NS & NT & NJ).
          destruct Ha as [Ha|[Ha|(j & Hj & NE & FPj)]]; [apply NS; unfold PDSL_STATICS in *; lia| exact (NT Ha)|].
          apply (NJ j Hj NE); [| exact FPj].
          exact (lux_words_apart srep_def srep_inf trep tfp m d (pws c) LA LBL HA LRX j (N.to_nat slot) Hj SLT' NE (slot_fp_some _ _ _ _ FPj) OCC).
        + intros Fb.
          assert (Fb' : fp_blks L (obj_blks (h_p (nth (N.to_nat slot) (d_h d) h_empty))) a) by (rewrite NTH; exact Fb).
          assert (J0 : exists j0, (j0 < 16)%nat /\ j0 <> N.to_nat slot) by (destruct (Nat.eq_dec (N.to_nat slot) 0); [exists 1%nat| exists 0%nat]; lia).
          destruct J0 as (j0 & Hj0 & NE0).
          destruct Ha as [Ha|[Ha|(j & Hj & NE & FPj)]].
          * destruct (LUX_APART_BLKS m d (pws c) LA LBL HA st (ac_lb F) (N.to_nat slot) j0 a LRX HP ND SLT' Hj0 (not_eq_sym NE0) Fb') as (_ & NS & _).
            apply NS. unfold PDSL_STATICS in *. lia.
          * destruct (LUX_APART_BLKS m d (pws c) LA LBL HA st (ac_lb F) (N.to_nat slot) j0 a LRX HP ND SLT' Hj0 (not_eq_sym NE0) Fb') as (_ & _ & NT).
            exact (NT Ha).
          * destruct (LUX_APART_BLKS m d (pws c) LA LBL HA st (ac_lb F) (N.to_nat slot) j a LRX HP ND SLT' Hj (not_eq_sym NE) Fb') as (NJ & _ & _).
            exact (NJ FPj).
      - exact (outside_forallG O a NOUT).
      - cbn [outside]. split; [lia| exact I]. }
    set (e' := {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := hn |}) in *.
    set (eN := {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := hnL |}) in *.
    assert (LRX' : LIBX m' dN (pws c) LA LBL HA).
    { pose proof (lu_same srep_def srep_inf trep srep_def_frame srep_inf_frame srep_def_map srep_inf_map tfp trep_frame
                    m m' d (pws c) LA LBL HA (N.to_nat slot) eN pv LRX SLT') as LS.
      assert (PERM : Permutation (obj_blks (h_p (nth (N.to_nat slot) (d_h d) h_empty))) (obj_blks (h_p eN))).
      { rewrite NTH. unfold eN. cbn [h_p obj_blks]. rewrite EBLK. apply Permutation_refl. }
      specialize (LS PERM AG).
      assert (LPS : length (pws c) = 16%nat) by (exact (LibRepP.lux_ps16 LRX)).
      rewrite (set_nth_nth_error (pws c) (N.to_nat slot) pv) in LS by (rewrite <- PWSL; apply nth_error_nth'; rewrite LPS; exact SLT').
      unfold dN. rewrite set_nthN_set_nth. apply LS.
      - unfold eN. unfold slot_rep. cbn [h_kind h_p h_n kind_of hpP]. split; [reflexivity|]. split; [exact PVP|]. split; [| exact SREP'].
        exists sblk. split; [exact INsblk|]. split; [exact EPV| change (Z.of_N SIZEOF_z_stream) with 112; lia].
      - intros _ a FS TF. refine (proj1 (proj2 (LUX_APART_STRM m d (pws c) LA LBL HA st (ac_lb F) (N.to_nat slot) a LRX HP ND SLT' _ _)) TF).
        + rewrite NTH. reflexivity.
        + rewrite PWSL. exact FS.
      - intros _. rewrite <- PWSL. apply (lux_words_same srep_def srep_inf trep tfp m d (pws c) LA LBL HA (N.to_nat slot) LRX SLT').
        rewrite NTH. cbn [h_p]. discriminate.
      - (* THE ONE CHANGE: the new slot's agreement with the table is the caller's premise *)
        exact ZOK.
      - LibRepP.btn.
      - (* DU LibRepP: slot_blk := True *) exact I. }
    assert (HNR : 0 <= hn < 2^64).
    { pose proof (vw_h _ WF) as HW. rewrite Forall_forall in HW.
      assert (IN : In (nth (N.to_nat slot) (d_h d) h_empty) (d_h d)) by (apply nth_In; rewrite (vw_h_len _ WF); exact SLT').
      pose proof (HW _ IN) as X. rewrite NTH in X. unfold h_wf in X. cbn in X. tauto. }
    assert (DI' : dinv d') by (unfold d', e'; apply hstore_dinv; [exact DI| reflexivity| unfold K_DEF; lia| exact HNR]).
    assert (REL' : vm_rel hpP (ac_pay F) (ac_cfg F) d' c).
    { pose proof REL as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19 & r20 & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
      unfold d'. unfold vm_rel. cbn -[zlength hpP set_nthN].
      repeat (split; [assumption|]). split; [| split; assumption].
      rewrite set_nthN_set_nth. eapply hs_rel_sameG; [exact HSR| rewrite (vw_h_len _ WF); exact SLT'| exact NTH| reflexivity
                                                 | unfold e'; cbn [h_n]; reflexivity| intros pv0 Hp; exact Hp]. }
    assert (MC' : MemInvPc (fun m0 (_ : DS) ps0 LA0 LBL0 => LIB m0 dN ps0 LA0 LBL0) hpP F d' st m' c).
    { eapply (minvc_close_supdS (fun m0 (_ : DS) ps0 LA0 LBL0 => LIB m0 dN ps0 LA0 LBL0) hpP F d d' st m m' XL c c LA LBL errv);
        [ exact V | exact REL | exact WF | exact CH | exact HP | exact ALLOCINJ | exact PAY | exact CFG | exact IB1 | exact IB2 | exact IB3
        | exact UP | exact UR | exact SO | exact AOK | exact PR | exact XDOM | exact MI' | exact STF' | exact HP' | exact ERR' | exact AUX'
        | exists HA; exact LRX' | exact SCR' | exact V' | exact REL' | exact (di_wf _ DI') | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
        | exact BAND' ]. }
    split; [exact MC'|]. split; [exact FR'|]. split; [exact PRP|]. split; [exact DI'| exact LRX'].
  Qed.
End RefileZO.
