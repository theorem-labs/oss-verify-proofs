(*                           finished and published by        (                                             ) from          's released
   draft (        ): ONE edit, ZD_STACK_P -> ZD_STACK_U (the DU name in D17b/DU/Tr2/Sp/ZdStmtDU         ). rc 0 over       copy t3,
   5.53 s, slowest sentence 0.81 s, 0.65 GiB; Print Assumptions (Chk_deflateGetDictionary_siteO_r2.v): the 13 kernel primitives. *)
(*                      for        (                                           ;       's go-ahead       ): PROOF of the DU site
                                                    (        , author          ), at the concrete DU library representation
   LibRepP.librepP srep_def srep_inf trep tfp and LibRepP.hpP of          's D17b/DU/Tr2/LibRepP (fae5162c), from       's
   D17b/DU/Tr2/Sp/ZdStmt2DU.zd_lib2DU (        ) field zd2_getdict (deflateGetDictionary_stmtU) as the premise ZD2 (    b).
   Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.deflateGetDictionary_siteO_r2_proof (   ).
   The DU PORT of              's plain proof                                                     (6c1d67e0): the same
   steps; only the image and vocabulary modules are the DU ones (AddrU, DUImg, DU F_syscalls / RMalloc* / StdioFiles /
   RDriver_iface / RMalloc_ifaceP, D17b/DU/Sp/USpPres, D17b/DU/Tr2/{PSpFrame, ArmStmtP, LibRepP}, D17b/DU/Tr2/Sp/{ZdStmtDU,
   ZdStmt2DU, PA_fr_lib, PA_minv}), the dlen word is SPF + P_S_OFF = SPF + 264 (plain 280), and the constant bands are the
   three UBSan bands (      's DU PA_minv.pconsts_transport takes three disjointness facts).
   Route, as the plain proof: the 11-15 D17b/DP/Sp/P_dgetdict.v l.302-458 (the call of arm 7 from an inlined frame), its
   helpers def_slot_low7 (l.169), CB2_merge7 / rw_cells_CB_bytes7 / blk_ivls_forall7 (l.59-100), P_infO_lib.v
   rw_cells_C8_eqO (l.85) and presP_armS (l.264, here with the dlen word as the window), proved locally under their 11-15
   names (RULING    ).
   Section hypotheses: exactly the 11-15 Section laws of P_dgetdict.v that this step uses: srep_def_frame, srep_inf_frame,
   trep_frame, trep_fp (P_dgetdict.v:120-126, through LibRepP.lr_frame_ok) and ZD2 (P_dgetdict.v:133). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2.
Import -(notations) ZIface DeflateState InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg F_syscalls RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZdStmtDU ZdStmt2DU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import deflateGetDictionary_siteO_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
(** 11-15 P_dgetdict.v l.56: the two [zlength]s as [Z.of_nat (length _)] *)
Ltac zlen7 := cbv beta delta [ZIface.zlength Prelim.zlength] in *.

(* ===================================================================== *)
(** ** small facts (11-15 P_dgetdict.v l.59-100, P_infO_lib.v l.85; RULING    ) *)
(* ===================================================================== *)
(** two CB cells side by side are one CB cell (P_dgetdict.v CB2_merge7) *)
Lemma CB2_merge7 : forall m A n1 n2 bs1 bs2 N, rw_cells psegs m A [CB n1 bs1; CB n2 bs2] -> (n1 + n2)%nat = N -> exists bs, rw_cells psegs m A [CB N bs].
Proof.
  intros m A n1 n2 bs1 bs2 N H E. pose proof (rw_cells_merge psegs m A [] [CB n1 bs1; CB n2 bs2] [] H) as X.
  cbn [app cells_size csize] in X. rewrite Nat.add_0_r in X. rewrite E in X. eexists; exact X.
Qed.

(** P_dgetdict.v rw_cells_CB_bytes7 *)
Lemma rw_cells_CB_bytes7 : forall m A n bs, rw_cells psegs m A [CB n bs] -> bytes_at psegs m A bs.
Proof. intros m A n bs [[_ B] _]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B. Qed.

(** a stream's block intervals, one property for each mapped block (P_dgetdict.v blk_ivls_forall7) *)
Lemma blk_ivls_forall7 : forall L ids (P : Z * Z -> Prop),
  (forall b blk, In b ids -> L b = Some blk -> P (blk_addr blk, blk_addr blk + blk_size blk)) -> Forall P (blk_ivls L ids).
Proof.
  intros L ids P. unfold blk_ivls. induction ids as [|b ids IH]; intros H; cbn [flat_map]; [constructor|].
  apply Forall_app. split.
  - destruct (L b) as [blk|] eqn:E; [constructor; [eapply H; [left; reflexivity| exact E]| constructor]| constructor].
  - apply IH. intros b' blk' Hb' E'. eapply H; [right; exact Hb'| exact E'].
Qed.

(** one word read two ways (P_infO_lib.v rw_cells_C8_eqO) *)
Lemma rw_cells_C8_eqO : forall m A (x y : word), rw_cells psegs m A [C8 x] -> rw_cells psegs m A [C8 y] -> x = y.
Proof.
  intros m A x y R1 R2.
  pose proof (rw_cells_bytes_at _ _ _ _ R1) as (_ & _ & H1). pose proof (rw_cells_bytes_at _ _ _ _ R2) as (_ & _ & H2).
  cbn [cells_bytes cbytes] in H1, H2. rewrite !app_nil_r in H1, H2.
  assert (E : le8 x = le8 y).
  { apply List.nth_error_ext. intros i. pose proof (length_le8 x) as Lx. pose proof (length_le8 y) as Ly.
    destruct (Nat.lt_ge_cases i 8) as [LT|GE].
    - rewrite <- (H1 i ltac:(lia)), <- (H2 i ltac:(lia)). reflexivity.
    - rewrite !(proj2 (nth_error_None _ _)) by lia. reflexivity. }
  rewrite <- (le_bytes_to_word_le8 x), <- (le_bytes_to_word_le8 y), E. reflexivity.
Qed.

Section DgdSiteProof.
  Context {rc : runConstT}.
  (** M2's representation predicates and their laws (11-15 P_dgetdict.v l.116-126: LibRepP's Section, as arm 7) *)
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlib.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  (** M2's deflate entry points (11-15 P_dgetdict.v l.133) *)
  Hypothesis ZD2 : zd_lib2DU srep_def trep.

  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).
  #[local] Abbreviation LIBX := (librepPx srep_def srep_inf trep tfp).
  #[local] Abbreviation MINVC := (MemInvPc (librepP srep_def srep_inf trep tfp) hpP).
  Let LR_FRAME := lr_frame_ok srep_def srep_inf trep srep_def_frame srep_inf_frame tfp trep_frame trep_fp.
  Let LR_VM := lr_vm_ok srep_def srep_inf trep tfp.

  (** the six 11-15 conjuncts of [pactx_ok] (C1 adds a 7th) *)
  Lemma pactx6 : forall F, pactx_ok F ->
    ac_sp F mod 16 = 0 /\ ATOP <= ac_lo F /\ ac_lo F + ARM_STACK_P <= ac_sp F /\ ac_sp F + P_TR_FRAME <= ac_ab F /\ ac_ab F <= 2^47
    /\ In (ac_buf F) (ac_lb F).
  Proof. intros F H. unfold pactx_ok in H. tauto. Qed.

  (** a K_DEF slot of an opened invariant: its stream's footprint in heap blocks below ATOP (11-15 P_dgetdict.v l.169) *)
  Lemma def_slot_low7 : forall F (d : DS) st m c LA LBL HA slot z ds hn pv,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> LIBX m d (pws c) LA LBL HA -> (slot < 16)%N ->
    nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} -> nthN slot (pws c) 0 = pv ->
    srep_def m (bmap (d_blocks d) LBL) HA pv z ds
    /\ (forall a, fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (def_blks ds) a -> 0 <= a < ATOP /\ (a < AddrU.img_lo \/ AddrU.img_hi <= a))
    /\ Forall (fun iv : Z * Z => 0 <= fst iv /\ snd iv <= ATOP /\ (snd iv <= AddrU.img_lo \/ AddrU.img_hi <= fst iv)) (strm_ivls (bmap (d_blocks d) LBL) pv ds)
    /\ (exists sblk, In sblk (lib_arena LA) /\ pv = blk_addr sblk + 16 /\ 16 + 112 <= blk_size sblk).
  Proof.
    intros F d st m c LA LBL HA slot z ds hn pv HP LRX SLT NTH PWSL.
    pose proof (LibRepP.lux_slot_rep LRX) as SL.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    pose proof (SL (N.to_nat slot) SLT') as SR. unfold slot_rep in SR.
    rewrite nthN_nth in NTH. rewrite nthN_nth in PWSL. rewrite NTH, PWSL in SR. cbn [h_kind h_p kind_of] in SR.
    destruct SR as (_ & _ & ILA & SREP).
    destruct ILA as (sblk & INsblk & EPV & SBSZ). change (Z.of_N SIZEOF_z_stream) with 112 in SBSZ.
    assert (INsblkL : In sblk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact (LibRepP.pay_arena_sub _ _ INsblk)).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INsblkL) as (SB1 & SB2 & SB3 & SB4 & SB5).
    split; [exact SREP|]. split; [| split].
    - intros a [Ha|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      + unfold fp_strm in Ha. change (Z.of_N SIZEOF_z_stream) with 112 in Ha. clear -Ha EPV SBSZ SB1 SB3 SB4 SB5. lia.
      + assert (IN0 : In blk0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; eapply bmap_In; exact Hblk0).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN0) as (R1 & _ & R3 & R4 & R5). clear -R0 R1 R3 R4 R5. lia.
    - unfold strm_ivls. constructor.
      + cbn [fst snd]. unfold ZSTRM_SIZE. clear -EPV SBSZ SB1 SB3 SB4 SB5. lia.
      + apply blk_ivls_forall7. intros b blk Hb E.
        assert (IN0 : In blk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; eapply bmap_In; exact E).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN0) as (R1 & _ & R3 & R4 & R5). cbn [fst snd]. clear -R1 R3 R4 R5. lia.
    - exists sblk. split; [exact (LibRepP.pay_arena_sub _ _ INsblk)| split; [exact EPV| exact SBSZ]].
  Qed.

  (** [presP] with the dlen word as the window (11-15 P_infO_lib.v presP_armS, window W17 replaced by the 4 dlen bytes) *)
  Lemma presP_dgd : forall F st LA LBL m m' W S,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> munch W m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => (ac_lo F <= fst iv /\ snd iv <= ac_sp F) \/ (ac_sp F + P_S_OFF <= fst iv /\ snd iv <= ac_sp F + P_S_OFF + 4) \/ In iv S) W ->
    scr_ivs LA S -> presP F (fun a => ac_sp F + P_S_OFF <= a < ac_sp F + P_S_OFF + 4) m m'.
  Proof.
    intros F st LA LBL m m' W S HP AOK MU WM FW SI a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof (pactx6 F AOK) as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P, P_S_OFF in *.
    pose proof (scr_facts_of st (ac_lb F) LA LBL S m HP SI) as SF.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, (x < ac_lo F \/ (ac_sp F <= x /\ ~ (ac_sp F + 264 <= x < ac_sp F + 264 + 4))) -> (forall iv, In iv S -> ~ (fst iv <= x < snd iv)) -> outside W x).
    { intros x H1 H4. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. destruct F1 as [F1|[F1|F1]]; try lia. pose proof (H4 _ F1). cbn in *. lia. }
    unfold pclient, plib_w, GLOBALS_TOP, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply OUT; [lia|]. intros iv Hiv. destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). lia.
    - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
      apply OUT; [lia|]. intros iv Hiv.
      destruct (sf_blk _ _ _ SF iv b Hiv HbL (lb_not_tail st (ac_lb F) LA LBL m b HP Hb)); lia.
    - unfold ralloc_static in NU. apply OUT; [lia|].
      intros iv Hiv. destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). lia.
  Qed.

  (** THE CORE: the site's statement with the premise 0 <= sdict < 2^64 (   , the     's fix of       ) next to the
      statics-cell premise *)
  Theorem deflateGetDictionary_siteO_r2_core :
    forall (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (slot : N) (z : zstrm) (ds : deflate_state) (hnv sdict : Z)
           (jl : word)
           (x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      pactx_ok F -> MINVC F d st m c ->
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |} ->
      dslp_win13 ds = false ->
      rw_cells psegs m (PDSL_STATICS + 24) [C8 (Z_to_bv 64 sdict)] -> 0 <= sdict < 2^64 ->
      rw_cells psegs m (ac_sp F + P_S_OFF) [C4 jl] ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      evt psegs (dgd_postO LIB hpP F d st m c ds sdict jl FR x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9
                 (wz (nthN slot (pws c) 0)) (wz sdict) (wz (ac_sp F + P_S_OFF)) x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_DEFLATEGETDICTIONARY_r2) fc None m (seg_rom psegs)).
  Proof.
    intros F d st m c slot z ds hnv sdict jl x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
      AOK MIc SLT NTH W13 SDC SDR DLW X1E FRM.
    pose proof MIc as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    destruct LR as [HA LRX].
    pose proof (pactx6 F AOK) as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    (* the window fact deflateGetDictionary's statement asks = the site's patch-13x premise *)
    assert (GE : ds_strstart ds + ds_lookahead ds <= ds_high_water ds)
      by (pose proof W13 as X; unfold dslp_win13 in X; apply Z.ltb_ge in X; exact X).
    (* ---- the scratch layer: sc_dict's payload is the statics cell's word ---- *)
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegs _ _ [_; _] _) SCC) as [_ SCC34]. cbn [cells_size csize Nat.add] in SCC34.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC34) as [SD24 _]. cbn [cells_size csize Nat.add] in SD24.
    replace (PDSL_STATICS + 8 + Z.of_nat 16) with (PDSL_STATICS + 24) in SD24 by lia.
    clear SCC34.
    assert (IN3L : In (p3, A3, 32784) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN3L) as (Z1 & Z2 & Z3 & Z4 & Z5). cbn in Z1, Z2, Z3, Z4, Z5.
    assert (A3E : sdict = A3 + 16).
    { pose proof (rw_cells_C8_eqO _ _ _ _ SDC SD24) as EA3. apply (f_equal bv_unsigned) in EA3.
      rewrite !unsigned_lit in EA3 by (clear - SDR Z1 Z4 AH; lia). exact EA3. }
    subst sdict. clear SD24.
    (* ---- the slot's stream: its representation and footprint (below ATOP <= lo) ---- *)
    destruct (def_slot_low7 F d st m c LA LBL HA slot z ds hnv (nthN slot (pws c) 0) HP LRX SLT NTH eq_refl) as (SREP & FPA & SIV & (sblk & INsblk & EPV & SBSZ)).
    assert (INsblkL : In sblk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact INsblk).
    (* ---- the dictionary buffer: sc_dict's payload, a scratch interval ---- *)
    set (S := [(A3 + 16, A3 + 16 + 32768)]).
    assert (TL3 : In (p3, A3, 32784) (scr_tail LA)).
    { (unfold scr_tail; rewrite ELA, length_app; cbn [length]; replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia;
      rewrite skipn_app, skipn_all2 by lia; replace (length LA0 + 1 - length LA0)%nat with 1%nat by lia; cbn; tauto). }
    assert (SI3 : scr_ivs LA S).
    { intros iv [<-|[]]. exists (p3, A3, 32784). (split; [exact TL3| cbn; lia]). }
    pose proof (scr_facts_of st (ac_lb F) LA LBL S m HP SI3) as SF3.
    assert (DSB : A3 + 16 + 32768 <= blk_addr sblk \/ blk_addr sblk + blk_size sblk <= A3 + 16).
    { exact (sf_blk _ _ _ SF3 (A3 + 16, A3 + 16 + 32768) sblk (or_introl eq_refl) INsblkL (lib_arena_not_tail st (ac_lb F) LA LBL m sblk HP INsblk)). }
    unfold wz, P_DEFLATEGETDICTIONARY_r2, P_S_OFF in *.
    (* ==== deflateGetDictionary (M2's statement, callee level, sp = SPF) ==== *)
    pose proof ZD2 as [_ _ _ _ GD _ _ _ _ _].
    eapply evt_cut.
    { eapply (GD (bmap (d_blocks d) LBL) HA m FR fc) with (lo := ac_lo F) (dcap := 32768) (jl := jl) (junk := j3);
        [ exact SREP
        | unfold zd_pre, ZD_STACK_U; rewrite !unsigned_lit by (clear -ALO CE AL AH AAB AB47; lia); split; [exact MEMI|]; split; [exact ST|];
          split; [clear - ALO; lia|]; split; [clear -A16; Z.div_mod_to_equations; lia|]; split; [exact X1E| exact FRM]
        | unfold stk_apart; rewrite unsigned_lit by (clear -ALO CE AL AH AAB AB47; lia);
          eapply Forall_impl; [| exact SIV]; intros [l h] (H1 & H2 & _); cbn [fst snd] in *; right; clear - H2 CE; lia
        | exact J3
        | lia
        | clear - Z1; lia
        | exact DLW
        | clear -A16; Z.div_mod_to_equations; lia
        | right; clear - Z4 CE ALO; lia
        | rewrite unsigned_lit by (clear -ALO CE AL AH AAB AB47; lia); lia
        | intros a Ha; split; intros X;
            [ destruct Ha as [Ha|Ha];
              [ unfold fp_strm in X; change (Z.of_N SIZEOF_z_stream) with 112 in X; rewrite EPV in X; clear - X Ha DSB SBSZ; lia
              | destruct (FPA a (or_introl X)) as [R _]; clear - R Ha CE ALO; lia ]
            | destruct Ha as [Ha|Ha];
              [ destruct X as (b0 & blk0 & Hb0 & Hblk0 & R0);
                pose proof (bmap_In _ _ _ _ Hblk0) as IB;
                assert (IBL : In blk0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact IB);
                destruct (sf_blk _ _ _ SF3 (A3 + 16, A3 + 16 + 32768) blk0 (or_introl eq_refl) IBL (lbl_not_tail st (ac_lb F) LA LBL m blk0 HP IB)) as [Y|Y];
                  cbn [fst snd] in Y; clear - Y R0 Ha; lia
              | destruct (FPA a (or_intror X)) as [R _]; clear - R Ha CE ALO; lia ] ]
        | right; clear - Z4 CE ALO; lia
        | exact GE ]. }
    cbv beta. intros ms5 PO5.
    destruct (deflateGetDictionary_m ds) as [rcv dd] eqn:EGD.
    destruct PO5 as (u0 & u1 & u2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & u3 & u4 & u5 & u6 & fc5 & m5 & -> & FRM5 & RCR & MU5 & WM5 & MEMI5 & ST5 & SREP5 & DLC5 & DDL & DDB & junk' & DP5).
    apply evt_done.
    rewrite unsigned_lit in ST5, MU5 by (clear -ALO CE AL AH AAB AB47; lia). cbn [app] in MU5.
    assert (DLR : 0 <= zlength dd <= 32768) by (clear - DDL; zlen7; lia).
    set (W5 := [(A3 + 16, A3 + 16 + 32768); (ac_sp F + 264, ac_sp F + 264 + 4); (ac_lo F, ac_sp F)]) in MU5.
    (* the dictionary at m5: the copied bytes, then junk; as one CB 32768 cell for the scratch layer *)
    assert (DICTB5 : bytes_at psegs m5 (A3 + 16) (to_bytes dd)).
    { apply (rw_cells_CB_bytes7 m5 (A3 + 16) (length dd)). exact (proj1 (proj1 (rw_cells_app psegs m5 _ [_] [_]) DP5)). }
    destruct (CB2_merge7 m5 (A3 + 16) _ _ _ _ 32768 DP5) as (j3n & DICT5').
    { apply Nat2Z.inj. rewrite Nat2Z.inj_add, Z2Nat.id by (unfold zlength in *; lia).
      assert (E32 : Z.of_nat 32768 = 32768) by (vm_compute; reflexivity). rewrite E32. unfold zlength in *. lia. }
    clear DP5.
    (* ---- V and the constant band at m5 ---- *)
    assert (V5 : VAT psegs m5 (ac_sp F + P_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU5| exact WM5| rewrite vcells_size; subst W5; unfold P_V_OFF; try unfold VSIZE; cbn; clear - Z4 CE ALO; lia]. }
    assert (BAND5 : PCONSTS_any F m5).
    { eapply pconsts_transport; [exact BAND| exact MU5| exact WM5| | |]; subst W5; unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; cbn; clear - Z4 CE ALO; lia. }
    (* ---- the scratch layer at m5: sc_dict holds the dictionary, sc_in / sc_out untouched ---- *)
    assert (WA5 : warm W5 (ac_lo F) (ac_sp F + P_LOCALS_OFF) S).
    { subst W5. unfold P_LOCALS_OFF. apply warm_cons_scr; [left; reflexivity|]. apply warm_cons_stk; [lia| lia|]. apply warm_cons_stk; [lia| lia|]. apply warm_nil. }
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN1L) as (B1 & B2 & B3 & B4 & B5). cbn in B1, B2, B3, B4, B5.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN2L) as (G1 & G2 & G3 & G4 & G5). cbn in G1, G2, G3, G4, G5.
    pose proof (scr_last_sep st (ac_lb F) LA LBL LA0 m _ _ _ _ _ HP ELA ltac:(apply in_or_app; right; right; left; reflexivity)) as D13. cbn in D13.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    assert (NE32 : blk_id (p3, A3, 32784) <> blk_id (p2, A2, 16400)).
    { rewrite ELA in ND. replace (LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]) with ((LA0 ++ [(p4, A4, 32784); (p3, A3, 32784)]) ++ [(p2, A2, 16400); (p1, A1, 8208)]) in ND by (rewrite <- app_assoc; reflexivity).
      rewrite !map_app in ND. pose proof (nodup_mid _ _ _ _ ND) as ND2. rewrite <- !map_app in ND2.
      exact (nodup_map_split blk_id _ _ _ _ ND2 ltac:(apply in_or_app; right; right; left; reflexivity) (or_introl eq_refl)). }
    pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP IN3L IN2L NE32) as D23. cbn in D23.
    clear ND.
    assert (J15 : rw_cells psegs m5 (A1 + 16) [CB 8192 j1]).
    { eapply rw_cells_transport; [exact J1| exact MU5| exact WM5|]. change (Z.of_nat (cells_size [CB 8192 j1])) with 8192. subst W5. cbn [disjoint_from]. clear - D13 B4 Z4 CE ALO. lia. }
    assert (J25 : rw_cells psegs m5 (A2 + 16) [CB 16384 j2]).
    { eapply rw_cells_transport; [exact J2| exact MU5| exact WM5|]. change (Z.of_nat (cells_size [CB 16384 j2])) with 16384. subst W5. cbn [disjoint_from]. clear - D23 G4 Z4 CE ALO. lia. }
    assert (SCC5 : rw_cells psegs m5 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]).
    { eapply (statics_ptrs_frame_arm _ (ac_lo F) (ac_sp F + P_LOCALS_OFF) _ st (ac_lb F) LA LBL m m5 WA5 HP SI3 CE MU5 WM5); [exact SCC| cbn; lia]. }
    assert (SCR5 : scratch_ok m5 d LA).
    { split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3n.
      split; [exact ELA|]. split; [exact SCC5|]. split; [exact J15|]. split; [exact J25|]. exact DICT5'. }
    (* stdout's FILE and buffer are image cells, apart from W5 *)
    assert (SO5 : stdout_file m5 (ps_so st)).
    { destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
      exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| auto]]].
      - eapply rw_cells_transport; [exact F1| exact MU5| exact WM5|]. unfold file_cells. subst W5. cbn. clear - Z4 Z5 CE ALO AL. lia.
      - eapply rw_cells_transport; [exact F3| exact MU5| exact WM5|]. subst W5. cbn. clear - Z4 Z5 CE ALO AL. lia. }
    assert (MC5 : MINVC F d st m5 c).
    { eapply (minvc_close_arm LIB hpP LR_FRAME LR_VM F d d st st m m5 W5 S c c LA LBL errv);
        [ exact V | exact REL | exact WF | exact CH | exact HP | exists HA; exact LRX | exact ALLOCINJ | exact PAY | exact CFG | exact IB1 | exact IB2 | exact IB3
        | exact ERR | exact UP | exact UR | exact AUX | exact AOK | exact BAND5 | exact MU5 | exact WM5 | exact WA5 | exact SI3 | exact MEMI5 | exact ST5 | exact SO5 | reflexivity
        | exact SCR5 | exact V5 | exact REL | exact WF | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
        | reflexivity | reflexivity ]. }
    assert (SD24m5 : rw_cells psegs m5 (PDSL_STATICS + 24) [C8 (Z_to_bv 64 (A3 + 16))]).
    { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SDC| exact MU5| exact WM5| subst W5; cbn; clear - Z4 Z5 CE ALO; lia]. }
    assert (PR5 : presP F (fun a => ac_sp F + P_S_OFF <= a < ac_sp F + P_S_OFF + 4) m m5).
    { eapply (presP_dgd F st LA LBL m m5 W5 S); [exact HP| exact AOK| exact MU5| exact WM5| | exact SI3].
      subst W5. unfold P_S_OFF. constructor; [right; right; left; reflexivity|]. constructor; [cbn; right; left; lia|]. constructor; [cbn; left; lia| constructor]. }
    (* ---- the post ---- *)
    unfold dgd_postO. rewrite EGD.
    exists u0, u1, u2, r1, r2, r3, r4, r5, r6, r7, u3, u4, u5, u6, fc5, m5.
    split; [reflexivity|]. split; [exact FRM5|]. split; [exact RCR|].
    split; [exact MC5|]. split; [unfold P_S_OFF; exact DLC5|]. split; [exact DDL|]. split; [exact DDB|].
    split; [exact SD24m5|]. split; [exact DICTB5| exact PR5].
  Qed.

  (** THE SITE (text md5         ,          's r2 of        with the range premise) at the concrete instance *)
  Theorem deflateGetDictionary_siteO_r2_proof : deflateGetDictionary_siteO_r2_stmt LIB hpP.
  Proof. exact deflateGetDictionary_siteO_r2_core. Qed.
End DgdSiteProof.

Check deflateGetDictionary_siteO_r2_proof.
(* Print Assumptions: checks/PA_dgd.v (kept out of this file, speed gate    ) *)
