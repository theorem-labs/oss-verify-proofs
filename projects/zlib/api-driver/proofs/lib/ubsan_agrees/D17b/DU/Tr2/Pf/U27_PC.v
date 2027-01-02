(*                        for           (U_A27 OPWALK segment C; split                                          ): UBSan arm 27
   [mutate] on the r2 UBSan pin, from target_run+0x2004 with dsl_dup's dsl_zalloc GRANTED (the (true, _) case of du
   zalloc_siteA_r2's post, at sp = SPF) through          's tr_C1 (memcpy, flip / dsl_fill / none, the kind string, the dsl_note
   call, ra target_run+0x28f4) and          's mut_DEU (note / report / hput / join) to AtJoin.
   Model: the [Some copy] branch of op_mutateD (DslZlibD l.125-142) at d5 = zgrant d4 pz (16 + newn), copy = U27_ML.mut_dup newn bs.
   Entry facts = what segment B (        , mut_phB) holds after the zalloc call: the opened invariant and frame / slot facts
   BEFORE the call (at d4 / st4 / m4 / v4), and the granted post's pieces (zsite_common at m5 plus the true-branch facts).
   Module D17b.DU.Tr2.Pf.U27_PC. Imports: built       modules;          's published U27_WA / WB / WC / G2 and my U27_ML
   (published,     copies until placed);          's U27_PDE (mut_DEU) once published. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_fr_lib P_fr_core P_fr_note P_fr_mut2 P_fr_mut4 PA_fr_lib PA_model P_vnote.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_zalloc_spec_r2 zalloc_siteA_r2 u8_pre_ofA_r2
  note_siteG_r2 report_siteGP_r2 acct_tailK_r2 acct_post_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm U_u8 H_fill.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require Import U27_WA U27_WB U27_WC U27_G2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require U27_ML.   (* qualified only: DU PA_mut also has a mut_line *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require Import U27_PCS.   (* the statement *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require U27_PDE.   (*          's mut_DEU, used qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require PSpMD.   (* implM_prefix / implMD_ret_bind / implMD_pure_bind, used qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require PA_hnO.   (* rw_cells_presP_keepO, used qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require u8_pre_ofA_r2_proof.   (* the PROVED u8_pre site *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import SpinePure ArmKitP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** a one-band cell list is its bytes *)
Lemma rw_cells_CB_bytes27 : forall m A n (bs : list byte), rw_cells psegs m A [CB n bs] -> bytes_at psegs m A bs.
Proof. intros m A n bs [[_ HB] _]. cbn [cells_bytes cbytes] in HB. rewrite app_nil_r in HB. exact HB. Qed.

(** an arena chain pairs its D-state list with its block list one to one *)
Lemma arena_chain_len27 : forall m head (ar : list (bptr * Z)) LA, arena_chain psegs m head ar LA -> length ar = length LA.
Proof.
  intros m head ar. revert head. induction ar as [|[b0 t] ar IH]; intros head [|[[b' A] sz] LA] CH; cbn in CH |- *; try contradiction; [reflexivity|].
  destruct CH as (_ & _ & _ & _ & _ & next & _ & CH'). f_equal. exact (IH next LA CH').
Qed.

(** DU P_infO_lib.implMD_bind_assoc17 (   , restated) *)
Lemma implMD_bind_assoc27 : forall {A B C} (m0 : MD PState bptr DslZlib.zt DslZlib.zobj A) (g : A -> MD PState bptr DslZlib.zt DslZlib.zobj B)
    (f : B -> MD PState bptr DslZlib.zt DslZlib.zobj C) (d : DS) st Q ms,
  implM psegs (bindD m0 (fun a => bindD (g a) f) d) st Q ms -> implM psegs (bindD (bindD m0 g) f d) st Q ms.
Proof. intros A B C m0 g f d st Q ms H. unfold bindD in *. apply implM_bind_assoc. exact H. Qed.

(** a smaller window keeps more (presP is antitone in the window) *)
Lemma presP_mono27 {rc : runConstT} : forall F (W W' : Z -> Prop) m m', presP F W m m' -> (forall a, W a -> W' a) -> presP F W' m m'.
Proof.
  intros F W W' m m' PR HW a Ha HC. apply PR; [exact Ha|]. unfold pclient in *.
  destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2; apply HW; exact X]| right; exact HC].
Qed.

(**           A27_G3.dinv_sd_rng / mf_sd_rng (   , restated): dsl_fill moves only the rng *)
Lemma dinv_sd_rng27 : forall (d : DS) x, dinv d -> 0 <= x < 2^64 -> dinv (sd_rng d x).
Proof. intros d x DI XR. destruct DI as [W L A H0 HB HID]. constructor; dvcbn; try assumption. destruct W; constructor; dvcbn; try assumption. Qed.
Lemma mf_sd_rng27 : forall k (d d1 : DS) x, mf k d d1 -> mf k d (sd_rng d1 x).
Proof. intros k d d1 x MF. destruct MF; constructor; dvcbn; assumption. Qed.

(** 11-15 P_fr_mut.v l.559 /           A27_G2.nodup_mid_ne (   , restated) *)
Lemma nodup_mid_ne27 {X Y} (f : X -> Y) : forall (l1 l2 : list X) x b, List.NoDup (map f (l1 ++ x :: l2)) -> In b (l1 ++ l2) -> f b <> f x.
Proof.
  intros l1 l2 x b ND IN E. revert ND IN. induction l1 as [|y l1 IH]; cbn; intros ND IN.
  - inversion ND as [|z l NIN ND']; subst. apply NIN. rewrite <- E. apply in_map. exact IN.
  - inversion ND as [|z l NIN ND']; subst. destruct IN as [<-|IN].
    + apply NIN. rewrite map_app. cbn. apply in_or_app. right. left. symmetry. exact E.
    + exact (IH ND' IN).
Qed.

Section U27PC.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** the laws (D17b/DU/Tr2/ArmStmtP.arm_machP fields,    ):          's U27_PDE Section texts (mut_DEU's 14 hypotheses, same
      names and order) with LR_ARENA (field lr_arena) after LR_VM and LR_BYTES (field lr_bytes) after LR_FILE. The lemma
      [mut_phC] is closed by [Proof using] over exactly these 16, in this order. *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
    d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  Hypothesis LR_CLEAR : forall m d ps LA LBL i, librep m d ps LA LBL -> lib_payload (h_p (nthN i (d_h d) h_empty)) = false ->
    librep m (hclr i d) (set_nthN i ps 0) LA LBL.
  Hypothesis LR_FILE : lr_file_stmt librep.
  Hypothesis LR_BYTES : forall m d ps LA LBL i o bs, librep m d ps LA LBL -> (i < 16)%N ->
    h_p (nthN i (d_h d) h_empty) = Some o -> (o = ZO_raw bs \/ o = ZO_zbuf bs) ->
    h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegs m (nthN i ps 0) (to_bytes bs)
    /\ exists p A t, In (p, A, t) (lib_arena LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
    (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
    /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
    /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Hypothesis LR_ZSTRM : forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
    lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arena LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t.
  Hypothesis LR_HP_SOME : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv.
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.
  Hypothesis AM_KILL_DEF : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
    kill_stmtP librep hp P_DEFLATE_END (zkill_def z ds) pv F i d.
  Hypothesis AM_KILL_INF : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
    kill_stmtP librep hp P_INFLATE_END (zkill_inf z st) pv F i d.
  Hypothesis TW : towrite_stmt.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis report_siteGP_r2 : report_siteGP_r2_stmt.
  Hypothesis acct_post_t3788_r2 : acct_post_t3788_r2_stmt librep hp.

  #[local] Abbreviation AINVx := (AINV librep hp).

  (* ==================================================================== *)
  (** ** the GROW state (DU port of          's A27_G2 Section ArmG2,      GOPEN, fresh_disjoint, ainv_close_grow,
         presP_of_grow; the fresh block's size written 16 + n as du zalloc_siteA_r2's post writes it) *)
  (* ==================================================================== *)
  (** between dsl_dup's granted dsl_zalloc and the first note: librep still at the OLD state [dB] and list [LA] *)
  Definition GOPENU (F : actxP) (dB d : DS) (s : PState) (m : mem) (c : vmc) (LA LBL : list block) (errv : word) (p : bptr) (A n : Z) : Prop :=
      VAT psegs m (ac_sp F + P_V_OFF) c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d
      /\ PCONSTS_any F m
      /\ (exists next, rw_cells psegs m A [C8 (Z_to_bv 64 next); C8 (Z_to_bv 64 (16 + n))] /\ arena_chain psegs m next (d_arena dB) LA)
      /\ scratch_ok m dB LA
      /\ RHEAP s (ac_lb F ++ ((p, A, 16 + n) :: LA) ++ LBL) m /\ librep m dB (pws c) LA LBL
      /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d
      /\ stdout_file m (ps_so s)
      /\ bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))
      /\ blk_addr (ac_buf F) <= ac_cfg F /\ ac_cfg F + zlength (d_cfg d) <= ac_pay F /\ ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
      /\ rw_cells psegs m RERRNO [C4 errv] /\ stdout_ptr_cells m /\ prelro_cells0 m
      /\ mem_inv psegs m /\ stk psegs m (ac_lo F) (ac_sp F) /\ rauxv_ok m (ac_ab F)
      /\ mv_arena c = A /\ 0 < A /\ 0 <= n <= 65536
      /\ d_arena d = (p, 16 + n) :: d_arena dB /\ d_h d = d_h dB /\ d_t d = d_t dB /\ d_blocks d = d_blocks dB
      /\ d_prog d = d_prog dB /\ d_cfg d = d_cfg dB.

  (** blocks of the old lists are disjoint from the fresh block (A27_G2.fresh_disjoint) *)
  Lemma fresh_disjointU : forall F s LA LBL m p A t b0,
    RHEAP s (ac_lb F ++ ((p, A, t) :: LA) ++ LBL) m -> In b0 (LA ++ LBL) \/ In b0 (ac_lb F) ->
    blk_addr b0 + blk_size b0 <= A \/ A + t <= blk_addr b0.
  Proof.
    intros F s LA LBL m p A t b0 HP Hb.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    assert (HbL : In b0 (ac_lb F ++ ((p, A, t) :: LA) ++ LBL)).
    { destruct Hb as [Hb|Hb]; [| apply in_or_app; left; exact Hb].
      apply in_or_app; right. apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [apply in_or_app; left; right; exact Hb| apply in_or_app; right; exact Hb]. }
    assert (NE : blk_id (p, A, t) <> blk_id b0).
    { destruct Hb as [Hb|Hb].
      - intros E. rewrite map_app in ND. cbn [map app] in ND. apply List.NoDup_app_remove_l in ND. inversion ND as [|x l NI ND']; subst.
        apply NI. rewrite E. apply in_map. exact Hb.
      - intros E. exact (nodup_mid_ne27 blk_id (ac_lb F) (LA ++ LBL) (p, A, t) b0 ND ltac:(apply in_or_app; left; exact Hb) (eq_sym E)). }
    pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; left; reflexivity) HbL NE) as DJ.
    cbn in DJ. lia.
  Qed.

  (** closing the GROW state: the fresh block joins the representation (A27_G2.ainv_close_grow) *)
  Lemma ainv_close_growU : forall F (dB d d2 : DS) st m m2 W (c c2 : vmc) LA LBL errv (p : bptr) (A n : Z),
    pactx_ok F -> GOPENU F dB d st m c LA LBL errv p A n ->
    munch W m m2 -> wmono psegs m m2 -> wgrowP W (ac_lo F) (ac_sp F) (ac_sp F + P_V_OFF) A n ->
    mem_inv psegs m2 -> stk psegs m2 (ac_lo F) (ac_sp F) ->
    VAT psegs m2 (ac_sp F + P_V_OFF) c2 -> vm_rel hp (ac_pay F) (ac_cfg F) d2 c2 -> vm_wf d2 -> mv_arena c2 = A -> mv_h c2 = mv_h c ->
    d_arena d2 = d_arena d -> d_h d2 = d_h d -> d_t d2 = d_t d -> d_blocks d2 = d_blocks d ->
    d_prog d2 = d_prog d -> d_cfg d2 = d_cfg d -> d_sched32 d2 = d_sched32 d -> d_alloc_n d2 = d_alloc_n d ->
    AINVx F d2 st m2 c2 ((p, A, 16 + n) :: LA) LBL errv.
  Proof.
    intros F dB d d2 st m m2 W c c2 LA LBL errv p A n AOK GO MU WM WG MI2 ST2 V2 REL2 WF2 EAR EHV EA EH ET EB EP EC ES EN.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF, VSIZE in *.
    destruct GO as (V1 & REL1 & WF1 & BAND1 & (next & HC & CH1) & SC1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB1 & IB2 & IB3 & ERR1 & UP1 & UR1 & MI1 & ST1 & AUX1
                     & EA1 & AP & NR & DA & DH & DT & DBL & DP & DC).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 ltac:(apply in_or_app; right; apply in_or_app; left; left; reflexivity)) as (BA1 & BA2 & BA3 & BA4 & BA5).
    cbn [blk_addr blk_size fst snd] in BA1, BA2, BA3, BA4, BA5.
    assert (ABO : arena_blocks_of dB LA) by (eapply arena_chain_blocks_of; exact CH1).
    (* cells inside a block of the old lists survive *)
    assert (TBLK : forall b0 A0 cs, In b0 (LA ++ LBL) -> blk_addr b0 <= A0 -> A0 + Z.of_nat (cells_size cs) <= blk_addr b0 + blk_size b0 ->
                   rw_cells psegs m A0 cs -> rw_cells psegs m2 A0 cs).
    { intros b0 A0 cs Hb B1 B2 H.
      assert (HbL : In b0 (ac_lb F ++ ((p, A, 16 + n) :: LA) ++ LBL)).
      { apply in_or_app; right. apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [apply in_or_app; left; right; exact Hb| apply in_or_app; right; exact Hb]. }
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 HbL) as (Q1 & _ & _ & Q4 & _).
      pose proof (fresh_disjointU F st LA LBL m p A (16 + n) b0 HP1 (or_introl Hb)) as DJ.
      eapply rw_cells_transport; [exact H| exact MU| exact WM|]. eapply wgrowP_disjoint; [exact WG| lia| lia| lia]. }
    #[local] Ltac img WG := eapply wgrowP_disjoint; [exact WG| cbn; lia| cbn; lia| cbn; lia].
    unfold AINV.
    split; [exact V2|]. split; [exact REL2|]. split; [exact WF2|].
    split. { destruct BAND1 as (af & rp & BD1 & BD2 & BD3). exists af, rp. unfold PCONSTS, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF in *. split; [|split].
             - eapply rw_cells_transport; [exact BD1| exact MU| exact WM| img WG].
             - eapply rw_cells_transport; [exact BD2| exact MU| exact WM| img WG].
             - eapply rw_cells_transport; [exact BD3| exact MU| exact WM| rewrite const_cellsB_size; img WG]. }
    split. { rewrite EAR, EA, DA. cbn [arena_chain].
             split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact AP|]. split; [lia|]. exists next. split.
             - eapply rw_cells_transport; [exact HC| exact MU| exact WM| img WG].
             - eapply arena_chain_keep; [| exact CH1]. intros b0 A0 cs Hb Ba Bb H. apply (TBLK b0); [apply in_or_app; left; exact Hb| exact Ba| exact Bb| exact H]. }
    split. { pose proof SC1 as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
             unfold scratch_ok. rewrite ET, DT. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
             exists ((p, A, 16 + n) :: LA0), p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [rewrite ELA; reflexivity|].
             assert (INL : forall b0, In b0 [(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> In b0 (LA ++ LBL)).
             { intros b0 Hb. apply in_or_app. left. rewrite ELA. apply in_or_app. right. right. exact Hb. }
             split; [eapply rw_cells_transport; [exact SCC| exact MU| exact WM| unfold PDSL_STATICS; img WG]|].
             split. { apply (TBLK (p1, A1, 8208)); [apply INL; cbn; tauto| cbn [blk_addr fst snd]; lia| change (Z.of_nat (cells_size [CB 8192 j1])) with 8192; cbn [blk_addr blk_size fst snd]; lia| exact J1]. }
             split. { apply (TBLK (p2, A2, 16400)); [apply INL; cbn; tauto| cbn [blk_addr fst snd]; lia| change (Z.of_nat (cells_size [CB 16384 j2])) with 16384; cbn [blk_addr blk_size fst snd]; lia| exact J2]. }
             apply (TBLK (p3, A3, 32784)); [apply INL; cbn; tauto| cbn [blk_addr fst snd]; lia| change (Z.of_nat (cells_size [CB 32768 j3])) with 32768; cbn [blk_addr blk_size fst snd]; lia| exact J3]. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP1| exact MU| exact WM|].
             eapply Forall_impl; [| exact WG]. intros [l h] X. unfold rclient_write_ok. cbn [fst snd] in X |- *.
             destruct X as [X|[X|X]]; [left; lia| left; lia| right; right]. exists (p, A, 16 + n). split; [apply in_or_app; right; apply in_or_app; left; left; reflexivity| cbn [blk_addr blk_size fst snd]; lia]. }
    split. { unfold pws. rewrite EHV. fold (pws c).
             apply (LR_ARENA m2 d2 (pws c) LA LBL dB p A (16 + n)); [rewrite EA; exact DA| rewrite EH; exact DH| rewrite ET; exact DT| rewrite EB; exact DBL|].
             apply (LR_FRAME m m2 dB (pws c) LA LBL LR1); [| exact ABO].
             intros a Ha. apply MU. unfold PLIB_W_LO, PLIB_W_HI in Ha.
             assert (R : 0 <= a < 2^64 /\ ((exists b0, In b0 (LA ++ LBL) /\ blk_addr b0 <= a < blk_addr b0 + blk_size b0) \/ PLIB_W_LO <= a < PLIB_W_HI)).
             { destruct Ha as [(b0 & Hb & Hr)|[(b0 & Hb & Hr)|Ha]].
               - assert (HbL : In b0 (ac_lb F ++ ((p, A, 16 + n) :: LA) ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb).
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 HbL) as (Q1 & _ & _ & Q4 & _).
                 split; [lia|]. left. exists b0. split; [apply in_or_app; right; exact Hb| exact Hr].
               - apply in_lib_arena in Hb. assert (HbL : In b0 (ac_lb F ++ ((p, A, 16 + n) :: LA) ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; right; exact Hb).
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 HbL) as (Q1 & _ & _ & Q4 & _).
                 split; [lia|]. left. exists b0. split; [apply in_or_app; left; exact Hb| exact Hr].
               - split; [unfold PLIB_W_LO, PLIB_W_HI in Ha; lia|]. right. exact Ha. }
             destruct R as [Ra R]. rewrite wa_unsigned by lia.
             destruct R as [(b0 & Hb & Hr)|R].
             + assert (HbL : In b0 (ac_lb F ++ ((p, A, 16 + n) :: LA) ++ LBL)).
               { apply in_or_app; right. apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [apply in_or_app; left; right; exact Hb| apply in_or_app; right; exact Hb]. }
               pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 HbL) as (Q1 & _ & _ & Q4 & _).
               pose proof (fresh_disjointU F st LA LBL m p A (16 + n) b0 HP1 (or_introl Hb)) as DJ.
               eapply wgrowP_outside; [exact WG| lia| lia| lia].
             + unfold PLIB_W_LO, PLIB_W_HI in R. eapply wgrowP_outside; [exact WG| lia| lia| lia]. }
    split. { unfold allocinj_cells in AEF1 |- *. rewrite EC, ES, EN. destruct AEF1 as (Q1 & Q2 & Q3 & rest & LRr & Q4). unfold PAEF_BLOCK, PAEF_EXT in *.
             split; [eapply rw_cells_transport; [exact Q1| exact MU| exact WM| img WG]|].
             split; [eapply rw_cells_transport; [exact Q2| exact MU| exact WM| img WG]|].
             split; [eapply rw_cells_transport; [exact Q3| exact MU| exact WM| img WG]|].
             exists rest. split; [exact LRr|]. eapply rw_cells_transport; [exact Q4| exact MU| exact WM|].
             change (Z.of_nat (cells_size [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])) with 4096. img WG. }
    split. { destruct SO1 as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6). exists flags, mode, tail, bufbytes.
             split; [eapply rw_cells_transport; [exact F1| exact MU| exact WM| img WG]|]. split; [exact F2|].
             split; [eapply rw_cells_transport; [exact F3| exact MU| exact WM| change (Z.of_nat (cells_size [CB 1024 bufbytes])) with 1024; img WG]| auto]. }
    assert (TB : forall A0 bs, bytes_at psegs m A0 bs -> blk_addr (ac_buf F) <= A0 -> A0 + Z.of_nat (length bs) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
                 bytes_at psegs m2 A0 bs).
    { intros A0 bs H B1 B2.
      pose proof (fresh_disjointU F st LA LBL m p A (16 + n) (ac_buf F) HP1 (or_intror INB)) as DJ.
      eapply bytes_at_transport; [exact H| exact MU|]. eapply wgrowP_disjoint; [exact WG| lia| lia| lia]. }
    split. { rewrite EP. apply (TB _ _ PAY1); [unfold zlength in *; lia| rewrite to_bytes_length; unfold zlength in *; lia]. }
    split. { rewrite EC. apply (TB _ _ CFG1); [unfold zlength in *; lia| rewrite to_bytes_length; unfold zlength in *; lia]. }
    rewrite EP, EC. split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { unfold RERRNO in *. eapply rw_cells_transport; [exact ERR1| exact MU| exact WM| img WG]. }
    split. { destruct UP1 as [U1 U2]. unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *.
             split; [eapply rw_cells_transport; [exact U1| exact MU| exact WM| img WG]| eapply rw_cells_transport; [exact U2| exact MU| exact WM| img WG]]. }
    split. { unfold prelro_cells0, PRELRO_LO, PRELRO_HI in *. intros a Ha. rewrite <- (UR1 a Ha). apply MU. unfold wz. rewrite unsigned_lit by lia.
             eapply wgrowP_outside; [exact WG| lia| lia| lia]. }
    split; [exact MI2|]. split; [exact ST2|].
    eapply rauxv_ok_frame; [exact AUX1| exact MU| exact WM|].
    eapply Forall_impl; [| exact WG]. intros [l h] X. unfold VSIZE in X. cbn [fst snd] in X |- *. unfold RAUXV_CELL. lia.
  Qed.

  (** the client's view survives edits confined to the stack below SPF, V and the fresh block's payload (A27_G2.presP_of_grow) *)
  Lemma presP_of_growU : forall F st LA LBL m m' W p A n,
    pactx_ok F -> RHEAP st (ac_lb F ++ ((p, A, 16 + n) :: LA) ++ LBL) m ->
    munch W m m' -> wmono psegs m m' -> wgrowP W (ac_lo F) (ac_sp F) (ac_sp F + P_V_OFF) A n ->
    presP F (winArmP F) m m'.
  Proof.
    intros F st LA LBL m m' W p A n AOK HP MU WM WG a Ha HC. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.
    unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF, VSIZE in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; left; reflexivity)) as (BA1 & BA2 & BA3 & BA4 & BA5).
    cbn [blk_addr blk_size fst snd] in BA1, BA2, BA3, BA4, BA5.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    unfold pclient, winArmP, PRELRO_LO, GLOBALS_TOP, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF, P_SAVES_OFF in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - eapply wgrowP_outside; [exact WG| lia| unfold VSIZE; lia| lia].
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _).
      pose proof (fresh_disjointU F st LA LBL m p A (16 + n) b HP (or_intror Hb)) as DJ.
      eapply wgrowP_outside; [exact WG| lia| unfold VSIZE; lia| lia].
    - eapply wgrowP_outside; [exact WG| lia| unfold VSIZE; lia| lia].
  Qed.

  (** the GROW state from the opened invariant before dsl_zalloc and the granted post of du zalloc_siteA_r2 (at sp = SPF) *)
  Lemma gopenU_of_post : forall F (d4 : DS) st4 st5 m4 m5 (v4 : vmc) LA LBL errv errv' (pz : bptr) A n,
    pactx_ok F -> AINVx F d4 st4 m4 v4 LA LBL errv -> 0 <= n <= 65536 ->
    zsite_common F st4 st5 d4 LA LBL (ac_sp F) m4 m5 errv' -> rblock_range A (16 + n) ->
    VAT psegs m5 (ac_sp F + P_V_OFF) (zgrow_c v4 A (16 + n)) ->
    vm_rel hp (ac_pay F) (ac_cfg F) (zgrant d4 pz (16 + n)) (zgrow_c v4 A (16 + n)) -> vm_wf (zgrant d4 pz (16 + n)) ->
    arena_chain psegs m5 A (d_arena (zgrant d4 pz (16 + n))) ((pz, A, 16 + n) :: LA) ->
    scratch_ok m5 (zgrant d4 pz (16 + n)) ((pz, A, 16 + n) :: LA) ->
    RHEAP st5 (ac_lb F ++ ((pz, A, 16 + n) :: LA) ++ LBL) m5 -> librep m5 d4 (pws v4) LA LBL ->
    GOPENU F d4 (zgrant d4 pz (16 + n)) st5 m5 (zgrow_c v4 A (16 + n)) LA LBL errv' pz A n.
  Proof.
    intros F d4 st4 st5 m4 m5 v4 LA LBL errv errv' pz A n AOK AI NR ZC RB V5 REL5 WF5 CH5 SC5 HP5 LR5.
    destruct AI as (V4 & REL4 & WF4 & BAND4 & CH4 & SC4 & HP4 & LR4 & AEF4 & SO4 & PAY4 & CFG4 & IB1 & IB2 & IB3 & ERR4 & UP4 & UR4 & MI4 & ST4 & AUX4).
    destruct ZC as (MI5 & ST5 & ERR5 & AUX5 & ESO & AEF5 & SO5 & PAY5 & CFG5 & UP5 & UR5 & FRM5 & PR5 & RP5).
    destruct RB as (RB1 & RB2 & RB3 & RB4 & RB5).
    pose proof (zgrantP_fields d4 pz (16 + n)) as (ZF1 & ZF2 & ZF3 & ZF4 & ZF5 & ZF6 & ZF7 & ZF8 & ZF9 & ZF10).
    change (zgrantP d4 pz (16 + n)) with (zgrant d4 pz (16 + n)) in ZF1, ZF2, ZF3, ZF4, ZF5, ZF6, ZF7, ZF8, ZF9, ZF10.
    unfold GOPENU.
    split; [exact V5|]. split; [exact REL5|]. split; [exact WF5|].
    split. { destruct BAND4 as (af & rp & BD1 & BD2 & BD3). exists af, rp. unfold PCONSTS, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF in *.
             split; [eapply FRM5; [exact BD1| lia| cbn; unfold P_V_OFF; lia]|].
             split; [eapply FRM5; [exact BD2| lia| cbn; unfold P_V_OFF; lia]|].
             eapply FRM5; [exact BD3| lia| rewrite const_cellsB_size; unfold P_V_OFF; lia]. }
    split. { rewrite ZF8 in CH5. cbn [arena_chain] in CH5. destruct CH5 as (_ & _ & _ & _ & _ & next & HC & CH').
             exists next. split; [exact HC| exact CH']. }
    split. { destruct SC4 as (_ & _ & _ & _ & LA0' & q1 & q2 & q3 & q4 & B1 & B2 & B3 & B4 & k1 & k2 & k3 & ELA4 & _).
             destruct SC5 as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
             destruct LA0 as [|b0 LA0''].
             - exfalso. cbn [app] in ELA. injection ELA as _ _ _ ELA'. rewrite ELA' in ELA4.
               apply (f_equal (@length block)) in ELA4. rewrite length_app in ELA4. cbn [length] in ELA4. lia.
             - cbn [app] in ELA. injection ELA as _ ELA'. rewrite ZF6 in T1, T2, T3, T4.
               unfold scratch_ok. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
               exists LA0'', p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3.
               split; [exact ELA'|]. split; [exact SCC|]. split; [exact J1|]. split; [exact J2| exact J3]. }
    split; [exact HP5|].
    split. { replace (pws (zgrow_c v4 A (16 + n))) with (pws v4) by (destruct v4; reflexivity). exact LR5. }
    split. { unfold allocinj_cells in AEF5 |- *. rewrite ZF3, ZF1, ZF2. exact AEF5. }
    split; [exact SO5|].
    split; [rewrite ZF4; exact PAY5|]. split; [rewrite ZF3; exact CFG5|].
    rewrite ZF3, ZF4. split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [exact ERR5|]. split; [exact UP5|]. split; [exact UR5|]. split; [exact MI5|]. split; [exact ST5|]. split; [exact AUX5|].
    split; [destruct v4; reflexivity|]. split; [lia|]. split; [lia|].
    split; [exact ZF8|]. split; [exact ZF5|]. split; [exact ZF6|]. split; [exact ZF7|]. split; [exact ZF4| exact ZF3].
  Qed.

  (* ==================================================================== *)
  (** ** from tr_C1's exit (the dsl_note call, ra target_run+0x28f4) through          's mut_DEU to AtJoin *)
  (* ==================================================================== *)
  Lemma phC_note : forall F (d0 d4 dG d8 : DS) (st5 : PState) (m0 m5 m8 : mem) (vG c8 : vmc) (LA LBL : list block) (errv' : word)
      (pz : bptr) (A : Z) (kfb : bool) (mode sn off newn lenS lenr mask c3 c4 kind : Z) (copy' : list Z)
      (y5 y6 y7 y28 y29 y30 y31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> frm0 fc -> GOPENU F d4 dG st5 m5 vG LA LBL errv' pz A newn ->
    dinv d8 -> mf 0 d0 d8 -> arm_room d0 -> d_n_ok d0 < d_budget d0 -> d_n_liberr d0 < d_budget d0 -> d_n_skip d0 < d_budget d0 ->
    presP F (winArmP F) m0 m5 ->
    rw_cells psegs m5 (ac_sp F + 144) [C8 (wz 27)] -> rw_cells psegs m5 (ac_sp F + 88) [C8 (wz sn)] ->
    rw_cells psegs m5 (ac_sp F + 264) [C8 (wz sn)] ->
    (exists scr, rw_cells psegs m5 (ac_sp F) [CB 48 scr]) -> (exists sc2, rw_cells psegs m5 (ac_sp F + 64) [CB 24 sc2]) ->
    (exists hl, rw_cells psegs m5 (ac_sp F + 272) [CB 232 hl]) -> (exists lc, rw_cells psegs m5 (ac_sp F + 1152) [CB 56 lc]) ->
    (* tr_C1's exit *)
    munch [(ac_sp F + 504 + 168, ac_sp F + 504 + 176); (A + 16, A + 16 + newn)] m5 m8 -> wmono psegs m5 m8 ->
    mem_inv psegs m8 -> stk psegs m8 (ac_lo F) (ac_sp F) ->
    VAT psegs m8 (ac_sp F + P_V_OFF) c8 -> vm_rel hp (ac_pay F) (ac_cfg F) d8 c8 -> vm_wf d8 -> mv_arena c8 = A -> mv_h c8 = mv_h vG ->
    d_arena d8 = d_arena dG -> d_h d8 = d_h dG -> d_t d8 = d_t dG -> d_blocks d8 = d_blocks dG ->
    d_prog d8 = d_prog dG -> d_cfg d8 = d_cfg dG -> d_sched32 d8 = d_sched32 dG -> d_alloc_n d8 = d_alloc_n dG ->
    bytes_at psegs m8 (A + 16) (to_bytes copy') -> zlength copy' = newn -> 0 < newn <= 65536 -> Forall (fun b => 0 <= b < 256) copy' ->
    kind = (if kfb then K_ZBUF else K_RAW) -> 0 <= mode < 3 -> 0 < sn < 2^64 -> 0 <= off < sn -> 0 <= lenS < 2^64 ->
    (mode = 2 -> lenr = lenS) -> 1 <= mask <= 255 ->
    implM psegs
      ((znote ps_so set_so_ps (U27_ML.mut_line kfb (Z.to_N mode) sn off lenr mask) ;;;
        zreport ps_so set_so_ps (DslBytes.s "  out"%string) 0 copy' ;;;
        _ <- DslPrimD.dsl_hput DslZlib.Lz (z_killD zkill_def zkill_inf) kind (Some (DslZlib.obj_of_kind kind copy')) newn ;;
        DslPrimD.ret DSL_OK) d8) st5
      (AtJoin librep hp F d0 m0)
      (MS (mkR (wz P27_RA_NOTE) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) y5 y6 y7 (wz newn) (wz off) (wz (ac_sp F + 504))
               (wz P27_FMT) (wz (kstr27 (Z.b2z kfb))) (wz mode) (wz sn) (wz off) (wz (m5_len mode lenS)) (wz mask)
               (wz mask) (wz lenS) (wz (Z.b2z kfb)) (wz c4) (wz c3) (wz mode) (wz sn) (wz (ac_sp F + P_VH_END))
               (wz (A + 16)) (wz kind) y28 y29 y30 y31)
          FR (wz U_DSL_NOTE27) fc None m8 (seg_rom psegs)).
  Proof.
    intros until fc.
    intros AOK FRM GO DINV8 MF8 ROOM NOK NLE NSK PR5 OP5 SN88 SN264 [scr S0] [sc2 S64] [hl S272] [lc SLC]
           MU WM MI8 ST8 V8 REL8 WF8 EA8 EHV EAR EH ET EB EP EC ES EN CPY CL NR CBY EK MR SNR OFR LSR LRS MKR.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof GO as (V1 & REL1 & WF1 & BAND1 & (next & HC & CH1) & SC1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB1 & IB2 & IB3 & ERR1 & UP1 & UR1
                      & MI1 & ST1 & AUX1 & EA1 & AP & NRG & DA & DH & DT & DBL & DP & DC).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 ltac:(apply in_or_app; right; apply in_or_app; left; left; reflexivity)) as (BA1 & BA2 & BA3 & BA4 & BA5).
    cbn [blk_addr blk_size fst snd] in BA1, BA2, BA3, BA4, BA5.
    assert (WG : wgrowP [(ac_sp F + 504 + 168, ac_sp F + 504 + 176); (A + 16, A + 16 + newn)] (ac_lo F) (ac_sp F) (ac_sp F + P_V_OFF) A newn).
    { unfold wgrowP, P_V_OFF, VSIZE. constructor; [cbn; lia|]. constructor; [cbn; lia| constructor]. }
    pose proof (ainv_close_growU F d4 dG d8 st5 m5 m8 _ vG c8 LA LBL errv' pz A newn AOK GO MU WM WG MI8 ST8 V8 REL8 WF8 EA8 EHV EAR EH ET EB EP EC ES EN) as AI8.
    assert (ZLOC : forall (i : N) (o : DslZlib.zobj), (i < 16)%N -> h_p (nthN i (d_h d4) h_empty) = Some o -> lib_payload (Some o) = true ->
                   exists p' A' t', In (p', A', t') (lib_arena LA) /\ A' + 16 <= nthN i (pws vG) 0 /\ nthN i (pws vG) 0 + 112 <= A' + t')
      by (intros i o Hi HPo LP; exact (LR_ZSTRM m5 d4 (pws vG) LA LBL i o LR1 Hi HPo LP)).
    assert (LA4 : (4 <= length LA)%nat).
    { destruct SC1 as (_ & _ & _ & _ & LA0 & q1 & q2 & q3 & q4 & B1 & B2 & B3 & B4 & k1 & k2 & k3 & ELA0 & _). rewrite ELA0, length_app. cbn [length]. lia. }
    unfold U27_ML.mut_line.
    replace (wz (A + 16)) with (wz (mv_arena c8 + 16)) by (rewrite EA8; reflexivity).
    eapply (U27_PDE.mut_DEU zkill_def zkill_inf librep hp LR_FRAME LR_VM LR_CLEAR LR_FILE LR_KINDS LR_ZSTRM LR_HP_SOME LR_HP_NONE AM_KILL_DEF AM_KILL_INF TW
              note_siteG_r2 report_siteGP_r2 acct_post_t3788_r2
              F d0 d8 st5 m0 m8 c8 ((pz, A, 16 + newn) :: LA) LBL errv' kfb mode sn off newn lenS lenr mask c3 c4 kind copy' pz (d_arena d4)
              y5 y6 y7 y28 y29 y30 y31 FR fc).
    - exact AOK.
    - exact AI8.
    - exact DINV8.
    - exact MF8.
    - exact ROOM.
    - exact NOK.
    - exact NLE.
    - exact NSK.
    - eapply presP_trans; [exact PR5|]. eapply (presP_of_growU F st5 LA LBL m5 m8 _ pz A newn); [exact AOK| exact HP1| exact MU| exact WM| exact WG].
    - eapply rw_cells_transport; [exact OP5| exact MU| exact WM| cbn; lia].
    - eapply rw_cells_transport; [exact SN88| exact MU| exact WM| cbn; lia].
    - eapply rw_cells_transport; [exact SN264| exact MU| exact WM| cbn; lia].
    - exists scr. eapply rw_cells_transport; [exact S0| exact MU| exact WM| cbn; lia].
    - exists sc2. eapply rw_cells_transport; [exact S64| exact MU| exact WM| cbn; lia].
    - exists hl. eapply rw_cells_transport; [exact S272| exact MU| exact WM| cbn; lia].
    - exists lc. eapply rw_cells_transport; [exact SLC| exact MU| exact WM| cbn; lia].
    - rewrite EAR, DA. reflexivity.
    - rewrite EA8. exact CPY.
    - exact CL.
    - exact NR.
    - exact CBY.
    - rewrite (arena_chain_len27 _ _ _ _ CH1). exact LA4.
    - intros j Hj Hn. unfold pws. rewrite EHV. fold (pws vG). rewrite EA8. rewrite EH, DH in Hn.
      destruct (h_p (nthN j (d_h d4) h_empty)) as [o|] eqn:EPo; [|congruence].
      destruct o as [bs|bs|z ds|z st0].
      + destruct (LR_BYTES m5 d4 (pws vG) LA LBL j (ZO_raw bs) bs LR1 Hj EPo (or_introl eq_refl)) as (_ & _ & p2 & A2 & t2 & IN2 & EW & T2).
        apply in_lib_arena in IN2. pose proof (fresh_disjointU F st5 LA LBL m5 pz A (16 + newn) (p2, A2, t2) HP1 (or_introl (in_or_app _ _ _ (or_introl IN2)))) as DJ.
        cbn [blk_addr blk_size fst snd] in DJ. rewrite EW. unfold zlength in T2. lia.
      + destruct (LR_BYTES m5 d4 (pws vG) LA LBL j (ZO_zbuf bs) bs LR1 Hj EPo (or_intror eq_refl)) as (_ & _ & p2 & A2 & t2 & IN2 & EW & T2).
        apply in_lib_arena in IN2. pose proof (fresh_disjointU F st5 LA LBL m5 pz A (16 + newn) (p2, A2, t2) HP1 (or_introl (in_or_app _ _ _ (or_introl IN2)))) as DJ.
        cbn [blk_addr blk_size fst snd] in DJ. rewrite EW. unfold zlength in T2. lia.
      + destruct (ZLOC j (ZO_def z ds) Hj EPo eq_refl) as (p2 & A2 & t2 & IN2 & L1 & L2).
        apply in_lib_arena in IN2. pose proof (fresh_disjointU F st5 LA LBL m5 pz A (16 + newn) (p2, A2, t2) HP1 (or_introl (in_or_app _ _ _ (or_introl IN2)))) as DJ.
        cbn [blk_addr blk_size fst snd] in DJ. lia.
      + destruct (ZLOC j (ZO_inf z st0) Hj EPo eq_refl) as (p2 & A2 & t2 & IN2 & L1 & L2).
        apply in_lib_arena in IN2. pose proof (fresh_disjointU F st5 LA LBL m5 pz A (16 + newn) (p2, A2, t2) HP1 (or_introl (in_or_app _ _ _ (or_introl IN2)))) as DJ.
        cbn [blk_addr blk_size fst snd] in DJ. lia.
    - intros j ob Hj HPo LP. unfold pws. rewrite EHV. fold (pws vG). rewrite EA8. rewrite EH, DH in HPo.
      destruct (ZLOC j ob Hj HPo LP) as (p2 & A2 & t2 & IN2 & L1 & L2).
      apply in_lib_arena in IN2. pose proof (fresh_disjointU F st5 LA LBL m5 pz A (16 + newn) (p2, A2, t2) HP1 (or_introl (in_or_app _ _ _ (or_introl IN2)))) as DJ.
      cbn [blk_addr blk_size fst snd] in DJ. lia.
    - exists ((pz, A, 16 + newn) :: LA), m5, d4, (pws vG), LBL.
      pose proof AI8 as (_ & _ & _ & _ & CH8 & _). split; [exact CH8|]. split; [exact LR1|]. rewrite ET, DT. reflexivity.
    - exact EK.
    - exact MR.
    - exact SNR.
    - exact OFR.
    - exact LSR.
    - exact LRS.
    - exact MKR.
    - exact FRM.
  Qed.

  (* ==================================================================== *)
  (** ** SEGMENT C *)
  (* ==================================================================== *)
  Lemma mut_phC : mut_phC_stmt zkill_def zkill_inf librep hp.
  Proof using LR_FRAME LR_VM LR_ARENA LR_CLEAR LR_FILE LR_BYTES LR_KINDS LR_ZSTRM LR_HP_SOME LR_HP_NONE AM_KILL_DEF AM_KILL_INF TW
              note_siteG_r2 report_siteGP_r2 acct_post_t3788_r2.
    unfold mut_phC_stmt.
    intros F d0 d4 st4 st5 m0 m4 m5 v4 LA LBL errv errv' pz A slot o bs p kfb mode sn off len mask newn c2 c3 c4 kind
           t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR fc
           AOK FRM AI4 DINV4 MF4 ROOM NOK NLE NSK PR4 OP4 SN88 SN264 [scr S0] [sc2 S64] [hl S272] [lc SLC]
           SLT EPo OKo EHN ESN SNR EPW SRC4 BSB (pb & Ab & tb & INLA & EPA & TBS)
           EK M3 OFR C2R C3R C4R ELEN EMASK ENEWN ZC RB LIVE V5 REL5 WF5 CH5 SC5 HP5 LR5 ZERO5.
    subst len mask.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P in *.
    assert (NV : 1 <= newn <= sn /\ (mode = 1%N \/ newn = sn) /\ (mode <> 1%N -> off < newn)).
    { clear - ENEWN OFR SNR. rewrite ENEWN. destruct (N.eqb_spec mode 1) as [E1|E1]; destruct (Z.eqb_spec off 0) as [E2|E2]; cbv beta iota; lia. }
    destruct NV as (NV1 & NV2 & NV3).
    set (d5 := zgrant d4 pz (16 + newn)) in *. set (v5 := zgrow_c v4 A (16 + newn)) in *.
    pose proof (gopenU_of_post F d4 st4 st5 m4 m5 v4 LA LBL errv errv' pz A newn AOK AI4 ltac:(lia) ZC RB V5 REL5 WF5 CH5 SC5 HP5 LR5) as GO.
    fold d5 v5 in GO.
    pose proof GO as (_ & _ & _ & BAND5 & _ & _ & _ & _ & _ & _ & PAY5 & _ & IB1 & IB2 & IB3 & _ & _ & _ & _ & _ & _ & EA5 & _ & _ & DA5 & DH5 & DT5 & DB5 & DP5 & DC5).
    pose proof ZC as (MI5 & ST5 & _ & _ & _ & _ & _ & _ & _ & _ & _ & FRM5 & PRV5 & RP5).
    (* block facts *)
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5 ltac:(apply in_or_app; right; apply in_or_app; left; left; reflexivity)) as (BA1 & BA2 & BA3 & BA4 & BA5).
    cbn [blk_addr blk_size fst snd] in BA1, BA2, BA3, BA4, BA5.
    assert (INS : In (pb, Ab, tb) LA) by (apply in_lib_arena; exact INLA).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5 ltac:(apply in_or_app; right; apply in_or_app; left; right; exact INS)) as (SB1 & SB2 & SB3 & SB4 & SB5).
    cbn [blk_addr blk_size fst snd] in SB1, SB2, SB3, SB4, SB5.
    pose proof (fresh_disjointU F st5 LA LBL m5 pz A (16 + newn) (pb, Ab, tb) HP5 (or_introl (in_or_app _ _ _ (or_introl INS)))) as DJS.
    pose proof (fresh_disjointU F st5 LA LBL m5 pz A (16 + newn) (ac_buf F) HP5 (or_intror INB)) as DJB.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5 ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    cbn [blk_addr blk_size fst snd] in DJS. pose proof ATOP_lo as AL.
    (* the frame at m5 (dsl_zalloc keeps [SPF, SPF+504) and everything outside V) *)
    assert (OP5 : rw_cells psegs m5 (ac_sp F + 144) [C8 (wz 27)]) by (eapply FRM5; [exact OP4| lia| cbn; unfold P_V_OFF; lia]).
    assert (SN88' : rw_cells psegs m5 (ac_sp F + 88) [C8 (wz sn)]) by (eapply FRM5; [exact SN88| lia| cbn; unfold P_V_OFF; lia]).
    assert (SN264' : rw_cells psegs m5 (ac_sp F + 264) [C8 (wz sn)]) by (eapply FRM5; [exact SN264| lia| cbn; unfold P_V_OFF; lia]).
    assert (S0' : rw_cells psegs m5 (ac_sp F) [CB 48 scr]) by (eapply FRM5; [exact S0| lia| cbn; unfold P_V_OFF; lia]).
    assert (S64' : rw_cells psegs m5 (ac_sp F + 64) [CB 24 sc2]) by (eapply FRM5; [exact S64| lia| cbn; unfold P_V_OFF; lia]).
    assert (S272' : rw_cells psegs m5 (ac_sp F + 272) [CB 232 hl]) by (eapply FRM5; [exact S272| lia| cbn; unfold P_V_OFF; lia]).
    assert (SLC' : rw_cells psegs m5 (ac_sp F + 1152) [CB 56 lc]).
    { eapply PA_hnO.rw_cells_presP_keepO; [exact SLC| exact PRV5| lia| cbn; lia|]. intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
    assert (PR5 : presP F (winArmP F) m0 m5).
    { eapply presP_trans; [exact PR4|]. eapply presP_mono27; [exact PRV5|]. intros a X. unfold winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *. lia. }
    assert (CC5 : rw_cells psegs m5 (ac_sp F + 48) (const_cellsC (ac_sp F))) by (destruct BAND5 as (af & rp & BC & _ & _); exact BC).
    (* the source bytes at m5 *)
    assert (SRC5 : bytes_at psegs m5 p (to_bytes (zfirstn newn bs))).
    { assert (SR : bytes_at psegs m5 p (to_bytes bs)).
      { eapply rpres_bytes_at; [exact RP5| exact SRC4| |].
        - right. right. exists (pb, Ab, tb). split; [apply in_or_app; right; apply in_or_app; left; exact INS|]. cbn [blk_addr blk_size fst snd].
          rewrite to_bytes_length. unfold zlength in *. lia.
        - intros a Ha. unfold vwin_al, P_V_OFF. rewrite to_bytes_length in Ha. unfold zlength in *. lia. }
      rewrite <- (firstn_skipn (Z.to_nat newn) (to_bytes bs)) in SR. apply bytes_at_app in SR. destruct SR as [SRa _].
      unfold zfirstn, to_bytes in *. rewrite firstn_map in SRa. exact SRa. }
    (* the operand-read precondition from the opened invariant (the proved site) *)
    pose proof (u8_pre_ofA_r2_proof.u8_pre_ofA_r2_proof hp F d5 st5 m5 v5 ((pz, A, 16 + newn) :: LA) LBL AOK V5 REL5 WF5 CH5 HP5 IB1 IB2 IB3) as (WFC & U8P & PAY0 & PAYT).
    pose proof REL5 as (EPR & EPL & _).
    assert (KFR : 0 <= Z.b2z kfb < 2) by (destruct kfb; cbn; lia).
    assert (NLB0 : newn <= zlength bs) by (clear - NV1 ESN; lia).
    assert (SL : length (to_bytes (zfirstn newn bs)) = Z.to_nat newn)
      by (clear - NLB0 NV1; rewrite to_bytes_length; unfold zfirstn; rewrite length_firstn; unfold zlength in NLB0; lia).
    assert (DINV5 : dinv d5) by (change d5 with (zgrantP d4 pz (16 + newn)); apply zgrantP_dinv; [exact DINV4| lia| exact LIVE]).
    assert (MF5 : mf 0 d0 d5) by (change d5 with (zgrantP d4 pz (16 + newn)); apply zgrantP_mf; exact MF4).
    assert (CB5 : Forall (fun b => 0 <= b < 256) bs) by exact BSB.
    assert (NLB : newn <= zlength bs) by exact NLB0.
    (* the arithmetic side conditions of tr_C1 / phC_note / U27_ML, once, over trimmed contexts (    ) *)
    assert (TC1 : 0 <= ac_lo F) by (clear - BA1 BA4 CE; lia).
    assert (TC2 : ac_lo F + 32 <= ac_sp F) by (clear - ALO; lia).
    assert (TC3 : ac_sp F + 1312 <= 2^64) by (clear - AAB AB47; lia).
    assert (TC9 : mv_prog v5 + mv_prog_len v5 <= ac_lo F) by (rewrite EPR, EPL; clear - PAYT CE; lia).
    assert (TC13 : 0 < sn < 2^64) by (clear - SNR; lia).
    assert (TC14 : 0 < p < 2^64) by (clear - EPA SB1 SB3 SB4 TBS SNR CE ALO AAB AB47; lia).
    assert (TC15 : 0 <= off < sn) by (clear - OFR; lia).
    assert (TC16 : 1 <= newn <= 65536) by (clear - NV1 SNR; lia).
    assert (TC16' : 0 < newn <= 65536) by (clear - TC16; lia).
    assert (TC17 : newn <= sn) by (clear - NV1; lia).
    assert (TC25 : 0 < A + 16) by (clear - BA1; lia).
    assert (TC26 : A + 16 + newn <= ac_lo F) by (clear - BA4 CE; lia).
    assert (TC27 : A + 16 + newn <= mv_prog v5 \/ mv_prog v5 + mv_prog_len v5 <= A + 16)
      by (rewrite EPR, EPL; clear - IB1 IB2 IB3 DJB; unfold zlength in *; lia).
    assert (TC31 : p + newn <= A + 16 \/ A + 16 + newn <= p) by (clear - EPA TBS DJS ESN NV1 SB1; lia).
    assert (TC32 : p + newn <= ac_lo F) by (clear - EPA TBS SB4 CE NV1 ESN; lia).
    assert (TCM : 1 <= 1 + c4 mod 255 <= 255) by (clear - C4R; pose proof (Z.mod_pos_bound c4 255 ltac:(lia)); lia).
    assert (TCL : 0 <= (c2 + 256 * c3) mod sn + 1 < 2^64) by (clear - SNR; pose proof (Z.mod_pos_bound (c2 + 256 * c3) sn ltac:(lia)); lia).
    unfold mutC_rest, wz.
    assert (M012 : mode = 0%N \/ mode = 1%N \/ mode = 2%N) by (clear - M3; lia).
    destruct M012 as [EM|[EM|EM]]; subst mode.
    - (* mode 0: copy[off] ^= mask *)
      assert (HON : 0 <= off < newn) by (clear - OFR NV3; split; [lia| apply NV3; discriminate]).
      cbn [N.eqb]. apply PSpMD.implMD_ret_bind. cbv beta iota.
      apply PSpMD.implM_prefix.
      eapply (tr_C1 _ (ac_sp F) (ac_lo F) v5 (to_bytes (d_prog d5)) sn p off newn (Z.of_N 0) c2 c3 c4 (Z.b2z kfb) (A + 16)
                (to_bytes (zfirstn newn bs)) (repeat (Z_to_bv 8 0) (Z.to_nat newn)) m5 FR fc
                (Z_to_bv 64 P27_RET_ZALLOC) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 kind) t3 t4 t5 t6).
      1: exact TC1. 1: exact TC2. 1: exact TC3. 1: exact V5. 1: (unfold u8ro; rewrite EPR; exact PAY5). 1: exact MI5. 1: exact U8P. 1: exact ST5.
      1: exact TC9. 1: exact SN264'. 1: exact SN88'. 1: exact CC5.
      1: exact TC13. 1: exact TC14. 1: exact TC15. 1: exact TC16. 1: exact TC17. 1: (right; clear - NV2; destruct NV2 as [X|X]; [discriminate X| exact X]).
      1: (clear; cbn; lia). 1: (intros _; exact (proj2 HON)).
      1: exact C2R. 1: exact C3R. 1: exact C4R. 1: exact KFR. 1: exact TC25. 1: exact TC26. 1: exact TC27.
      1: exact ZERO5. 1: exact SRC5. 1: exact SL. 1: exact TC31. 1: exact TC32.
      intros m8 y5 y6 y7 y28 y29 y30 y31 V8 U8 MI8 ST8 S264 S88 SCC CPY8 SRC8 MU8 WM8. apply evt_done.
      apply rw_cells_CB_bytes27 in CPY8. unfold out27 in CPY8.
      eapply (phC_note F d0 d4 d5 d5 st5 m0 m5 m8 v5 v5 LA LBL errv' pz A kfb (Z.of_N 0) sn off newn _ _ (1 + c4 mod 255) c3 c4 kind _
                y5 y6 y7 y28 y29 y30 y31 FR fc).
      1: exact AOK. 1: exact FRM. 1: exact GO. 1: exact DINV5. 1: exact MF5. 1: exact ROOM. 1: exact NOK. 1: exact NLE. 1: exact NSK.
      1: exact PR5. 1: exact OP5. 1: exact SN88'. 1: exact SN264'. 1: (exists scr; exact S0'). 1: (exists sc2; exact S64').
      1: (exists hl; exact S272'). 1: (exists lc; exact SLC'). 1: exact MU8. 1: exact WM8. 1: exact MI8. 1: exact ST8.
      1: exact V8. 1: exact REL5. 1: exact WF5. 1: exact EA5. 1: reflexivity.
      1: reflexivity. 1: reflexivity. 1: reflexivity. 1: reflexivity. 1: reflexivity. 1: reflexivity. 1: reflexivity. 1: reflexivity.
      1: (change (set_nthN (Z.to_N off) (U27_ML.mut_dup newn bs) (Z.lxor (nthN (Z.to_N off) (U27_ML.mut_dup newn bs) 0) (1 + c4 mod 255)))
            with (U27_ML.mut_copy 0%N off (1 + c4 mod 255) 0 (mv_rng v5) (U27_ML.mut_dup newn bs));
          rewrite (U27_ML.mut_copy_eq 0%N off (1 + c4 mod 255) 0 (mv_rng v5) bs newn CB5 HON NLB ltac:(clear; lia) ltac:(intros X; discriminate X) TCM);
          exact CPY8).
      1: exact (U27_ML.mut_copy_len 0%N off (1 + c4 mod 255) 0 (mv_rng v5) bs newn CB5 HON NLB ltac:(clear; lia) ltac:(intros X; discriminate X) TCM).
      1: exact TC16'.
      1: exact (U27_ML.mut_copy_bytes 0%N off (1 + c4 mod 255) 0 (mv_rng v5) bs newn CB5 HON NLB ltac:(clear; lia) ltac:(intros X; discriminate X) TCM).
      1: exact EK. 1: (clear; cbn; lia). 1: exact TC13. 1: exact TC15.
      1: (cbn [Z.of_N Z.eqb Pos.eqb]; exact TCL).
      1: (intros X; cbn in X; discriminate X). 1: exact TCM.
    - (* mode 1: no edit *)
      cbn [N.eqb Pos.eqb]. apply PSpMD.implMD_ret_bind. cbv beta iota.
      apply PSpMD.implM_prefix.
      eapply (tr_C1 _ (ac_sp F) (ac_lo F) v5 (to_bytes (d_prog d5)) sn p off newn (Z.of_N 1) c2 c3 c4 (Z.b2z kfb) (A + 16)
                (to_bytes (zfirstn newn bs)) (repeat (Z_to_bv 8 0) (Z.to_nat newn)) m5 FR fc
                (Z_to_bv 64 P27_RET_ZALLOC) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 kind) t3 t4 t5 t6).
      1: exact TC1. 1: exact TC2. 1: exact TC3. 1: exact V5. 1: (unfold u8ro; rewrite EPR; exact PAY5). 1: exact MI5. 1: exact U8P. 1: exact ST5.
      1: exact TC9. 1: exact SN264'. 1: exact SN88'. 1: exact CC5.
      1: exact TC13. 1: exact TC14. 1: exact TC15. 1: exact TC16. 1: exact TC17. 1: (left; reflexivity).
      1: (clear; cbn; lia). 1: (intros X; exfalso; apply X; reflexivity).
      1: exact C2R. 1: exact C3R. 1: exact C4R. 1: exact KFR. 1: exact TC25. 1: exact TC26. 1: exact TC27.
      1: exact ZERO5. 1: exact SRC5. 1: exact SL. 1: exact TC31. 1: exact TC32.
      intros m8 y5 y6 y7 y28 y29 y30 y31 V8 U8 MI8 ST8 S264 S88 SCC CPY8 SRC8 MU8 WM8. apply evt_done.
      apply rw_cells_CB_bytes27 in CPY8. unfold out27 in CPY8.
      eapply (phC_note F d0 d4 d5 d5 st5 m0 m5 m8 v5 v5 LA LBL errv' pz A kfb (Z.of_N 1) sn off newn _ _ (1 + c4 mod 255) c3 c4 kind _
                y5 y6 y7 y28 y29 y30 y31 FR fc).
      1: exact AOK. 1: exact FRM. 1: exact GO. 1: exact DINV5. 1: exact MF5. 1: exact ROOM. 1: exact NOK. 1: exact NLE. 1: exact NSK.
      1: exact PR5. 1: exact OP5. 1: exact SN88'. 1: exact SN264'. 1: (exists scr; exact S0'). 1: (exists sc2; exact S64').
      1: (exists hl; exact S272'). 1: (exists lc; exact SLC'). 1: exact MU8. 1: exact WM8. 1: exact MI8. 1: exact ST8.
      1: exact V8. 1: exact REL5. 1: exact WF5. 1: exact EA5. 1: reflexivity.
      1: reflexivity. 1: reflexivity. 1: reflexivity. 1: reflexivity. 1: reflexivity. 1: reflexivity. 1: reflexivity. 1: reflexivity.
      1: (rewrite (U27_ML.mut_dup_eq newn bs CB5); exact CPY8).
      1: (rewrite (U27_ML.mut_dup_eq newn bs CB5); clear - NLB0 NV1; unfold zlength, zfirstn in *; rewrite length_firstn; lia).
      1: exact TC16'.
      1: (rewrite (U27_ML.mut_dup_eq newn bs CB5); unfold zfirstn; apply KitFacts.bytes_ok_firstn; exact CB5).
      1: exact EK. 1: (clear; cbn; lia). 1: exact TC13. 1: exact TC15.
      1: (cbn [Z.of_N Z.eqb Pos.eqb]; exact TCL).
      1: (intros X; cbn in X; discriminate X). 1: exact TCM.
    - (* mode 2: dsl_fill over copy[off .. off+len') *)
      assert (NSN : newn = sn) by (clear - NV2; destruct NV2 as [X|X]; [discriminate X| exact X]).
      assert (HON : 0 <= off < newn) by (clear - OFR NV3; split; [lia| apply NV3; discriminate]).
      cbn [N.eqb Pos.eqb]. cbv zeta.
      remember ((c2 + 256 * c3) mod sn + 1) as lenM eqn:ElenM.
      remember (if newn - off <? lenM then newn - off else lenM) as len' eqn:Elen'.
      assert (LB : 1 <= len' /\ off + len' <= newn)
        by (clear - Elen' ElenM NSN OFR SNR NV1; subst len' lenM; pose proof (Z.mod_pos_bound (c2 + 256 * c3) sn ltac:(lia));
            destruct (Z.ltb_spec (newn - off) ((c2 + 256 * c3) mod sn + 1)); lia).
      apply implMD_bind_assoc27. unfold DslPrimD.dsl_fill. apply PSpMD.implMD_pure_bind.
      destruct (fill_bytes (N.to_nat (Z.to_N len')) (d_rng d5) []) as [fb x'] eqn:EFB. cbn [fst snd].
      apply PSpMD.implMD_ret_bind. cbv beta iota.
      pose proof REL5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ERNG & _).
      assert (KEQ : N.to_nat (Z.to_N len') = Z.to_nat len') by (clear - LB; lia).
      rewrite KEQ, H_fill.fill_bytes_post, <- ERNG in EFB. injection EFB as Efb Ex'.
      pose proof (vw_rng _ WF5) as RNG. rewrite <- ERNG in RNG.
      assert (FXR : 0 <= x' < 2^64) by (rewrite <- Ex'; apply H_fill.fb_last_range; exact RNG).
      apply PSpMD.implM_prefix.
      eapply (tr_C1 _ (ac_sp F) (ac_lo F) v5 (to_bytes (d_prog d5)) sn p off newn (Z.of_N 2) c2 c3 c4 (Z.b2z kfb) (A + 16)
                (to_bytes (zfirstn newn bs)) (repeat (Z_to_bv 8 0) (Z.to_nat newn)) m5 FR fc
                (Z_to_bv 64 P27_RET_ZALLOC) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 kind) t3 t4 t5 t6).
      1: exact TC1. 1: exact TC2. 1: exact TC3. 1: exact V5. 1: (unfold u8ro; rewrite EPR; exact PAY5). 1: exact MI5. 1: exact U8P. 1: exact ST5.
      1: exact TC9. 1: exact SN264'. 1: exact SN88'. 1: exact CC5.
      1: exact TC13. 1: exact TC14. 1: exact TC15. 1: exact TC16. 1: exact TC17. 1: (right; exact NSN).
      1: (clear; cbn; lia). 1: (intros _; exact (proj2 HON)).
      1: exact C2R. 1: exact C3R. 1: exact C4R. 1: exact KFR. 1: exact TC25. 1: exact TC26. 1: exact TC27.
      1: exact ZERO5. 1: exact SRC5. 1: exact SL. 1: exact TC31. 1: exact TC32.
      intros m8 y5 y6 y7 y28 y29 y30 y31 V8 U8 MI8 ST8 S264 S88 SCC CPY8 SRC8 MU8 WM8. apply evt_done.
      apply rw_cells_CB_bytes27 in CPY8. unfold out27 in CPY8.
      remember (if (c2 + 256 * c3) mod sn <? sn - off then (c2 + 256 * c3) mod sn + 1 else sn - off) as lenc eqn:Elenc in *.
      assert (LEQ : len' = lenc).
      { clear - Elen' ElenM Elenc NSN OFR SNR. subst len' lenc lenM. rewrite NSN. pose proof (Z.mod_pos_bound (c2 + 256 * c3) sn ltac:(lia)).
        destruct (Z.ltb_spec (sn - off) ((c2 + 256 * c3) mod sn + 1)); destruct (Z.ltb_spec ((c2 + 256 * c3) mod sn) (sn - off)); lia. }
      assert (HLC : 1 <= lenc <= newn - off) by (clear - LEQ LB; lia).
      assert (TCC : 0 <= lenc < 2^64) by (clear - HLC TC17 TC13 OFR; lia).
      assert (FBE : fb = fst (fill_bytes (Z.to_nat lenc) (mv_rng v5) [])) by (rewrite H_fill.fill_bytes_post; cbn [fst]; rewrite <- LEQ; exact (eq_sym Efb)).
      assert (XE : x' = fb_last (Z.to_nat lenc) (mv_rng v5)) by (rewrite <- LEQ; exact (eq_sym Ex')).
      rewrite <- XE in V8.
      assert (M2C : 2%N = 2%N -> newn = zlength bs /\ 1 <= lenc <= newn - off) by (intros _; split; [clear - NSN ESN; lia| exact HLC]).
      eapply (phC_note F d0 d4 d5 (sd_rng d5 x') st5 m0 m5 m8 v5 (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.VmCells.set_rng v5 x') LA LBL errv' pz A kfb
                (Z.of_N 2) sn off newn _ _ (1 + c4 mod 255) c3 c4 kind _ y5 y6 y7 y28 y29 y30 y31 FR fc).
      1: exact AOK. 1: exact FRM. 1: exact GO. 1: exact (dinv_sd_rng27 d5 x' DINV5 FXR). 1: exact (mf_sd_rng27 0 d0 d5 x' MF5).
      1: exact ROOM. 1: exact NOK. 1: exact NLE. 1: exact NSK.
      1: exact PR5. 1: exact OP5. 1: exact SN88'. 1: exact SN264'. 1: (exists scr; exact S0'). 1: (exists sc2; exact S64').
      1: (exists hl; exact S272'). 1: (exists lc; exact SLC'). 1: exact MU8. 1: exact WM8. 1: exact MI8. 1: exact ST8.
      1: exact V8.
      1: (unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.VmCells.set_rng; vm_rel_from REL5).
      1: (clear - WF5 FXR; destruct WF5; constructor; dvcbn; try assumption; exact FXR).
      1: exact EA5. 1: reflexivity.
      1: reflexivity. 1: reflexivity. 1: reflexivity. 1: reflexivity. 1: reflexivity. 1: reflexivity. 1: reflexivity. 1: reflexivity.
      1: (rewrite FBE, LEQ;
          change (firstn (Z.to_nat off) (U27_ML.mut_dup newn bs) ++ fst (fill_bytes (Z.to_nat lenc) (mv_rng v5) [])
                    ++ skipn (Z.to_nat (off + lenc)) (U27_ML.mut_dup newn bs))
            with (U27_ML.mut_copy 2%N off (1 + c4 mod 255) lenc (mv_rng v5) (U27_ML.mut_dup newn bs));
          rewrite (U27_ML.mut_copy_eq 2%N off (1 + c4 mod 255) lenc (mv_rng v5) bs newn CB5 HON NLB ltac:(clear; lia) M2C TCM);
          exact CPY8).
      1: (rewrite FBE, LEQ; exact (U27_ML.mut_copy_len 2%N off (1 + c4 mod 255) lenc (mv_rng v5) bs newn CB5 HON NLB ltac:(clear; lia) M2C TCM)).
      1: exact TC16'.
      1: (rewrite FBE, LEQ; exact (U27_ML.mut_copy_bytes 2%N off (1 + c4 mod 255) lenc (mv_rng v5) bs newn CB5 HON NLB ltac:(clear; lia) M2C TCM)).
      1: exact EK. 1: (clear; cbn; lia). 1: exact TC13. 1: exact TC15.
      1: (cbn [Z.of_N Z.eqb Pos.eqb]; exact TCC).
      1: (intros _; cbn [Z.of_N Z.eqb Pos.eqb]; exact LEQ). 1: exact TCM.
  Qed.
End U27PC.
