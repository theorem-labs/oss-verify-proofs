(*                        for        (           ,    ; claim                 ;       's message          of       ):
   D17b/DU/Tr2/Sp/P_fr_core.v =         's D17b/DP/Tr2/Sp/P_fr_core.v (md5                                 ) carried to the r2
   UBSAN vocabulary D17b/DU/Tr2/{PSpFrame, ArmStmtP, PSpInv}, D17b/DU/Sp/USpPres and the UBSan image modules (AddrU, DUImg,
   DU RMalloc_ifaceP / RMallocRep / RMallocTree / RMalloc_iface / StdioFiles / RDriver_iface). Same lemma names, Section
   variables and argument order (11-15 sources: see the DP file's header: P_fr_mut.v, P_fr_mut2.v, P_arm_lib.v, PA_hput.v).
   Statement changes from the DP r2 text (the r2 UBSan frame: 1312, V @504, locals @1152, saves @1208; NO hn / op spill word
   and NO prime cell: P_HN_OFF and P_PRIME_OFF do not exist on DU):
     - noteW: a Notation for the published DU site's anote_siteL_r2.noteW_r2 (                                  l.61; the DP
       text's list, V's offset spelt 504 = P_V_OFF; SPF + 648 .. 672 on DU) (rev. 2,       's     request; rev. 1 bab505f6 had
       its own Definition of the same list).
     - aminv_machine: AddrU.img_hi (DP: AddrP.img_hi); P_TR_FRAME is the DU 1312.
     - pscratch_frame: the window side condition lists the DU frame's NON-scratch windows: band C [SPF + P_BANDC_OFF, SPF + 64),
       band A [SPF + P_BAND_OFF, SPF + 144), band B [SPF + P_BANDB_OFF, SPF + P_S_OFF), V [SPF + P_V_OFF, SPF + P_LOCALS_OFF),
       below SPF, at/above SPF + P_SAVES_OFF (DP: band A [SPF + P_BAND_OFF, SPF + P_HN_OFF) and V .. locals, below, above).
       The proof transports the FIVE DU pscratch bands (scratch 48 @SPF, 32 @SPF+64, 8 @SPF+144, line 240 @P_S_OFF, locals 56
       @P_LOCALS_OFF; DP: four).
     - pscratch_presP_none: same statement; the proof walks the five DU bands.
     - presP_arm_of_note / presP_of_munch_in: same statements; DU winArmP has four pieces ([SPF, +48), [+64, +96), [+144, +152),
       [P_S_OFF, P_SAVES_OFF)).
     - AINV: the body of D17b/DU/Tr2/ArmStmtP.MemInvPc (text-identical to the DP body).
     - ainv_reframeL / minvK_reframeL: same text (wbelow W (ac_lo F) (ac_sp F + P_LOCALS_OFF), DU 1152).
   Proof changes: pactx_ok is read through pactx_parts (a projection, so the conjunct RULING R6 appends does not matter).
   Not in the piece (as DP): hs_rel_clearL, acct_postL.
   The frame-library lemmas the piece uses (wbelow, wbelow_disjoint / _outside, VAT_lengths, in_lib_arena, scratch_ok_frame,
   arena_head_range, hs_rel_wf, vm_rel_wf, to_bytes_length, arena_chain_frame, arena_chain_blocks_of,                ,
   stdout_file_frame, stdout_ptr_cells_frame, prelro_cells0_frame, bytes_at_block_frame) come from the built DU twin
   D17b/DU/Tr2/Sp/P_fr_lib.v (           ,         ; rev. 3,       's request 40b8164: rev. 1-2 had local     copies, so
   wbelow was a second constant). Imports: built       modules only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslRunD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites Require anote_siteL_r2.   (* noteW_r2: the DU note footprint (      ,    ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_fr_lib.   (* LAST: the built DU twin (                    ) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** the six parts of [pactx_ok] the piece reads (by projection, so an appended conjunct (RULING R6) does not matter) *)
Lemma pactx_parts {rc : runConstT} : forall F, pactx_ok F ->
  ac_sp F mod 16 = 0 /\ ATOP <= ac_lo F /\ ac_lo F + ARM_STACK_P <= ac_sp F /\ ac_sp F + P_TR_FRAME <= ac_ab F /\ ac_ab F <= 2^47
  /\ In (ac_buf F) (ac_lb F).
Proof. intros F H. unfold pactx_ok in H. tauto. Qed.

(* ===================================================================== *)
(** ** The piece (DP r2 D17b/DP/Tr2/Sp/P_fr_core.v over the DU vocabulary) *)
(* ===================================================================== *)
(** P_fr_mut.v l.42-45 (for       's accounting tail): two pure facts, text identical *)
Lemma fnv_fold2_acct : forall d op rc, fnv_fold d [op; rc] = acct_digest d op rc.
Proof. intros. unfold fnv_fold, acct_digest. cbn [fold_left]. rewrite !fnv_step_spec. reflexivity. Qed.
Lemma norm_rc_small : forall r, 0 <= r <= 2 -> norm_rc r = r.
Proof. intros r Hr. unfold norm_rc, DSL_OK, DSL_LIBERR, DSL_SKIP. destruct (Z.eqb_spec r 0); destruct (Z.eqb_spec r 1); cbn; lia. Qed.

Section FrCore.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** the law texts (fields of D17b/DU/Tr2/ArmStmtP.arm_machP: lr_frame l.354, lr_vm l.363, lr_kinds l.397), as 11-15 P_arm_lib's
      Section hypotheses, same names and order *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
    (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
    /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
    /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).

  #[local] Abbreviation MINV := (MemInvP librep hp).
  #[local] Abbreviation MINVc := (MemInvPc librep hp).
  #[local] Abbreviation mem := (word -> option byte).

  (* ==================================================================== *)
  (** ** P_fr_mut.v: the note's footprint and what it leaves of the caller's facts *)
  (* ==================================================================== *)
  (** P_fr_mut.v l.74: the note's footprint is the published DU site's [noteW_r2] (                                  l.61:
      the same list, V's offset spelt 504 = P_V_OFF), so the note site's [munch (noteW_r2 F)] is this lemma's premise as is
      (      's     request         ,        agreed) *)
  Notation noteW := anote_siteL_r2.noteW_r2 (only parsing).

  (** P_fr_mut.v l.84: the arm's window takes the note's V writes; the rest of the footprint is not the caller's *)
  Lemma presP_arm_of_note : forall F st L m m',
    RHEAP st (ac_lb F ++ L) m -> pactx_ok F -> munch (noteW F) m m' -> wmono psegs m m' -> presP F (winArmP F) m m'.
  Proof.
    intros F st L m m' HP AOK MU WM a Ha HC. destruct (pactx_parts F AOK) as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold ARM_STACK_P in *.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    unfold anote_siteL_r2.noteW_r2, pclient, PRELRO_LO, winArmP, plib_w, GLOBALS_TOP, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF, P_SAVES_OFF, P_V_OFF in *. cbn.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - repeat split; lia.
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
      repeat split; lia.
    - repeat split; try lia.
  Qed.

  (** P_fr_mut.v l.197 (AddrU) *)
  Lemma aminv_machine : forall F (d : DS) st m c LA LBL,
    pactx_ok F ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    vmc_wf c
    /\ ATOP + 65536 <= ac_sp F /\ AddrU.img_hi + 65536 <= ac_sp F /\ ac_sp F + P_TR_FRAME <= 2^47 /\ ac_sp F mod 16 = 0
    /\ ATOP <= ac_lo F /\ ac_lo F + 65536 <= ac_sp F
    /\ 0 < blk_addr (ac_buf F) /\ blk_addr (ac_buf F) + blk_size (ac_buf F) <= ATOP
    /\ mv_prog c + mv_prog_len c <= ATOP /\ 0 <= mv_arena c < 2^64.
  Proof.
    intros F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3.
    destruct (pactx_parts F AOK) as (A16 & CE & ALO & AAB & AB47 & INB).
    pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (arena_head_range st _ m _ _ _ CH HP ltac:(intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb)) as HR.
    pose proof REL as (E1 & E2 & _).
    assert (WFC : vmc_wf c).
    { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia. exact (proj1 (VAT_lengths _ _ _ V)). }
    split; [exact WFC|]. pose proof (wf_arena c WFC) as RA. unfold zu64 in RA. rewrite E1, E2. unfold zlength in *. repeat split; lia.
  Qed.

  (** P_fr_mut.v l.219 *)
  Lemma presP_of_munch_in : forall F st L (Wl : list (Z * Z)) m m',
    RHEAP st (ac_lb F ++ L) m -> ATOP <= ac_sp F ->
    munch Wl m m' -> wmono psegs m m' -> Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> winArmP F a) Wl ->
    presP F (winArmP F) m m'.
  Proof.
    intros F st L Wl m m' HP SPA MU WM FW a Ha HC. pose proof ATOP_lo as AL. split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, ~ winArmP F x -> outside Wl x).
    { intros x Hx. clear MU. induction Wl as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. intros R. apply Hx. apply F1. exact R. }
    apply OUT. unfold pclient, winArmP, PRELRO_LO, GLOBALS_TOP, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF, P_SAVES_OFF in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]]; [exact H2| |].
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _). lia.
    - lia.
  Qed.

  (** P_fr_mut.v l.244, over the five DU pscratch bands; the windows are the DU frame's non-scratch pieces (header) *)
  Lemma pscratch_frame : forall F m m' W,
    pscratch F m -> munch W m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => (ac_sp F + P_BANDC_OFF <= fst iv /\ snd iv <= ac_sp F + 64) \/ (ac_sp F + P_BAND_OFF <= fst iv /\ snd iv <= ac_sp F + 144)
                              \/ (ac_sp F + P_BANDB_OFF <= fst iv /\ snd iv <= ac_sp F + P_S_OFF)
                              \/ (ac_sp F + P_V_OFF <= fst iv /\ snd iv <= ac_sp F + P_LOCALS_OFF)
                              \/ snd iv <= ac_sp F \/ ac_sp F + P_SAVES_OFF <= fst iv) W ->
    pscratch F m'.
  Proof.
    intros F m m' W. unfold pscratch, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF, P_V_OFF, P_LOCALS_OFF, P_SAVES_OFF.
    intros (S1 & S2 & S3 & S4 & S5) MU WM FW.
    destruct S1 as [scr S1]. destruct S2 as [sc2 S2]. destruct S3 as [sc3 S3]. destruct S4 as [hl S4]. destruct S5 as [lc S5].
    assert (DJ : forall A n, (ac_sp F <= A /\ A + n <= ac_sp F + 48) \/ (ac_sp F + 64 <= A /\ A + n <= ac_sp F + 96)
                             \/ (ac_sp F + 144 <= A /\ A + n <= ac_sp F + 152) \/ (ac_sp F + 264 <= A /\ A + n <= ac_sp F + 504)
                             \/ (ac_sp F + 1152 <= A /\ A + n <= ac_sp F + 1208) -> disjoint_from W A n).
    { intros A n HA. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2]. }
    split; [| split; [| split; [| split]]].
    - exists scr. eapply rw_cells_transport; [exact S1| exact MU| exact WM| change (Z.of_nat _) with 48; apply DJ; lia].
    - exists sc2. eapply rw_cells_transport; [exact S2| exact MU| exact WM| change (Z.of_nat _) with 32; apply DJ; lia].
    - exists sc3. eapply rw_cells_transport; [exact S3| exact MU| exact WM| change (Z.of_nat _) with 8; apply DJ; lia].
    - exists hl. eapply rw_cells_transport; [exact S4| exact MU| exact WM| change (Z.of_nat _) with 240; apply DJ; lia].
    - exists lc. eapply rw_cells_transport; [exact S5| exact MU| exact WM| change (Z.of_nat _) with 56; apply DJ; lia].
  Qed.

  (** P_fr_mut.v l.542 (helper of pscratch_presP_none) *)
  Lemma rw_cells_presP_none : forall F m m' A cs,
    rw_cells psegs m A cs -> presP F (fun _ => False) m m' -> ac_sp F <= A -> rw_cells psegs m' A cs.
  Proof.
    intros F m m' A cs [[Hwf HB] HW0] PR LoA. split; [split; [exact Hwf|]|].
    - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
      rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
      destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| intros X; exact X])) as [E _]. rewrite E. reflexivity.
    - destruct HW0 as (W0 & W1' & W2'). split; [exact W0|]. split; [exact W1'|]. intros i Hi.
      destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| intros X; exact X])) as [_ X]. apply X. apply W2'. exact Hi.
  Qed.

  (** P_fr_mut.v l.553, over the five DU pscratch bands *)
  Lemma pscratch_presP_none : forall F m m', pscratch F m -> presP F (fun _ => False) m m' -> pscratch F m'.
  Proof.
    intros F m m' ((scr & S1) & (sc2 & S2) & (sc3 & S3) & (hl & S4) & (loc & S5)) PR. unfold pscratch, P_S_OFF, P_LOCALS_OFF in *.
    split; [exists scr| split; [exists sc2| split; [exists sc3| split; [exists hl| exists loc]]]];
      (eapply rw_cells_presP_none; [eassumption| exact PR| lia]).
  Qed.

  (* ==================================================================== *)
  (** ** P_fr_mut2.v: the relation with V's record and the block lists in view (= the body of DU Tr2/ArmStmtP.MemInvPc) *)
  (* ==================================================================== *)
  (** P_fr_mut2.v l.142 *)
  Definition AINV (F : actxP) (d : DS) (s : PState) (m : mem) (c : vmc) (LA LBL : list block) (errv : word) : Prop :=
      VAT psegs m (ac_sp F + P_V_OFF) c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d
      /\ PCONSTS_any F m
      /\ arena_chain psegs m (mv_arena c) (d_arena d) LA /\ scratch_ok m d LA
      /\ RHEAP s (ac_lb F ++ LA ++ LBL) m /\ librep m d (pws c) LA LBL
      /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m d
      /\ stdout_file m (ps_so s)
      /\ bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))
      /\ blk_addr (ac_buf F) <= ac_cfg F /\ ac_cfg F + zlength (d_cfg d) <= ac_pay F /\ ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
      /\ rw_cells psegs m RERRNO [C4 errv] /\ stdout_ptr_cells m /\ prelro_cells0 m
      /\ mem_inv psegs m /\ stk psegs m (ac_lo F) (ac_sp F) /\ rauxv_ok m (ac_ab F).

  (** P_fr_mut2.v l.154-159 *)
  Lemma AINV_minvc : forall F d s m c LA LBL errv, AINV F d s m c LA LBL errv -> MINVc F d s m c.
  Proof. intros F d s m c LA LBL errv H. exists LA, LBL, errv. exact H. Qed.
  Lemma AINV_minv : forall F d s m c LA LBL errv, AINV F d s m c LA LBL errv -> MINV F d s m.
  Proof. intros F d s m c LA LBL errv H. exists c, LA, LBL, errv. exact H. Qed.
  Lemma minvc_AINV : forall F d s m c, MINVc F d s m c -> exists LA LBL errv, AINV F d s m c LA LBL errv.
  Proof. intros F d s m c (LA & LBL & errv & H). exists LA, LBL, errv. exact H. Qed.

  #[local] Abbreviation AINVx := AINV.

  (* ==================================================================== *)
  (** ** P_arm_lib.v *)
  (* ==================================================================== *)
  (** P_arm_lib.v l.81: the opened relation through a silent fragment writing only inside the frame below the saves *)
  Lemma ainv_reframeL : forall F (d d' : DS) st m m' W (c c' : vmc) LA LBL errv,
    AINVx F d st m c LA LBL errv -> pactx_ok F -> PCONSTS_any F m' ->
    munch W m m' -> wmono psegs m m' -> wbelow W (ac_lo F) (ac_sp F + P_LOCALS_OFF) -> mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
    VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    AINVx F d' st m' c' LA LBL errv.
  Proof.
    intros F d d' st m m' W c c' LA LBL errv AI AOK BAND' MU WM WB MI' ST' V' REL' WF' EAR EHC EA EH ET EB EP EC ES EN.
    destruct AI as (V & REL & WF & BAND & CH & SC & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    destruct (pactx_parts F AOK) as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_LOCALS_OFF in *.
    assert (ABO : arena_blocks_of d LA) by (eapply arena_chain_blocks_of; exact CH).
    unfold AINV.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split; [exact BAND'|].
    split. { rewrite EAR, EA. eapply (arena_chain_frame st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SC| exact HP| | exact MU| exact WM| exact WB| exact CE| exact ET].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
    split. { unfold pws. rewrite EHC. apply (LR_VM m' d d' (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             apply (LR_FRAME m m' d (pws c) LA LBL LR); [| exact ABO]. intros a Ha. apply MU.
             assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
             { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
               - destruct Ha as (b & Hb & Hr).
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & _). lia.
               - destruct Ha as (b & Hb & Hr). apply in_lib_arena in Hb.
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & _). lia. }
             unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB| lia]. }
    split. { rewrite <- EC in *. unfold aef_cells. rewrite EC, ES, EN. eapply aef_cells_frame; [exact AEF| exact MU| exact WM| exact WB| lia]. }
    split; [eapply stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]|].
    split. { rewrite EP. eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { rewrite EC. eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]]. }
    split; [eapply stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
    split; [eapply prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
    split; [exact MI'|]. split; [exact ST'|].
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia.
  Qed.

  (** PA_hput.v l.265 (helper of slot_factsL) *)
  Lemma hs_rel_nth_error : forall hs cs i kd p n,
    hs_rel hp hs cs -> nth_error cs i = Some (kd, p, n) -> h_rel hp (nth i hs h_empty) (kd, p, n).
  Proof.
    intros hs cs i kd p n R E. pose proof (hs_rel_length _ _ _ R) as L.
    assert (Hi : (i < length cs)%nat) by (apply nth_error_Some; congruence).
    rewrite <- (nth_error_nth _ _ hzero E). apply hs_rel_nth; [exact R| lia].
  Qed.

  (** P_arm_lib.v l.136 *)
  Lemma slot_factsL : forall F (d : DS) c m ps LA LBL i,
    vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> librep m d ps LA LBL -> 0 <= i < 16 ->
    exists kd p n, nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n)
      /\ kd = h_kind (nthN (Z.to_N i) (d_h d) h_empty) /\ hp (h_p (nthN (Z.to_N i) (d_h d) h_empty)) p /\ 0 <= p < 2^64
      /\ n = h_n (nthN (Z.to_N i) (d_h d) h_empty)
      /\ (kd = K_DEF <-> exists z ds, h_p (nthN (Z.to_N i) (d_h d) h_empty) = Some (ZO_def z ds))
      /\ (kd = K_INF <-> exists z st, h_p (nthN (Z.to_N i) (d_h d) h_empty) = Some (ZO_inf z st))
      /\ (kd = 0 -> h_p (nthN (Z.to_N i) (d_h d) h_empty) = None)
      /\ 0 <= kd <= 64.
  Proof.
    intros F d c m ps LA LBL i REL WF LR IR.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS & _).
    pose proof (hs_rel_length _ _ _ HS) as HL. pose proof (vw_h_len _ WF) as DL.
    destruct (nth_error (mv_h c) (Z.to_nat i)) as [[[kd p] n]|] eqn:E.
    2:{ apply nth_error_None in E. lia. }
    exists kd, p, n. split; [reflexivity|].
    pose proof (hs_rel_nth_error _ _ _ _ _ _ HS E) as HR. rewrite nthN_nth. replace (N.to_nat (Z.to_N i)) with (Z.to_nat i) by lia.
    destruct HR as (E1 & E2 & E3 & E4).
    assert (IN : In (nth (Z.to_nat i) (d_h d) h_empty) (d_h d)) by (apply nth_In; lia).
    pose proof (LR_KINDS m d ps LA LBL _ LR IN) as (KD & KI & K0 & _).
    pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) _ IN) as [KR _].
    subst kd n. repeat (split; [first [assumption| reflexivity]|]). exact KR.
  Qed.

  (** P_arm_lib.v l.160: the destructor's PRE from the opened relation, through a silent fragment that cleared V's slot [i] *)
  Lemma minvK_reframeL : forall F (d : DS) i st m m' W (c c' : vmc) LA LBL errv,
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m ->
    rauxv_ok m (ac_ab F) ->
    PCONSTS_any F m' ->
    pactx_ok F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    ac_cfg F + zlength (d_cfg d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) -> arena_blocks_of d LA ->
    munch W m m' -> wmono psegs m m' -> wbelow W (ac_lo F) (ac_sp F + P_LOCALS_OFF) -> mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
    VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) (hclr i d) c' -> mv_arena c' = mv_arena c ->
    pws c' = set_nthN i (pws c) 0 -> (N.to_nat i < length (mv_h c))%nat ->
    MemInvPKc librep hp F i (nthN i (pws c) 0) d st m' c' LA LBL.
  Proof.
    intros F d i st m m' W c c' LA LBL errv V REL WF CH SC HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX BAND AOK PEND CEND ABO MU WM WB MI' ST' V' REL' EAR PWSC IL.
    destruct (pactx_parts F AOK) as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_LOCALS_OFF in *.
    assert (PWR : set_nthN i (pws c') (nthN i (pws c) 0) = pws c).
    { rewrite PWSC, !set_nthN_set_nth, nthN_nth.
      assert (SR : forall {A} (l : list A) k v dd, (k < length l)%nat -> set_nth k (set_nth k l v) (nth k l dd) = l).
      { intros A l. induction l as [|x l IH]; intros [|k] v dd H; cbn in *; try lia; [reflexivity|]. rewrite IH by lia. reflexivity. }
      apply SR. unfold pws. rewrite length_map. exact IL. }
    exists errv.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF|]. split; [exact BAND|].
    split. { rewrite EAR. eapply (arena_chain_frame st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SC| exact HP| | exact MU| exact WM| exact WB| exact CE| reflexivity].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
    split. { rewrite PWR. apply (LR_FRAME m m' d (pws c) LA LBL LR); [| exact ABO]. intros a Ha. apply MU.
             assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
             { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
               - destruct Ha as (b & Hb & Hr).
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & _). lia.
               - destruct Ha as (b & Hb & Hr). apply in_lib_arena in Hb.
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & _). lia. }
             unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB| lia]. }
    split; [eapply aef_cells_frame; [exact AEF| exact MU| exact WM| exact WB| lia]|].
    split; [eapply stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]|].
    split. { eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]]. }
    split; [eapply stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
    split; [eapply prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
    split; [exact MI'|]. split; [exact ST'|].
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia.
  Qed.
End FrCore.
