(*                      for           (the     's        order: U_A27 piece (b), phase D+E): UBSan arm 27 [mutate] on the r2 UBSan
   pin, from the dsl_note call state (         's tr_C1 exit, U27_WC.v) to the join AtJoin (U27_G2.v) with rc = DSL_OK:
     dsl_note  (the du site note_siteG_r2, at sp = SPF)            "mutate kind=.. mode=.. src=.. off=.. len=.. mask=..\n"
     tr_D      (target_run+0x28f4 .. jal dsl_report; U27_WD)
     dsl_report(the du site report_siteGP_r2, at sp = SPF)          "  out" rc 0, the copy at s10, n = s0
     tr_E      (target_run+0x2910 .. jal dsl_hput; U27_WD)
     dsl_hput  (DU D17b/DU/Tr2/Sp/PA_hput.hput_siteP, at sp = SPF)  kind = s11, p = s10, n = s0
     tr_F      (target_run+0x2924: s10 := 0; U27_WD) -> target_run+0x2928 = P_T3788
     the join  (the du site acct_post_t3788_r2, rc = 0).
   Conclusion and machine state as          's                                       ; the znote argument written literally as
   op_mutateD has it (DslZlibD, the [znote (s"mutate kind=" ++ ...)] line), mut_line not yet in       
   Porting base (plain r2):          's A27_G3.mut_ph2b_r2 (note + report) and A27_G5.mut_ph3_r2 (hput), carried to DU with the
   published DU sites instead of the plain anote_sitePx_r2 (so the arena chain and the copy are carried across the two notes by
   the note footprint, D17b/DU/Tr2/Sp/P_fr_note.arena_chain_frame_note, Lib/Frame.bytes_at_transport).
   Tree path D17b/DU/Tr2/Pf/U27_PDE.v (                  ; placement agreed with          ). Imports: built       modules,
   and          's PUBLISHED D17b/DU/Tr2/Pf/U27_WA / U27_WC / U27_WD / U27_G2 (U27_WC imports U27_WB): PROVISIONAL (    )
   until        places them; md5s in                      Section hypotheses: the names of 11-15 UBSan D17b/DU/Sp/U_mutT.v
   and of DU PA_hput's Section (   ). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_fr_lib P_fr_core P_fr_note P_fr_mut2 P_fr_mut3 PA_fr_lib PA_hnO PA_model P_vnote H_hput PA_hput.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import note_siteG_r2 report_siteGP_r2 acct_tailK_r2 acct_post_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require Import U27_WA U27_WC U27_WD U27_G2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import SpinePure ArmKitP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
Ltac zlen27 := cbv beta delta [ZIface.zlength Prelim.zlength] in *.

(* ===================================================================== *)
(** ** symbol checks (each a closed equality, by evaluation)                *)
(* ===================================================================== *)
Lemma e_note27 : U_DSL_NOTE27 = P_DSL_NOTE_r2. Proof. vm_compute. reflexivity. Qed.
Lemma e_report27 : U_DSL_REPORT27 = P_DSL_REPORT_r2. Proof. vm_compute. reflexivity. Qed.
Lemma e_hput27 : U_DSL_HPUT27 = U_DSL_HPUT. Proof. vm_compute. reflexivity. Qed.
Lemma e_skip27 : P27_SKIP = P_T3788. Proof. vm_compute. reflexivity. Qed.
Lemma e_ranote27 : P27_RA_NOTE = P27_RET_NOTE. Proof. vm_compute. reflexivity. Qed.

(* ===================================================================== *)
(** ** small pieces (     restated locally)                                *)
(* ===================================================================== *)
(** an empty frame's cells (the inlined arm calls at sp = SPF; =          's rw_cells_nil17) *)
Lemma rw_cells_nil27 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

(** two adjacent cells as one CB band *)
Lemma cb_then_c8 : forall m A B n (h : list byte) (w : word),
  rw_cells psegs m A [CB n h] -> A + Z.of_nat n = B -> rw_cells psegs m B [C8 w] -> exists h', rw_cells psegs m A [CB (n + 8) h'].
Proof.
  intros m A B n h w R1 EB R2.
  assert (X : rw_cells psegs m A ([] ++ [CB n h; C8 w] ++ [])).
  { cbn [app]. apply (proj2 (rw_cells_app psegs m A [CB n h] [C8 w])). split; [exact R1|].
    replace (A + Z.of_nat (cells_size [CB n h])) with B by (cbn [cells_size csize]; lia). exact R2. }
  pose proof (rw_cells_merge psegs m A [] [CB n h; C8 w] [] X) as Y. cbn [app] in Y.
  exists (cells_bytes [CB n h; C8 w]). replace (n + 8)%nat with (cells_size [CB n h; C8 w]) by (cbn [cells_size csize]; lia). exact Y.
Qed.
Lemma c8_then_cb : forall m A B n (h : list byte) (w : word),
  rw_cells psegs m A [C8 w] -> A + 8 = B -> rw_cells psegs m B [CB n h] -> exists h', rw_cells psegs m A [CB (8 + n) h'].
Proof.
  intros m A B n h w R1 EB R2.
  assert (X : rw_cells psegs m A ([] ++ [C8 w; CB n h] ++ [])).
  { cbn [app]. apply (proj2 (rw_cells_app psegs m A [C8 w] [CB n h])). split; [exact R1|].
    replace (A + Z.of_nat (cells_size [C8 w])) with B by (cbn [cells_size csize]; lia). exact R2. }
  pose proof (rw_cells_merge psegs m A [] [C8 w; CB n h] [] X) as Y. cbn [app] in Y.
  exists (cells_bytes [C8 w; CB n h]). replace (8 + n)%nat with (cells_size [C8 w; CB n h]) by (cbn [cells_size csize]; lia). exact Y.
Qed.
Lemma c8_cb : forall m A (w : word), rw_cells psegs m A [C8 w] -> exists h, rw_cells psegs m A [CB 8 h].
Proof.
  intros m A w R. pose proof (rw_cells_merge psegs m A [] [C8 w] [] R) as Y. cbn [app] in Y.
  exists (cells_bytes [C8 w]). exact Y.
Qed.

(** a note leaves V's slot words and the arena head alone *)
Lemma vnote_vmc_f_keep27 : forall fold l (v : vmc) n e, mv_arena (vnote_vmc_f fold l v n e) = mv_arena v /\ pws (vnote_vmc_f fold l v n e) = pws v.
Proof. intros fold l v n e. destruct v. split; reflexivity. Qed.

(** the graded frame through dsl_hput's state steps (          A27_G5.mf_hput_post, over hputP_post's kill_frame) *)
Lemma mf_hput_post27 : forall k (d d10 dk d' : DS) (slot : N) hs,
  mf k d d10 -> kill_frame (hclr slot (snd (A26D.u8D d10))) dk -> d' = sd_h dk hs -> mf k d d'.
Proof.
  intros k d d10 dk d' slot hs MF KF ED. subst d'. rewrite (kf_eq _ _ KF). unfold hclr, A26D.u8D.
  destruct (Z.leb_spec (d_fe d10) (d_pc d10)) as [L|L]; destruct MF; constructor; cbn; try assumption; lia.
Qed.

Section Win27.
  Context {rc : runConstT}.

  (** the note's footprint at sp = SPF: the stack window, or exactly the stdout FILE / its buffer *)
  Lemma wnote_noteG27 : forall F, pactx_ok F -> wnote (noteW_G_r2 F (ac_sp F)) (ac_lo F) (ac_sp F + 1312).
  Proof.
    intros F AOK. destruct (pactx_parts F AOK) as (A16 & CE & ALO & AAB & AB47 & INB). unfold ARM_STACK_P in ALO.
    unfold wnote, noteW_G_r2, P_V_OFF.
    apply Forall_cons; [left; cbn [fst snd]; lia|].
    apply Forall_cons; [left; cbn [fst snd]; lia|].
    apply Forall_cons; [right; left; cbn [fst snd]; split; vm_compute; reflexivity|].
    apply Forall_cons; [right; right; cbn [fst snd]; split; vm_compute; reflexivity|].
    apply Forall_nil.
  Qed.

  (** the five pscratch bands lie outside V: they ride across a [presP F (winVP F)] (the note, report and hput posts) *)
  Lemma pscratch_presV27 : forall F m m', pactx_ok F -> pscratch F m -> presP F (winVP F) m m' -> pscratch F m'.
  Proof.
    intros F m m' AOK ((scr & S1) & (sc2 & S2) & (sc3 & S3) & (hl & S4) & (lc & S5)) PR.
    destruct (pactx_parts F AOK) as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME in AAB.
    unfold pscratch.
    split; [exists scr| split; [exists sc2| split; [exists sc3| split; [exists hl| exists lc]]]];
      (eapply rw_cells_presP_keepO; [eassumption| exact PR| unfold P_S_OFF, P_LOCALS_OFF; lia| cbn [cells_size csize]; unfold P_S_OFF, P_LOCALS_OFF; lia|];
       intros a Ha X; unfold winVP, P_V_OFF in X; cbn [cells_size csize] in Ha; unfold P_S_OFF, P_LOCALS_OFF in Ha; lia).
  Qed.

  (** a cell at/above SPF outside V rides across a [presP F (winVP F)] *)
  Lemma rw_cells_presV27 : forall F m m' A cs, pactx_ok F -> rw_cells psegs m A cs -> presP F (winVP F) m m' ->
    ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + P_V_OFF -> rw_cells psegs m' A cs.
  Proof.
    intros F m m' A cs AOK R PR LO HI. destruct (pactx_parts F AOK) as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME in AAB.
    unfold P_V_OFF in HI.
    eapply rw_cells_presP_keepO; [exact R| exact PR| exact LO| lia|].
    intros a Ha X. unfold winVP, P_V_OFF in X. lia.
  Qed.
End Win27.

(* ===================================================================== *)
(** ** the piece                                                           *)
(* ===================================================================== *)
Section U27PDE.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** the laws (D17b/DU/Tr2/ArmStmtP.arm_machP fields,    ; the Section of DU PA_hput.Sites, same names and texts) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_CLEAR : forall m d ps LA LBL i, librep m d ps LA LBL -> lib_payload (h_p (nthN i (d_h d) h_empty)) = false ->
    librep m (hclr i d) (set_nthN i ps 0) LA LBL.
  Hypothesis LR_FILE : lr_file_stmt librep.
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
  (** the du sites (                ) *)
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis report_siteGP_r2 : report_siteGP_r2_stmt.
  Hypothesis acct_post_t3788_r2 : acct_post_t3788_r2_stmt librep hp.

  #[local] Abbreviation MINVC := (MemInvPc librep hp).

  Lemma mut_DEU : forall F (d0 d8 : DS) st8 (m0 m8 : mem) (c8 : vmc) LA LBL errv (kfb : bool) (mode sn off newn lenS lenr mask c3 c4 kind : Z)
      (copy' : list Z) (p : bptr) (ar : list (bptr * Z)) (y5 y6 y7 y28 y29 y30 y31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> AINV librep hp F d8 st8 m8 c8 LA LBL errv -> dinv d8 -> mf 0 d0 d8 -> arm_room d0 ->
    d_n_ok d0 < d_budget d0 -> d_n_liberr d0 < d_budget d0 -> d_n_skip d0 < d_budget d0 ->
    presP F (winArmP F) m0 m8 ->
    (* the frame: the op word, sn twice, the rest of pscratch (any bytes) *)
    rw_cells psegs m8 (ac_sp F + 144) [C8 (wz 27)] -> rw_cells psegs m8 (ac_sp F + 88) [C8 (wz sn)] -> rw_cells psegs m8 (ac_sp F + 264) [C8 (wz sn)] ->
    (exists scr, rw_cells psegs m8 (ac_sp F) [CB 48 scr]) -> (exists sc2, rw_cells psegs m8 (ac_sp F + 64) [CB 24 sc2]) ->
    (exists hl, rw_cells psegs m8 (ac_sp F + 272) [CB 232 hl]) -> (exists lc, rw_cells psegs m8 (ac_sp F + 1152) [CB 56 lc]) ->
    (* the copy: the arena head *)
    d_arena d8 = (p, 16 + newn) :: ar -> bytes_at psegs m8 (mv_arena c8 + 16) (to_bytes copy') -> zlength copy' = newn ->
    0 < newn <= 65536 -> Forall (fun b => 0 <= b < 256) copy' ->
    (* hput_siteP's premises at d8 / c8 *)
    (4 <= length ar)%nat ->
    (forall (j : N), (j < 16)%N -> h_p (nthN j (d_h d8) h_empty) <> None -> nthN j (pws c8) 0 <> mv_arena c8 + 16) ->
    (forall (j : N) (ob : DslZlib.zobj), (j < 16)%N -> h_p (nthN j (d_h d8) h_empty) = Some ob -> lib_payload (Some ob) = true ->
       ~ (mv_arena c8 <= nthN j (pws c8) 0 < mv_arena c8 + (16 + newn))) ->
    (exists (LAg : list block) (m0' : mem) (d0' : DS) (ps0 : list Z) (LBL0 : list block),
       arena_chain psegs m8 (mv_arena c8) (d_arena d8) LAg /\ librep m0' d0' ps0 (tl LAg) LBL0 /\ d_t d0' = d_t d8) ->
    (* the op's values *)
    kind = (if kfb then K_ZBUF else K_RAW) -> 0 <= mode < 3 -> 0 < sn < 2^64 -> 0 <= off < sn -> 0 <= lenS < 2^64 ->
    (mode = 2 -> lenr = lenS) -> 1 <= mask <= 255 ->
    frm0 fc ->
    implM psegs
      ((znote ps_so set_so_ps (s"mutate kind=" ++ (if kfb then s"zbuf" else s"raw") ++ s" mode=" ++ udecN (Z.to_N mode)
                                ++ s" src=" ++ udecZ sn ++ s" off=" ++ udecZ off ++ s" len=" ++ udecZ (if (Z.to_N mode =? 2)%N then lenr else 0)
                                ++ s" mask=" ++ DslZlib.hex2 mask ++ DslZlib.nl) ;;;
        zreport ps_so set_so_ps (s"  out") 0 copy' ;;;
        _ <- DslPrimD.dsl_hput DslZlib.Lz (@z_killD PState bptr zkill_def zkill_inf) kind (Some (DslZlib.obj_of_kind kind copy')) newn ;;
        DslPrimD.ret DSL_OK) d8) st8
      (AtJoin librep hp F d0 m0)
      (MS (mkR (wz P27_RA_NOTE) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) y5 y6 y7 (wz newn) (wz off) (wz (ac_sp F + 504))
               (wz P27_FMT) (wz (kstr27 (Z.b2z kfb))) (wz mode) (wz sn) (wz off) (wz (m5_len mode lenS)) (wz mask)
               (wz mask) (wz lenS) (wz (Z.b2z kfb)) (wz c4) (wz c3) (wz mode) (wz sn) (wz (ac_sp F + P_VH_END))
               (wz (mv_arena c8 + 16)) (wz kind) y28 y29 y30 y31)
          FR (wz U_DSL_NOTE27) fc None m8 (seg_rom psegs)).
  Proof.
    intros until fc.
    intros AOK AI DI8 MF8 ROOM NOK NLE NSK PR8 OP8 SN88 SN264 [scr S0] [sc2 S64] [hl S272] [lc SLC]
           DAR CPY CL NR CBY AR4 HW HV [LAg [m0' [d0' [ps0 [LBL0 [CHg [LR0 ET0]]]]]]] EK MR SNR OFR LSR LRS MKR FRM.
    subst newn. unfold wz in *.
    pose proof AI as (V & REL & WF & BAND & CH & SC & HP & LR8 & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    destruct (pactx_parts F AOK) as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3.
    pose proof (mf_out_bytes _ _ _ MF8) as OB8.
    pose proof (arena_chain_uniqX m8 (mv_arena c8) (d_arena d8) LA LAg CH CHg) as ELA. subst LAg. clear CHg.
    (* the copy's block: the arena head, in the heap *)
    assert (HB : In (p, mv_arena c8, 16 + zlength copy') LA).
    { clear - CH DAR. rewrite DAR in CH. destruct LA as [|[[b0 A0] s0] LA']; cbn in CH; [contradiction|].
      destruct CH as (E1 & E2 & E3 & _). subst. left. reflexivity. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl HB))))) as (Y1 & Y2 & Y3 & Y4 & Y5).
    cbn [blk_addr blk_size fst snd] in Y1, Y2, Y3, Y4, Y5.
    assert (DJ : disjoint_from (noteW_G_r2 F (ac_sp F)) (mv_arena c8 + 16) (Z.of_nat (length (to_bytes copy')))).
    { unfold noteW_G_r2. rewrite to_bytes_length. cbn [disjoint_from fst snd]. zlen27. unfold P_V_OFF. clear - Y1 Y4 Y5 CE AL ALO NR. lia. }
    (* the arm's frame at m8 *)
    assert (PS8 : pscratch F m8).
    { unfold pscratch, P_S_OFF, P_LOCALS_OFF. split; [exists scr; exact S0|]. split.
      - destruct (cb_then_c8 m8 (ac_sp F + 64) (ac_sp F + 88) 24 sc2 (wz sn) S64 ltac:(cbn; lia) SN88) as [h' H']. exists h'. exact H'.
      - split; [exact (c8_cb m8 (ac_sp F + 144) (wz 27) OP8)|]. split; [| exists lc; exact SLC].
        destruct (c8_then_cb m8 (ac_sp F + 264) (ac_sp F + 272) 232 hl (wz sn) SN264 ltac:(lia) S272) as [h' H']. exists h'. exact H'. }
    clear S0 S64 S272 SLC SN88 SN264.
    (* ==== the note: dsl_note(V, fmt, kind string, mode, sn, off, len, mask) at sp = SPF ==== *)
    assert (LEN : (if (Z.to_N mode =? 2)%N then lenr else 0) = m5_len mode lenS).
    { unfold m5_len. destruct (Z.eqb_spec mode 2) as [E|E].
      - subst mode. rewrite (LRS eq_refl). reflexivity.
      - destruct (N.eqb_spec (Z.to_N mode) 2) as [E2|E2]; [| reflexivity].
        exfalso. apply E. rewrite <- (Z2N.id mode) by lia. rewrite E2. reflexivity. }
    assert (MDN : udecN (Z.to_N mode) = udecZ mode) by (unfold udecN; rewrite Z2N.id by lia; reflexivity).
    rewrite LEN, MDN. clear LEN MDN.
    assert (M5R : 0 <= m5_len mode lenS < 2^64) by (unfold m5_len; destruct (mode =? 2); lia).
    pose proof (udecZ_length mode) as LN1. pose proof (udecZ_length sn) as LN2. pose proof (udecZ_length off) as LN3.
    pose proof (udecZ_length (m5_len mode lenS)) as LN4.
    assert (LN5 : (2 <= length (DslZlib.hex2 mask) <= 22)%nat) by exact (hexw_length 2 mask).
    set (l1 := s"mutate kind=" ++ _).
    assert (LL1 : 1 <= zlength l1 <= 239).
    { subst l1. clear - LN1 LN2 LN3 LN4 LN5. zlen27. unfold DslZlib.nl. cbv delta [DslBytes.byte] in *.
      generalize dependent (DslZlib.hex2 mask). generalize dependent (udecZ (m5_len mode lenS)). generalize dependent (udecZ off).
      generalize dependent (udecZ sn). generalize dependent (udecZ mode). intros.
      rewrite !length_app. destruct kfb; cbn [Datatypes.length DslBytes.s Nat.add]; lia. }
    assert (BL1 : Forall (fun ch => 0 <= ch < 256) l1).
    { subst l1. unfold DslZlib.nl.
      apply bytes_ok_app; [apply bytes_ok_s|]. apply bytes_ok_app; [destruct kfb; apply bytes_ok_s|].
      apply bytes_ok_app; [apply bytes_ok_s|]. apply bytes_ok_app; [apply bytes_ok_udecZ|].
      apply bytes_ok_app; [apply bytes_ok_s|]. apply bytes_ok_app; [apply bytes_ok_udecZ|].
      apply bytes_ok_app; [apply bytes_ok_s|]. apply bytes_ok_app; [apply bytes_ok_udecZ|].
      apply bytes_ok_app; [apply bytes_ok_s|]. apply bytes_ok_app; [apply bytes_ok_udecZ|].
      apply bytes_ok_app; [apply bytes_ok_s|]. apply bytes_ok_app; [exact (bytes_ok_hexw 2 mask)|].
      apply bytes_ok_cons; [lia| apply bytes_ok_nil]. }
    assert (RL1 : renders ZF_mutate_kind [PA_s (if kfb then s"zbuf" else s"raw"); PA_u mode; PA_lu sn; PA_lu off; PA_lu (m5_len mode lenS); PA_u mask] l1).
    { subst l1. unfold DslZlib.nl. apply zline_mutate; try lia. clear. destruct kfb; zlen27; cbn [Datatypes.length DslBytes.s]; lia. }
    eapply implMD_bind.
    { rewrite e_note27.
      eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d8 st8 m8 c8 ZF_mutate_kind l1
                [PA_s (if kfb then s"zbuf" else s"raw"); PA_u mode; PA_lu sn; PA_lu off; PA_lu (m5_len mode lenS); PA_u mask] P27_FMT [] []);
        [ exact AOK | exists LA, LBL, errv; exact AI | apply rw_cells_nil27; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
        | cbn [u64s map app]; apply bytes_at_nil; lia
        | vm_compute; reflexivity
        | | exact RL1 | vm_compute; reflexivity | exact LL1 | exact BL1
        | unfold zlength; cbn [length Z.of_nat]; lia
        | clear - OB8 RM3; lia
        | exact FRM ].
      cbn [args_static_r2 arg_static_r2 app]. unfold wz.
      split; [destruct kfb; vm_compute; reflexivity|].
      rewrite !unsigned_lit by lia.
      split; [split; [lia| apply Z.mod_small; lia]|].
      split; [lia|]. split; [lia|]. split; [lia|].
      split; [split; [lia| apply Z.mod_small; lia]| exact I]. }
    cbv beta. intros [] d9 st9 ms9 PO9.
    destruct PO9 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR9 & fc9 & m9 & -> & FRM9 & ED9 & MC9 & FRc9 & PR9 & MU9 & WM9).
    cbn [snd] in ED9, MC9. subst d9. clear FRc9.
    pose proof (vnote_vmc_f_keep27 true l1 c8 (zlength l1) (vnote_emitted c8 (zlength l1))) as (EA9 & PW9).
    set (c9 := vnote_vmc_f true l1 c8 (zlength l1) (vnote_emitted c8 (zlength l1))) in *.
    pose proof (P_fr_note.vnote_d_same true l1 d8) as (QA & QH & QT & _).
    assert (DI9 : dinv (vnote_d true l1 d8)) by (apply vnote_d_dinv; [lia| clear - OB8 RM3; lia| exact DI8]).
    assert (MF9 : mf 1 d0 (vnote_d true l1 d8)) by (apply (mf_note 0 d0 d8 true l1 MF8); lia).
    pose proof (vnote_d_ob true l1 d8) as OB9.
    set (d9 := vnote_d true l1 d8) in *.
    assert (CP9 : bytes_at psegs m9 (mv_arena c8 + 16) (to_bytes copy')) by (eapply bytes_at_transport; [exact CPY| exact MU9| exact DJ]).
    rewrite (ret_pc_even P27_RA_NOTE) by (unfold P27_RA_NOTE; cbn; lia).
    (* ==== tr_D: the report's arguments ==== *)
    rewrite e_ranote27.
    apply implM_prefix'. eapply (tr_D _ (ac_sp F) m9 FR9 fc9); [lia| lia|]. apply evt_done. cbv beta.
    rewrite e_report27.
    (* ==== the report: dsl_report(V, "  out", 0, copy, n) at sp = SPF ==== *)
    eapply implMD_bind.
    { eapply (report_siteGP_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d9 st9 m9 c9 (s"  out") copy' P27_STR_OUT (mv_arena c8 + 16) 0 []);
        [ exact AOK | exact MC9 | apply rw_cells_nil27; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
        | vm_compute; reflexivity
        | cbn; lia
        | lia
        | exact CBY | exact CP9 | clear - Y1; lia | clear - Y1 Y4 AH NR; zlen27; lia
        | rewrite OB9; clear - OB8 RM3 LL1; lia
        | exact FRM9 ]. }
    cbv beta. intros [] d10 st10 ms10 PO10.
    destruct PO10 as (o0' & o1' & o2' & r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & o3' & o4' & o5' & o6' & FR10 & fc10 & m10 & -> & FRM10 & ED10 & MC10 & FRc10 & PR10 & MU10 & WM10).
    cbn [snd] in ED10, MC10. subst d10. clear FRc10.
    set (l2 := firstn 239 (report_line (s"  out") 0 copy')) in *.
    assert (LL2 : 0 <= zlength l2 <= 239) by (subst l2; zlen27; rewrite length_firstn; lia).
    pose proof (vnote_vmc_f_keep27 true l2 c9 (zlength l2) (vnote_emitted c9 (zlength l2))) as (EA10 & PW10).
    set (c10 := vnote_vmc_f true l2 c9 (zlength l2) (vnote_emitted c9 (zlength l2))) in *.
    pose proof (P_fr_note.vnote_d_same true l2 d9) as (RA & RH & RT & _).
    assert (DI10 : dinv (vnote_d true l2 d9))
      by (apply vnote_d_dinv; [clear - LL2; cbv delta [DslBytes.byte] in *; lia| rewrite OB9; clear - OB8 RM3 LL1; lia| exact DI9]).
    assert (MF10 : mf 2 d0 (vnote_d true l2 d9)) by (apply (mf_note 1 d0 d9 true l2 MF9); clear - LL2; cbv delta [DslBytes.byte] in *; lia).
    set (d10 := vnote_d true l2 d9) in *.
    rewrite (ret_pc_even P27_RA_REPORT) by (unfold P27_RA_REPORT; cbn; lia).
    (* ==== tr_E: the hput's arguments ==== *)
    apply implM_prefix'. eapply (tr_E _ (ac_sp F) m10 FR10 fc10); [lia| lia|]. apply evt_done. cbv beta.
    (* the copy and the arena chain at m10: the two notes' footprints miss the heap *)
    assert (MU810 : munch (noteW_G_r2 F (ac_sp F)) m8 m10) by (eapply munch_trans; [exact MU9| exact MU10]).
    assert (WM810 : wmono psegs m8 m10) by (eapply wmono_trans; [exact WM9| exact WM10]).
    assert (CP10 : bytes_at psegs m10 (mv_arena c8 + 16) (to_bytes copy')) by (eapply bytes_at_transport; [exact CPY| exact MU810| exact DJ]).
    assert (CH10 : arena_chain psegs m10 (mv_arena c8) (d_arena d8) LA).
    { eapply (arena_chain_frame_note st8 (ac_lb F ++ LA ++ LBL) m8 m10 _ (ac_lo F) (ac_sp F + 1312));
        [exact CH| exact HP| | exact MU810| exact WM810| exact (wnote_noteG27 F AOK)| exact CE].
      intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    assert (EA : mv_arena c10 = mv_arena c8) by (rewrite EA10; exact EA9).
    assert (PW : pws c10 = pws c8) by (rewrite PW10; exact PW9).
    assert (DA : d_arena d10 = d_arena d8) by (rewrite RA; exact QA).
    assert (DH : d_h d10 = d_h d8) by (rewrite RH; exact QH).
    assert (DT : d_t d10 = d_t d8) by (rewrite RT; exact QT).
    (* ==== the hput: dsl_hput(V, kind, copy, n) at sp = SPF ==== *)
    rewrite e_hput27. rewrite <- EA.
    eapply implMD_bind.
    { eapply (hput_siteP librep hp LR_FRAME LR_VM LR_CLEAR LR_FILE LR_KINDS LR_ZSTRM LR_HP_SOME LR_HP_NONE zkill_def zkill_inf AM_KILL_DEF AM_KILL_INF
                F d10 st10 m10 c10 kind (DslZlib.obj_of_kind kind copy') copy' p (16 + zlength copy') ar LA m0' d0' ps0 LBL0 (ac_sp F) []);
        [ exact AOK | exact MC10 | exact DI10 | apply rw_cells_nil27; lia | cbn; lia | exact A16 | unfold ARM_STACK_P, KILL_STACK_P; lia
        | destruct kfb; subst kind; [right| left]; split; reflexivity
        | exact CBY | rewrite DA; exact DAR | lia | rewrite EA; exact CP10
        | intros j ob Hj Hp Hl; rewrite PW, EA; apply (HV j ob Hj); [rewrite <- DH; exact Hp| exact Hl]
        | exact AR4
        | intros j Hj Hn; rewrite PW, EA; apply (HW j Hj); rewrite <- DH; exact Hn
        | rewrite EA, DA; exact CH10 | exact LR0 | rewrite DT; exact ET0
        | vm_compute; reflexivity | exact FRM10 ]. }
    intros slot d11 st11 ms11 PO11.
    destruct PO11 as (ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR11 & fc11 & m11 & dk & c11
                      & -> & FRM11 & MC11 & FRc11 & PR11 & ESL & KF & DIK & ED11 & DI11).
    (* ==== tr_F: s10 := DSL_OK, the join target_run+0x2928 ==== *)
    apply implMD_ret.
    rewrite (ret_pc_even P27_RA_HPUT) by (unfold P27_RA_HPUT; cbn; lia).
    eapply tr_F. apply evt_done.
    unfold AtJoin. cbn [fst snd].
    rewrite e_skip27.
    assert (VA : forall a, winVP F a -> winArmP F a) by (intros a Ha; unfold winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *; lia).
    assert (PRA : presP F (winArmP F) m0 m11).
    { eapply presP_trans; [exact PR8|]. eapply presP_trans; [eapply presP_weakenO; [exact VA| exact PR9]|].
      eapply presP_trans; [eapply presP_weakenO; [exact VA| exact PR10]|]. eapply presP_weakenO; [exact VA| exact PR11]. }
    assert (PS11 : pscratch F m11).
    { eapply pscratch_presV27; [exact AOK| | exact PR11]. eapply pscratch_presV27; [exact AOK| | exact PR10].
      eapply pscratch_presV27; [exact AOK| exact PS8| exact PR9]. }
    assert (OP11 : rw_cells psegs m11 (ac_sp F + 144) [C8 (wz 27)]).
    { eapply rw_cells_presV27; [exact AOK| | exact PR11| lia| cbn; unfold P_V_OFF; lia].
      eapply rw_cells_presV27; [exact AOK| | exact PR10| lia| cbn; unfold P_V_OFF; lia].
      eapply rw_cells_presV27; [exact AOK| exact OP8| exact PR9| lia| cbn; unfold P_V_OFF; lia]. }
    assert (MF11 : mf 2 d0 d11) by (eapply mf_hput_post27; [exact MF10| exact KF| exact ED11]).
    assert (AF : arm_frame d0 d11) by (eapply (mf_arm_frame 2); [exact MF11| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
    eapply (acct_post_t3788_r2 LR_FRAME LR_VM F 27%N d0 d11 m0 m11 st11 c11 DSL_OK).
    - unfold acct_pre. refine (conj AOK (conj NOK (conj NLE (conj NSK (conj _ (conj _ (conj MC11 (conj PS11 (conj PRA (conj DI11 (conj AF FRM11)))))))))));
        [unfold DSL_OK; lia| cbn; lia].
    - exact OP11.
  Qed.
End U27PDE.
