(*                   (api r2          UBSAN pin         , lps         ):                          , the UBSan (DU) twin (   )
   of       's D17b/DP/Tr2/Sp/A_noteGO.v (md5         ); its lemma note_siteG proves                                 's body.
   Changes: (1) names: D17b.DP -> D17b.DU, AddrP -> AddrU, DPImg -> DUImg, Sp/PSpPres -> Sp/USpPres; (2) the stack-word bound
   literal P_V_OFF 520 -> 504 (DU V at SPF + 504, as du/note_siteG_r2.v); (3) DU P_vnote.P_dsl_note_spec has one more premise,
   vA mod 8 = 0 (the r2 UBSan V-alignment guard), proved from pactx_ok's ac_sp F mod 16 = 0 and P_V_OFF = 504;
   (4)       's DU pconsts_transport takes the three DU band disjointness facts (bands C, A, B: P_BANDC_OFF, P_BAND_OFF,
   P_BANDB_OFF) where DP takes two. *)
(*                   (api r2          PLAIN, lps         ): D17b/DP/Tr2/Sp/A_noteGO.v = w2 D17b/DP/Sp/A_noteGO.v (md5         )
   retargeted to the r2 vocabulary (    path, same names). Changes: imports (Tr2/PSpFrame, Tr2/ArmStmtP, Tr2/Sp helpers); the
   stack-word literal 536 -> 520 (P_V_OFF);       's Tr2 pconsts_transport takes two disjointness facts (   ). The statement
   is                              's body (proved there by note_siteG_r2_proof). *)
(*                    r3 (unit-d's ask of       ): ONE premise weaker: the note's stack words need only end below V
   (sp + 8 * zlength stw <= ac_sp F + 536, 536 = P_V_OFF; was <= ac_sp F), so an inlined arm may pass them at 0(sp) = SPF. P_vnote's
   P_dsl_note_spec asks only that; the note writes below sp, in V's out words and in stdout, never at [sp, V). Every caller
   of r2 still proves the new premise. Nothing else changed. *)
(*                    (G2 ORIG_S, INLINED-FRAME EDITION of a GENERIC site, DRAFT r0, NOT COMPILED): made from the     
   tree's patched text below by                       and the rules file of the same stem under orig/drafts/rules/ (every
   rule's count checked). The site takes ANY call sp with the caller's frame cells from sp up to SPF as a parameter, so an
   inlined arm calls it at sp = SPF with frame = []. Edits: the Orig/ imports; V's offset (the literal 496 -> P_V_OFF =
   536). OPEN for the compile: the Orig/ MemInvPc carries PCONSTS_any, which the Orig/ editions of the PA_ helpers
   (minvc_close_arm and the like) must pass through. *)
(*         (Part D,           ): A_noteG.note_siteG on the plain image: a note from a frame BELOW dsl_step's (want_def's /
   want_inf's create tails emit their note with their own frame live), generic in the representation as PA_note.note_siteP is.
   note_siteP's proof with the arm frame's sp (SPF - 304) made a parameter [sp] and s0 left free (P_vnote.P_dsl_note_spec is
   generic in both). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg Pf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_aflag P_vnote PA_fr_lib PA_lib PA_minv PA_model PA_note.                     (* Orig/ editions: PA_* inlined (        drafts r0) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslZlibD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Section ANoteGO.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis TW : towrite_stmt.
  #[local] Abbreviation mem := (word -> option byte).
  #[local] Abbreviation MINVC := (MemInvPc librep hp).

  (** the note's memory footprint: stack below [sp], V's output accounting cells, the stdout FILE, its buffer *)
  Definition noteW_G (F : actxP) (sp : Z) : list (Z * Z) :=
    [(ac_lo F, sp); (ac_sp F + P_V_OFF + 144, ac_sp F + P_V_OFF + 168); (AddrU.d___stdout_FILE, AddrU.d___stdout_FILE + 232); ((addr! (AddrU.d_stdout__buf + 0x8)), (addr! (AddrU.d_stdout__buf + 0x8)) + 1024)].

  (** the note post: callee-saved registers kept, the invariant re-packaged, the frame cells intact *)
  Definition noteG_post (F : actxP) (sp : Z) (d : DS) (c : vmc) (l : list Z) (m : mem) (frame : list cell)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : unit * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (ret_pc x1) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ snd r = vnote_d true l d
      /\ MINVC F (snd r) st' m' (vnote_vmc_f true l c (zlength l) (vnote_emitted c (zlength l)))
      /\ rw_cells psegs m' sp frame
      /\ presP F (winVP F) m m'
      /\ munch (noteW_G F sp) m m' /\ wmono psegs m m'.

  Lemma note_siteG : forall F (sp : Z) (d : DS) st m c (fmt line : list Z) (args : list parg) (A : Z) (stw : list word) (frame : list cell)
      (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> MINVC F d st m c ->
    rw_cells psegs m sp frame -> sp + Z.of_nat (cells_size frame) = ac_sp F -> sp mod 16 = 0 -> ac_lo F + P_VNOTE_DEPTH <= sp ->
    bytes_at psegs m sp (u64s stw) ->
    fmt_static A fmt = true -> args_static ([x12; x13; x14; x15; x16; x17] ++ stw) args -> renders fmt args line ->
    fp_calls (length fmt) fmt args = [] -> 1 <= zlength line <= 239 -> Forall (fun ch => 0 <= ch < 256) line ->
    sp + 8 * zlength stw <= ac_sp F + 504 ->   (* r3 (unit-d       ): stack words may sit at [SPF, V), 536 = P_V_OFF as a literal so callers' lia sees it; was <= ac_sp F *)
    d_out_bytes d + 239 < 2^63 -> frm0 fc ->
    implM psegs (znote ps_so set_so_ps line d) st
      (noteG_post F sp d c line m frame x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + P_V_OFF)) (wz A) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_DSL_NOTE) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros AOK MI FRM FSZ SP16 SPLO STWB FS AS REN FPC LLR BY STWL OBR FRM0.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB. unfold P_VNOTE_DEPTH in SPLO.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    pose proof P_V_OFF_val as EVO. pose proof P_LOCALS_OFF_val as ELO.   (* r2: V's offset and V's end are names in later goals *)
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & _ & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    pose proof (vw_out_written _ WF) as ROW. pose proof (vw_out_bytes _ WF) as ROB.
    unfold wz in *.
    pose proof (RHEAP_ssp _ _ _ HP) as SSP.
    assert (SPC : stdout_ptr_cells m) by (destruct UP as [U1 U2]; split; [exact U1| exact U2]).
    (* P_dsl_note_spec takes the printf pieces, not the rendered line *)
    destruct REN as (ps & PP & CAT). subst line.
    assert (LEN239 : firstn (Z.to_nat DSL_LINE_CLIP) (concat ps) = concat ps).
    { apply firstn_all2. unfold zlength in LLR. change (Z.to_nat DSL_LINE_CLIP) with 239%nat. Lia.lia. }
    destruct (stk_split _ _ _ sp _ ST ltac:(Lia.lia)) as [STlo SThi].
    (* the model: znote = dsl_note Lz = dsl_vnote_v true *)
    unfold znote, DslPrimD.dsl_note.
    eapply (implM_dsl_vnote_v Lz eq_refl eq_refl true (concat ps) d st (vnote_emitted c (zlength (firstn 239 (concat ps))))).
    { unfold vnote_emitted, vnote_em, P_vnote.DSL_OUT_MAX. rewrite E9, E23. destruct (d_terse d); cbn [zb Z.eqb negb andb]; reflexivity. }
    change (Z.to_nat DSL_LINE_CLIP) with 239%nat in *.
    eapply implM_post_evt_sp.
    { eapply implM_keeps with (f := ps_heap).
      2:{ destruct (vnote_emitted c (zlength (firstn 239 (concat ps)))); [apply stdout_fwritex_k; intros; reflexivity| apply keeps_ret]. }
      eapply (P_dsl_note_spec ps_so set_so_ps (fun s0 so => eq_refl) (fun s0 so so' => eq_refl) TW vsnprintf_c_proof
                sp (ac_sp F + P_V_OFF) (ac_lo F) A c st CAN fmt args ps (zlength (concat ps)) stw m FR fc);
        [ Lia.lia | unfold P_VNOTE_DEPTH; Lia.lia | Lia.lia | Lia.lia
        | exact SP16 | unfold P_V_OFF; Lia.lia   (*        DU: vA mod 8 = 0 *)
        | exact V | exact WFC | rewrite E22; Lia.lia | rewrite E23; Lia.lia
        | exact FS | exact AS | exact PP | exact FPC | Lia.lia | exact BY | exact STWB
        | exact STlo | exact SO | exact SSP | exact SPC | exact MEMI | exact FRM0 ]. }
    cbv beta. intros [] st2 ms2 [PO HEQ].
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & -> & FRM' & MU & WM & MI' & ST' & V' & SO' & SSP' & SPC').
    change (Z.to_nat DSL_LINE_CLIP) with 239%nat in V'.
    rewrite LEN239 in *.
    apply evt_done. exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m'.
    split; [reflexivity|]. split; [exact FRM'|]. split; [reflexivity|]. cbn [snd].
    assert (FRM2 : rw_cells psegs m' sp frame).
    { eapply rw_cells_transport; [exact FRM| exact MU| exact WM| cbn; Lia.lia]. }
    pose proof (vnote_d_same true (concat ps) d) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11).
    assert (BAND' : PCONSTS_any F m').   (* Orig/: the band through the note's footprint (below sp, V's out words, the stdout FILE and buffer: image data below ATOP) *)
    { eapply pconsts_transport; [exact BAND| exact MU| exact WM| | |]; cbn [disjoint_from]; unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF in *; repeat split; try exact I; Lia.lia. }
    split; [| split; [exact FRM2| split; [| split; [exact MU| exact WM]]]].
    - eapply (minvc_close_arm librep hp LR_FRAME LR_VM F d (vnote_d true (concat ps) d) st st2 m m'
                [(ac_lo F, sp); (ac_sp F + P_V_OFF + 144, ac_sp F + P_V_OFF + 168); (AddrU.d___stdout_FILE, AddrU.d___stdout_FILE + 232); ((addr! (AddrU.d_stdout__buf + 0x8)), (addr! (AddrU.d_stdout__buf + 0x8)) + 1024)] []
                c _ LA LBL errv);
        try first [exact BAND'| exact V| exact REL| exact WF| exact CH| exact HP| exact LR| exact ALLOCINJ| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU| exact WM| exact MI'| exact SO'| exact HEQ| exact V'
                  | exact Q1| exact Q2| exact Q3| exact Q4| exact Q5| exact Q6| exact Q7| exact Q8].
      + apply warm_cons_stk; [Lia.lia| Lia.lia|]. apply warm_cons_stk; [Lia.lia| Lia.lia|]. apply warm_cons_file. apply warm_cons_buf. apply warm_nil.
      + intros iv [].
      + (* stk lo SPF from stk lo sp and the frame cells *)
        pose proof (stk_release psegs m' (ac_lo F) sp frame ST' FRM2 ltac:(Lia.lia)) as STF.
        rewrite FSZ in STF. exact STF.
      + (* scratch_ok: untouched (stack / FILE / BUF only) *)
        eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SCR| exact Q3| exact HP| | exact MU| exact WM|].
        * intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb.
        * constructor; [left; cbn; Lia.lia|]. constructor; [left; cbn; Lia.lia|]. constructor; [right; left; cbn; Lia.lia|]. constructor; [right; right; cbn; Lia.lia| constructor].
      + apply vnote_rel. exact REL.
      + apply vnote_wf; [exact WF| Lia.lia| exact OBR].
      + unfold vnote_vmc_f. vmcbn. reflexivity.
      + unfold vnote_vmc_f. vmcbn. reflexivity.
    - eapply (presP_arm F st LA LBL m m' _ []); [exact HP| exact AOK| exact MU| exact WM| | intros iv []].
      apply wpres_cons_stk; [Lia.lia| Lia.lia|]. apply wpres_cons_V; [Lia.lia| Lia.lia|]. apply wpres_cons_file. apply wpres_cons_buf. apply wpres_nil.
  Qed.
End ANoteGO.
