(*                      (api r2          PLAIN, pin            , lps         ): THE PROOF of the fixed statement
   D17b/DP/Tr2/Seg/P_A23.P_A23_stmt = Tr2/ArmStmtP.arm_stmtPxB 23 (ARM 23, inf_copy, entry target_run+0x10ac, exit target_run+0x3b2c).
   Port of the 11-15 D17b/DP/Sp/P_icopyO.v (w2 plain text; arm_stmtP 23 there is icopy_O l.330) by symbol plus offset:
   the machine pieces are D17b/DP/Tr2/Pf/P_A23_head (ic23_s0 .. ic23_s5, ic23_fail: r2 offsets target_run+0x10ac .. +0x1168,
   +0x1730), the small pure lemmas D17b/DP/Tr2/Pf/P_A23_lib (RULING    ), every shared fact a published site (R3,    ,    ,    ) or an
   arm_machP field law (   ); the budget lift is the shared ArmBud_r2.arm_stmtPxB_of0 with BK23 / BKK23 (   ).
   SECTION HYPOTHESES (each with its 11-15 source; P_icopyO.v = w2 D17b/DP/Sp/P_icopyO.v):
     LR_FRAME, LR_VM   arm_machP fields lr_frame / lr_vm (11-15: P_icopyO.v l.211-212 Let LR_FRAME / LR_VM, from the srep laws l.144-150)
     LR_ARENA          arm_machP field lr_arena (11-15: P_zinlO.v l.205, the Section law zinl_grantO took; P_icopyO.v l.279)
     TW                towrite_stmt (P_icopyO.v l.158)
     want_inf_site_stmtO_r2  (P_icopyO.v l.160 WI : A_wantinfO_stmt.want_inf_site_stmtO)
     hput_siteL_r2     PendRep_r2.hput_siteL_stmt_r2 (P_icopyO.v l.161 HPUT : A_hputLP.hput_siteL_stmt;    )
     Z23               zstepD 23 = ZArmsGen.op_inf_copy (P_icopyO.v l.162; r2 dsl.c fa6ddf48 l.1423-1436 is the same op: R4)
     MALLOC            rmalloc_stmt (P_icopyO.v l.209)
     zinl_mallocO_r2   (P_icopyO.v l.263 P_zinlO.zinl_mallocO, the lemma the arm's stitch called)
     zinl_grantO_r2    (P_icopyO.v l.279 P_zinlO.zinl_grantO)
     icopy_call_site_r2 (P_icopyO.v l.451-647: minvc_close_grow2P, LibRepP slot laws, ZI_COPY l.159 ZiStmt2DP.inflateCopy_stmtP,
                       pend_close, plain_close, packaged at the call site; published by          , owner       )
     note_siteG_r2     (P_icopyO.v l.588 / l.649 A_noteGO.note_siteG)
     tail_generic_r2, acct_from_tailK_r2  (P_icopyO.v l.213 ACCT := P_infO_lib.acct_from_tailK, l.326 P_tails.tail_generic)
     BK23, BKK23       the budget lift's two model facts (   ; 11-15 ArmBudP.arm_stmtPxB_of0's premises).
   No other hypothesis; no axiom. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate Api14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP ExitKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec ArmKitP DslMonad DslPrimD DslRunD DslZlibD ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen SpinePure BudDef BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import A_copyL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import zinl_mallocO_r2 zinl_grantO_r2 PendRep_r2 note_siteG_r2
     want_inf_site_stmtO_r2 acct_tailK_r2 icopy_call_site_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_A23.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_A23_head P_A23_lib.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation KILLDP := (z_killD (zkillD_def raw_malloc raw_free) (zkillD_inf raw_malloc raw_free) : Z -> option DslZlib.zobj -> Z -> MD PState bptr DslZlib.zt DslZlib.zobj unit).

(** arm 23 from inflateCopy's call on (11-15 P_icopyO.v l.82 c23_kO, unchanged) *)
Definition c23_kO (z : zstrm) (ist : inflate_state) (hn : Z) : MD PState bptr DslZlib.zt DslZlib.zobj Z :=
  r <- ZHooksD.zliftD raw_malloc raw_free req_fa G0 (fun hk => Api14.inflateCopy14_m hk ist) ;;
  let '(od, rc) := r in
  znote ps_so set_so_ps (copy_line (s"inf_copy rc=") rc) ;;;
  match od with
  | Some dd => if rc =? Z_OK
               then (_ <- DslPrimD.dsl_hput DslZlib.Lz KILLDP K_INF (Some (ZO_inf z dd)) hn ;; ret DSL_OK)
               else ret DSL_LIBERR
  | None => ret DSL_LIBERR
  end.

(** 11-15 P_icopyO.v l.93 (unchanged) *)
Lemma op_inf_copy_unfoldO : ZArmsGen.op_inf_copy raw_malloc raw_free ps_so set_so_ps =
  (w <- want_inf_mP ;;
   match w with
   | None => ret DSL_SKIP
   | Some (slot, hn, z, st) =>
       ok <- DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz SIZEOF_z_stream ;;
       if negb ok then ret DSL_SKIP else c23_kO z st hn
   end).
Proof. reflexivity. Qed.

(** the arm's window: V and the hn word at SPF + 280 (11-15 P_icopyO.v l.130 W23 at SPF + 296) *)
Definition W23 (F : actxP) (a : Z) : Prop := hnWinO F (ac_sp F + 280) a.

Section Arm23O.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** the representation's laws: arm_machP's fields (   ) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
    d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  (** the sites and the library statements the arm calls *)
  Hypothesis TW : towrite_stmt.
  Hypothesis want_inf_site_stmtO_r2 : want_inf_site_stmtO_r2_stmt librep hp.
  Hypothesis hput_siteL_r2 : hput_siteL_stmt_r2 librep hp.
  Hypothesis Z23 : zstepD 23%N = ZArmsGen.op_inf_copy raw_malloc raw_free ps_so set_so_ps.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis zinl_mallocO_r2 : zinl_mallocO_r2_stmt.
  Hypothesis zinl_grantO_r2 : zinl_grantO_r2_stmt librep hp.
  Hypothesis icopy_call_site_r2 : icopy_call_site_r2_stmt librep hp.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis tail_generic_r2 : tail_generic_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.
  Hypothesis BK23 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 23%N.
  Hypothesis BKK23 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 23%N.

  (** *** THE INLINED dsl_zalloc COPY OF ARM 23 AS ONE SITE (11-15 P_icopyO.v l.170-290, r2): from the return of want_inf
      (a0 = the source stream pv, not NULL) through target_run+0x10bc .. +0x1134 to EITHER the accounting tail with s11 = 2
      (the model refused: nothing changed) OR inflateCopy's entry with zinl_grantO_r2's facts *)
  Definition zinl23_post (F : actxP) (d : DS) (st : PState) (c : vmc) (LA LBL : list block) (m : mem) (pv : Z)
      (x1 x19 x20 x21 x22 x23 x24 x25 x26 : word) : bool * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => exists (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word),
      frm0 fc' /\ zsite_common F st st' d LA LBL (ac_sp F) m m' errv'
      /\ match r with
         | (false, d') =>
             (exists y9 y10 y11 y18 : word,
                ms' = MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 (wz pv) y9 y10 y11 a2 a3 a4 a5 a6 a7
                              y18 x19 x20 x21 x22 x23 x24 x25 x26 (wz 2) t3 t4 t5 t6) FR' (wz P_ACCT) fc' None m' (seg_rom psegs))
             /\ d' = d /\ VAT psegs m' (ac_sp F + P_V_OFF) c /\ arena_chain psegs m' (mv_arena c) (d_arena d) LA
             /\ scratch_ok m' d LA /\ RHEAP st' (ac_lb F ++ LA ++ LBL) m' /\ librep m' d (pws c) LA LBL
         | (true, d') => exists (p : bptr) (A : Z),
             ms' = MS (mkR (wz P_IC_RET_COPY) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 (wz pv) (wz (A + 16)) (wz (A + 16)) (wz pv) a2 a3 a4 a5 a6 a7
                           (wz 128) x19 x20 x21 x22 x23 x24 x25 x26 (wz 2) t3 t4 t5 t6) FR' (wz P_INFLATECOPY) fc' None m' (seg_rom psegs)
             /\ d' = zgrant d p (16 + 112)
             /\ zinl_grantP librep hp F d st c LA LBL m (ac_sp F) 112 st' m' errv' p A
         end.

  Definition zinl23_site_stmt : Prop :=
    forall F (d : DS) st m c LA LBL errv (pv : Z) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    pactx_ok F ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> PCONSTS_any F m ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> mem_inv psegs m -> rauxv_ok m (ac_ab F) ->
    stk psegs m (ac_lo F) (ac_sp F) ->
    dinv d -> 0 < pv < 2^64 -> frm0 fc ->
    implM psegs (DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz SIZEOF_z_stream d) st
      (zinl23_post F d st c LA LBL m pv x1 x19 x20 x21 x22 x23 x24 x25 x26)
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_IC_RET_WI) fc None m (seg_rom psegs)).

  (** THE ARM's STITCH OF THE INLINED ALLOC (11-15 P_icopyO.v l.231): ic23_s1 / ic23_s2 around zinl_refusedO (P_A23_lib),
      zinl_mallocO_r2 and zinl_grantO_r2 *)
  Lemma zinl23_site : zinl23_site_stmt.
  Proof.
    unfold zinl23_site_stmt.
    intros F d st m c LA LBL errv pv FR fc x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           AOK V REL WF BAND CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI AUX ST DI PVP FRM.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & _ & _).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ELV & _).
    pose proof (vw_live _ WF) as RLV.
    pose proof BAND as (af & rp & PC).
    change SIZEOF_z_stream with (Z.to_N 112).
    unfold wz.
    apply implM_prefix'.
    eapply (ic23_s1 _ (ac_sp F) pv af rp (ac_k F) c m FR fc); [lia| lia| lia| exact V| exact WFC| exact PC| lia| | |].
    - intros X. exfalso. lia.
    - (* ---- the live cap refuses: the model's step returns false; the machine is at the accounting tail ---- *)
      intros y10 y11 y12 _ C. apply evt_done.
      eapply (zinl_refusedO d st 112); [lia| lia| lia|].
      apply evt_done. unfold zinl23_post.
      exists x5, x6, x7, y12, x13, x14, x15, x16, x17, x28, x29, x30, x31, FR, fc, m, errv.
      split; [exact FRM|]. split.
      { unfold zsite_common. split; [exact MEMI|]. split; [exact ST|]. split; [exact ERR|]. split; [exact AUX|]. split; [reflexivity|].
        split; [exact AEF|]. split; [exact SO|]. split; [exact PAY|]. split; [exact CFG|]. split; [exact UP|]. split; [exact UR|].
        split; [intros A0 cs H0 _ _; exact H0|].
        split; [intros a _ _; split; [reflexivity| intros X; exact X]|].
        unfold rpres. intros a _ _ _. split; [reflexivity| intros X; exact X]. }
      split; [exists x9, y10, y11, x18; reflexivity|].
      split; [reflexivity|]. split; [exact V|]. split; [exact CH|]. split; [exact SCR|]. split; [exact HP| exact LR].
    - (* ---- the cap passes: the call (zinl_mallocO_r2), then memset and the link (ic23_s2), then the grant (zinl_grantO_r2) ---- *)
      intros y11 y12 _ C. apply evt_done.
      eapply implM_post_evt.
      { eapply (zinl_mallocO_r2 MALLOC (ac_lo F) (ac_ab F) (ac_sp F) 112 d st (ac_lb F ++ LA ++ LBL) m FR fc errv);
          [exact HP| exact AUX| lia| exact AB47| exact ST| exact CE| unfold ZINL_STACK_P, RMALLOC_STACK; lia| exact ERR| exact MEMI| lia| lia| lia]. }
      cbv beta. intros [ok dz] st' ms' PO.
      destruct PO as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2 & errv2 & p & A & -> & E & MALP).
      injection E as -> ->.
      pose proof MALP as (MI2 & ST2 & ERR2 & AUX2 & HPR & FAE & SOE & BR & HEAP2 & (junk & BLK2)).
      pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
      unfold wz.
      rewrite (ret_pc_even P_IC_RET_MALLOC) by (unfold P_IC_RET_MALLOC; cbn; lia).
      assert (V2 : VAT psegs m2 (ac_sp F + P_V_OFF) c).
      { unfold VAT in *. eapply rheap_pres_rw_cells; [exact HPR| exact V| left; unfold P_V_OFF; lia]. }
      eapply (ic23_s2 _ (ac_sp F) pv A c junk m2 FR fc); [lia| lia| lia| lia| unfold P_V_OFF in V2; exact V2| exact WFC| exact MI2| | |].
      + intros _. split; [exact BLK2| lia].
      + intros X. exfalso. lia.
      + intros m' y5 y6 y7 z12 z13 z14 z15 z16 z17 y28 y29 y30 y31 _ V' BLK' MU' WM' MI'. apply evt_done.
        assert (GP : zinl_grantP librep hp F d st c LA LBL m (ac_sp F) 112 st' m' errv2 p A).
        { eapply (zinl_grantO_r2 LR_FRAME LR_ARENA F d st st' m m2 m' c LA LBL errv errv2 (ac_sp F) 112 p A);
            first [exact AOK| exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG
                  | exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR| exact MEMI| exact AUX| exact ST| exact A16| exact MALP
                  | exact WM'| exact MI'| idtac].
          all: try (unfold ZINL_STACK_P, RMALLOC_STACK; lia).
          all: try (unfold P_V_OFF; exact MU').
          all: try (unfold P_V_OFF in V' |- *; exact V').
          all: try exact BLK'. }
        unfold zinl23_post.
        exists y5, y6, y7, z12, z13, z14, z15, z16, z17, y28, y29, y30, y31, FR, fc, m', errv2.
        split; [exact FRM|]. split; [exact (proj1 GP)|].
        exists p, A. split; [reflexivity|]. split; [reflexivity| exact GP].
  Qed.

  (** EVERY EXIT (11-15 P_icopyO.v l.295 icopy_exit, r2 bands): at the accounting tail with s11 = rcv, the accounting from the
      relation at the last memory; the scratch bands ride from the entry memory across the arm's window, the hn word is given at
      the last memory *)
  Lemma icopy_exit : forall F (d dn : DS) (m mn : mem) (stn : PState) (cn : vmc) (rcv : Z) (scr hs loc h2 : list byte) (wn : word)
      (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 : word) (FRn : bvmap 5 word) (fcn : bv 32),
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d -> 0 <= rcv <= 2 ->
    MemInvPc librep hp F dn stn mn cn -> dinv dn -> arm_frame d dn ->
    rw_cells psegs m (ac_sp F) [CB 80 scr] -> rw_cells psegs m (ac_sp F + 264) [CB 8 hs] -> rw_cells psegs m (ac_sp F + 1168) [CB 56 loc] ->
    rw_cells psegs m (ac_sp F + 288) [CB 232 h2] ->
    presP F (W23 F) m mn -> rw_cells psegs mn (ac_sp F + 280) [C8 wn] -> frm0 fcn ->
    evt psegs (arm_postP librep hp F 23%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) (tt, account_fun (Z.of_N 23%N) rcv dn) stn)
      (MS (plregs (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
                  x16 x17 x18 (Z_to_bv 64 23) (Z_to_bv 64 rcv) x28 x29 x30 x31)
          FRn (Z_to_bv 64 P_ACCT) fcn None mn (seg_rom psegs)).
  Proof.
    intros until fcn. intros AOK NOK NLE NSK RCB MCn DIn AFn SB0 SBH SB2 SH2 PRn HNn FRMn.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    assert (PR17 : presP F (W17 F) m mn).
    { eapply presP_mono; [| exact PRn]. intros a [H|[_ H]]; [left; exact H| right; lia]. }
    assert (SH2n : rw_cells psegs mn (ac_sp F + 288) [CB 232 h2]).
    { eapply (rw_cells_presP_keepO F (W23 F) m mn); [exact SH2| exact PRn| lia| cbn; lia|].
      intros a Ha [X|[_ X]]; [unfold winVP, P_V_OFF in X; cbn in Ha; lia| cbn in Ha; lia]. }
    assert (HLn : exists hl, rw_cells psegs mn (ac_sp F + P_S_OFF) [CB 240 hl]).
    { assert (X : rw_cells psegs mn (ac_sp F + 280) ([] ++ [C8 wn; CB 232 h2] ++ [])).
      { cbn [app]. apply (proj2 (rw_cells_app psegs _ _ [_] _)). split; [exact HNn|]. cbn [cells_size csize Nat.add].
        replace (ac_sp F + 280 + Z.of_nat 8) with (ac_sp F + 288) by lia. exact SH2n. }
      pose proof (rw_cells_merge psegs mn _ [] _ [] X) as Y. cbn [app cells_size csize Nat.add] in Y. unfold P_S_OFF. eexists. exact Y. }
    pose proof (pscratch_W17 F m mn scr hs loc AOK SB0 SBH SB2 PR17 HLn) as PSCRn.
    assert (PRAn : presP F (winArmP F) m mn) by (eapply presP_mono; [exact (W17_arm F)| exact PR17]).
    destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 23%N d dn m mn stn cn rcv AOK NOK NLE NSK RCB MCn PSCRn PRAn DIn AFn)
      as (WFCn & Vn & MEMIn & SP0 & SPB & PRM & TK).
    unfold P_ACCT. change (addr! (AddrP.f_target_run + 0x3acc)) with P_TAIL_GENERIC.
    eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) cn FRn fcn WFCn mn 23 rcv); [lia| exact RCB| exact Vn| exact PRM| exact MEMIn|].
    exact (TK x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 23) (Z_to_bv 64 rcv) x28 x29 x30 x31 FRn fcn FRMn).
  Qed.

  (** THE CORE (11-15 P_icopyO.v l.330 icopy_O): arm_stmtP 23 over the r2 vocabulary *)
  Theorem icopy_O : arm_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp 23%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s11 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    destruct PSCR as ((scr & SB0) & (hs & SBH) & (hl & SB1) & (loc & SB2)). unfold P_HN_OFF, P_S_OFF, P_LOCALS_OFF in SBH, SB1, SB2.
    (* the        band [280,520): [280,288) the hn word | [288,520) *)
    pose proof (rw_cells_split_CB psegs m (ac_sp F + 280) [] 240 hl [] [8; 232]%nat SB1 ltac:(reflexivity)) as SBs.
    cbn [mk_CB_cells app] in SBs.
    lazymatch type of SBs with rw_cells _ _ _ (CB 8 ?a :: CB 232 ?b :: _) => set (h1 := a) in SBs; set (h2 := b) in SBs end.
    pose proof (rw_cells_cb_words m (ac_sp F + 280) [] 1 h1 [CB 232 h2] SBs) as SHw.
    cbn [zcells zjunks app map firstn skipn] in SHw. clear SBs.
    set (whn := zjunk _) in SHw.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SHw) as [HN0 SH2]. cbn [cells_size csize Nat.add] in SH2. change (Z.of_nat 8) with 8 in SH2.
    replace (ac_sp F + 280 + 8) with (ac_sp F + 288) in SH2 by lia.
    clear SHw.
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 23%N d) with (zstepD 23%N d).
    rewrite Z23, op_inf_copy_unfoldO.
    unfold arm_regsP. rewrite <- P_IC_ENTRY_arm. unfold wz in *.
    (* ==== +0x10ac: hn := 0 ; want_inf(V, &hn) ==== *)
    apply implM_prefix'. eapply (ic23_s0 _ (ac_sp F) (Z_to_bv 64 whn) m FR fc); [lia| lia| exact MEMI| exact HN0|].
    intros m1 HN1 MU1 WM1 MI1. apply evt_done.
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (BAND1 : PCONSTS_any F m1)
      by (eapply pconsts_transport; [exact BAND| exact MU1| exact WM1| unfold P_BAND_OFF; cbn; lia| unfold P_PRIME_OFF; cbn; lia]).
    assert (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; unfold P_V_OFF; try unfold VSIZE; cbn; lia]. }
    assert (MC1 : MemInvPc librep hp F d st m1 c).
    { eapply (minvc_reframe librep hp LR_FRAME LR_VM F d d st m m1 _ c c LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact BAND1| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| reflexivity].
      all: try (eapply arena_chain_blocks_of; exact CH).
      all: try (unfold wbelow; repeat constructor; cbn; lia).
      all: unfold zlength in *; lia. }
    assert (PR01 : presP F (W23 F) m m1).
    { eapply (presP_storeO F st (LA ++ LBL) m m1 _ (ac_sp F + 280) (ac_sp F + 288)); [exact HP| exact AOK| lia| exact MU1| exact WM1|].
      intros a Ha. right. split; lia. }
    pose proof MC1 as (LA1 & LBL1 & errv1 & V1' & REL1 & WF1 & BAND1' & CH1 & SCR1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31 & ERR1 & UP1 & UR1 & MEMI1 & ST1' & AUX1).
    (* ==== w <- want_inf ==== *)
    eapply implMD_bind.
    { pose proof want_inf_site_stmtO_r2 as WIs. unfold want_inf_site_stmtO_r2_stmt, P_V_OFF in WIs.
      eapply (WIs F d st m1 c LA1 LBL1 errv1 (ac_sp F + 280));
        first [ exact AOK| exact V1'| exact REL1| exact WF1| exact BAND1'| exact CH1| exact SCR1| exact HP1| exact LR1| exact AEF1| exact SO1| exact PAY1| exact CFG1
              | exact IB11| exact IB21| exact IB31| exact ERR1| exact UP1| exact UR1| exact MEMI1| exact AUX1| exact ST1'| exact DI| exact RM1
              | (unfold ZI_TICKS_P; lia)| lia| (right; split; [reflexivity| eexists; exact HN1])| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & HNC & WRES).
    rewrite (ret_pc_even P_IC_RET_WI) by (unfold P_IC_RET_WI; cbn; lia).
    destruct (HNC ltac:(lia)) as (w2 & HN2 & HNV).
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    pose proof (u8_pre_ofA hp F d2 st2 m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as (WFC2 & _ & _).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
    assert (PR02 : presP F (W23 F) m m2) by (eapply presP_trans; [exact PR01| exact PR2]).
    assert (AF2 : arm_frame d d2) by (eapply (mf_arm_frame 1); [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
    destruct w as [[[[slot hnv] z] ist]|].
    2:{ (* ===== want_inf gave NULL: SKIP (target_run+0x10c4 -> the accounting tail with s11 = 2) ===== *)
      subst pv.
      pose proof REL2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ELV2 & _).
      pose proof (vw_live _ WF2) as RLV2.
      pose proof BAND2 as (af2 & rp2 & PC2').
      apply implM_prefix'.
      eapply (ic23_s1 _ (ac_sp F) 0 af2 rp2 (ac_k F) c2 m2 FR2 fc2); [lia| lia| lia| exact V2| exact WFC2| exact PC2'| lia| | |].
      - intros _. apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done. cbn [fst snd].
        rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
        eapply (icopy_exit F d d2 m m2 st2 c2 DSL_SKIP scr hs loc h2 w2);
          [exact AOK| exact NOK| exact NLE| exact NSK| unfold DSL_SKIP; lia| exact MC2| exact DI2| exact AF2| exact SB0| exact SBH| exact SB2| exact SH2
          | exact PR02| exact HN2| exact FRM2].
      - intros y10 y11 y12 X. exfalso. apply X. reflexivity.
      - intros y11 y12 X. exfalso. apply X. reflexivity. }
    (* ===== the source stream at pv: the inlined dsl_zalloc(V, 112) (the arm's stitch zinl23_site) ===== *)
    destruct WRES as (PVP & SLT & HNR & NTH & PWSL). cbn beta iota in HNV. subst w2.
    cbn beta iota zeta.
    eapply implMD_bind.
    { eapply (zinl23_site F d2 st2 m2 c2 LA2 LBL2 errv2 pv FR2 fc2);
        first [ exact AOK| exact V2| exact REL2| exact WF2| exact BAND2| exact CH2| exact SCR2| exact HP2| exact LR2| exact AEF2| exact SO2| exact PAY2| exact CFG2
              | exact IB12| exact IB22| exact IB32| exact ERR2| exact UP2| exact UR2| exact MEMI2| exact AUX2| exact ST2| exact DI2| exact PVP| exact FRM2 ]. }
    cbv beta. intros ok dz st4 ms4 PO.
    destruct PO as (q0' & q1' & q2' & b2 & b3 & b4 & b5 & b6 & b7 & q3' & q4' & q5' & q6' & FR4 & fc4 & m4 & errv4 & FRM4 & ZC & CASE).
    pose proof ZC as (MI4 & ST4 & ERR4 & AUX4 & SOE4 & AEF4 & SO4 & PAY4 & CFG4 & UP4 & UR4 & FRK4 & PR24 & RP24). unfold P_V_OFF in FRK4, RP24.
    assert (PR04 : presP F (W23 F) m m4).
    { eapply presP_trans; [exact PR02|]. eapply presP_mono; [| exact PR24]. intros a H. left. exact H. }
    assert (BAND4 : PCONSTS_any F m4).
    { eapply (band_presO F (winVP F) m2 m4); [exact BAND2| exact PR24| exact AOK|]. intros a Ha X. unfold winVP, P_V_OFF, P_BAND_OFF, P_PRIME_OFF in *. lia. }
    assert (HN4 : rw_cells psegs m4 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]) by (apply (FRK4 _ _ HN2); [lia| cbn; lia]).
    destruct ok.
    2:{ (* ======== the arena refused: DSL_SKIP, nothing changed; the site left the machine at the accounting tail ======== *)
      destruct CASE as ((y9 & y10 & y11 & y18 & ->) & Edz & V4 & CH4 & SCR4 & HP4 & LR4). subst dz. cbn [negb].
      assert (MC4 : MemInvPc librep hp F d2 st4 m4 c2).
      { exists LA2, LBL2, errv4.
        split; [exact V4|]. split; [exact REL2|]. split; [exact WF2|]. split; [exact BAND4|]. split; [exact CH4|]. split; [exact SCR4|]. split; [exact HP4|]. split; [exact LR4|].
        split; [exact AEF4|]. split; [exact SO4|]. split; [exact PAY4|]. split; [exact CFG4|].
        split; [exact IB12|]. split; [exact IB22|]. split; [exact IB32|].
        split; [exact ERR4|]. split; [exact UP4|]. split; [exact UR4|]. split; [exact MI4|]. split; [exact ST4| exact AUX4]. }
      apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      eapply (icopy_exit F d d2 m m4 st4 c2 DSL_SKIP scr hs loc h2 (Z_to_bv 64 hnv));
        [exact AOK| exact NOK| exact NLE| exact NSK| unfold DSL_SKIP; lia| exact MC4| exact DI2| exact AF2| exact SB0| exact SBH| exact SB2| exact SH2
        | exact PR04| exact HN4| exact FRM4]. }
    (* ======== granted: the fresh zeroed 128-byte block (p, A) heads the arena; the machine is at inflateCopy's entry ======== *)
    destruct CASE as (p & A & -> & Edz & GP). subst dz. cbn [negb].
    set (cg := zgrow_c c2 A (16 + 112)) in *.
    set (dg := zgrant d2 p (16 + 112)) in *.
    pose proof (zgrant_fields d2 p (16 + 112)) as (G_ar & G_h & G_t & G_bl & G_pg & G_cf & G_sc & G_an & G_lv & G_pc & G_fe & G_ob & G_rg).
    fold dg in G_ar, G_h, G_t, G_bl, G_pg, G_cf, G_sc, G_an, G_lv, G_pc, G_fe, G_ob, G_rg.
    assert (PCg : d_pc dg <= d_fe dg) by (rewrite G_pc, G_fe; exact PC2).
    assert (MFg : mf 1 d dg).
    { replace 1 with (1 + 0) by reflexivity. eapply mf_trans; [exact MF2| subst dg; apply zgrant_mf0O; exact PC2| clear; lia| clear; lia]. }
    (* ==== the copy call: icopy_call_site_r2 at sp = SPF ==== *)
    unfold c23_kO.
    eapply implMD_bind.
    { eapply (icopy_call_site_r2 F d2 st2 st4 m2 m4 c2 LA2 LBL2 errv4 p A pv hnv slot z ist);
        [ exact AOK| exact GP| exact BAND4| exact IB12| exact IB22| exact IB32| exact DI2| exact PC2
        | (pose proof (mf_alloc_n _ _ _ MF2); unfold ZI2_TICKS; lia)
        | exact SLT| exact NTH| exact PWSL| exact PVP| exact HNR| (unfold P_IC_RET_COPY; vm_compute; reflexivity)| exact FRM4 ]. }
    cbv beta. intros [od rcv] d1 st5 ms5 PO5. unfold icopy_post in PO5. cbv beta iota zeta in PO5.
    destruct PO5 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR5 & fc5 & m5 & -> & FRM5 & RCR & DI1 & MF1 & PR45 & FRK5 & OD).
    change (zgrant d2 p (16 + 112)) with dg in MF1. change (zgrow_c c2 A (16 + 112)) with cg in OD.
    rewrite (ret_pc_even P_IC_RET_COPY) by (unfold P_IC_RET_COPY; cbn; lia).
    assert (HN5 : rw_cells psegs m5 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]) by (apply (FRK5 _ _ HN4); [lia| cbn; unfold P_V_OFF; lia]).
    assert (PR05 : presP F (W23 F) m m5).
    { eapply presP_trans; [exact PR04|]. eapply presP_mono; [| exact PR45]. intros a H. left. exact H. }
    assert (PC1 : d_pc d1 <= d_fe d1) by (pose proof (mf_pc _ _ _ MF1); pose proof (mf_fe _ _ _ MF1); lia).
    assert (OB1 : d_out_bytes d1 + 239 < 2^63).
    { pose proof (mf_out_bytes _ _ _ MFg). pose proof (mf_out_bytes _ _ _ MF1). unfold ZI2_TICKS in *. lia. }
    assert (TAGL : zlength (s"inf_copy rc=") <= 200) by (vm_compute; discriminate).
    assert (TAGB : Forall (fun ch => 0 <= ch < 256) (s"inf_copy rc=")) by (apply bytes_ok_s).
    pose proof (copy_line_lenO (s"inf_copy rc=") rcv TAGL) as LL1. pose proof (copy_line_bytesO (s"inf_copy rc=") rcv TAGB) as LB1.
    set (l1 := copy_line (s"inf_copy rc=") rcv) in *.
    assert (MFn : forall (dn : DS), mf 1 d1 dn -> mf 4 d dn).
    { intros dn M. replace 4 with (1 + ZI2_TICKS + 1) by reflexivity.
      eapply mf_trans; [eapply mf_trans; [exact MFg| exact MF1| unfold ZI2_TICKS; lia| unfold ZI2_TICKS; lia]| exact M| unfold ZI2_TICKS; lia| unfold ZI2_TICKS; lia]. }
    (* ==== +0x1138: rc into s0 ; the note's arguments ==== *)
    apply implM_prefix'. eapply (ic23_s3 _ (ac_sp F) (Z_to_bv 64 rcv) m5 FR5 fc5); [lia| lia|]. apply evt_done.
    cbv beta iota.
    destruct od as [dd|].
    + (* ======== Z_OK: the copy is pending (   ), the note, then filed ======== *)
      destruct OD as (RC0 & P & nb & PL & MP5).
      pose proof PL as [_ PLF PLVM _ _ _ _ _].
      eapply implMD_bind.
      { eapply (note_siteG_r2 P hp PLF PLVM TW F (ac_sp F) d1 st5 m5 cg ZF_inf_copy_rc l1 [PA_i rcv] AddrP.a_target_run_22 [] []);
          [ exact AOK | exact MP5 | apply rw_cells_nil17; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
          | cbn [u64s map app]; apply bytes_at_nil; lia
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]; split; [split; [clear - RCR; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_gdO]| exact I]
          | subst l1; apply zline_inf_copy; exact RCR
          | vm_compute; reflexivity
          | exact LL1
          | exact LB1
          | unfold zlength; cbn [length Z.of_nat]; lia
          | exact OB1
          | exact FRM5 ]. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (n0 & n1 & n2 & k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & n3 & n4 & n5 & n6 & FR6 & fc6 & m6 & -> & FRM6 & Ed6 & MP6 & FRc6 & PR56 & MU6 & WM6).
      cbn [snd] in Ed6. subst d6. cbn [snd] in MP6.
      assert (DI6 : dinv (vnote_d_r2 true l1 d1)) by (apply vnote_d_dinv; [clear - LL1; lia| exact OB1| exact DI1]).
      assert (MF06 : mf 4 d (vnote_d_r2 true l1 d1)) by (apply MFn; apply vnote_d_mf; [clear - LL1; lia| exact PC1]).
      rewrite (ret_pc_even P_IC_RET_NOTE) by (unfold P_IC_RET_NOTE; cbn; lia).
      assert (HN6 : rw_cells psegs m6 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]).
      { eapply (rw_cells_presP_keepO F (winVP F) m5 m6); [exact HN5| exact PR56| lia| cbn; lia|]. intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
      (* ==== rc = 0: a3 := hn ; a0 := V ; a1 := 4 ; a2 := s1 ; dsl_hput(V, K_INF, the copy, n) ==== *)
      subst rcv. change (Z_OK =? Z_OK) with true. cbv iota.
      apply implM_prefix'.
      eapply (ic23_s4 _ (ac_sp F) Z_OK (Z_to_bv 64 hnv) m6 FR6 fc6); [lia| lia| unfold Z_OK; lia| exact HN6| intros X; exfalso; apply X; reflexivity| intros _].
      apply evt_done.
      eapply implMD_bind.
      { eapply (hput_siteL_r2 P F (vnote_d_r2 true l1 d1) st6 m6 _ K_INF (ZO_inf z dd) (A + 16) hnv nb (ac_sp F) []);
          [ exact PL| exact AOK| exact MP6| exact DI6| apply rw_cells_nil17; lia| cbn; lia| exact A16| unfold ARM_STACK_P, KILL_STACK_P; lia
          | right; split; [reflexivity| exists z, dd; reflexivity]| exact HNR| (unfold P_IC_RET_HPUT; vm_compute; reflexivity)| exact FRM6 ]. }
      cbv beta. intros slot7 d7 st7 ms7 PO7. unfold hputL_post_r2 in PO7.
      destruct PO7 as (ra7 & u0 & u1 & u2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR7 & fc7 & m7 & dk & c7' & -> & FRM7 & MC7 & FRc7 & PR67
                       & Eslot & KF7 & DK7 & Ed7 & DI7 & SL16 & PW7).
      assert (MF7 : mf 4 d d7).
      { rewrite Ed7. replace 4 with (4 + 0) by lia. eapply mf_trans; [exact MF06| eapply mf0_hput_shapeO; [exact KF7|]| lia| lia].
        pose proof (vw_cur _ (di_wf _ DI6)) as (_ & X & _). exact X. }
      assert (HN7 : rw_cells psegs m7 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]).
      { eapply (rw_cells_presP_keepO F (winVP F) m6 m7); [exact HN6| exact PR67| lia| cbn; lia|]. intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
      assert (PR07 : presP F (W23 F) m m7).
      { eapply presP_trans; [exact PR05|]. eapply presP_mono; [intros a H; left; exact H|]. eapply presP_trans; [exact PR56| exact PR67]. }
      apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      rewrite (ret_pc_even P_IC_RET_HPUT) by (unfold P_IC_RET_HPUT; cbn; lia).
      eapply ic23_s5.
      eapply (icopy_exit F d d7 m m7 st7 c7' DSL_OK scr hs loc h2 (Z_to_bv 64 hnv));
        [exact AOK| exact NOK| exact NLE| exact NSK| unfold DSL_OK; lia| exact MC7| exact DI7
        | eapply (mf_arm_frame 4); [exact MF7| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]
        | exact SB0| exact SBH| exact SB2| exact SH2| exact PR07| exact HN7| exact FRM7].
    + (* ======== the copy failed: no grant; the note; DSL_LIBERR through target_run+0x1730 ======== *)
      destruct OD as (RCN & MC5).
      eapply implMD_bind.
      { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d1 st5 m5 cg ZF_inf_copy_rc l1 [PA_i rcv] AddrP.a_target_run_22 [] []);
          [ exact AOK | exact MC5 | apply rw_cells_nil17; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
          | cbn [u64s map app]; apply bytes_at_nil; lia
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]; split; [split; [clear - RCR; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_gdO]| exact I]
          | subst l1; apply zline_inf_copy; exact RCR
          | vm_compute; reflexivity
          | exact LL1
          | exact LB1
          | unfold zlength; cbn [length Z.of_nat]; lia
          | exact OB1
          | exact FRM5 ]. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (n0 & n1 & n2 & k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & n3 & n4 & n5 & n6 & FR6 & fc6 & m6 & -> & FRM6 & Ed6 & MC6 & FRc6 & PR56 & MU6 & WM6).
      cbn [snd] in Ed6. subst d6. cbn [snd] in MC6.
      assert (DI6 : dinv (vnote_d_r2 true l1 d1)) by (apply vnote_d_dinv; [clear - LL1; lia| exact OB1| exact DI1]).
      assert (MF06 : mf 4 d (vnote_d_r2 true l1 d1)) by (apply MFn; apply vnote_d_mf; [clear - LL1; lia| exact PC1]).
      rewrite (ret_pc_even P_IC_RET_NOTE) by (unfold P_IC_RET_NOTE; cbn; lia).
      assert (HN6 : rw_cells psegs m6 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]).
      { eapply (rw_cells_presP_keepO F (winVP F) m5 m6); [exact HN5| exact PR56| lia| cbn; lia|]. intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
      assert (PR06 : presP F (W23 F) m m6).
      { eapply presP_trans; [exact PR05|]. eapply presP_mono; [intros a H; left; exact H| exact PR56]. }
      cbv beta iota.
      apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      eapply (ic23_s4 _ (ac_sp F) rcv (Z_to_bv 64 hnv) m6 FR6 fc6); [lia| lia| exact RCR| exact HN6| intros _| intros X; exfalso; apply RCN; rewrite X; reflexivity].
      eapply ic23_fail.
      eapply (icopy_exit F d (vnote_d_r2 true l1 d1) m m6 st6 _ DSL_LIBERR scr hs loc h2 (Z_to_bv 64 hnv));
        [exact AOK| exact NOK| exact NLE| exact NSK| unfold DSL_LIBERR; lia| exact MC6| exact DI6
        | eapply (mf_arm_frame 4); [exact MF06| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]
        | exact SB0| exact SBH| exact SB2| exact SH2| exact PR06| exact HN6| exact FRM6].
  Qed.

  (** THE TOP: the fixed statement, by the shared budget lift (   ) *)
  Theorem P_A23_proof : P_A23_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold P_A23_stmt.
    apply (arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 23%N); [| exact BK23| exact BKK23].
    apply arm_stmtPx_of. exact icopy_O.
  Qed.
End Arm23O.
