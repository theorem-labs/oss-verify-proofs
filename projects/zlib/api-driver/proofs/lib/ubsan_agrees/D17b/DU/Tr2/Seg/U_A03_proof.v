(*           /                         target_run segment U_A03 = ARM 3 (def_new) on the r2 UBSAN pin (api r2         ,
               ubsan         , lps         ): the proof of the fixed statement D17b/DU/Tr2/Seg/U_A03.U_A03_stmt (= arm_stmtPxB 3).
   Route (        R1, R3, R5,    ,    ,    ,    ): the 11-15 UBSan arm-3 proof (        D17b/DU/Sp/A3.v Section Arm3 l.70-125, its
   head A3_head.v and tail A3_tail / A3_ctail) in the plain shape of the 11-15 plain proof (w2 D17b/DP/Sp/P_defnewO.v Section
   Arm3O l.231-320), the r2 UBSan offsets (machine walk: D17b/DU/Tr2/Seg/U_A03_walk), the model head in D17b/DU/Tr2/Seg/U_A03_lib (over the
   BUILT DU Tr2/Sp/PA_model), every shared fact a Section Hypothesis from a published site (                    ), the budget
   lift by sites/du/ArmBud_r2 (   ).
   Pieces: ua3_note_tail (dsl_note's entry .. the tail), ua3_init_tail (deflateInit2_'s entry .. the note), ua3_core (the arm,
   arm_stmtP 3), U_A03_proof (the statement, arm_stmtPxB 3, by du/ArmBud_r2). Walk by          ; lib, core and tails by
               (the successor seat). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Bytes Mem Frame MState Exec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface.   (* towrite_stmt *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres USpVm U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ByteFacts ArmKitP ZArmsD BudDef BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv PA_hnO PA_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require PA_sites.   (* implMD_bind_cps, qualified *)
(* the shared sites (R3,    ,    ): statements only *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_flag_spec_r2 dsl_zalloc_spec_r2 zalloc_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import acct_tailK_r2 acct_post_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require note_siteG_r2 PendRep_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require zinl_close2O_r2 deflateInit2_siteO_r2 note_msg_siteO_r2 LibRepGrant_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmtDU ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Printf_model Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require U_zlinesD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Pf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require P_vnote.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_model.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A03.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require U_A03_walk U_A03_lib.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** the model's init with the plain choice pushed into its arguments (11-15 w2 D17b/DP/Sp/P_defnewO.v l.124 dn_init_eq) *)
Lemma dn_init_eq : forall (plain : bool) level wb0 ml st0,
  ZHooksD.zliftD raw_malloc raw_free (T:=DslZlib.zt) (H:=DslZlib.zobj) ZHooksD.req_fa ZHooksD.G0 (fun hk => if plain then Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL Z_DEFAULT_STRATEGY
                                                 else Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED (if plain then 15 else wb0) ml st0)
  = ZHooksD.zliftD raw_malloc raw_free (T:=DslZlib.zt) (H:=DslZlib.zobj) ZHooksD.req_fa ZHooksD.G0 (fun hk => Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED
                                                 (if plain then 15 else wb0) (if plain then 8 else ml) (if plain then 0 else st0)).
Proof. intros [|] level wb0 ml st0; reflexivity. Qed.

(** op_def_new from [ok <- new_stream] on, at the r2 instance, in named pieces (the 11-15 UBSan         D17b/DU/Sp/A3.v l.47
    a3_create_k form; the text is ZArmsGen.v l.275-290's), so the arm's goals carry a name instead of the whole tail (   ) *)
Definition ua3_k_note (os : option deflate_state) (zr : ZRet) (wb : Z) : MD PState bptr DslZlib.zt DslZlib.zobj Z :=
  match os with
  | Some ds =>
      if zr_rc zr =? Z_OK then
        _ <- DslPrimD.dsl_hput DslZlib.Lz (z_killD (zkillD_def raw_malloc raw_free) (zkillD_inf raw_malloc raw_free)) K_DEF
               (Some (ZO_def (zr_strm zr) ds)) (wb + WB_BIAS) ;; DslPrimD.ret DSL_OK
      else (ZArmsGen.note_msg ps_so set_so_ps (zr_strm zr) ;;; DslPrimD.ret DSL_LIBERR)
  | None => ZArmsGen.note_msg ps_so set_so_ps (zr_strm zr) ;;; DslPrimD.ret DSL_LIBERR
  end.
Definition ua3_k_init (plain : bool) (level wb0 ml st : Z) : MD PState bptr DslZlib.zt DslZlib.zobj Z :=
  let wb := if plain then 15 else wb0 in
  r <- ZHooksD.zliftD raw_malloc raw_free (T:=DslZlib.zt) (H:=DslZlib.zobj) ZHooksD.req_fa ZHooksD.G0
         (fun hk => if plain then Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL Z_DEFAULT_STRATEGY
                    else Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml st) ;;
  let '(os, zr) := r in
  znote ps_so set_so_ps (s"def_new lvl=" ++ sdecZ level ++ s" wb=" ++ sdecZ wb ++ s" ml=" ++ sdecZ ml ++ s" st=" ++ sdecZ st
        ++ s" plain=" ++ sdecZ (if plain then 1 else 0) ++ s" rc=" ++ sdecZ (zr_rc zr) ++ nl) ;;;
  ua3_k_note os zr wb.
Definition ua3_k_flag (level wb0 ml st : Z) (plain : bool) : MD PState bptr DslZlib.zt DslZlib.zobj Z :=
  ok <- DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz SIZEOF_z_stream ;;
  if negb ok then DslPrimD.ret DSL_SKIP else ua3_k_init plain level wb0 ml st.
Lemma op_def_new_unfold : ZArmsGen.op_def_new raw_malloc raw_free ps_so set_so_ps =
  (lv <- DslPrimD.dsl_choice 12 ;; mlc <- DslPrimD.dsl_choice 11 ;; stc <- DslPrimD.dsl_choice 6 ;;
   bs <- DslPrimD.dsl_choice 8 ;; wrap <- DslPrimD.dsl_choice 3 ;;
   plain <- DslPrimD.dsl_flag ;;
   ua3_k_flag (-2 + Z.of_N lv) (ZArmsGen.wb_of (8 + Z.of_N bs) wrap) (Z.of_N mlc) (Z.of_N stc) plain).
Proof. reflexivity. Qed.

Section Arm3U.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> dstate bptr DslZlib.zt DslZlib.zobj -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** the arm family has the 11-15 op_def_new at index 3 (R4,      dsl.c fa6ddf48 l.863-886 = ZArmsGen.op_def_new l.267-290,
      same reads, note, report and return; ZArmsGen has no op_def_new_r2) — 11-15 P_defnewO.v:253, A3.v:96 *)
  Hypothesis Z3 : zstepD 3%N = ZArmsGen.op_def_new raw_malloc raw_free ps_so set_so_ps.
  (** the representation laws used (     the arm_machP field shapes; 11-15 A3.v:98-100 Let LR_FRAME / LR_VM / LR_ARENA,
      P_defnewO.v:268-269) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
      d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  (** dsl.c's fa_ready byte is 1 under the representation (     the arm_machP field lr_fa_ready's shape; 11-15 P_defnewO.v
      l.459 LibRepP.lux_fa_ready of the concrete librepP) — read by new_stream's hook stores *)
  Hypothesis LR_FA_READY : forall m d ps LA LBL, librep m d ps LA LBL -> rw_cells psegs m (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]].
  (** allocator and __towrite (11-15 P_defnewO.v:254, :256; A3.v:94) *)
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis TW : towrite_stmt.
  (** the call sites (R3; 11-15 sources in each site file's header) *)
  Hypothesis dsl_flag_spec_r2 : dsl_flag_spec_stmt_r2.                                   (* 11-15 H_flag.v:65 *)
  Hypothesis zalloc_siteA_r2 : zalloc_siteA_r2_stmt librep hp.                           (* 11-15 A_sites.v:168 *)
  Hypothesis zinl_close2O_r2 : zinl_close2O_r2.zinl_close2O_r2_stmt.                    (* 11-15 P_zinlO.v:403; DU A_sites.v:305 *)
  Hypothesis deflateInit2_siteO_r2 : deflateInit2_siteO_r2.deflateInit2_siteO_r2_stmt librep hp.  (* 11-15 ZdStmtDU.v:96 + pend / plain close *)
  Hypothesis note_siteG_r2 : note_siteG_r2.note_siteG_r2_stmt.                          (* 11-15 A_noteGO.v:66 *)
  Hypothesis note_msg_siteO_r2 : note_msg_siteO_r2.note_msg_siteO_r2_stmt.              (* 11-15 PA_notemsg.v note_msg_siteO *)
  Hypothesis hput_siteL_r2 : PendRep_r2.hput_siteL_stmt_r2 librep hp.                     (* 11-15 A_hputLP.v:99 *)
  Hypothesis acct_post_t2930_r2 : acct_post_t2930_r2_stmt librep hp.                     (* 11-15 P_infO_lib acct_from_tailK + P_tails *)
  Hypothesis acct_post_t2934_r2 : acct_post_t2934_r2_stmt librep hp.
  (** the budget lift (   ) *)
  Hypothesis BK3 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 3%N.
  Hypothesis BKK3 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 3%N.

  #[local] Abbreviation MINVC := (MemInvPc librep hp).

  (** ARM 3 from dsl_note's entry (target_run+0x20dc .. jal dsl_note, ra +0x2104) to the accounting tail +0x2930: the note,
      then dsl_hput of the pending stream (rc = Z_OK) or note_msg (rc <> Z_OK), DSL_OK / DSL_LIBERR (11-15 w2 P_defnewO.v
      l.637-821); [os] / [zr] / [nb] as du/deflateInit2_siteO_r2's post leaves them *)
  Lemma ua3_note_tail : forall (F : actxP) (d : DS) (m : mem) (c : vmc) (P : list byte) (kpl : bool) (A : Z)
      (d8 : DS) (st8 : PState) (m8 : mem) (c7 : vmc) (os : option deflate_state) (zr : ZRet) (nb : list (N * (bptr * Z)))
      (t0' t1' t2' t3' t4' t5' t6' s10 : word) (FR1 : bvmap 5 word) (fc1 : bv 32),
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d -> arm_room d ->
    rblock_range A (16 + 112) ->
    0 <= U_A03_walk.ua3_b1 c P < 256 -> 0 <= U_A03_walk.ua3_b2 c P < 256 -> 0 <= U_A03_walk.ua3_b3 c P < 256 ->
    -15 <= U_A03_walk.ua3_wb0 c P <= 31 -> -2^31 <= zr_rc zr < 2^31 -> frm0 fc1 ->
    dinv d8 -> mf 5 d d8 -> d_pc d8 <= d_fe d8 -> d_out_bytes d8 = d_out_bytes d ->
    pscratch F m8 -> presP F (winArmP F) m m8 -> rw_cells psegs m8 (ac_sp F + 144) [C8 (Z_to_bv 64 (Z.of_N 3))] ->
    match os with
    | Some ds => zr_rc zr = Z_OK /\ ds_gzhead ds = 0
                 /\ exists Pp, PendRep_r2.pend_laws librep hp Pp K_DEF (ZO_def (zr_strm zr) ds) (A + 16)
                                  ((if kpl then 15 else U_A03_walk.ua3_wb0 c P) + WB_BIAS) nb /\ MemInvPc Pp hp F d8 st8 m8 c7
    | None => zr_rc zr <> Z_OK /\ nb = [] /\ MemInvPc librep hp F d8 st8 m8 c7
              /\ exists ma, ZRepU.zmsgU (zs_msg (zr_strm zr)) = Some ma /\ rw_cells psegs m8 (A + 16 + AddrU.o_z_stream__msg) [C8 (Z_to_bv 64 ma)]
    end ->
    evt psegs (fun ms' => implM psegs
                 (bindD (znote ps_so set_so_ps (U_A03_lib.dn_lineO (U_A03_walk.ua3_b1 c P mod 12 - 2) (if kpl then 15 else U_A03_walk.ua3_wb0 c P)
                           (U_A03_walk.ua3_b2 c P mod 11) (U_A03_walk.ua3_b3 c P mod 6) (if kpl then 1 else 0) (zr_rc zr)))
                        (fun _ => ua3_k_note os zr (if kpl then 15 else U_A03_walk.ua3_wb0 c P)) d8) st8
                 (fun r st' ms'' => implM psegs (accountD (Z.of_N 3) (fst r) (snd r)) st'
                                      (arm_postP librep hp F 3 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms'') ms')
      (MS (mkR (Z_to_bv 64 U_A03_walk.UA3_RET_NOTE) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0' t1' t2'
               (Z_to_bv 64 (if kpl then 15 else U_A03_walk.ua3_wb0 c P)) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 (ac_sp F + P_V_OFF))
               (Z_to_bv 64 U_A03_walk.U_A3_FMT) (Z_to_bv 64 (U_A03_walk.ua3_b1 c P mod 12 - 2))
               (Z_to_bv 64 (if kpl then 15 else U_A03_walk.ua3_wb0 c P)) (Z_to_bv 64 (U_A03_walk.ua3_b2 c P mod 11))
               (Z_to_bv 64 (U_A03_walk.ua3_b3 c P mod 6)) (Z_to_bv 64 (Z.b2z kpl)) (Z_to_bv 64 (zr_rc zr))
               (Z_to_bv 64 (U_A03_walk.ua3_b2 c P mod 11)) (Z_to_bv 64 (U_A03_walk.ua3_b1 c P mod 12 - 2))
               (Z_to_bv 64 (Z.b2z kpl)) (Z_to_bv 64 171) (Z_to_bv 64 (U_A03_walk.ua3_b3 c P mod 6)) (Z_to_bv 64 (zr_rc zr))
               (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 (ac_sp F + P_VH_END)) s10 (Z_to_bv 64 1) t3' t4' t5' t6')
          FR1 (Z_to_bv 64 U_A03_walk.U_DSL_NOTE) fc1 None m8 (seg_rom psegs)).
  Proof.
    intros F d m c P kpl A d8 st8 m8 c7 os zr nb t0' t1' t2' t3' t4' t5' t6' s10 FR1 fc1
           AOK NOK NLE NSK ROOM RBR B1R B2R B3R WB0R RCR FRM1 DI8 M08 PC8 EOB8 PSCR8 PR08 OP8 OS.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_TICKS_MAX in RM2. unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3.
    pose proof RBR as (BA1 & BA2 & BA3 & BA4 & BA5).
    set (q := A + 16) in *.
    pose proof (Z.mod_pos_bound (U_A03_walk.ua3_b1 c P) 12 eq_refl) as M12.
    pose proof (Z.mod_pos_bound (U_A03_walk.ua3_b2 c P) 11 eq_refl) as M11.
    pose proof (Z.mod_pos_bound (U_A03_walk.ua3_b3 c P) 6 eq_refl) as M6.
    assert (OB8 : d_out_bytes d8 + 239 < 2^63) by (rewrite EOB8; lia).
    assert (WBV : -2^31 <= (if kpl then 15 else U_A03_walk.ua3_wb0 c P) < 2^31) by (destruct kpl; lia).
    assert (WBV' : -15 <= (if kpl then 15 else U_A03_walk.ua3_wb0 c P) <= 31) by (destruct kpl; lia).
    assert (PLR : -2^31 <= (if kpl then 1 else 0) < 2^31) by (destruct kpl; lia).
    apply evt_done.
    destruct os as [ds|].
    - (* ======== Z_OK: the stream is pending: the note, dsl_hput, DSL_OK ======== *)
      destruct OS as (RC0 & GZ0 & Pp & PL & MP8).
      eapply implMD_bind.
      { eapply (note_siteG_r2 Pp hp (PendRep_r2.pl_frame _ _ _ _ _ _ _ _ PL) (PendRep_r2.pl_vm _ _ _ _ _ _ _ _ PL) TW F (ac_sp F) d8 st8 m8 c7
                  Printf_zfmts.ZF_def_new_lvl _
                  [Printf_model.PA_i (U_A03_walk.ua3_b1 c P mod 12 - 2); Printf_model.PA_i (if kpl then 15 else U_A03_walk.ua3_wb0 c P);
                   Printf_model.PA_i (U_A03_walk.ua3_b2 c P mod 11); Printf_model.PA_i (U_A03_walk.ua3_b3 c P mod 6);
                   Printf_model.PA_i (if kpl then 1 else 0); Printf_model.PA_i (zr_rc zr)]
                  U_A03_walk.U_A3_FMT [] []);
          [ exact AOK| exact MP8| apply U_A03_lib.dn_rw_cells_nil; lia| cbn; lia| exact A16| unfold P_vnote.P_VNOTE_DEPTH; lia
          | cbn [u64s map app]; apply bytes_at_nil; lia
          | exact U_A03_lib.dn_fmt_static
          | cbn [Pf_iface.args_static app];
            split; [apply U_A03_lib.li_arg; lia|]; split; [apply U_A03_lib.li_arg; exact WBV|]; split; [apply U_A03_lib.li_arg; lia|];
            split; [apply U_A03_lib.li_arg; lia|]; split; [apply U_A03_lib.li_arg; exact PLR|]; split; [apply U_A03_lib.li_arg; exact RCR| exact I]
          | unfold nl; apply U_zlinesD.zline_def_new; lia
          | apply U_A03_lib.dn_fp_calls
          | exact (U_A03_lib.dn_lineO_len _ _ _ _ _ _)
          | exact (U_A03_lib.dn_lineO_bytes _ _ _ _ _ _)
          | unfold zlength; cbn [length Z.of_nat]; lia
          | exact OB8
          | exact FRM1 ]. }
      cbv beta. intros [] d9 st9 ms9 PO9.
      destruct PO9 as (n0 & n1 & n2 & na0 & na1 & na2 & na3 & na4 & na5 & na6 & na7 & n3 & n4 & n5 & n6 & FR9 & fc9 & m9 & -> & FRM9 & Ed9 & MP9
                       & FRc9 & PR89 & MU89 & WM89).
      cbn [snd] in Ed9, MP9. subst d9.
      lazymatch type of MP9 with context [note_siteG_r2.vnote_d_r2 true ?l d8] => set (l1 := l) in * end.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; exact (U_A03_lib.dn_lineO_len _ _ _ _ _ _)).
      assert (DI9 : dinv (note_siteG_r2.vnote_d_r2 true l1 d8)) by (apply vnote_d_dinv; [lia| exact OB8| exact DI8]).
      assert (M89 : mf 1 d8 (note_siteG_r2.vnote_d_r2 true l1 d8)) by (apply vnote_d_mf; [lia| exact PC8]).
      rewrite (ret_pc_even U_A03_walk.UA3_RET_NOTE) by (unfold U_A03_walk.UA3_RET_NOTE; cbn; lia).
      unfold ua3_k_note. cbv beta iota. replace (zr_rc zr =? Z_OK) with true by (rewrite RC0; reflexivity).
      apply implM_prefix'.
      eapply (U_A03_walk.ua3_ret_note FR9 fc9 (ac_sp F) _ m9 (if kpl then 15 else U_A03_walk.ua3_wb0 c P) (zr_rc zr) (Z_to_bv 64 q));
        [lia| unfold P_TR_FRAME; lia| exact RCR| exact WBV| intros _| intros X; exfalso; apply X; rewrite RC0; reflexivity].
      apply evt_done.
      (* ==== dsl_hput(V, K_DEF, s, wb + 64) of the pending stream (the site PendRep_r2.hput_siteL_stmt_r2) ==== *)
      eapply implMD_bind.
      { eapply (hput_siteL_r2 Pp F (note_siteG_r2.vnote_d_r2 true l1 d8) st9 m9 _ K_DEF (ZO_def (zr_strm zr) ds) q
                  ((if kpl then 15 else U_A03_walk.ua3_wb0 c P) + WB_BIAS) nb (ac_sp F) []);
          [ exact PL| exact AOK| exact MP9| exact DI9| apply U_A03_lib.dn_rw_cells_nil; lia| cbn; lia| exact A16
          | unfold ARM_STACK_P, KILL_STACK_P; lia
          | left; split; [reflexivity| exists (zr_strm zr), ds; reflexivity]| unfold WB_BIAS; lia
          | unfold U_A03_walk.UA3_RET_HPUT; vm_compute; reflexivity| exact FRM9 ]. }
      cbv beta. intros slot d10 st10 ms10 PO10.
      destruct PO10 as (ra10 & k0 & k1 & k2 & ka0 & ka1 & ka2 & ka3 & ka4 & ka5 & ka6 & ka7 & k3 & k4 & k5 & k6 & FR10 & fc10 & m10 & dk & c10 & -> & FRM10
                        & MC10 & FRc10 & PR910 & Eslot & KF10 & DK10 & Ed10 & DI10 & SL16 & PW10).
      rewrite (ret_pc_even U_A03_walk.UA3_RET_HPUT) by (unfold U_A03_walk.UA3_RET_HPUT; cbn; lia).
      assert (M910 : mf 0 (note_siteG_r2.vnote_d_r2 true l1 d8) d10).
      { rewrite Ed10. eapply U_A03_lib.mf0_hput_shapeO; [exact KF10|]. pose proof (mf_pc _ _ _ M89); pose proof (mf_fe _ _ _ M89); lia. }
      assert (M010 : mf 6 d d10).
      { change 6 with (5 + (1 + 0)). eapply mf_trans; [exact M08| eapply mf_trans; [exact M89| exact M910| lia| lia]| lia| lia]. }
      assert (PR810 : presP F (winVP F) m8 m10) by (eapply presP_trans; [exact PR89| exact PR910]).
      apply implM_prefix'.
      eapply (U_A03_walk.ua3_ret_hput FR10 fc10 (ac_sp F)).
      apply evt_done. apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      eapply (acct_post_t2930_r2 LR_FRAME LR_VM F 3%N d d10 m m10 st10 c10 DSL_OK).
      + unfold acct_pre. split; [exact AOK|]. split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|].
        split; [unfold DSL_OK; lia|]. split; [cbn; lia|]. split; [exact MC10|].
        split; [eapply U_A03_lib.pscratch_keepV; [exact AOK| exact PSCR8| exact PR810]|].
        split; [eapply presP_trans; [exact PR08| eapply presP_weakenO; [exact (U_A03_lib.winVP_arm F)| exact PR810]]|].
        split; [exact DI10|]. split; [eapply (mf_arm_frame 6); [exact M010| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]| exact FRM10].
      + unfold P_OP_SPILL.
        eapply (rw_cells_presP_keepO F (winVP F) m8 m10); [exact OP8| exact PR810| lia| cbn; lia| intros a Ha X; unfold winVP, P_V_OFF in X; cbn in Ha; lia].
    - (* ======== the init failed: the note, note_msg, DSL_LIBERR ======== *)
      destruct OS as (RCN & -> & MC8 & ma & MSG & MSGC).
      eapply implMD_bind.
      { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d8 st8 m8 c7
                  Printf_zfmts.ZF_def_new_lvl _
                  [Printf_model.PA_i (U_A03_walk.ua3_b1 c P mod 12 - 2); Printf_model.PA_i (if kpl then 15 else U_A03_walk.ua3_wb0 c P);
                   Printf_model.PA_i (U_A03_walk.ua3_b2 c P mod 11); Printf_model.PA_i (U_A03_walk.ua3_b3 c P mod 6);
                   Printf_model.PA_i (if kpl then 1 else 0); Printf_model.PA_i (zr_rc zr)]
                  U_A03_walk.U_A3_FMT [] []);
          [ exact AOK| exact MC8| apply U_A03_lib.dn_rw_cells_nil; lia| cbn; lia| exact A16| unfold P_vnote.P_VNOTE_DEPTH; lia
          | cbn [u64s map app]; apply bytes_at_nil; lia
          | exact U_A03_lib.dn_fmt_static
          | cbn [Pf_iface.args_static app];
            split; [apply U_A03_lib.li_arg; lia|]; split; [apply U_A03_lib.li_arg; exact WBV|]; split; [apply U_A03_lib.li_arg; lia|];
            split; [apply U_A03_lib.li_arg; lia|]; split; [apply U_A03_lib.li_arg; exact PLR|]; split; [apply U_A03_lib.li_arg; exact RCR| exact I]
          | unfold nl; apply U_zlinesD.zline_def_new; lia
          | apply U_A03_lib.dn_fp_calls
          | exact (U_A03_lib.dn_lineO_len _ _ _ _ _ _)
          | exact (U_A03_lib.dn_lineO_bytes _ _ _ _ _ _)
          | unfold zlength; cbn [length Z.of_nat]; lia
          | exact OB8
          | exact FRM1 ]. }
      cbv beta. intros [] d9 st9 ms9 PO9.
      destruct PO9 as (n0 & n1 & n2 & na0 & na1 & na2 & na3 & na4 & na5 & na6 & na7 & n3 & n4 & n5 & n6 & FR9 & fc9 & m9 & -> & FRM9 & Ed9 & MC9
                       & FRc9 & PR89 & MU89 & WM89).
      cbn [snd] in Ed9, MC9. subst d9.
      lazymatch type of MC9 with context [note_siteG_r2.vnote_d_r2 true ?l d8] => set (l1 := l) in * end.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; exact (U_A03_lib.dn_lineO_len _ _ _ _ _ _)).
      assert (DI9 : dinv (note_siteG_r2.vnote_d_r2 true l1 d8)) by (apply vnote_d_dinv; [lia| exact OB8| exact DI8]).
      assert (M89 : mf 1 d8 (note_siteG_r2.vnote_d_r2 true l1 d8)) by (apply vnote_d_mf; [lia| exact PC8]).
      assert (OB9 : d_out_bytes (note_siteG_r2.vnote_d_r2 true l1 d8) + 239 < 2^63).
      { pose proof (mf_out_bytes _ _ _ M89) as X. rewrite EOB8 in X. lia. }
      assert (MSG9 : rw_cells psegs m9 (q + AddrU.o_z_stream__msg) [C8 (Z_to_bv 64 ma)]).
      { eapply rw_cells_transport; [exact MSGC| exact MU89| exact WM89|].
        unfold note_siteG_r2.noteW_G_r2; cbn; unfold P_V_OFF; subst q; lia. }
      rewrite (ret_pc_even U_A03_walk.UA3_RET_NOTE) by (unfold U_A03_walk.UA3_RET_NOTE; cbn; lia).
      unfold ua3_k_note. cbv beta iota.
      apply implM_prefix'.
      eapply (U_A03_walk.ua3_ret_note FR9 fc9 (ac_sp F) _ m9 (if kpl then 15 else U_A03_walk.ua3_wb0 c P) (zr_rc zr) (Z_to_bv 64 q));
        [lia| unfold P_TR_FRAME; lia| exact RCR| exact WBV| intros X; exfalso; exact (RCN X)| intros _].
      apply evt_done.
      (* ==== note_msg(V, s) (the site du/note_msg_siteO_r2) ==== *)
      eapply implMD_bind.
      { eapply (note_msg_siteO_r2 librep hp LR_FRAME LR_VM TW F (note_siteG_r2.vnote_d_r2 true l1 d8) st9 m9 _ (zr_strm zr) q ma);
          [ exact AOK| exact MC9| exact MSG| exact MSG9| subst q; Z.div_mod_to_equations; lia| subst q; lia| subst q; lia| exact OB9| exact FRM9 ]. }
      cbv beta. intros [] d11 st11 ms11 PO11.
      destruct PO11 as (j0 & j1 & j2 & ja0 & ja1 & ja2 & ja3 & ja4 & ja5 & ja6 & ja7 & j3 & j4 & j5 & j6 & FR11 & fc11 & m11 & -> & FRM11 & Ed11 & MC11
                        & FRc11 & PR911 & MU911 & WM911).
      cbn [snd] in Ed11, MC11. subst d11.
      set (l2 := note_msg_siteO_r2.nm_lineP_r2 (zr_strm zr)) in *.
      rewrite (ret_pc_even U_A03_walk.UA3_RET_NMSG) by (unfold U_A03_walk.UA3_RET_NMSG; cbn; lia).
      assert (LL2 : zlength l2 <= 239).
      { subst l2. unfold note_msg_siteO_r2.nm_lineP_r2. destruct (zs_msg (zr_strm zr) =? _); [unfold zlength; cbn; lia|].
        unfold zlength. rewrite length_firstn. lia. }
      assert (DI11 : dinv (note_siteG_r2.vnote_d_r2 true l2 (note_siteG_r2.vnote_d_r2 true l1 d8)))
        by (apply vnote_d_dinv; [exact LL2| exact OB9| exact DI9]).
      assert (M911 : mf 1 (note_siteG_r2.vnote_d_r2 true l1 d8) (note_siteG_r2.vnote_d_r2 true l2 (note_siteG_r2.vnote_d_r2 true l1 d8))).
      { apply vnote_d_mf; [exact LL2|]. pose proof (mf_pc _ _ _ M89); pose proof (mf_fe _ _ _ M89); lia. }
      assert (M011 : mf 7 d (note_siteG_r2.vnote_d_r2 true l2 (note_siteG_r2.vnote_d_r2 true l1 d8))).
      { change 7 with (5 + (1 + 1)). eapply mf_trans; [exact M08| eapply mf_trans; [exact M89| exact M911| lia| lia]| lia| lia]. }
      assert (PR811 : presP F (winVP F) m8 m11) by (eapply presP_trans; [exact PR89| exact PR911]).
      apply implM_prefix'.
      eapply (U_A03_walk.ua3_ret_nmsg FR11 fc11 (ac_sp F)).
      apply evt_done. apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      eapply (acct_post_t2930_r2 LR_FRAME LR_VM F 3%N d _ m m11 st11 _ DSL_LIBERR).
      + unfold acct_pre. split; [exact AOK|]. split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|].
        split; [unfold DSL_LIBERR; lia|]. split; [cbn; lia|]. split; [exact MC11|].
        split; [eapply U_A03_lib.pscratch_keepV; [exact AOK| exact PSCR8| exact PR811]|].
        split; [eapply presP_trans; [exact PR08| eapply presP_weakenO; [exact (U_A03_lib.winVP_arm F)| exact PR811]]|].
        split; [exact DI11|]. split; [eapply (mf_arm_frame 7); [exact M011| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]| exact FRM11].
      + unfold P_OP_SPILL.
        eapply (rw_cells_presP_keepO F (winVP F) m8 m11); [exact OP8| exact PR811| lia| cbn; lia| intros a Ha X; unfold winVP, P_V_OFF in X; cbn in Ha; lia].
  Qed.

  (** ARM 3 from deflateInit2_'s entry (plain: through deflateInit_'s tail jump, ra target_run+0x1e00; else ra +0x20d8) to the
      note's entry and on (ua3_note_tail): the closing of the grant (du/zinl_close2O_r2), the init (du/deflateInit2_siteO_r2),
      the D-state after it, the two returns (11-15 w2 P_defnewO.v l.508-636) *)
  Lemma ua3_init_tail : forall (F : actxP) (d d6 : DS) (st st4 : PState) (m m3 m4 m5 : mem) (c c6 : vmc) (LA3 LBL3 : list block)
      (errv4 : word) (p : bptr) (A : Z) (kpl : bool) (P : list byte) (q0' q1' q2' q3' q4' q5' q6' s10 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d -> arm_room d -> frm0 fc ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d6) <= ac_pay F ->
    ac_pay F + zlength (d_prog d6) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    zinl_close2O_r2.zinl_grantP librep hp F d6 st c6 LA3 LBL3 m3 (ac_sp F + -16) 112 st4 m4 errv4 p A ->
    dinv d6 -> mf 0 d d6 -> d_alloc_n d6 = d_alloc_n d -> d_out_bytes d6 = d_out_bytes d ->
    PCONSTS_any F m4 -> pscratch F m4 -> presP F (winArmP F) m m4 -> rw_cells psegs m4 (ac_sp F + 144) [C8 (Z_to_bv 64 (Z.of_N 3))] ->
    0 <= U_A03_walk.ua3_b1 c P < 256 -> 0 <= U_A03_walk.ua3_b2 c P < 256 -> 0 <= U_A03_walk.ua3_b3 c P < 256 ->
    -15 <= U_A03_walk.ua3_wb0 c P <= 31 ->
    munch [(A + 16 + 64, A + 16 + 88)] m4 m5 -> wmono psegs m4 m5 -> mem_inv psegs m5 -> stk psegs m5 (ac_lo F) (ac_sp F) ->
    rw_cells psegs m5 (A + 16) ZdStmtDU.fresh_zstream_cells ->
    evt psegs (fun ms' => implM psegs
                 (ua3_k_init kpl (U_A03_walk.ua3_b1 c P mod 12 - 2) (U_A03_walk.ua3_wb0 c P) (U_A03_walk.ua3_b2 c P mod 11)
                    (U_A03_walk.ua3_b3 c P mod 6) (zgrant d6 p (16 + 112))) st4
                 (fun r st' ms'' => implM psegs (accountD (Z.of_N 3) (fst r) (snd r)) st'
                                      (arm_postP librep hp F 3 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms'') ms')
      (MS (mkR (Z_to_bv 64 (if kpl then U_A03_walk.UA3_RET_INIT_ else U_A03_walk.UA3_RET_INIT2)) (Z_to_bv 64 (ac_sp F))
               (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) q0' q1' q2'
               (Z_to_bv 64 (U_A03_walk.ua3_wb0 c P)) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 (A + 16))
               (Z_to_bv 64 (U_A03_walk.ua3_b1 c P mod 12 - 2)) (Z_to_bv 64 8)
               (Z_to_bv 64 (if kpl then 15 else U_A03_walk.ua3_wb0 c P))
               (Z_to_bv 64 (if kpl then 8 else U_A03_walk.ua3_b2 c P mod 11))
               (Z_to_bv 64 (if kpl then 0 else U_A03_walk.ua3_b3 c P mod 6))
               (Z_to_bv 64 U_A03_walk.U_ZLIB_VERSION) (Z_to_bv 64 112)
               (Z_to_bv 64 (U_A03_walk.ua3_b2 c P mod 11)) (Z_to_bv 64 (U_A03_walk.ua3_b1 c P mod 12 - 2))
               (Z_to_bv 64 (Z.b2z kpl)) (Z_to_bv 64 171) (Z_to_bv 64 (U_A03_walk.ua3_b3 c P mod 6))
               (Z_to_bv 64 (U_A03_walk.ua3_b3 c P))
               (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 (ac_sp F + P_VH_END)) s10 (Z_to_bv 64 1) q3' q4' q5' q6')
          FR (Z_to_bv 64 U_A03_walk.U_DEFLATEINIT2) fc None m5 (seg_rom psegs)).
  Proof.
    intros F d d6 st st4 m m3 m4 m5 c c6 LA3 LBL3 errv4 p A kpl P q0' q1' q2' q3' q4' q5' q6' s10 FR fc
           AOK NOK NLE NSK ROOM FRM IB13 IB23 IB33 GP DI6 M06 E6N E6OB BAND4 PSCR4 PR04 OP4 B1R B2R B3R WB0R MU45 WM45 MI5 ST5 ZS5.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof GP as (ZC & RBR & LIVE & V4 & REL4 & WF4 & CH4 & SCR4 & HP4 & LR4 & ZB4).
    pose proof RBR as (BA1 & BA2 & BA3 & BA4 & BA5).
    set (d7 := zgrant d6 p (16 + 112)) in *. set (c7 := zgrow_c c6 A (16 + 112)) in *.
    pose proof (U_A03_lib.zgrant_fields d6 p (16 + 112)) as (G_ar & G_h & G_t & G_bl & G_pg & G_cf & G_sc & G_an & G_lv & G_pc & G_fe & G_ob & G_rg).
    fold d7 in G_ar, G_h, G_t, G_bl, G_pg, G_cf, G_sc, G_an, G_lv, G_pc, G_fe, G_ob, G_rg.
    set (q := A + 16) in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_TICKS_MAX in RM2. unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3.
    assert (PC6 : d_pc d6 <= d_fe d6) by (pose proof (mf_pc _ _ _ M06); pose proof (mf_fe _ _ _ M06); lia).
    assert (PC7 : d_pc d7 <= d_fe d7) by (rewrite G_pc, G_fe; exact PC6).
    assert (DI7 : dinv d7) by (subst d7; apply U_A03_lib.zgrant_dinv; [exact DI6| lia| exact LIVE]).
    assert (M07 : mf 0 d d7) by (change 0 with (0 + 0); eapply mf_trans; [exact M06| apply U_A03_lib.zgrant_mf0O; exact PC6| lia| lia]).
    pose proof (Z.mod_pos_bound (U_A03_walk.ua3_b1 c P) 12 eq_refl) as M12.
    pose proof (Z.mod_pos_bound (U_A03_walk.ua3_b2 c P) 11 eq_refl) as M11.
    pose proof (Z.mod_pos_bound (U_A03_walk.ua3_b3 c P) 6 eq_refl) as M6.
    assert (PR45F : forall m5, munch [(q + 64, q + 88)] m4 m5 -> wmono psegs m4 m5 -> presP F (winVP F) m4 m5).
    { intros m5' MU WM. eapply (U_A03_lib.presP_dn_blkwrite F st4 LA3 LBL3 (p, A, 16 + 112) m4 m5' (q + 64) 24);
        [exact AOK| exact HP4| cbn [blk_addr blk_size fst snd]; subst q; lia| cbn [blk_addr blk_size fst snd]; subst q; lia
        | replace (q + 64 + 24) with (q + 88) by lia; exact MU| exact WM]. }
    apply evt_done.
    pose proof (PR45F m5 MU45 WM45) as PR45.
    assert (BAND5 : PCONSTS_any F m5).
    { eapply (U_A03_lib.band_presO F (winVP F) m4 m5); [exact BAND4| exact PR45| exact AOK|].
      intros a Ha X. unfold winVP, P_V_OFF, P_S_OFF, P_BANDC_OFF in *. lia. }
    assert (V5 : VAT psegs m5 (ac_sp F + P_V_OFF) c7).
    { unfold VAT in *. eapply rw_cells_transport; [exact V4| exact MU45| exact WM45| rewrite vcells_size; unfold P_V_OFF; try unfold VSIZE; cbn; subst q; lia]. }
    assert (MG : MemInvPc (LibRepGrant_r2.librepG librep) hp F d7 st4 m5 c7).
    { eapply (zinl_close2O_r2 librep hp LR_FRAME F d6 d7 st st4 m3 m4 m5 [(q + 64, q + 88)] c6 c7 LA3 LBL3 errv4 p A 112 (ac_sp F + -16)).
      all: try first [exact AOK| exact IB13| exact IB23| exact IB33| exact MU45| exact WM45| exact MI5| exact ST5| exact BAND5| exact V5| exact REL4| exact WF4
                     | exact G_ar| exact G_h| exact G_t| exact G_bl| exact G_pg| exact G_cf| exact G_sc| exact G_an].
      all: try (subst c7; unfold zgrow_c; vmcbn; reflexivity).
      all: try (unfold zinl_close2O_r2.wgrow; constructor; [right; right; cbn; subst q; lia| constructor]).
      all: try lia.
      unfold zinl_close2O_r2.zinl_grantP. split; [exact ZC|]. split; [exact RBR|]. split; [exact LIVE|]. split; [exact V4|].
      split; [exact REL4|]. split; [exact WF4|]. split; [exact CH4|]. split; [exact SCR4|]. split; [exact HP4|]. split; [exact LR4| exact ZB4]. }
    pose proof MG as (LAg & LBLg & errvg & Vg & RELg & WFg & BANDg & CHg & SCRg & HPg & LRg & AEFg & SOg & PAYg & CFGg & IB1g & IB2g & IB3g
                      & ERRg & UPg & URg & MEMIg & STg & AUXg).
    (* ==== the init: the model's two deflateInit2_m calls as one, at deflateInit2_'s entry (the site du/deflateInit2_siteO_r2) ==== *)
    unfold ua3_k_init. cbv beta iota zeta.
    rewrite (dn_init_eq kpl (U_A03_walk.ua3_b1 c P mod 12 - 2) (U_A03_walk.ua3_wb0 c P) (U_A03_walk.ua3_b2 c P mod 11) (U_A03_walk.ua3_b3 c P mod 6)).
    eapply implMD_bind.
    { eapply (deflateInit2_siteO_r2 F d7 st4 m5 c7 q (U_A03_walk.ua3_b1 c P mod 12 - 2) (if kpl then 15 else U_A03_walk.ua3_wb0 c P)
                (if kpl then 8 else U_A03_walk.ua3_b2 c P mod 11) (if kpl then 0 else U_A03_walk.ua3_b3 c P mod 6));
        [ exact AOK| exact MG| exact DI7| exact (vw_sched32 _ WFg)| pose proof (vw_alloc_n _ WFg); lia
        | unfold ZdStmtDU.ZD_TICKS; rewrite G_an, E6N; lia| exact (vw_cfg _ WFg)| exact (di_ids _ DI7)
        | exists p, (d_arena d6); rewrite G_ar; reflexivity| subst c7 q; unfold zgrow_c; vmcbn; reflexivity| exact ZS5
        | lia| destruct kpl; lia| destruct kpl; lia| destruct kpl; lia
        | destruct kpl; unfold U_A03_walk.UA3_RET_INIT_, U_A03_walk.UA3_RET_INIT2; vm_compute; reflexivity| exact FRM
        | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity ]. }
    cbv beta. intros [os zr] d8 st8 ms8 PO.
    destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR1 & fc1 & m8 & nb & -> & FRM1 & RCR
                    & ED8 & AN8 & IDS8 & ND8 & PR58 & OS).
    rewrite (ret_pc_even (if kpl then U_A03_walk.UA3_RET_INIT_ else U_A03_walk.UA3_RET_INIT2))
      by (destruct kpl; unfold U_A03_walk.UA3_RET_INIT_, U_A03_walk.UA3_RET_INIT2; cbn; lia).
    (* the D-state after the init: the grants' blocks, the ticks *)
    assert (E8 : d_h d8 = d_h d7 /\ d_t d8 = d_t d7 /\ d_arena d8 = d_arena d7 /\ d_prog d8 = d_prog d7 /\ d_cfg d8 = d_cfg d7
                 /\ d_pc d8 = d_pc d7 /\ d_fe d8 = d_fe d7 /\ d_out_bytes d8 = d_out_bytes d7) by (rewrite ED8; repeat split; reflexivity).
    destruct E8 as (Eh8 & Et8 & Ea8 & Ep8 & Ec8 & Epc8 & Efe8 & Eob8).
    unfold ZdStmtDU.ZD_TICKS in AN8.
    assert (M78 : mf 5 d7 d8).
    { rewrite ED8. pose proof (vw_cur _ WFg). pose proof (vw_out_written _ WFg). pose proof (vw_alloc_n _ WFg).
      constructor; cbn; try reflexivity; try lia; exists []; reflexivity. }
    assert (DI8 : dinv d8).
    { pose proof DI7 as [W7 L7 Ar7 H07 HB7 [FI ND]].
      assert (FRS : forall b x, In b (map fst nb) -> In x (d_blocks d7) -> fst x <> b).
      { intros b x Hb Hx E. pose proof (IDS8 b Hb) as Rb.
        pose proof (proj1 (Forall_forall _ _) FI x Hx) as Rx. cbn beta in Rx. rewrite E in Rx. lia. }
      rewrite ED8. constructor; cbn; try assumption.
      - destruct W7; constructor; cbn; try assumption; lia.
      - split.
        + apply Forall_app. split; [apply Forall_forall; intros x Hx; pose proof (IDS8 (fst x) (in_map _ _ _ Hx)); lia|].
          eapply Forall_impl; [| exact FI]. cbn. intros x Hx. lia.
        + rewrite map_app. apply U_A03_lib.dn_nodup_app3; [exact ND8| exact ND|].
          intros b Hb Hb'. apply in_map_iff in Hb' as (x & Ex & Hx). exact (FRS b x Hb Hx Ex). }
    assert (PR58V : presP F (winVP F) m5 m8) by (eapply presP_weakenO; [| exact PR58]; intros a X; destruct X).
    assert (PR48 : presP F (winVP F) m4 m8) by (eapply presP_trans; [exact PR45| exact PR58V]).
    assert (OB8 : d_out_bytes d8 + 239 < 2^63) by (rewrite Eob8, G_ob, E6OB; lia).
    assert (WBV : -2^31 <= (if kpl then 15 else U_A03_walk.ua3_wb0 c P) < 2^31) by (destruct kpl; lia).
    assert (WBV' : -15 <= (if kpl then 15 else U_A03_walk.ua3_wb0 c P) <= 31) by (destruct kpl; lia).
    assert (PLR : -2^31 <= (if kpl then 1 else 0) < 2^31) by (destruct kpl; lia).
    cbv beta iota.
    apply implM_prefix'.
    (* ==== one continuation for both inits' returns: from dsl_note's entry (+0x20dc .. jal dsl_note) ==== *)
    lazymatch goal with |- evt _ ?Qm _ =>
      assert (TAIL2 : evt psegs Qm
                (MS (mkR (Z_to_bv 64 U_A03_walk.UA3_RET_NOTE) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0' t1' t2'
                         (Z_to_bv 64 (if kpl then 15 else U_A03_walk.ua3_wb0 c P)) (Z_to_bv 64 q) (Z_to_bv 64 (ac_sp F + P_V_OFF))
                         (Z_to_bv 64 U_A03_walk.U_A3_FMT) (Z_to_bv 64 (U_A03_walk.ua3_b1 c P mod 12 - 2))
                         (Z_to_bv 64 (if kpl then 15 else U_A03_walk.ua3_wb0 c P)) (Z_to_bv 64 (U_A03_walk.ua3_b2 c P mod 11))
                         (Z_to_bv 64 (U_A03_walk.ua3_b3 c P mod 6)) (Z_to_bv 64 (Z.b2z kpl)) (Z_to_bv 64 (zr_rc zr))
                         (Z_to_bv 64 (U_A03_walk.ua3_b2 c P mod 11)) (Z_to_bv 64 (U_A03_walk.ua3_b1 c P mod 12 - 2))
                         (Z_to_bv 64 (Z.b2z kpl)) (Z_to_bv 64 171) (Z_to_bv 64 (U_A03_walk.ua3_b3 c P mod 6)) (Z_to_bv 64 (zr_rc zr))
                         (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 (ac_sp F + P_VH_END)) s10 (Z_to_bv 64 1) t3' t4' t5' t6')
                    FR1 (Z_to_bv 64 U_A03_walk.U_DSL_NOTE) fc1 None m8 (seg_rom psegs)))
    end.
    2:{ destruct kpl.
        - eapply (U_A03_walk.ua3_ret_init_ FR1 fc1 (ac_sp F)); [lia| unfold P_TR_FRAME; lia| exact TAIL2].
        - eapply (U_A03_walk.ua3_ret_init2 FR1 fc1 (ac_sp F)); [lia| unfold P_TR_FRAME; lia| exact TAIL2]. }
    assert (OP8 : rw_cells psegs m8 (ac_sp F + 144) [C8 (Z_to_bv 64 (Z.of_N 3))]).
    { eapply (rw_cells_presP_keepO F (winVP F) m4 m8); [exact OP4| exact PR48| lia| cbn; lia| intros a Ha X; unfold winVP, P_V_OFF in X; cbn in Ha; lia]. }
    assert (PSCR8 : pscratch F m8) by (eapply U_A03_lib.pscratch_keepV; [exact AOK| exact PSCR4| exact PR48]).
    exact (ua3_note_tail F d m c P kpl A d8 st8 m8 c7 os zr nb t0' t1' t2' t3' t4' t5' t6' s10 FR1 fc1 AOK NOK NLE NSK ROOM RBR
             B1R B2R B3R WB0R RCR FRM1 DI8
             ltac:(change 5 with (0 + 5); eapply mf_trans; [exact M07| exact M78| lia| lia])
             ltac:(rewrite Epc8, Efe8; exact PC7) ltac:(rewrite Eob8, G_ob, E6OB; reflexivity)
             PSCR8 ltac:(eapply presP_trans; [exact PR04| eapply presP_weakenO; [exact (U_A03_lib.winVP_arm F)| exact PR48]])
             OP8 OS).
  Qed.

  (** THE CORE: the arm in the arm_stmtP form *)
  Lemma ua3_core : arm_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp 3%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    destruct PSCR as ((scr & SB0) & (sc2 & SB1) & (sc3 & SB2) & (hl & SB3) & (loc & SB4)).
    unfold P_S_OFF, P_LOCALS_OFF in SB3, SB4.
    (* the op-spill bytes [SPF+144, +152) as one C8 cell (11-15 P_defnewO.v l.340-347) *)
    pose proof (rw_cells_cb_words m (ac_sp F + 144) [] 1 sc3 [] SB2) as SB2w.
    cbn [zcells zjunks app map firstn skipn] in SB2w.
    lazymatch type of SB2w with rw_cells _ _ _ [C8 ?w] => set (w144 := w) in SB2w end.
    (* the opened facts for the operand reads *)
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PAYP & PTOP).
    pose proof REL as (F1 & F2 & EPC & F4 & EFE & Frest).
    set (P := to_bytes (d_prog d)) in *.
    assert (PB : u8ro psegs m (mv_prog c) P) by (rewrite F1; unfold u8ro; subst P; exact PAY).
    assert (PCd : d_pc d <= d_fe d) by (destruct PRE as (_ & _ & _ & _ & _ & X & _); rewrite <- EPC, <- EFE; exact X).
    (* ==== the model: the five choices, the flag (pure D steps) ==== *)
    apply PA_sites.implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 3%N d) with (zstepD 3%N d).
    rewrite Z3, op_def_new_unfold.
    eapply (implMD_run_bind (DslPrimD.dsl_choice 12) (choiceD 12)); [intros st0; apply dsl_choice_run|]. cbv beta.
    eapply (implMD_run_bind (DslPrimD.dsl_choice 11) (choiceD 11)); [intros st0; apply dsl_choice_run|]. cbv beta.
    eapply (implMD_run_bind (DslPrimD.dsl_choice 6) (choiceD 6)); [intros st0; apply dsl_choice_run|]. cbv beta.
    eapply (implMD_run_bind (DslPrimD.dsl_choice 8) (choiceD 8)); [intros st0; apply dsl_choice_run|]. cbv beta.
    eapply (implMD_run_bind (DslPrimD.dsl_choice 3) (choiceD 3)); [intros st0; apply dsl_choice_run|]. cbv beta zeta.
    pose proof (U_A03_lib.ua3_choices_sim hp (ac_pay F) (ac_cfg F) d c REL DI PCd) as CS. cbv zeta in CS. fold P in CS.
    destruct CS as (REL5 & DI5 & K05 & M05 & PC5 & EQL & EQM & EQS & EQW).
    rewrite EQL, EQM, EQS, EQW.
    remember (snd (choiceD 3 (snd (choiceD 8 (snd (choiceD 6 (snd (choiceD 11 (snd (choiceD 12 d)))))))))) as d5 eqn:ED5.
    eapply (implMD_run_bind DslPrimD.dsl_flag flagD); [intros st0; apply dsl_flag_run|].
    pose proof K05 as (E5P & _).
    pose proof (U_A03_lib.ua3_flag_sim hp (ac_pay F) (ac_cfg F) d5 (U_A03_walk.ua3_v5 c) P REL5 DI5 PC5
                  ltac:(subst P; rewrite E5P; reflexivity)) as (EQF & REL6 & DI6 & K56 & M56).
    destruct (flagD d5) as [kpl d6] eqn:EF6. cbn [fst snd] in EQF, REL6, DI6, K56, M56 |- *.
    set (c6 := flag_vmc (U_A03_walk.ua3_v5 c) P) in *.
    assert (K06 : dkeep d d6) by (eapply dkeep_trans; [exact K05| exact K56]).
    assert (M06 : mf 0 d d6) by (change 0 with (0 + 0); eapply mf_trans; [exact M05| exact M56| lia| lia]).
    pose proof K06 as (E6P & E6C & E6F & E6H & E6T & E6A & E6B & E6S & E6N & E6OB & E6OW & E6DG & E6TE).
    assert (EHV6 : mv_h c6 = mv_h c /\ mv_arena c6 = mv_arena c)
      by (subst c6; unfold flag_vmc, U_A03_walk.ua3_v5, U_A03_walk.ua3_v4, U_A03_walk.ua3_v3, U_A03_walk.ua3_v2,
          U_A03_walk.ua3_v1; vmcbn; split; reflexivity).
    destruct EHV6 as (EHV6 & EAR6).
    (* ==== the machine: +0xce0 .. dsl_flag .. new_stream .. dsl_zalloc's entry ==== *)
    unfold arm_regsP. rewrite U_A03_walk.UA3_ENTRY_arm. unfold wz in *.
    apply implM_prefix'.
    eapply (U_A03_walk.ua3_ch FR fc (ac_sp F) c P);
      [lia| unfold P_TR_FRAME; lia| exact SB2w| exact V| exact PB| exact MEMI| exact PRE| rewrite F1, F2; unfold zlength in *; lia|].
    intros m1 z11 z12 z13 MU1 WM1 MI1 OP1 V1 PB1.
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; unfold P_V_OFF; lia]).
    eapply evt_cut.
    { eapply (dsl_flag_spec_r2 (ac_sp F) (ac_sp F + P_V_OFF) (U_A03_walk.ua3_v5 c) P (ac_lo F) m1 FR fc);
        [ exact V1| exact PB1| exact MI1
        | unfold U_A03_walk.ua3_v5, U_A03_walk.ua3_v4, U_A03_walk.ua3_v3, U_A03_walk.ua3_v2, U_A03_walk.ua3_v1;
          do 5 apply u8_pre_next; exact PRE
        | unfold flag_ok, U_A03_walk.ua3_v5, U_A03_walk.ua3_v4, U_A03_walk.ua3_v3, U_A03_walk.ua3_v2, U_A03_walk.ua3_v1; vmcbn;
          pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB & ENB);
          rewrite EB, ENB; pose proof (vw_bits _ WF); pose proof (vw_nbits _ WF); lia
        | exact ST1| lia| unfold P_V_OFF; lia
        | unfold U_A03_walk.ua3_v5, U_A03_walk.ua3_v4, U_A03_walk.ua3_v3, U_A03_walk.ua3_v2, U_A03_walk.ua3_v1; vmcbn;
          rewrite F1, F2; unfold zlength in *; lia ]. }
    intros ms2 (x1' & x11' & x12' & x13' & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2).
    rewrite (ret_pc_even U_A03_walk.UA3_RET_FLAG) by (unfold U_A03_walk.UA3_RET_FLAG; cbn; lia).
    eapply (U_A03_walk.ua3_fl FR fc (ac_sp F)); [lia| unfold P_TR_FRAME; lia|].
    eapply (U_A03_walk.ua3_ns_enter FR fc (ac_sp F) (ac_lo F)); [lia| lia| lia| exact ST2| exact MI2|].
    intros m3 j8 MU3 WM3 MI3 ST3 FR3.
    apply evt_done.
    (* ==== the relation at dsl_zalloc's entry (m3) ==== *)
    set (W3 := [(ac_sp F + 144, ac_sp F + 152); (ac_sp F + P_V_OFF + 16, ac_sp F + P_V_OFF + 24);
                (ac_sp F + P_V_OFF + 576, ac_sp F + P_V_OFF + 584); (ac_sp F - 16, ac_sp F)]).
    assert (MU03 : munch W3 m m3).
    { eapply munch_trans; [eapply munch_trans|].
      - eapply munch_weaken; [| exact MU1]. intros x H. subst W3. cbn [outside] in *. tauto.
      - eapply munch_weaken; [| exact MU2]. intros x H. subst W3. cbn [outside] in *. tauto.
      - eapply munch_weaken; [| exact MU3]. intros x H. subst W3. cbn [outside] in *. tauto. }
    assert (WM03 : wmono psegs m m3) by (eapply wmono_trans; [eapply wmono_trans; [exact WM1| exact WM2]| exact WM3]).
    assert (ST3F : stk psegs m3 (ac_lo F) (ac_sp F)).
    { pose proof (stk_release psegs m3 (ac_lo F) _ _ ST3 FR3 ltac:(lia)) as X. cbn [cells_size csize Nat.add] in X.
      replace (ac_sp F + -16 + Z.of_nat 16) with (ac_sp F) in X by lia. exact X. }
    assert (V3 : VAT psegs m3 (ac_sp F + P_V_OFF) c6).
    { unfold VAT in *. eapply rw_cells_transport; [exact V2| exact MU3| exact WM3| rewrite vcells_size; unfold P_V_OFF; try unfold VSIZE; cbn; lia]. }
    assert (BAND3 : PCONSTS_any F m3)
      by (eapply pconsts_transport; [exact BAND| exact MU03| exact WM03| subst W3; unfold P_BANDC_OFF, P_V_OFF; cbn; lia
                                    | subst W3; unfold P_BAND_OFF, P_V_OFF; cbn; lia| subst W3; unfold P_BANDB_OFF, P_V_OFF; cbn; lia]).
    assert (MC3 : MINVC F d6 st m3 c6).
    { eapply (minvc_reframe librep hp LR_FRAME LR_VM F d d6 st m m3 W3 c c6 LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact BAND3| exact MU03| exact WM03| exact MI3| exact ST3F| exact V3| exact REL6
                  | exact (di_wf _ DI6)| exact EAR6| exact EHV6| exact E6A| exact E6H| exact E6T| exact E6B| exact E6P| exact E6C| exact E6S| exact E6N].
      all: try (eapply arena_chain_blocks_of; exact CH).
      all: try (subst W3; unfold wbelow, P_LOCALS_OFF, P_V_OFF; repeat constructor; cbn; lia).
      all: unfold zlength in *; lia. }
    pose proof MC3 as (LA3 & LBL3 & errv3 & V3' & REL3 & WF3 & BAND3' & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33
                       & ERR3 & UP3 & UR3 & MEMI3 & ST3' & AUX3).
    assert (OP3 : rw_cells psegs m3 (ac_sp F + 144) [C8 (Z_to_bv 64 (Z.of_N 3))]).
    { eapply rw_cells_transport; [eapply rw_cells_transport; [exact OP1| exact MU2| exact WM2| cbn; unfold P_V_OFF; lia]| exact MU3| exact WM3| cbn; lia]. }
    (* ==== ok <- new_stream = dsl_zalloc(V, 112) (the site zalloc_siteA_r2, called from new_stream's frame at SPF-16) ==== *)
    eapply implMD_bind.
    { change SIZEOF_z_stream with (Z.to_N 112).
      eapply (zalloc_siteA_r2 LR_FRAME LR_VM LR_ARENA MALLOC TW F d6 st m3 c6 LA3 LBL3 errv3 (ac_sp F + -16) 112 FR fc);
        first [ exact AOK| exact V3'| exact REL3| exact WF3| exact CH3| exact SCR3| exact HP3| exact LR3| exact AEF3| exact SO3| exact PAY3| exact CFG3
              | exact IB13| exact IB23| exact IB33| exact ERR3| exact UP3| exact UR3| exact MEMI3| exact AUX3| exact ST3| exact FRM
              | (unfold ZALLOC_STACK, RMALLOC_STACK; lia)
              | (replace (ac_sp F + -16) with (ac_sp F + (-1) * 16) by lia; rewrite Z_mod_plus_full; exact A16)
              | lia]. }
    cbv beta. intros ok dz st4 ms4 PO.
    destruct PO as (q0' & q1' & q2' & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3' & q4' & q5' & q6' & m4 & errv4 & -> & ZC & CASE).
    pose proof ZC as (MI4 & ST4 & ERR4 & AUX4 & SOE4 & AEF4 & SO4 & PAY4 & CFG4 & UP4 & UR4 & FRK4 & PR34 & RP34).
    rewrite (ret_pc_even U_A03_walk.U_NS_RET_ZALLOC) by (unfold U_A03_walk.U_NS_RET_ZALLOC; cbn; lia).
    assert (BAND4 : PCONSTS_any F m4).
    { eapply (U_A03_lib.band_presO F (winVP F) m3 m4); [exact BAND3| exact PR34| exact AOK|].
      intros a Ha X. unfold winVP, P_V_OFF, P_S_OFF, P_BANDC_OFF in *. lia. }
    assert (OP4 : rw_cells psegs m4 (ac_sp F + 144) [C8 (Z_to_bv 64 (Z.of_N 3))]) by (apply (FRK4 _ _ OP3); [lia| cbn; unfold P_V_OFF; lia]).
    assert (PR04 : presP F (winArmP F) m m4).
    { eapply presP_trans; [| eapply presP_weakenO; [exact (U_A03_lib.winVP_arm F)| exact PR34]].
      eapply (U_A03_lib.presP_munch_arm F st (LA ++ LBL) m m3 W3 HP AOK MU03 WM03).
      subst W3. unfold P_V_OFF.
      apply Forall_cons; [cbn; lia|]. apply Forall_cons; [cbn; lia|]. apply Forall_cons; [cbn; lia|].
      apply Forall_cons; [cbn; lia|]. apply Forall_nil. }
    assert (PSCR4 : pscratch F m4).
    { assert (T : forall A0 cs, rw_cells psegs m A0 cs -> disjoint_from W3 A0 (Z.of_nat (cells_size cs)) ->
                  ac_sp F + -16 <= A0 -> A0 + Z.of_nat (cells_size cs) <= ac_sp F + P_V_OFF -> rw_cells psegs m4 A0 cs).
      { intros A0 cs H D B1 B2. apply (FRK4 _ _ (rw_cells_transport psegs _ _ _ _ _ H MU03 WM03 D)); [exact B1| exact B2]. }
      unfold pscratch, P_S_OFF, P_LOCALS_OFF.
      split; [exists scr; apply T; [exact SB0| subst W3; unfold P_V_OFF; cbn; lia| lia| cbn; unfold P_V_OFF; lia]|].
      split; [exists sc2; apply T; [exact SB1| subst W3; unfold P_V_OFF; cbn; lia| lia| cbn; unfold P_V_OFF; lia]|].
      split.
      { pose proof (rw_cells_merge psegs m4 (ac_sp F + 144) [] [C8 (Z_to_bv 64 (Z.of_N 3))] [] ltac:(cbn [app]; exact OP4)) as Y.
        cbn [app cells_size csize Nat.add] in Y. eexists. exact Y. }
      split; [exists hl; apply T; [exact SB3| subst W3; unfold P_V_OFF; cbn; lia| lia| cbn; unfold P_V_OFF; lia]|].
      exists loc. eapply (rw_cells_presP_keepO F (winVP F) m3 m4); [| exact PR34| lia| cbn; lia|].
      - eapply rw_cells_transport; [exact SB4| exact MU03| exact WM03| subst W3; unfold P_V_OFF; cbn; lia].
      - intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
    assert (AF6 : arm_frame d d6) by (eapply (mf_arm_frame 0); [exact M06| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
    destruct ok.
    2:{ (* ======== the arena refused: DSL_SKIP; back in new_stream with a0 = 0, its epilogue, +0x1e0c, the tail at +0x2934 ======== *)
      destruct CASE as (Edz & Ea0 & V4 & CH4 & SCR4 & HP4 & LR4). subst dz b0. cbn [negb].
      apply implM_prefix'.
      eapply (U_A03_walk.ua3_ns_null FR fc (ac_sp F) (ac_lo F)); [lia| lia| exact ST4| exact MI4| apply (FRK4 _ _ FR3); [lia| cbn; unfold P_V_OFF; lia]|].
      intros ST4F. apply evt_done. apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      assert (MC4 : MINVC F d6 st4 m4 c6).
      { exists LA3, LBL3, errv4.
        split; [exact V4|]. split; [exact REL3|]. split; [exact WF3|]. split; [exact BAND4|]. split; [exact CH4|]. split; [exact SCR4|].
        split; [exact HP4|]. split; [exact LR4|]. split; [exact AEF4|]. split; [exact SO4|]. split; [exact PAY4|]. split; [exact CFG4|].
        split; [exact IB13|]. split; [exact IB23|]. split; [exact IB33|].
        split; [exact ERR4|]. split; [exact UP4|]. split; [exact UR4|]. split; [exact MI4|]. split; [exact ST4F| exact AUX4]. }
      eapply (acct_post_t2934_r2 LR_FRAME LR_VM F 3%N d d6 m m4 st4 c6 DSL_SKIP).
      - unfold acct_pre. split; [exact AOK|]. split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|].
        split; [unfold DSL_SKIP; lia|]. split; [cbn; lia|]. split; [exact MC4|]. split; [exact PSCR4|]. split; [exact PR04|].
        split; [exact DI6|]. split; [exact AF6| exact FRM].
      - unfold P_OP_SPILL. exact OP4. }
    (* ======== granted: the fresh 128-byte block (p, A) heads the arena; back in new_stream with a0 = A + 16 ======== *)
    destruct CASE as (p & A & -> & -> & RBR & LIVE & V4 & REL4 & WF4 & CH4 & SCR4 & HP4 & LR4 & ZB4). cbn [negb].
    pose proof RBR as (BA1 & BA2 & BA3 & BA4 & BA5).
    set (d7 := zgrant d6 p (16 + 112)) in *. set (c7 := zgrow_c c6 A (16 + 112)) in *.
    pose proof (U_A03_lib.zgrant_fields d6 p (16 + 112)) as (G_ar & G_h & G_t & G_bl & G_pg & G_cf & G_sc & G_an & G_lv & G_pc & G_fe & G_ob & G_rg).
    fold d7 in G_ar, G_h, G_t, G_bl, G_pg, G_cf, G_sc, G_an, G_lv, G_pc, G_fe, G_ob, G_rg.
    set (q := A + 16) in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_TICKS_MAX in RM2. unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3.
    assert (FAR4 : rw_cells psegs m4 AddrU.d_fa_ready [CB 1 [Z_to_bv 8 1]]).
    { pose proof (LR_FA_READY _ _ _ _ _ LR4) as X. unfold PDSL_STATICS in X. exact X. }
    assert (ZB4s : rw_cells psegs m4 q [CB 64 (repeat (Z_to_bv 8 0) 64); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0);
                                        CB 24 (repeat (Z_to_bv 8 0) 24)]).
    { eapply rw_cells_recast; [exact ZB4| cbn; repeat split; reflexivity| vm_compute; reflexivity| vm_compute; reflexivity]. }
    assert (PC6 : d_pc d6 <= d_fe d6) by (pose proof (mf_pc _ _ _ M06); pose proof (mf_fe _ _ _ M06); lia).
    assert (PC7 : d_pc d7 <= d_fe d7) by (rewrite G_pc, G_fe; exact PC6).
    assert (DI7 : dinv d7) by (subst d7; apply U_A03_lib.zgrant_dinv; [exact DI6| lia| exact LIVE]).
    assert (M07 : mf 0 d d7) by (change 0 with (0 + 0); eapply mf_trans; [exact M06| apply U_A03_lib.zgrant_mf0O; exact PC6| lia| lia]).
    assert (B1R : 0 <= U_A03_walk.ua3_b1 c P < 256) by (apply u8_val_range).
    assert (B2R : 0 <= U_A03_walk.ua3_b2 c P < 256) by (apply u8_val_range).
    assert (B3R : 0 <= U_A03_walk.ua3_b3 c P < 256) by (apply u8_val_range).
    assert (WB0R : -15 <= U_A03_walk.ua3_wb0 c P <= 31).
    { unfold U_A03_walk.ua3_wb0, U_A03_walk.wbZ, U_A03_walk.ua3_bs, U_A03_walk.ua3_wrap.
      pose proof (Z.mod_pos_bound (U_A03_walk.ua3_b4 c P) 8 eq_refl).
      destruct (_ =? 0); [lia|]. destruct (_ =? 1); lia. }
    pose proof (Z.mod_pos_bound (U_A03_walk.ua3_b1 c P) 12 eq_refl) as M12.
    pose proof (Z.mod_pos_bound (U_A03_walk.ua3_b2 c P) 11 eq_refl) as M11.
    pose proof (Z.mod_pos_bound (U_A03_walk.ua3_b3 c P) 6 eq_refl) as M6.
    assert (PR45F : forall m5, munch [(q + 64, q + 88)] m4 m5 -> wmono psegs m4 m5 -> presP F (winVP F) m4 m5).
    { intros m5 MU WM. eapply (U_A03_lib.presP_dn_blkwrite F st4 LA3 LBL3 (p, A, 16 + 112) m4 m5 (q + 64) 24);
        [exact AOK| exact HP4| cbn [blk_addr blk_size fst snd]; subst q; lia| cbn [blk_addr blk_size fst snd]; subst q; lia
        | replace (q + 64 + 24) with (q + 88) by lia; exact MU| exact WM]. }
    apply implM_prefix'.
    (* ==== one continuation for both ways of the flag: from deflateInit2_'s entry (plain: through deflateInit_'s tail jump) ==== *)
    lazymatch goal with |- evt _ ?Qm _ =>
      assert (TAIL : forall (m5 : mem), munch [(q + 64, q + 88)] m4 m5 -> wmono psegs m4 m5 -> mem_inv psegs m5 ->
                stk psegs m5 (ac_lo F) (ac_sp F) -> rw_cells psegs m5 q ZdStmtDU.fresh_zstream_cells ->
                evt psegs Qm
                  (MS (mkR (Z_to_bv 64 (if kpl then U_A03_walk.UA3_RET_INIT_ else U_A03_walk.UA3_RET_INIT2)) (Z_to_bv 64 (ac_sp F))
                           (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) q0' q1' q2'
                           (Z_to_bv 64 (U_A03_walk.ua3_wb0 c P)) (Z_to_bv 64 q) (Z_to_bv 64 q)
                           (Z_to_bv 64 (U_A03_walk.ua3_b1 c P mod 12 - 2)) (Z_to_bv 64 8)
                           (Z_to_bv 64 (if kpl then 15 else U_A03_walk.ua3_wb0 c P))
                           (Z_to_bv 64 (if kpl then 8 else U_A03_walk.ua3_b2 c P mod 11))
                           (Z_to_bv 64 (if kpl then 0 else U_A03_walk.ua3_b3 c P mod 6))
                           (Z_to_bv 64 U_A03_walk.U_ZLIB_VERSION) (Z_to_bv 64 112)
                           (Z_to_bv 64 (U_A03_walk.ua3_b2 c P mod 11)) (Z_to_bv 64 (U_A03_walk.ua3_b1 c P mod 12 - 2))
                           (Z_to_bv 64 (Z.b2z kpl)) (Z_to_bv 64 171) (Z_to_bv 64 (U_A03_walk.ua3_b3 c P mod 6))
                           (Z_to_bv 64 (U_A03_walk.ua3_b3 c P))
                           (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 (ac_sp F + P_VH_END)) s10 (Z_to_bv 64 1) q3' q4' q5' q6')
                      FR (Z_to_bv 64 U_A03_walk.U_DEFLATEINIT2) fc None m5 (seg_rom psegs)))
    end.
    { intros m5 MU45 WM45 MI5 ST5 ZS5.
      assert (GP : zinl_close2O_r2.zinl_grantP librep hp F d6 st c6 LA3 LBL3 m3 (ac_sp F + -16) 112 st4 m4 errv4 p A).
      { unfold zinl_close2O_r2.zinl_grantP. split; [exact ZC|]. split; [exact RBR|]. split; [exact LIVE|]. split; [exact V4|].
        split; [exact REL4|]. split; [exact WF4|]. split; [exact CH4|]. split; [exact SCR4|]. split; [exact HP4|]. split; [exact LR4| exact ZB4]. }
      exact (ua3_init_tail F d d6 st st4 m m3 m4 m5 c c6 LA3 LBL3 errv4 p A kpl P q0' q1' q2' q3' q4' q5' q6' s10 FR fc
               AOK NOK NLE NSK ROOM FRM IB13 IB23 IB33 GP DI6 M06 E6N E6OB BAND4 PSCR4 PR04 OP4 B1R B2R B3R WB0R MU45 WM45 MI5 ST5 ZS5). }
    (* the two ways of the flag at new_stream+0x10, each into TAIL *)
    rewrite <- EQF.
    destruct kpl.
    - eapply (U_A03_walk.ua3_ns_fill FR fc (ac_sp F) (ac_lo F) _ m4 _ q j8 (U_A03_walk.ua3_b1 c P) (U_A03_walk.ua3_b2 c P)
                (U_A03_walk.ua3_b3 c P) (U_A03_walk.ua3_wb0 c P) (U_A03_walk.ua3_bs c P) 1).
      all: try first [exact B1R| exact B2R| exact B3R| exact ST4| exact MI4| exact ZB4s| exact FAR4
                     | (left; reflexivity)| (right; reflexivity)| (intros X; discriminate X)
                     | (apply (FRK4 _ _ FR3); [lia| cbn; unfold P_V_OFF; lia])].
      all: try (subst q; lia).
      all: try (subst q; Z.div_mod_to_equations; lia).
      all: try (lazymatch goal with |- word => exact (Z_to_bv 64 0) end).   (* ns_fill's unused x9 binder *)
      intros _ m5 elv eml est -> -> -> MUq WMq MIq STq ZSq. exact (TAIL m5 MUq WMq MIq STq ZSq).
    - eapply (U_A03_walk.ua3_ns_fill FR fc (ac_sp F) (ac_lo F) _ m4 _ q j8 (U_A03_walk.ua3_b1 c P) (U_A03_walk.ua3_b2 c P)
                (U_A03_walk.ua3_b3 c P) (U_A03_walk.ua3_wb0 c P) (U_A03_walk.ua3_bs c P) 0).
      all: try first [exact B1R| exact B2R| exact B3R| exact ST4| exact MI4| exact ZB4s| exact FAR4
                     | (left; reflexivity)| (right; reflexivity)| (intros X; discriminate X)
                     | (apply (FRK4 _ _ FR3); [lia| cbn; unfold P_V_OFF; lia])].
      all: try (subst q; lia).
      all: try (subst q; Z.div_mod_to_equations; lia).
      all: try (lazymatch goal with |- word => exact (Z_to_bv 64 0) end).   (* ns_fill's unused x9 binder *)
      intros _ m5 elv eml est -> -> -> MUq WMq MIq STq ZSq. exact (TAIL m5 MUq WMq MIq STq ZSq).
  Qed.

  Theorem U_A03_proof : U_A03_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold U_A03_stmt.
    apply (ArmBud_r2.arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 3%N); [| exact BK3| exact BKK3].
    apply arm_stmtPx_of. exact ua3_core.
  Qed.
End Arm3U.
