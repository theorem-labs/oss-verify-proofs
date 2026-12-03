(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA Callee6a ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Stdio_kit StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShzArithA.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpPresSA ArmReadLemA A_minvA ASpKitSA ASpKitFSA ASpCloseSA AFpZoneSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import SA_tr_J SA_tr_V.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require Import SA_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_fmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import A_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_u16f A_vop_u64F A_vop_libA A_nsiteS A_vsiteA A_runsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpKitSSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_Vchk_lib SA_Vkit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_V3_SUB1_walk.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
Local Notation wz z := (Z_to_bv 64 z).

Section SegV1SA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepS    : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable zser_def  : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAS m (wa a) <> None -> wview psegsAS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAS m (wa (shadow_of a)) <> None -> wview psegsAS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSA m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
   
  Hypothesis VSITE : vnote_siteA_stmt librep hp AI.

  #[local] Abbreviation TGT :=
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf zkill_gz
       zser_def zser_inf zser_gz zser_fd).

   
  Lemma implMDA_bindDv : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> implMDA RNG' (f a d') s' Q ms') ->
    implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD.
    eapply ImplAKit.implMDA_bind; [exact H|]. intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.
  Lemma implMDA_evalDv : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) s (x : A * DS) Q ms,
    ma d s = Monad.mret x s -> implMDA RNG (f (fst x) (snd x)) s Q ms -> implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s x Q ms E H. unfold bindD.
    eapply (ImplAKit.implMDA_bind RNG _ _ s (fun a s' RNG' ms' => a = x /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - pose proof (ImplAKit.implMDA_ret RNG x s (fun a s' RNG' ms' => a = x /\ s' = s /\ RNG' = RNG /\ ms' = ms) ms) as R.
      unfold implMDA in R |- *. rewrite E. apply R. apply ExecF.evtF_done. auto.
    - intros a s' RNG' ms' (-> & -> & -> & ->). exact H.
  Qed.
  Lemma implMDA_prefixv : forall {A} RNG (c : Monad.M PStateA A) s Q ms,
    ExecF.evtF psegsAS RNG (fun ms' => implMDA RNG c s Q ms') ms -> implMDA RNG c s Q ms.
  Proof. intros A RNG c s Q ms H. unfold implMDA in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_evtF; [exact H|]. intros ms' H'; exact H'. Qed.
  Lemma implMDA_retDv : forall {A} RNG (a : A) (d : DS) s Q ms,
    ExecF.evtF psegsAS RNG (Q (a, d) s RNG) ms -> implMDA RNG (DslPrimD.ret a d) s Q ms.
  Proof. intros A RNG a d s Q ms H. unfold DslPrimD.ret, retD. apply ImplAKit.implMDA_ret. exact H. Qed.

  Lemma hex_aux_lengthSA : forall k v acc, length (hex_aux k v acc) = (k + length acc)%nat.
  Proof. induction k as [|k IH]; intros v acc; cbn [hex_aux]; [reflexivity|]. rewrite IH. cbn [length]. lia. Qed.
  Lemma hex16_lengthSA : forall v, length (hex16 v) = 16%nat.
  Proof. intros v. unfold hex16. rewrite hex_aux_lengthSA. reflexivity. Qed.

   
  Lemma vu4_pc_boundsSA : forall (vA : Z) (v : vmc) (payload : list byte), u8_pre vA v payload ->
    mv_pc v <= mv_pc (vu4 v payload) <= mv_frame_end v.
  Proof.
    intros vA v payload PRE.
    pose proof (u16_pre_next _ _ _ PRE) as PRE1. pose proof (u16_pre_next _ _ _ PRE1) as PRE2.
    pose proof (u16_pre_next _ _ _ PRE2) as PRE3.
    pose proof PRE as (_ & _ & _ & _ & _ & L0 & _). pose proof PRE1 as (_ & _ & _ & _ & _ & L1 & _).
    pose proof PRE2 as (_ & _ & _ & _ & _ & L2 & _). pose proof PRE3 as (_ & _ & _ & _ & _ & L3 & _).
    pose proof (proj2 (u16_bounds _ payload _ L0)) as B0. pose proof (proj2 (u16_bounds _ payload _ L1)) as B1.
    pose proof (proj2 (u16_bounds _ payload _ L2)) as B2. pose proof (proj2 (u16_bounds _ payload _ L3)) as B3.
    unfold vu4, vu3, vu2, vu1, u16_pc in *. cbn [mv_pc mv_frame_end set_pc] in *. lia.
  Qed.

  Lemma V_digest_proofSA : V_check_stmtSA RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI 1.
  Proof.
    unfold V_check_stmtSA. intros F K SPE RNG d st m k s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 FR fc
      SP FPA MI SPR SINV DC DI AR FRM PC1 SUB -> -> -> ->.
    pose proof MI as MI0. destruct MI as (c & MC). pose proof MC as MC0.
    apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    close_ctxSA F K SPE SP.
    pose proof (minv_wfcA librep hp AI _ _ _ _ _ c LA LBL errv AOK MO) as WFC.
    pose proof MO as (V & REL & WF & _ & _ & _ & _ & _ & _ & PAY & _ & _ & _ & _ & _ & _ & MEMI & STK & _ & _ & SZST & SWST & SHZV & _).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E24 & _).
    eapply (implMDA_bindDv _ _ _ d st (fun r st' RNG' ms' => chk_midSA librep hp AI F SPE RNG k s sv m r st' RNG' ms' /\ dconstSA K (snd r)));
      [| intros ok d3 st3 RNG3 ms3 [H3 DC3];
         exact (chk_finishSA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG k s sv m ok d3 st3 RNG3 ms3 SP FPA DC3 H3)].
    unfold vop_checkD, fr_avail.
    eapply (implMDA_evalDv _ _ _ d st (Z.to_N (d_fe d - d_pc d), d)); [reflexivity|]. cbn [fst snd]. cbv zeta.
    unfold DSL_VOP_DIGEST. cbn [Z.eqb Pos.eqb].
    apply implMDA_prefixv.
    unfold SA_V_ENTRY. cbn [Z.eqb Pos.eqb]. change SA_V_DIGEST with SA_WD_DIGEST.
    replace (wz (d_fe d)) with (wz (mv_frame_end c)) by (rewrite E5; reflexivity).
    replace (wz (d_pc d)) with (wz (mv_pc c)) by (rewrite E3; reflexivity).
    pose proof FPA as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    assert (PL0 : 0 < zlength (d_prog d)) by (pose proof (vw_cur _ WF); lia).
    destruct (vop_ctx_ofSA librep hp AI F K SPE RNG d st m c SP FPA MC0 PL0) as (VCX & _ & _).
    pose proof VCX as (IMG & VB & VAL & V0 & WFC0 & MEMI0 & RV0 & U8 & PLEN & PCFE & FEPL & SZP & AMP & RP & RPS & SEP & SEPS
                       & SZV & RVS & VSS & SHB & PPOS & PLO & RSTK).
    assert (OPRE0 : u8_pre (V_A F) c (to_bytes (d_prog d))).
    { unfold u8_pre. refine (conj WFC0 (conj VAL (conj _ (conj VB (conj PLEN (conj PCFE (conj FEPL (conj PPOS SEP)))))))). lia. }
    eapply (trSA_D1 RNG _ F SPE (ac_lo F) c (to_bytes (d_prog d)) m FR fc).
    all: lazymatch goal with
         | |- forall _ : word, _ < 8 -> _ => idtac
         | |- forall (_ _ _ _ _ _ : word) (_ : word -> option byte), 8 <= _ -> _ => idtac
         | |- mv_pc _ <= mv_frame_end _ => rewrite E3, E5; pose proof (vw_cur _ WF); lia
         | |- mv_frame_end _ < 2^64 => pose proof (wf_frame_end c WFC) as R2; unfold zu64 in R2; lia
         | |- VAT _ _ _ _ => exact V
         | |- u8ro _ _ _ _ => unfold u8ro; rewrite E1; exact PAY
         | |- mem_inv _ _ => exact MEMI
         | |- stk _ _ _ _ => exact STK
         | |- ac_lo _ + 48 <= ac_sp _ => unfold ARM_STACK_A in ALS; lia
         | |- ATOP <= ac_lo _ => lia
         | |- ac_sp _ <= V_A _ \/ _ => right; unfold VSIZE, SA_V_SIZE in *; unfold ARM_STACK_A in ALS; lia
         | |- 0 < mv_prog_len _ => rewrite E2; pose proof (vw_cur _ WF); unfold zlength in *; lia
         | |- shz0 _ _ (V_A _) _ => exact SHZV
         | |- amem_rng (V_A _) _ => exact RV
         | |- rng _ AddrAS.img_lo _ => exact FP3
         | |- rng _ (V_A _) _ => exact FP6
         | |- rng _ (shadow_of (V_A _)) _ => exact FP7
         | |- _ => idtac
         end.
    all: lazymatch goal with
         | |- forall _ : word, _ < 8 -> _ => idtac
         | |- forall (_ _ _ _ _ _ : word) (_ : word -> option byte), 8 <= _ -> _ => idtac
         | |- u8_pre _ _ _ => exact OPRE0
         | |- mv_prog _ + mv_prog_len _ <= ac_lo _ => exact PLO
         | |- shbase_ok _ _ => exact SHB
         | |- shz _ _ (mv_prog _) _ => apply shz0_shz; [lia| rewrite E2; exact PL0| exact SZP]
         | |- amem_rng (mv_prog _) _ => exact AMP
         | |- rng _ (ac_lo _) _ => exact RSTK
         | |- rng _ (mv_prog _) _ => exact RP
         | |- rng _ (shadow_of (mv_prog _)) _ => exact RPS
         | |- _ <= V_A _ => exact IMG
         end.
    {  
      intros y10 LT.
      rewrite E5, E3 in LT.
      replace (8 <=? Z.to_N (d_fe d - d_pc d))%N with false by (symmetry; apply N.leb_gt; lia). cbn [negb].
      eapply trSA_Nfail. apply ExecF.evtF_done.
      eapply implMDA_bindDv.
      { unfold lregsSA, SA_DSL_VNOTE.
        change (V_A F) with (V_A (run_ctxSA F)). change (ac_gp F) with (ac_gp (run_ctxSA F)).
        eapply (VSITE (run_ctxSA F) RNG d st m c FMT_expect_digest_short _ [] SA_FMT_DIGEST_SHORT (ac_sp F) []).
        all: try lazymatch goal with
          | |- actx_siteA (run_ctxSA _) => eapply run_ctx_siteSA; exact SP
          | |- fpA (run_ctxSA _) _ => eapply fpA_runSA; [exact SP| exact FPA]
          | |- MemInvAc _ _ _ (run_ctxSA _) _ _ _ _ _ => eapply minvc_to_runSA; [exact SP| exact SPR| exact MC0]
          | |- FrameOccA.sm_free _ _ 0 => exact SMF0
          | |- FrameOccA.sm_free _ _ 3 => destruct SMF3 as (p1 & p2 & R1 & R2 & NE & N1 & _); exists p1; split; [exact R1| exact N1]
          | |- _ mod 16 = 0 => pose proof SP as (_ & _ & _ & SS1 & _); rewrite SS1; unfold sa_tr_s1; change 16 with (2^4);
              rewrite <- Z.land_ones by lia; rewrite <- Z.land_assoc; change (Z.land (-32) (Z.ones 4)) with 0; apply Z.land_0_r
          | |- _ - ARM_STACK_A + NOTE_STACK_A <= _ => cbn [run_ctxSA ac_sp]; unfold ARM_STACK_A, NOTE_STACK_A; lia
          | |- _ + 8 * zlength _ <= _ => cbn [run_ctxSA ac_sp]; unfold zlength; cbn [length Z.of_nat]; lia
          | |- bytes_at _ _ _ (u64s []) => cbn; repeat split; try (unfold ARM_STACK_A in *; lia); intros i Hi; cbn in Hi; lia
          | |- fmt_staticA _ _ = true => vm_compute; reflexivity
          | |- PL.fp_calls _ _ _ = [] => vm_compute; reflexivity
          | |- args_staticA _ [] => exact I
          | |- Printf_lines.renders _ _ _ => apply Printf_lines.line_expect_digest_short
          | |- 1 <= zlength _ <= 239 => unfold zlength; rewrite ?length_app; cbn [length DslBytes.s]; lia
          | |- Forall _ _ => repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | |- d_out_bytes _ + 239 < 2^63 => unfold aroomSA in AR; lia
          | |- frm0 _ => exact FRM
          end.
        all: lazymatch goal with |- bytes_at _ _ _ _ => cbn; split; [unfold ARM_STACK_A in *; lia| split; [cbn [length Z.of_nat]; unfold ARM_STACK_A in *; lia| intros i Hi; exfalso; cbn in Hi; exact (Nat.nlt_0_r i Hi)]] | _ => idtac end.
        }
       
      intros [] d4 st4 RNG4 ms4 (FK4 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR4 & fc4 & m4
                                 & -> & FRM4 & ED4 & MC4 & PR4 & MU4 & WM4 & UP4).
      apply implMDA_retDv.
      rewrite (ret_pc_even SA_K_R_SHORT) by (unfold SA_K_R_SHORT; first [reflexivity | lia]).
      eapply trSA_Rshort. apply ExecF.evtF_done.
      assert (MC5 : exists c5, MemInvAc librep hp AI F RNG4 d4 st4 m4 c5).
      { eexists. eapply minvc_from_runSA; [exact SP| | exact STK| exact SZST| exact SWST| exact MU4| exact WM4| exact MC4]. lia. }
      assert (PR5 : presFA AI F (winVA F) m m4).
      { eapply presFA_from_runSA; [exact SP| | exact PR4| exact MU4| exact WM4| exact UP4]. lia. }
      cbn [snd] in ED4 |- *.
      split.
      - split; [exact FK4|].
        exists (wz SA_K_R_SHORT), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, x19, x20, (wz 1), t3, t4, t5, t6, FR4, fc4, m4.
        split; [reflexivity|]. split; [exact FRM4|]. split; [exact MC5|].
        split; [exact (sprivSA_presFA AI F K SPE (winVA F) k s sv m m4 SP SPR PR5 (win_privSA_winVA F K SPE SP))|].
        split; [eapply presFA_weaken; [exact PR5| intros a Ha; apply winVA_winFSA; exact Ha]|].
        rewrite ED4. unfold vnote_dA. destruct (d_terse d); [| destruct (262144 <? _)]; cbn; unfold aroomSA in AR; lia.
      - rewrite ED4. unfold vnote_dA. destruct (d_terse d); [| destruct (262144 <? _)]; exact DC. }
    {  
      intros y10 y12 y13 y15 y16 y17 m' GE MU WM MI' V' PB' ST' SB' SZV' SZP'.
      rewrite E5, E3 in GE.
      replace (8 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply ExecF.evtF_done.
      assert (FB : Forall (fun b => 0 <= b < 256) (d_prog d)) by exact (vw_prog _ WF).
      assert (PC0 : 0 <= d_pc d) by (pose proof (vw_cur _ WF); lia).
      pose proof (u64DSA_val4 d c (to_bytes (d_prog d)) FB PC0 eq_refl E5 E3) as UV.
      eapply (implMDA_evalDv _ _ _ d st (u64DSA d)); [apply dsl_u64_evalSA|]. rewrite UV. cbn [fst snd].
      set (pc' := mv_pc (vu4 c (to_bytes (d_prog d)))) in *.
      set (want := u64_val4 c (to_bytes (d_prog d))) in *.
      eapply (implMDA_evalDv _ _ _ (sd_pc d pc') st (sd_pc d pc', sd_pc d pc')); [reflexivity|]. cbn [fst snd]. cbv zeta.
      rewrite (vu4_set_pcSA c (to_bytes (d_prog d))) in V'. fold pc' in V'.
      pose proof OPRE0 as OPRE.
      pose proof (vu4_pc_boundsSA _ _ _ OPRE) as PCB. fold pc' in PCB. rewrite E3, E5 in PCB.
      destruct (minv_advanceSA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d st m m' k s sv c pc'
                  [(V_A F + 16, V_A F + 24); (ac_sp F - 48, ac_sp F)] (ac_sp F - 48) SP SPR DC MC0 PCB V' MU WM)
        as ((c' & MC') & SPR' & PR' & DC' & WF')
        ; [ constructor; [left; cbn; unfold SA_V_SIZE; lia| constructor; [right; cbn; lia| constructor]]
          | unfold ARM_STACK_A in *; lia | lia | exact MI' | exact ST' | ].
      apply implMDA_prefixv. eapply trSA_Lfdc. apply ExecF.evtF_done.
      pose proof (u64_val4_rangeSA _ _ _ OPRE) as WR. fold want in WR.
      pose proof (vw_digest _ WF) as DGR.
      eapply implMDA_bindDv.
      { unfold lregsSA, SA_DSL_VNOTE.
        change (V_A F) with (V_A (run_ctxSA F)). change (ac_gp F) with (ac_gp (run_ctxSA F)).
        eapply (VSITE (run_ctxSA F) RNG (sd_pc d pc') st m' c' FMT_expect_digest _ _ SA_FMT_DIGEST (ac_sp F) []).
        all: try lazymatch goal with
          | |- Printf_lines.renders _ _ _ => unfold pass_fail; cbn [d_digest sd_pc]; apply Printf_lines.line_expect_digest; lia
          end.
        all: try lazymatch goal with
          | |- actx_siteA (run_ctxSA _) => eapply run_ctx_siteSA; exact SP
          | |- fpA (run_ctxSA _) _ => eapply fpA_runSA; [exact SP| exact FPA]
          | |- MemInvAc _ _ _ (run_ctxSA _) _ _ _ _ _ => eapply minvc_to_runSA; [exact SP| exact SPR'| exact MC']
          | |- FrameOccA.sm_free _ _ 0 => exact SMF0
          | |- FrameOccA.sm_free _ _ 3 => destruct SMF3 as (p1 & p2 & R1 & R2 & NE & N1 & _); exists p1; split; [exact R1| exact N1]
          | |- _ mod 16 = 0 => pose proof SP as (_ & _ & _ & SS1 & _); rewrite SS1; unfold sa_tr_s1; change 16 with (2^4);
              rewrite <- Z.land_ones by lia; rewrite <- Z.land_assoc; change (Z.land (-32) (Z.ones 4)) with 0; apply Z.land_0_r
          | |- _ - ARM_STACK_A + NOTE_STACK_A <= _ => cbn [run_ctxSA ac_sp]; unfold ARM_STACK_A, NOTE_STACK_A; lia
          | |- _ + 8 * zlength _ <= _ => cbn [run_ctxSA ac_sp]; unfold zlength; cbn [length Z.of_nat]; lia
          | |- bytes_at _ _ _ (u64s []) => cbn; split; [unfold ARM_STACK_A in *; lia| split; [cbn [length Z.of_nat]; unfold ARM_STACK_A in *; lia| intros i Hi; exfalso; cbn in Hi; exact (Nat.nlt_0_r i Hi)]]
          | |- fmt_staticA _ _ = true => vm_compute; reflexivity
          | |- PL.fp_calls _ _ _ = [] => vm_compute; reflexivity
          | |- 1 <= zlength _ <= 239 => unfold zlength; rewrite ?length_app; cbn [length DslBytes.s]; lia
          | |- d_out_bytes _ + 239 < 2^63 => cbn [d_out_bytes sd_pc]; unfold aroomSA in AR; lia
          | |- frm0 _ => exact FRM
          end.
        all: try lazymatch goal with
          | |- args_staticA _ _ =>
              cbn [args_staticA arg_staticA app]; rewrite E24;
              split; [split; [lia| apply unsigned_lit; lia]|];
              split; [split; [lia| apply unsigned_lit; lia]|];
              split; [| exact I];
              destruct (want =? d_digest d); unfold sa_pf_str, SA_STR_PASS, SA_STR_FAIL; vm_compute; reflexivity
          | |- 1 <= zlength _ <= 239 =>
              pose proof (hex16_lengthSA want) as LN1; pose proof (hex16_lengthSA (d_digest d)) as LN2;
              unfold zlength; rewrite ?length_app; cbn [d_digest sd_pc] in *; rewrite ?LN1, ?LN2;
              destruct (want =? d_digest d); unfold pass_fail; cbn [length DslBytes.s]; lia
          | |- Forall _ _ =>
              destruct (want =? d_digest (sd_pc d pc'));
              repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_hex16| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          end.
        }
       
      intros [] d4 st4 RNG4 ms4 (FK4 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR4 & fc4 & m4
                                 & -> & FRM4 & ED4 & MC4 & PR4 & MU4 & WM4 & UP4).
      apply implMDA_retDv.
      rewrite (ret_pc_even SA_K_R_LINE) by (unfold SA_K_R_LINE; first [reflexivity | lia]).
      eapply (trSA_Rfec RNG4 _ F SPE want (mv_digest c)); [exact WR| rewrite E24; exact DGR|].
      apply ExecF.evtF_done.
      pose proof MC' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZST2 & SWST2 & _).
      assert (MC5 : exists c5, MemInvAc librep hp AI F RNG4 d4 st4 m4 c5).
      { eexists. eapply minvc_from_runSA; [exact SP| | exact ST'| exact SZST2| exact SWST2| exact MU4| exact WM4| exact MC4]. lia. }
      assert (PR5 : presFA AI F (winVA F) m' m4).
      { eapply presFA_from_runSA; [exact SP| | exact PR4| exact MU4| exact WM4| exact UP4]. lia. }
      cbn [snd fst d_digest sd_pc] in ED4 |- *. rewrite E24.
      split.
      - split; [exact FK4|].
        exists (wz SA_K_R_LINE), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, (wz (d_digest d)), (wz want), (wz 1), t3, t4, t5, t6, FR4, fc4, m4.
        split; [reflexivity|]. split; [exact FRM4|]. split; [exact MC5|].
        split; [exact (sprivSA_presFA AI F K SPE (winVA F) k s sv m' m4 SP SPR' PR5 (win_privSA_winVA F K SPE SP))|].
        split; [eapply presFA_trans; [exact PR'| eapply presFA_weaken; [exact PR5| intros a Ha; apply winVA_winFSA; exact Ha]]|].
        rewrite ED4. unfold vnote_dA. destruct (d_terse _); [| destruct (262144 <? _)]; cbn; unfold aroomSA in AR; lia.
      - rewrite ED4. unfold vnote_dA. destruct (d_terse _); [| destruct (262144 <? _)]; exact DC'. }
  Qed.
End SegV1SA.
