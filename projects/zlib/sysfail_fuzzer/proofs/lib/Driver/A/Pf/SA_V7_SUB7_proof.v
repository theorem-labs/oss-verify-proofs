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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Bytes.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 U_u32 H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_vop_libA A_nsiteS A_vsiteA A_runsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpKitSSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_Vchk_lib SA_Vkit SA_Vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_V3_SUB1_walk SA_V7_SUB7_walk.    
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
Module PLm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.

 
Lemma udecZ_lenA7 : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v.
  assert (UA : forall f w, (length (udigits_aux w f) <= f)%nat).
  { induction f as [|f IH]; intros w; cbn [udigits_aux length]; [lia|].
    destruct (w =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (w / 10)). lia. }
  unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (UA 23%nat (v / 10)). lia.
Qed.
 
Lemma u32_funSA_pcA7 : forall fe payload pc, pc + 4 <= fe -> snd (u32_funSA fe payload pc) = pc + 4.
Proof.
  intros fe payload pc H. unfold u32_funSA, u16_fun, obyte.
  rewrite (proj2 (Z.ltb_lt pc fe)) by lia. cbv beta iota.
  rewrite (proj2 (Z.ltb_lt (pc + 1) fe)) by lia. cbv beta iota.
  rewrite (proj2 (Z.ltb_lt (pc + 1 + 1) fe)) by lia. cbv beta iota.
  rewrite (proj2 (Z.ltb_lt (pc + 1 + 1 + 1) fe)) by lia. cbv beta iota. cbn [snd]. lia.
Qed.

Section SegV7SA.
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

   
  Lemma implMDA_bindDvA7 : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> implMDA RNG' (f a d') s' Q ms') ->
    implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD.
    eapply ImplAKit.implMDA_bind; [exact H|]. intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.
  Lemma implMDA_evalDvA7 : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) s (x : A * DS) Q ms,
    ma d s = Monad.mret x s -> implMDA RNG (f (fst x) (snd x)) s Q ms -> implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s x Q ms E H. unfold bindD.
    eapply (ImplAKit.implMDA_bind RNG _ _ s (fun a s' RNG' ms' => a = x /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - pose proof (ImplAKit.implMDA_ret RNG x s (fun a s' RNG' ms' => a = x /\ s' = s /\ RNG' = RNG /\ ms' = ms) ms) as R.
      unfold implMDA in R |- *. rewrite E. apply R. apply ExecF.evtF_done. auto.
    - intros a s' RNG' ms' (-> & -> & -> & ->). exact H.
  Qed.
  Lemma implMDA_prefixvA7 : forall {A} RNG (c : Monad.M PStateA A) s Q ms,
    ExecF.evtF psegsAS RNG (fun ms' => implMDA RNG c s Q ms') ms -> implMDA RNG c s Q ms.
  Proof. intros A RNG c s Q ms H. unfold implMDA in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_evtF; [exact H|]. intros ms' H'; exact H'. Qed.

   
  Local Ltac vmid_sideA7 :=
    lazymatch goal with
    | |- fmt_staticA _ _ = true => vm_compute; reflexivity
    | |- PLm.fp_calls _ _ _ = [] => vm_compute; reflexivity
    | |- args_staticA _ [] => exact I
    | |- Forall _ _ => repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ
                                    | apply bytes_ok_cons; [lia|]| apply bytes_ok_nil
                                    | lazymatch goal with |- context [pass_fail ?b] => unfold pass_fail; destruct b end]
    | |- 0 <= _ < 2^64 => vm_compute; split; congruence
    | |- _ mod 2 = 0 => vm_compute; reflexivity
    | |- presFA _ _ _ ?m ?m => apply presFA_refl
    | |- _ => idtac
    end.

  Lemma V_alloc_proofSA : V_check_stmtSA RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI 7.
  Proof.
    unfold V_check_stmtSA. intros F K SPE RNG d st m k s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 FR fc
      SP FPA MI SPR SINV DC DI AR FRM PC1 SUB -> -> -> ->.
    pose proof MI as MI0. destruct MI as (c & MC). pose proof MC as MC0.
    apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    close_ctxSA F K SPE SP.
    pose proof MO as (V & REL & WF & _ & _ & _ & _ & AEF & _ & PAY & _ & _ & _ & _ & _ & _ & MEMI & STK & _).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E21 & _).
    unfold aroomSA in AR. destruct AR as (AR1 & AR2 & AR3).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog _ WF) as FB. pose proof (vw_alloc_n _ WF) as RAN.
    pose proof FPA as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    eapply (implMDA_bindDvA7 _ _ _ d st (fun r st' RNG' ms' => chk_midSA librep hp AI F SPE RNG k s sv m r st' RNG' ms' /\ dconstSA K (snd r)));
      [| intros ok d3 st3 RNG3 ms3 [H3 DC3];
         exact (chk_finishSA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG k s sv m ok d3 st3 RNG3 ms3 SP FPA DC3 H3)].
    unfold vop_checkD, fr_avail.
    eapply (implMDA_evalDvA7 _ _ _ d st (Z.to_N (d_fe d - d_pc d), d)); [reflexivity|]. cbn [fst snd]. cbv zeta.
    unfold DSL_VOP_DIGEST, DSL_VOP_COUNT, DSL_VOP_LAST, DSL_VOP_LIVE, DSL_VOP_SLOT, DSL_VOP_OBJ, DSL_VOP_ALLOC.
    cbn [Z.eqb Pos.eqb]. cbv iota.
     
    eapply (implMDA_evalDvA7 _ _ _ d st (d, d)); [reflexivity|]. cbn [fst snd]. cbv zeta.
    apply implMDA_prefixvA7.
    unfold SA_V_ENTRY. cbn [Z.eqb Pos.eqb]. cbv iota. change SA_V_ALLOC with SA_WA_ALLOC.
    assert (PL0 : 0 < zlength (d_prog d)) by lia.
    destruct (vop_ctx_ofSA librep hp AI F K SPE RNG d st m c SP FPA MC0 PL0) as (VCX & _ & _).
    pose proof AEF as (_ & CNT2 & _).
    eapply (trSA_A7 RNG _ F SPE (d_alloc_n d) c (to_bytes (d_prog d)) (wz (d_sched32 d)) m FR fc);
      [ exact VCX | exact CNT2 | lia
      | first [ eapply ExecF.rng_sub'; [exact FP3| unfold PAEF_BLOCK; vm_compute; split; congruence]
              | eapply ExecF.rng_sub'; [exact FP2| unfold PAEF_BLOCK; vm_compute; split; congruence]
              | eapply ExecF.rng_sub'; [exact FP4| unfold PAEF_BLOCK; vm_compute; split; congruence]
              | eapply ExecF.rng_sub'; [exact FP5| unfold PAEF_BLOCK; vm_compute; split; congruence] ]
      | | ].
    -  
      intros y10 y12 y13 y14 LT. rewrite E5, E3 in LT.
      eapply trSA_Nfail. apply ExecF.evtF_done.
      replace (4 <=? Z.to_N (d_fe d - d_pc d))%N with false by (symmetry; apply N.leb_gt; lia). cbn [negb]. cbv iota.
      eapply (vnote_midSA librep hp AI VSITE F K SPE RNG d st m m k s sv c FMT_expect_alloc_short _ [] SA_FMT_ALLOC_SHORT
                SA_K_R_SHORT false).
      all: try lazymatch goal with
        | |- Printf_lines.renders _ _ _ => apply Printf_lines.line_expect_alloc_short
        end.
      all: vmid_sideA7.
      all: try lazymatch goal with
        | |- spctx_okSA _ _ _ => exact SP
        | |- fpA _ _ => exact FPA
        | |- sprivSA _ _ _ _ _ _ => exact SPR
        | |- dconstSA _ _ => exact DC
        | |- MemInvAc _ _ _ _ _ _ _ _ _ => exact MC0
        | |- frm0 _ => exact FRM
        | |- d_out_bytes _ + 239 < 2^63 => lia
        | |- d_n_fail _ + 2 < 2^63 => lia
        | |- 1 <= zlength _ <= 239 => unfold zlength; rewrite ?length_app; cbn [length DslBytes.s]; lia
        end.
      intros RNG' Q' m' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 HQ.
      eapply trSA_Rshort. exact HQ.
    -  
      intros y10 y12 y13 y15 y16 y17 m' GE V' MU WM MI'. rewrite E5, E3 in GE.
      eapply trSA_Lfdc. apply ExecF.evtF_done.
      replace (4 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb]. cbv iota.
      assert (PC0 : 0 <= d_pc d) by lia.
      eapply (implMDA_evalDvA7 _ _ _ d st (u32DSA d)); [apply dsl_u32_evalSA|].
      rewrite (u32DSA_fun d FB PC0). rewrite (u32_funSA_pcA7 (d_fe d) (to_bytes (d_prog d)) (d_pc d)) by lia.
      cbn [fst snd]. cbv zeta.
      rewrite ?E5, ?E3, ?E21.
      assert (GOT : alloc_this_repeat d = (d_alloc_n d - d_alloc_base d) mod 2^32)
        by (unfold alloc_this_repeat; rewrite DslBytes.m32_mod; reflexivity).
      rewrite <- GOT.
      pose proof (u32_funSA_bytesA7 (d_fe d) (to_bytes (d_prog d)) (d_pc d) ltac:(lia)) as WB.
      set (want := fst (u32_funSA (d_fe d) (to_bytes (d_prog d)) (d_pc d))) in *.
      set (got := alloc_this_repeat d) in *.
      assert (WR : 0 <= want < 2^32).
      { rewrite WB. pose proof (zbyte_at_range (to_bytes (d_prog d)) (d_pc d)).
        pose proof (zbyte_at_range (to_bytes (d_prog d)) (d_pc d + 1)).
        pose proof (zbyte_at_range (to_bytes (d_prog d)) (d_pc d + 2)).
        pose proof (zbyte_at_range (to_bytes (d_prog d)) (d_pc d + 3)). lia. }
      assert (GR : 0 <= got < 2^32) by (rewrite GOT; apply Z.mod_pos_bound; lia).
      clearbody want got.
      rewrite E3 in V'.
      destruct (minv_advanceSA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d st m m' k s sv c (d_pc d + 4)
                  [(V_A F + 16, V_A F + 24)] (ac_sp F) SP SPR DC MC0 ltac:(lia) V' MU WM)
        as ((c' & MC') & SPR' & PR' & DC' & WF')
        ; [ constructor; [left; cbn; unfold SA_V_SIZE; lia| constructor]
          | unfold ARM_STACK_A in *; lia | lia | exact MI'
          | eapply stk_transport_disjoint; [exact STK| exact MU| exact WM| cbn; unfold SA_V_SIZE in *; lia] | ].
      eapply (vnote_midSA librep hp AI VSITE F K SPE RNG (sd_pc d (d_pc d + 4)) st m' m k s sv c' FMT_expect_alloc _
                [PLm.PA_lu want; PLm.PA_lu got; PLm.PA_s (pass_fail (want =? got))]
                SA_FMT_ALLOC SA_K_R_LINE (want =? got)).
      all: try lazymatch goal with
        | |- Printf_lines.renders _ _ _ => unfold pass_fail; apply Printf_lines.line_expect_alloc; lia
        end.
      all: vmid_sideA7.
      all: try lazymatch goal with
        | |- spctx_okSA _ _ _ => exact SP
        | |- fpA _ _ => exact FPA
        | |- sprivSA _ _ _ _ _ _ => exact SPR'
        | |- dconstSA _ _ => exact DC'
        | |- MemInvAc _ _ _ _ _ _ _ _ _ => exact MC'
        | |- presFA _ _ _ _ _ => exact PR'
        | |- frm0 _ => exact FRM
        | |- d_out_bytes _ + 239 < 2^63 => cbn [d_out_bytes sd_pc]; lia
        | |- d_n_fail _ + 2 < 2^63 => cbn [d_n_fail sd_pc]; lia
        | |- args_staticA _ _ =>
            cbn [args_staticA arg_staticA app];
            split; [split; [lia| apply unsigned_lit; lia]|];
            split; [split; [lia| apply unsigned_lit; lia]|];
            split; [| exact I];
            destruct (want =? got); unfold sa_pf_str, SA_STR_PASS, SA_STR_FAIL; vm_compute; reflexivity
        | |- 1 <= zlength _ <= 239 =>
            pose proof (udecZ_lenA7 want) as UL2; pose proof (udecZ_lenA7 got) as UL3;
            unfold zlength, pass_fail; rewrite ?length_app;
            destruct (want =? got); cbn [length DslBytes.s]; rewrite ?length_app; cbn [length]; lia
        end.
      intros RNG' Q' m'' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 HQ.
      eapply (trSA_Rfec RNG' Q' F SPE want got); [lia| lia|]. exact HQ.
  Qed.
End SegV7SA.
