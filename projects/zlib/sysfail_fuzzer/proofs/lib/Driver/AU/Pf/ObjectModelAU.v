(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Strings.String Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState DslMonad DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS DslZlibDS DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_vop_libA.
Import -(notations) DslBytes DslState DState.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Unset Lia Cache.

Local Lemma v_obj_check_evalSAU {rc : RunConst.runConstT} :
  forall resv step killdef killinf killgz zdef zinf zgz zfd d st,
  let tgt := DslZlibDSA.zlib_targetSA resv step killdef killinf killgz zdef zinf zgz zfd in
  let L := DslRunD.dtD_limits tgt in
  let report := fun (dn : DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj)
                    (line : list Z) (ok : bool) =>
    DslMonad.bindD (DslPrimD.dsl_vnote ModelA.psa_so ModelA.set_so_psa L line)
      (fun _ => DslMonad.retD ok) dn st in
  DslRunD.vop_checkD ModelA.psa_so ModelA.set_so_psa tgt 6 d st =
  if (d_fe d - d_pc d <? 14) then report d (s "expect obj short FAIL"%string ++ [10]) false
  else let '(slot,d1) := A_vop_libA.u8DSA d in
       let '(kind,d2) := A_vop_libA.u8DSA d1 in
       let '(want_n,d3) := A_vop_libA.u32DSA d2 in
       let '(want_h,d4) := A_vop_libA.u64DSA d3 in
       let prefix := s "expect obj slot="%string ++ udecZ slot in
       if Z.of_N (DSL_HANDLES L) <=? slot then report d4 (prefix ++ s " range FAIL"%string ++ [10]) false
       else let e := nthN (Z.to_N slot) (d_h d4) h_empty in
         if h_kind e =? 0 then report d4 (prefix ++ s " dead FAIL"%string ++ [10]) false
         else if negb (DslRunD.kind_matches_u (h_kind e) kind) then
           report d4 (prefix ++ s " want kind="%string ++ udecZ kind ++ s " got kind="%string ++ sdecZ (h_kind e) ++ s " FAIL"%string ++ [10]) false
         else match A_vop_libA.ser_valSA zdef zinf zgz zfd d4 (h_p e) (h_n e) with
         | None => report d4 (prefix ++ s " kind="%string ++ udecZ kind ++ s " unsupported FAIL"%string ++ [10]) false
         | Some stream =>
           let sr := ser_close L stream in
           let ok := ((Z.to_N want_n =? sr_n sr)%N && (want_h =? sr_h sr))%bool in
           report d4 (prefix ++ s " kind="%string ++ udecZ kind ++ s " want="%string ++ udecZ want_n ++ s "/"%string ++ hex16 want_h ++ s " got="%string ++ udecN (sr_n sr) ++ s "/"%string ++ hex16 (sr_h sr) ++ (if sr_trunc sr then s " trunc"%string else []) ++ s " "%string ++ DslRunD.pass_fail ok ++ [10]) ok
         end.
Proof.
  intros resv step killdef killinf killgz zdef zinf zgz zfd d st tgt L report.
  assert (BE : forall (A B : Type)
    (r : DslMonad.MD ModelA.PStateA AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj A)
    (k : A -> DslMonad.MD ModelA.PStateA AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj B)
    dn sn x, r dn sn = Monad.mret x sn -> DslMonad.bindD r k dn sn = k (fst x) (snd x) sn).
  { intros A B r k dn sn x E. unfold DslMonad.bindD, Monad.mbind. cbv beta. rewrite E. reflexivity. }
  assert (SER : forall k p n dn sn, DslRunD.dtD_serialize tgt k p n dn sn =
    Monad.mret (A_vop_libA.ser_valSA zdef zinf zgz zfd dn p n, dn) sn).
  { intros k p n dn sn. unfold tgt. cbn [DslZlibDSA.zlib_targetSA DslZlibDS.zlib_targetS DslRunD.dtD_serialize].
    unfold DslZlibDS.z_serS, A_vop_libA.ser_valSA.
    destruct p as [[bs|bs|z ds|z ist|g|fd]|]; try reflexivity;
      unfold DslPrimD.tget; rewrite A_vop_libA.bindD_pure_evalSA; reflexivity. }
  unfold DslRunD.vop_checkD, DslPrimD.fr_avail. rewrite A_vop_libA.bindD_pure_evalSA.
  cbv beta iota zeta delta [fst snd DslRun.DSL_VOP_DIGEST DslRun.DSL_VOP_COUNT DslRun.DSL_VOP_LAST
    DslRun.DSL_VOP_LIVE DslRun.DSL_VOP_SLOT DslRun.DSL_VOP_OBJ Z.eqb Pos.eqb].
  fold L. unfold report.
  destruct (d_fe d - d_pc d <? 14) eqn:S.
  - assert (E : (14 <=? Z.to_N (d_fe d - d_pc d))%N = false) by (apply N.leb_gt; apply Z.ltb_lt in S; lia).
    rewrite E. reflexivity.
  - assert (E : (14 <=? Z.to_N (d_fe d - d_pc d))%N = true) by (apply N.leb_le; apply Z.ltb_ge in S; lia).
    rewrite E. cbv beta iota zeta delta [negb].
    rewrite (BE _ _ _ _ _ _ _ (A_vop_libA.dsl_u8_evalSA d st)).
    destruct (A_vop_libA.u8DSA d) as [slot d1]. cbv beta iota zeta delta [fst snd].
    rewrite (BE _ _ _ _ _ _ _ (A_vop_libA.dsl_u8_evalSA d1 st)).
    destruct (A_vop_libA.u8DSA d1) as [kind d2]. cbv beta iota zeta delta [fst snd].
    rewrite (BE _ _ _ _ _ _ _ (A_vop_libA.dsl_u32_evalSA d2 st)).
    destruct (A_vop_libA.u32DSA d2) as [wn d3]. cbv beta iota zeta delta [fst snd].
    rewrite (BE _ _ _ _ _ _ _ (A_vop_libA.dsl_u64_evalSA d3 st)).
    destruct (A_vop_libA.u64DSA d3) as [wh dn]. cbv beta iota zeta delta [fst snd].
    destruct (Z.of_N (DSL_HANDLES L) <=? slot); [repeat rewrite <- app_assoc; reflexivity|].
    unfold DslPrimD.handle_at. rewrite A_vop_libA.bindD_pure_evalSA. cbv beta iota zeta delta [fst snd].
    set (e := nthN (Z.to_N slot) (d_h dn) h_empty).
    fold (Z.eqb (h_kind e) 0). destruct (h_kind e =? 0); [repeat rewrite <- app_assoc; reflexivity|].
    destruct (DslRunD.kind_matches_u (h_kind e) kind); cbn [negb]; [|repeat rewrite <- app_assoc; reflexivity].
    rewrite (BE _ _ _ _ _ _ _ (SER (h_kind e) (h_p e) (h_n e) dn st)).
    cbv beta iota zeta delta [fst snd]. destruct (A_vop_libA.ser_valSA zdef zinf zgz zfd dn (h_p e) (h_n e));
      repeat rewrite <- app_assoc; reflexivity.
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SegBaseSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePureSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require Import SAU_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA ASpPresSAU ArmReadLemA A_minvA ASpKitSAU ASpKitFSAU ASpCloseSAU ASpKitSSAU AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA ASpKitTDSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_VNoteSite.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_tr_regs SAU_VOP_run_ctx SAU_VOP_checks SAU_VOP_note_budget.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_Vkit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Module PLm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.
Module PFm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.
Module PLNm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_lines.
Module KFm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_u8_specA_r2 dsl_u32_specA_r2 dsl_u8_specA_r2_proof dsl_u32_specA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpKitBSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8 U_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require FpKitA.
Section ObjShort.
Context {rc : runConstT}.
Import MState USpTac FpKitA.
Local Open Scope Z_scope.

Local Lemma obj_short_entrySAU : forall (F : actxA) (K : spconstSAU) (SPE : Z)
  (RNG : ExecF.footprint) (c : vmc) (payload : list byte) (m : word -> option byte)
  (FR : bvmap 5 word) (fc : bv 32)
  (x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
  spctx_okSAU F K SPE -> fpA F RNG -> vop_ctxSAU F RNG c payload m ->
  0 <= mv_pc c -> mv_frame_end c - mv_pc c < 14 ->
  ExecF.evtF psegsAUS RNG
    (fun ms => exists y1 y5 y6 y7 y10 y12 y13 y14 y15 y16 y17 y20 y22 y24 y28 y29 y30 y31,
      ms = MS (lregsSAU F SPE y1 y5 y6 y7 y10 (wz AddrAUS.d___str__21)
               y12 y13 y14 y15 y16 y17 y20 y22 y24 y28 y29 y30 y31)
              FR (wz SAU_K_NOTE_FAIL) fc None m (seg_rom psegsAUS))
    (MS (lregsSAU F SPE x1 x5 x6 x7 (wz SAU_V_OBJ) (wz SAU_VOP_TABLE) (wz 6)
         x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
        FR (wz SAU_V_OBJ) fc None m (seg_rom psegsAUS)).
Proof.
  intros until x31. intros SP FP CTX PC0 SHORT.
  destruct CTX as (VI & VB & AL & VC & WF & MI & RV & RO & LEN & CUR & FE & REST).
  pose proof (wf_pc _ WF) as R1. pose proof (wf_frame_end _ WF) as R2.
  unfold zu64 in R1, R2. unfold VSIZE in *.
  unfold lregsSAU, SAU_V_OBJ, SAU_K_NOTE_FAIL, SAU_VOP_TABLE.
  remember (V_A F) as V in *. vat_open VC.

  do 12 first
    [ lazymatch goal with
      | |- ExecF.evtF _ _ _ (MS _ _ ?pc _ _ _ _) =>
          unify pc (wz SAU_K_NOTE_FAIL);
          apply ExecF.evtF_done; do 18 eexists; reflexivity
      end
    | brF_f B | brF_t B | zstep ].
Qed.

End ObjShort.

Section ObjShortClose.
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
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
  #[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
  #[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.

  #[local] Abbreviation TGT :=
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf zkill_gz
       zser_def zser_inf zser_gz zser_fd).

  #[local] Abbreviation MINV := (MemInvA librep hp AI).
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.

  Hypothesis GS_FRAME : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.

  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  Hypothesis HVNOTE : VOP_note_callerSAU librep hp AI.

Local Lemma obj_nonshort_model_check : forall (d : DS) (st : PStateA) (c : vmc),
  Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
  mv_pc c = d_pc d -> mv_frame_end c = d_fe d -> 14 <= d_fe d - d_pc d ->
  let p := d_pc d in let payload := to_bytes (d_prog d) in
  let slot := znth (d_prog d) p in let kind := znth (d_prog d) (p+1) in
  let want_n := U_u32.u32_val (set_pc c (p+2)) payload in
  let want_h := U_u32.u32_val (set_pc c (p+6)) payload + 2^32 * U_u32.u32_val (set_pc c (p+10)) payload in
  let d4 := sd_pc d (p+14) in let L := DslZlib.Lz in
  let report := fun dn line ok => DslMonad.bindD (DslPrimD.dsl_vnote psa_so set_so_psa L line)
      (fun _ => DslMonad.retD ok) dn st in
  vop_checkD psa_so set_so_psa TGT 6 d st =
       let prefix := s "expect obj slot="%string ++ udecZ slot in
       if 16 <=? slot then report d4 (prefix ++ s " range FAIL"%string ++ [10]) false
       else let e := nthN (Z.to_N slot) (d_h d) h_empty in
         if h_kind e =? 0 then report d4 (prefix ++ s " dead FAIL"%string ++ [10]) false
         else if negb (DslRunD.kind_matches_u (h_kind e) kind) then
           report d4 (prefix ++ s " want kind="%string ++ udecZ kind ++ s " got kind="%string ++ sdecZ (h_kind e) ++ s " FAIL"%string ++ [10]) false
         else match A_vop_libA.ser_valSA zser_def zser_inf zser_gz zser_fd d4 (h_p e) (h_n e) with
         | None => report d4 (prefix ++ s " kind="%string ++ udecZ kind ++ s " unsupported FAIL"%string ++ [10]) false
         | Some stream =>
           let sr := ser_close L stream in
           let ok := ((Z.to_N want_n =? sr_n sr)%N && (want_h =? sr_h sr))%bool in
           report d4 (prefix ++ s " kind="%string ++ udecZ kind ++ s " want="%string ++ udecZ want_n ++ s "/"%string ++ hex16 want_h ++ s " got="%string ++ udecN (sr_n sr) ++ s "/"%string ++ hex16 (sr_h sr) ++ (if sr_trunc sr then s " trunc"%string else []) ++ s " "%string ++ DslRunD.pass_fail ok ++ [10]) ok
         end.
Proof.
  intros d st c FB PC0 EPC EFE AV p payload slot kind want_n want_h d4 L report.
  refine (eq_trans (v_obj_check_evalSAU RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd d st) _).
  cbv beta zeta. fold p.
  assert (NS : (d_fe d - p <? 14) = false) by (apply Z.ltb_ge; lia).
  rewrite NS. assert (FIRST : A_vop_libA.u8DSA d = (slot,sd_pc d (p+1))).
  { unfold A_vop_libA.u8DSA. fold p. rewrite (proj2 (Z.leb_gt (d_fe d) p) ltac:(lia)). reflexivity. }
  assert (BYTE : forall q, p <= q < p+14 -> A_vop_libA.u8DSA (sd_pc d q) =
                    (znth (d_prog d) q,sd_pc d (q+1))).
  { intros q B. unfold A_vop_libA.u8DSA. rewrite A_vop_libA.d_fe_sd_pcSA, A_vop_libA.d_pc_sd_pcSA.
    rewrite (proj2 (Z.leb_gt (d_fe d) q) ltac:(lia)). rewrite A_vop_libA.d_prog_sd_pcSA, A_vop_libA.sd_pc_sd_pcSA. reflexivity. }
  rewrite FIRST. cbv beta iota. rewrite (BYTE (p+1) ltac:(lia)). cbv beta iota.
  assert (Add32 : forall v, mv_pc v + 4 <= mv_frame_end v -> U_u32.u32_pc v payload = mv_pc v + 4).
  { intros v H. unfold U_u32.u32_pc, U_u32.u32_fun, U_u32.obyte.
    repeat match goal with |- context [if ?a <? ?b then _ else _] =>
      let E := fresh in assert (E : (a <? b) = true) by (apply Z.ltb_lt; lia); rewrite E; cbn [snd] end. lia. }
  assert (BR : forall fe pl off, A_vop_libA.u32_funSA fe pl off = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_fun fe pl off).
  { intros fe pl off. unfold A_vop_libA.u32_funSA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u32_fun, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_fun.
    destruct (U_u32.obyte fe pl off) as [a p1]. cbv beta iota. destruct (U_u32.obyte fe pl p1) as [b p2]. cbv beta iota.
    destruct (U_u32.obyte fe pl p2) as [bthird p3]. cbv beta iota. destruct (U_u32.obyte fe pl p3) as [e p4]. cbv beta iota.
    f_equal. lia. }
  assert (RD : forall q, p <= q -> q+4 <= d_fe d ->
    A_vop_libA.u32DSA (sd_pc d q) = (U_u32.u32_val (set_pc c q) payload,sd_pc d (q+4))).
  { intros q LQ HQ. rewrite A_vop_libA.u32DSA_fun by
      (rewrite ?A_vop_libA.d_prog_sd_pcSA, ?A_vop_libA.d_pc_sd_pcSA; first [exact FB|unfold p in *; lia]).
    rewrite A_vop_libA.d_prog_sd_pcSA, A_vop_libA.d_pc_sd_pcSA, A_vop_libA.d_fe_sd_pcSA,
      BR, A_vop_libA.sd_pc_sd_pcSA. fold payload.
    pose proof (Add32 (set_pc c q) ltac:(vmcbn; rewrite EFE; lia)) as AQ.
    unfold U_u32.u32_val, U_u32.u32_pc in *. cbn [set_pc mv_pc mv_frame_end] in AQ |- *. rewrite EFE in AQ |- *.
    rewrite AQ. reflexivity. }
  replace (p+1+1) with (p+2) by lia. rewrite RD by (unfold p in *; lia). cbv beta iota.
  replace (p+2+4) with (p+6) by lia. unfold A_vop_libA.u64DSA. rewrite RD by (unfold p in *; lia). cbv beta iota.
  replace (p+6+4) with (p+10) by lia. rewrite RD by (unfold p in *; lia). cbv beta iota.
  replace (p+10+4) with (p+14) by lia. reflexivity.
Qed.
Local Lemma obj_serclose_check : forall L (stream : list Z), DSL_SER_MAX L = 4194304%N ->
  let acc := firstn (Z.to_nat 4194304) stream in
  let t := (if zlength stream <=? 4194304 then 0 else 1) in
  sr_n (ser_close L stream) = N.of_nat (length acc)
  /\ sr_h (ser_close L stream) = DslBytes.fnv_step (DslBytes.fnv64 acc) t
  /\ sr_trunc (ser_close L stream) = negb (zlength stream <=? 4194304).
Proof.
  intros L stream EL. cbv zeta. unfold ser_close. rewrite EL.
  rewrite KFm.lsplitN_firstn_skipn. change 4194304%N with (Z.to_N 4194304). rewrite (Z_N_nat 4194304).
  assert (LS : length (@skipn DslBytes.byte (Z.to_nat 4194304) stream) = (length stream - Z.to_nat 4194304)%nat) by apply length_skipn.
  unfold zlength. cbv zeta.
  destruct (@skipn DslBytes.byte (Z.to_nat 4194304) stream) as [|b rest'] eqn:SK; cbn [length] in LS.
  - replace (Z.of_nat (length stream) <=? 4194304) with true by (symmetry; apply Z.leb_le; lia). cbn [negb].
    split; [apply KFm.lengthN_length|]. split; [| reflexivity].
    reflexivity.
  - replace (Z.of_nat (length stream) <=? 4194304) with false by (symmetry; apply Z.leb_gt; lia). cbn [negb].
    split; [apply KFm.lengthN_length|]. split; [| reflexivity].
    reflexivity.
Qed.

Local Lemma obj_match_modelSAU : forall (d : DS) (st : PStateA) (c : vmc),
  Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
  mv_pc c = d_pc d -> mv_frame_end c = d_fe d -> 14 <= d_fe d - d_pc d ->
  let p := d_pc d in let payload := to_bytes (d_prog d) in
  let slot := znth (d_prog d) p in let kind := znth (d_prog d) (p+1) in
  let e := nthN (Z.to_N slot) (d_h d) h_empty in
  slot < 16 -> h_kind e <> 0 -> DslRunD.kind_matches_u (h_kind e) kind = true ->
  let want_n := U_u32.u32_val (set_pc c (p+2)) payload in
  let want_h := U_u32.u32_val (set_pc c (p+6)) payload + 2^32 * U_u32.u32_val (set_pc c (p+10)) payload in
  let d4 := sd_pc d (p+14) in
  let row := nthN (Z.to_N slot) (d_h d4) h_empty in
  let report := fun line ok => DslMonad.bindD (DslPrimD.dsl_vnote psa_so set_so_psa DslZlib.Lz line)
    (fun _ => DslMonad.retD ok) d4 st in
  let prefix := (s "expect obj slot="%string ++ udecZ slot) ++ s " kind="%string ++ udecZ kind in
  vop_checkD psa_so set_so_psa TGT 6 d st =
    match A_vop_libA.ser_valSA zser_def zser_inf zser_gz zser_fd d4 (h_p row) (h_n row) with
    | None => report (prefix ++ s " unsupported FAIL"%string ++ [10]) false
    | Some stream => let acc := firstn (Z.to_nat 4194304) stream in
      let t := if zlength stream <=? 4194304 then 0 else 1 in
      let got_n := N.of_nat (length acc) in let got_h := DslBytes.fnv_step (DslBytes.fnv64 acc) t in
      let ok := ((Z.to_N want_n =? got_n)%N && (want_h =? got_h))%bool in
      report (prefix ++ s " want="%string ++ udecZ want_n ++ s "/"%string ++ hex16 want_h ++
        s " got="%string ++ udecN got_n ++ s "/"%string ++ hex16 got_h ++
        (if negb (zlength stream <=? 4194304) then s " trunc"%string else []) ++ s " "%string ++ DslRunD.pass_fail ok ++ [10]) ok
    end.
Proof.
  intros d st c FB PC0 EPC EFE AV p payload slot kind e SL Live Match want_n want_h d4 row report prefix.
  rewrite (obj_nonshort_model_check d st c FB PC0 EPC EFE AV).
  cbv beta zeta. fold p payload slot kind want_n want_h d4. fold e.
  rewrite (proj2 (Z.leb_gt 16 slot) SL), (proj2 (Z.eqb_neq (h_kind e) 0) Live), Match.
  cbn [negb]. change row with e.
  destruct (A_vop_libA.ser_valSA zser_def zser_inf zser_gz zser_fd d4 (h_p e) (h_n e)) as [stream|].
  - destruct (obj_serclose_check DslZlib.Lz stream eq_refl) as (GN & GH & TR).
    rewrite GN, GH, TR. unfold report, prefix. repeat rewrite <- app_assoc. reflexivity.
  - unfold report, prefix. repeat rewrite <- app_assoc. reflexivity.
Qed.
End ObjShortClose.
