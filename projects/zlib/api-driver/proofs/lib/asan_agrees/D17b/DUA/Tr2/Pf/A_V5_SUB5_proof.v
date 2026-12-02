(*                          (row A_V5_SUB5,                 ; api r2          ASan pin         , lps         ). The proof
   of the r2 ASan VM check arm sub 6 (expect obj): A_V_stmts.V_check_stmtA ... 6, entry target_run+0x2a74 (A_V_stmts.A_V_OBJ),
   over my walk OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf.A_V5_SUB5_wO.
   Port of the 11-15         D17b/DUA/Sp/A_fr_V2A.v C_objA (l.519-978) and obj_tailA (l.343-512), same names, with the r2
   differences FORCED by the r2 code (see A_V5w's header):
   - the frame words the arm reads are r2's (ArmStmtA.aflo_cells): 456 = the shadow base, 520 = FB + 160, 528 = the FNV
     prime, 536 = the FNV basis (11-15: 504 basis, 512 shadow base, 528 prime, 536 &h); &h is s11 = V + 192;
   - the arm spills b0 to 424(s1) and want_h to 248(s1) (scratch words, ascrA): its closes are A_okitA.closeFS424 /
     closeFS248 (r2 additions), the others A_okitA.closeFS;
   - h' := (S.h ^ trunc) * prime is NOT stored back into S (r2): the tail's close is closeFS over the two stacked words;
   - the short line calls dsl_vnote directly (ra = + 0x2abc, then j the fail tail): A_Vfr_lib.T_noteA, not T_shortA;
   - every FAIL line returns to the restore + 0x4d38 (s6, s8 reloaded) before the fail tail: A_tr_VOBx.
   Section hypotheses: A_Vfr_lib's (11-15 A_fr_V0A's) and the serializer side (11-15 A_fr_V2A.v:298-315), word for word.
   Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Strings.String Strings.Ascii.
Import (notations) Stdlib.Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2 SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface MonadF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA ImplAKit FrameA FrameOccA Callee6a CalleeSnp6a CalleeFw6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Printf_model Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpInv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import ASpPure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpPres. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ArmReadA ASpMach A_nsiteS A_hsiteA A_zallocA ArmKitM2A A_vop_u64F ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitS ASpKitF ASpClose A_okitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslRunD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_V_stmts.
(* A_Vfr_lib v1 33721701 (                T_noteA / T_failA / T_shortA), placed l0bm *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require Import A_Vchk_lib A_Vfr_lib.
(*                      (   ): the 11-15 A_fr_V1A read helpers come from A_Vchk_lib v5 (neqb_zV, u32_fun_inV, u32_fun_u16V)
   and the NEW A_Vchk_lib2 (u64f_eqV / u64f_fstV / u64f_sndV, u32f_inV, u32f_at_pcV, u8f_at_pcV, u64_simA); import, never copy *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require Import A_Vchk_lib2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require Import A_V5_SUB5_wO.   (* LAST: the walk *)
Local Coercion OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le >-> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Module PL := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.
Module KM := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM2A.
Module VU := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_vop_u64F.

(** the obj line: its length and bytes, closed (11-15 A_fr_V2A.v:121-143,    ) *)
Lemma obj_line_lenA : forall slot kind wn wh (nN : N) h (trb okb : bool),
  1 <= zlength (DslBytes.s "expect obj slot="%string ++ udecZ slot ++ DslBytes.s " kind="%string ++ udecZ kind
                     ++ DslBytes.s " want="%string ++ udecZ wn ++ DslBytes.s "/"%string ++ hex16 wh
                     ++ DslBytes.s " got="%string ++ udecN nN ++ DslBytes.s "/"%string ++ hex16 h
                     ++ (if trb then DslBytes.s " trunc"%string else [])
                     ++ DslBytes.s " "%string ++ (if okb then DslBytes.s "pass"%string else DslBytes.s "FAIL"%string) ++ [10]) <= 239.
Proof.
  intros. pose proof (udecZ_lenU0 slot); pose proof (udecZ_lenU0 kind); pose proof (udecZ_lenU0 wn); pose proof (hex16_lenV wh);
  pose proof (udecZ_lenU0 (Z.of_N nN)); pose proof (hex16_lenV h). unfold udecN.
  destruct trb; destruct okb; unfold zlength; cbn [app DslBytes.s Datatypes.length String.length Ascii.N_of_ascii Nat.add];
    repeat (rewrite length_app; cbn [app DslBytes.s Datatypes.length String.length Ascii.N_of_ascii Nat.add]); lia.
Qed.
Lemma obj_line_bytesA : forall slot kind wn wh (nN : N) h (trb okb : bool),
  Forall (fun c => 0 <= c < 256) (DslBytes.s "expect obj slot="%string ++ udecZ slot ++ DslBytes.s " kind="%string ++ udecZ kind
                     ++ DslBytes.s " want="%string ++ udecZ wn ++ DslBytes.s "/"%string ++ hex16 wh
                     ++ DslBytes.s " got="%string ++ udecN nN ++ DslBytes.s "/"%string ++ hex16 h
                     ++ (if trb then DslBytes.s " trunc"%string else [])
                     ++ DslBytes.s " "%string ++ (if okb then DslBytes.s "pass"%string else DslBytes.s "FAIL"%string) ++ [10]).
Proof.
  intros. destruct trb; destruct okb;
  repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_udecN| apply bytes_ok_hex16
               | apply bytes_ok_cons; [lia|]| apply bytes_ok_nil].
Qed.

Lemma fpc_objV : forall a b c e f g s1 s2,
  PL.fp_calls (Datatypes.length OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_obj)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_obj
    [PL.PA_u a; PL.PA_u b; PL.PA_lu c; PL.PA_lu e; PL.PA_lu f; PL.PA_lu g; PL.PA_s s1; PL.PA_s s2] = [].
Proof. intros. vm_compute. reflexivity. Qed.
Lemma fpc_obj_shortV :
  PL.fp_calls (Datatypes.length OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_obj_short)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_obj_short [] = [].
Proof. vm_compute. reflexivity. Qed.
Lemma fpc_obj_rangeV : forall a,
  PL.fp_calls (Datatypes.length OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_obj_range)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_obj_range [PL.PA_u a] = [].
Proof. intros a. vm_compute. reflexivity. Qed.
Lemma fpc_obj_deadV : forall a,
  PL.fp_calls (Datatypes.length OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_obj_dead)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_obj_dead [PL.PA_u a] = [].
Proof. intros a. vm_compute. reflexivity. Qed.
Lemma fpc_obj_kindV : forall a b c,
  PL.fp_calls (Datatypes.length OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_obj_kind)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_obj_kind [PL.PA_u a; PL.PA_u b; PL.PA_i c] = [].
Proof. intros a b c. vm_compute. reflexivity. Qed.
Lemma fpc_obj_unsuppV : forall a b,
  PL.fp_calls (Datatypes.length OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_obj_unsupported)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_obj_unsupported [PL.PA_u a; PL.PA_u b] = [].
Proof. intros a b. vm_compute. reflexivity. Qed.

(** the slot's word in the serializer's argument (11-15 A_fr_V2A.v:182,    ; nthN by Z2N / N2Nat, no A_hsiteA) *)
Lemma pws_nthA : forall c i kd p n, nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n) -> 0 <= i -> nthN (Z.to_N i) (pws c) 0 = p.
Proof.
  intros c i kd p n NTH Hi. rewrite nthN_nth. replace (N.to_nat (Z.to_N i)) with (Z.to_nat i) by lia. unfold pws.
  apply nth_error_nth. rewrite (map_nth_error _ _ _ NTH). reflexivity.
Qed.

(** r2: the words of target_run's REAL frame that the obj arm reads (ArmStmtA.aflo_cells): the shadow base (456), FB + 160
    (520), the FNV prime (528), the FNV basis (536), and the two scratch words b0 / want_h use (424, 248), and S (568) *)
Lemma vframe_wordsA : forall `{rc : runConstT} F SPE T sv m, sprivXA F SPE T sv m ->
  rw_cells psegs m (ac_s1 F + 456) [C8 (Z_to_bv 64 SHB)]
  /\ rw_cells psegs m (ac_s1 F + 520) [C8 (Z_to_bv 64 (ac_fr F + 160))]
  /\ rw_cells psegs m (ac_s1 F + 528) [C8 (Z_to_bv 64 1099511628211)]
  /\ rw_cells psegs m (ac_s1 F + 536) [C8 (Z_to_bv 64 1469598103934665603)]
  /\ (exists w : Z, rw_cells psegs m (ac_s1 F + 424) [C8 (Z_to_bv 64 w)])
  /\ (exists w : Z, rw_cells psegs m (ac_s1 F + 248) [C8 (Z_to_bv 64 w)])
  /\ exists hv sn sw : word, rw_cells psegs m (S_A F) [C8 hv; C8 sn; C4 sw].
Proof.
  intros rc F SPE T sv m SPR.
  destruct (sprivXA_open _ _ _ _ _ SPR) as (X0 & hv0 & sn0 & sw0 & h20 & fsv0 & _ & AF0 & _ & _).
  pose proof (aframe_loA _ _ _ _ _ _ _ _ _ AF0) as FL0. unfold aflo_cells in FL0.
  pose proof (rw_cells_takeV m _ _ 1 (rw_cells_skipV m _ _ 57 FL0)) as W456.
  pose proof (rw_cells_takeV m _ _ 1 (rw_cells_skipV m _ _ 65 FL0)) as W520.
  pose proof (rw_cells_takeV m _ _ 1 (rw_cells_skipV m _ _ 66 FL0)) as W528.
  pose proof (rw_cells_takeV m _ _ 1 (rw_cells_skipV m _ _ 67 FL0)) as W536.
  pose proof (rw_cells_takeV m _ _ 1 (rw_cells_skipV m _ _ 53 FL0)) as W424.
  pose proof (rw_cells_takeV m _ _ 1 (rw_cells_skipV m _ _ 31 FL0)) as W248.
  (*      one sentence per hypothesis (the six at once took 2.35 s u) *)
  cbn [map firstn skipn cells_size csize Nat.add] in W456.
  cbn [map firstn skipn cells_size csize Nat.add] in W520.
  cbn [map firstn skipn cells_size csize Nat.add] in W528.
  cbn [map firstn skipn cells_size csize Nat.add] in W536.
  cbn [map firstn skipn cells_size csize Nat.add] in W424.
  cbn [map firstn skipn cells_size csize Nat.add] in W248.
  lazymatch type of W456 with rw_cells _ _ ?a _ => replace a with (ac_s1 F + 456) in W456 by (clear; cbn; lia) end.
  lazymatch type of W520 with rw_cells _ _ ?a _ => replace a with (ac_s1 F + 520) in W520 by (clear; cbn; lia) end.
  lazymatch type of W528 with rw_cells _ _ ?a _ => replace a with (ac_s1 F + 528) in W528 by (clear; cbn; lia) end.
  lazymatch type of W536 with rw_cells _ _ ?a _ => replace a with (ac_s1 F + 536) in W536 by (clear; cbn; lia) end.
  lazymatch type of W424 with rw_cells _ _ ?a _ => replace a with (ac_s1 F + 424) in W424 by (clear; cbn; lia) end.
  lazymatch type of W248 with rw_cells _ _ ?a _ => replace a with (ac_s1 F + 248) in W248 by (clear; cbn; lia) end.
  split; [exact W456|]. split; [exact W520|]. split; [exact W528|]. split; [exact W536|].
  split; [eexists; exact W424|]. split; [eexists; exact W248|].
  exists hv0, sn0, sw0. exact (sframe_openK _ _ _ _ _ _ _ _ _ AF0).
Qed.

(* ser_refusesA, ser_close_eqA, ser_acc_lengthA, fnv64_rangeA, sfx_staticV, pf_staticV, stk2_bytesA: A_Vchk_lib's (   ) *)

Section FrV5A.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation TGT := (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation MINV := (MemInvA librep hp AI glob_shzA).
  #[local] Abbreviation PRES F SPE := (presFA AI F (winFA F SPE)).
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis GS_SHO : forall L RNG st LB m, AHEAPa L RNG st LB m -> u8ro psegs m (shadow_of AddrA.d_stdout) [Z_to_bv 8 0].
  Hypothesis FREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis RTMS : forall L RNG st LB m, AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.rt_real_memset m.
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  Hypothesis HSM : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 3.
  Hypothesis VSN : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.vsnprintf_run6a.
  Hypothesis FWR : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeFw6a.fwrite_run6a psa_so set_so_psa.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameFlagA.fake_flag_a AI.

  (** the serializer side (11-15 A_fr_V2A.v:298-315, ASpMach.arm_machA's fields, word for word) *)
  Variable exit_kitA : mem -> Prop.
  Hypothesis SER_DEF : ser_stmtA librep hp AI glob_shzA DslZlib.K_DEF (ASpMach.ser_def_streamfA zser_def).
  Hypothesis SER_INF : ser_stmtA librep hp AI glob_shzA DslZlib.K_INF (ASpMach.ser_inf_streamfA zser_inf).
  Hypothesis SER_RAW : ser_stmtA librep hp AI glob_shzA DslZlib.K_RAW ASpMach.ser_bytes_streamfA.
  Hypothesis SER_ZBUF : ser_stmtA librep hp AI glob_shzA DslZlib.K_ZBUF ASpMach.ser_bytes_streamfA.
  Hypothesis SER_NONE : ser_none_stmtA librep hp AI glob_shzA.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
      (h_kind e = DslZlib.K_DEF <-> exists z ds, h_p e = Some (DslZlib.ZO_def z ds))
      /\ (h_kind e = DslZlib.K_INF <-> exists z st, h_p e = Some (DslZlib.ZO_inf z st))
      /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
      /\ (h_kind e = DslZlib.K_RAW <-> exists bs, h_p e = Some (DslZlib.ZO_raw bs))
      /\ (h_kind e = DslZlib.K_ZBUF <-> exists bs, h_p e = Some (DslZlib.ZO_zbuf bs)).
  Hypothesis LR_NOWIN13 : forall m d ps LA LBL i z ds, librep m d ps LA LBL ->
      h_p (nthN i (d_h d) h_empty) = Some (DslZlib.ZO_def z ds) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslZlibD.dslp_win13 ds = false.

  Local Notation VPOST := (A_V_stmts.vpostA librep hp AI glob_shzA).
  Local Notation T_noteV := (T_noteA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC
                               ACI_AUXV ACI_FILE ACI_BUF GS_SHO FREL RTMS HSM0 HSM VSN FWR FFLAG).
  Local Notation KOKV := (fun ok : bool => if ok then DslPrimD.ret tt else OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.chk_fail).
  Local Notation vrd_factsV := (vrd_factsA librep hp AI glob_shzA).
  Local Notation closeFSV := (closeFS librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF).
  Local Notation closeFS424V := (closeFS424 librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF).
  Local Notation closeFS248V := (closeFS248 librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF).

  (** the serializer's model step (11-15 A_fr_V2A.v:320, word for word) *)
  Lemma z_serD_evalA : forall kind (o : DslZlib.zobj) (n : Z) (d : DS) st, ser_refusesA o = false ->
    exists stream,
      dtD_serialize TGT kind (Some o) n d st = Monad.mret (Some stream, d) st
      /\ ((exists bs, o = DslZlib.ZO_raw bs /\ ASpMach.ser_bytes_streamfA d o n = Some stream)
          \/ (exists bs, o = DslZlib.ZO_zbuf bs /\ ASpMach.ser_bytes_streamfA d o n = Some stream)
          \/ (exists z ds, o = DslZlib.ZO_def z ds /\ ASpMach.ser_def_streamfA zser_def d o n = Some stream)
          \/ (exists z ist, o = DslZlib.ZO_inf z ist /\ ASpMach.ser_inf_streamfA zser_inf d o n = Some stream)).
  Proof.
    intros kind o n d st RFS.
    destruct o as [bs|bs|z ds|z ist].
    - exists bs. split; [reflexivity|]. left. exists bs. split; reflexivity.
    - exists bs. split; [reflexivity|]. right; left. exists bs. split; reflexivity.
    - cbn [ser_refusesA] in RFS.
      exists (zser_def (d_t d) n z ds). split.
      + unfold zlib_targetDA, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslZlibD.zlib_targetD. cbn [dtD_serialize].
        cbv beta iota delta [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslZlibD.z_serD]. rewrite RFS. reflexivity.
      + right; right; left. exists z, ds. split; [reflexivity|].
        unfold ASpMach.ser_def_streamfA; try rewrite RFS; reflexivity.
    - exists (zser_inf (d_t d) n z ist). split; [reflexivity|]. right; right; right. exists z, ist. split; reflexivity.
  Qed.

  (** a FAIL line's way back: its return + 0x4d38 (the restore of s6, s8) into the fail tail, from a fragment's facts
      (11-15 obj_wayXA, over r2's restore) *)
  Lemma obj_wayXA : forall F K SPE (RNG' : footprint) (T : atrsA) (sv : svregs) (m'' : mem)
      (FR' : bvmap 5 word) (fc' : bv 32) (Q' : machine_state -> Prop)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x24 x28 x29 x30 x31 : word),
    spctx_okA F K SPE -> fpA F RNG' -> sprivXA F SPE T sv m'' ->
    (forall y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y28 y29 y30 y31 : word,
       Q' (MS (jregsA F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 (wz 1) y21 y28 y29 y30 y31)
              FR' (wz A_TR_VF) fc' None m'' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG' Q'
      (MS (oregsV (ac_s1 F) (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)
                  x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz 1) x21 x22 x24 x28 x29 x30 x31)
          FR' (wz A_TR_VOBX) fc' None m'' (seg_rom psegs)).
  Proof.
    intros F K SPE RNG' T sv m'' FR' fc' Q' x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x24 x28 x29 x30 x31
      SP FP' SPR' HQ.
    destruct (vframe_wordsA F SPE T sv m'' SPR') as (W456 & W520 & _).
    (* the footprint reaches s1 + 672 (actx_okA: ac_sp F - 32 <= al_top), which covers every frame word the walk reads *)
    destruct (frame_ctxA _ _ _ _ SP FP') as (S1L & S1H & RS672).
    pose proof (@ATOP_lo rc) as AL.
    apply (A_tr_VOBx RNG' Q' (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) m'' FR' fc'
             x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz 1) x21 x22 x24 x28 x29 x30 x31);
      [ clear - S1L AL; unfold ARM_STACK_A in *; lia | exact S1H | exact W456 | exact W520 | exact RS672 | ].
    apply ExecF.evtF_done.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_tr_J.lregs0j (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz 1) x21
              x28 x29 x30 x31)
      with (jregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz 1) x21 x28 x29 x30 x31).
    exact (HQ x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz 1) x21 x28 x29 x30 x31).
  Qed.

  (** obj_tailA: back from a stream-returning dsl_serialize (+ 0x4680, a0 = 0, S = the stream's (fnv64 acc, n, trunc)):
      want_n, h' (NOT stored back, r2), the stacked note, the compare (11-15 A_fr_V2A.v:343-512) *)
  Lemma obj_tailA : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m0 m9 : mem)
      (T : atrsA) (sv : svregs) (stream : list Z) (slot kind want b0 b1 b2 b3 : Z)
      (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d st m9 -> sprivXA F SPE T sv m9 ->
    slots_invA F K T -> frm0 fc -> PRES F SPE m0 m9 -> S_cellsNA m9 F stream ->
    rw_cells psegs m9 (ac_s1 F + 424) [C8 (wz b0)] -> rw_cells psegs m9 (ac_s1 F + 248) [C8 (wz want)] ->
    0 <= slot < 16 -> 0 <= kind < 256 -> 0 <= want < 2^64 -> 0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
    d_out_bytes d + 239 < 2^63 -> d_n_fail d + 1 < 2^63 ->
    let wn := b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 in
    let sr := ser_close Lz stream in
    let ok := ((Z.to_N wn =? sr_n sr)%N && (want =? sr_h sr))%bool in
    ImplA.implMDA RNG
      (bindD (bindD (DslPrimD.dsl_vnote psa_so set_so_psa Lz
                (DslBytes.s "expect obj slot="%string ++ udecZ slot ++ DslBytes.s " kind="%string ++ udecZ kind
                 ++ DslBytes.s " want="%string ++ udecZ wn ++ DslBytes.s "/"%string ++ hex16 want
                 ++ DslBytes.s " got="%string ++ udecN (sr_n sr) ++ DslBytes.s "/"%string ++ hex16 (sr_h sr)
                 ++ (if sr_trunc sr then DslBytes.s " trunc"%string else [])
                 ++ DslBytes.s " "%string ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.pass_fail ok ++ [10]))
             (fun _ => DslPrimD.ret ok)) KOKV d) st
      (VPOST F K SPE RNG T sv m0)
      (MS (oregsV (ac_s1 F) (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)
                  (wz A_TR_VOBS) x5 x6 x7 (wz 0) x11 x12 x13 x14 x15 x16 x17 (wz slot) (wz (256 * b3)) (wz 1) (wz kind)
                  (wz (256 * b1)) (wz b2) x28 x29 x30 x31)
          FR (wz A_TR_VOBS) fc None m9 (seg_rom psegs)).
  Proof.
    intros until fc. intros SP FP MI SPR SINV FRM PR09 SC9 SL424 SL248 SR KR WR B0 B1 B2 B3 OBR NFR. cbv zeta.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'.
    destruct (frame_ctxA _ _ _ _ SP FP) as (S1L & S1H & RS1).
    destruct (vframe_wordsA F SPE T sv m9 SPR) as (W456 & W520 & W528 & _ & _).
    assert (STK1 : stk psegs m9 (ac_lo F) (ac_s1 F)).
    { destruct STK as (K0 & K1 & K2). split; [exact K0|]. split; [clear - K1 ESP'; lia|]. intros a Ha. apply K2. clear - Ha ESP'. lia. }
    assert (RS2 : ExecF.rng RNG (ac_s1 F - 16) 16)
      by (eapply ExecF.rng_sub'; [exact FP1| clear - TOP ALS ALO AAB AB47 AL ESP'; unfold ARM_STACK_A in *; lia]).
    pose proof (ser_close_eqA stream) as (En & Eh & Etr). pose proof (ser_acc_lengthA stream) as [AL1 AL2].
    rewrite En, Eh, Etr.
    unfold S_cellsNA in SC9. cbv zeta in SC9.
    change (if zlength stream <=? 4194304 then 0 else 1) with (ser_trA stream) in SC9.
    pose proof (fnv64_rangeA (@firstn Z (Z.to_nat 4194304) stream)) as HR.
    set (acc := @firstn Z (Z.to_nat 4194304) stream) in *. clearbody acc.
    assert (TB : ser_trA stream = (if zlength stream <=? 4194304 then 0 else 1)) by reflexivity.
    set (bt := zlength stream <=? 4194304) in *. set (tr := ser_trA stream) in *. clearbody tr bt.
    assert (TR : tr = 0 \/ tr = 1) by (rewrite TB; destruct bt; lia).
    assert (NL : Z.of_N (lengthN acc) = zlength acc) by (rewrite lengthN_length; unfold zlength; lia).
    assert (ACR : 0 <= zlength acc) by (unfold zlength; lia).
    set (wn := b0 + 256 * b1 + 65536 * b2 + 16777216 * b3).
    assert (WNR : 0 <= wn < 2^32) by (unfold wn; clear - B0 B1 B2 B3; lia).
    set (hh := obj_closeA (fnv64 acc) tr).
    assert (HHR : 0 <= hh < 2^64) by (unfold hh, obj_closeA; apply Z.mod_pos_bound; clear; lia).
    apply A_zallocA.implMDA_prefix.
    pose proof (fun Q =>
      A_tr_VOB3 RNG Q (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) (ac_lo F)
        slot kind want b0 b1 b2 b3 (fnv64 acc) (zlength acc) tr 0 m9 FR fc
        (wz A_TR_VOBS) x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31
        ltac:(clear - SR; lia) KR WR B0 B1 B2 B3 HR ltac:(clear - AL1 ACR; lia) TR ltac:(clear; lia)
        ltac:(clear - ALS ALO AL ESP'; unfold ARM_STACK_A in *; lia) S1H
        SL424 W456 W520 W528 SL248 SC9 STK1 ltac:(clear - ALS ALO AL ESP'; unfold ARM_STACK_A in *; lia) MEMI
        RS1 RS2) as WALK.
    cbv zeta in WALK. fold wn hh in WALK.
    (* the close at the note: the two stacked words below the frame base (S is not written back on r2) *)
    assert (CLOSE : forall (m10 : mem),
              munch [(ac_s1 F - 16, ac_s1 F)] m9 m10 -> wmono psegs m9 m10 -> mem_inv psegs m10 ->
              MemInvAc librep hp AI glob_shzA F RNG d st m10 c /\ sprivXA F SPE T sv m10 /\ PRES F SPE m0 m10).
    { intros m10 MU WM MI10.
      assert (V10 : VAT psegs m10 (V_A F) c).
      { unfold VAT in *. eapply rw_cells_munchD; [exact V| exact MU|]. rewrite vcells_size. cbn [disjoint_from].
        clear - VF ALS ESP'. unfold VSIZE, ARM_STACK_A in *. lia. }
      assert (SC10 : rw_cells psegs m10 (S_A F) [C8 (wz (fnv64 acc)); C8 (wz (zlength acc)); C4 (wz tr)]).
      { eapply rw_cells_munchD; [exact SC9| exact MU|].
        cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. unfold S_A, A_S_OFF. clear; lia. }
      assert (CL : MemInvAc librep hp AI glob_shzA F RNG d st m10 c /\ sprivXA F SPE T sv m10 /\ PRES F SPE m9 m10).
      { eapply (closeFSV F K SPE RNG d d st m9 m10 T sv c c LA LBL errv
                  [(ac_s1 F - 16, ac_s1 F)] (ac_s1 F - 16)
                  (wz (fnv64 acc)) (wz (zlength acc)) (wz tr) SP MO SPR MU WM MI10);
          [ constructor; [right; left; cbn [fst snd]; clear; lia| constructor]
          | clear - ALS ESP'; unfold ARM_STACK_A in *; lia
          | clear; lia
          | exact SC10 | exact V10 | exact REL | exact WF | reflexivity.. ]. }
      destruct CL as (CL1 & CL2 & CL3).
      split; [exact CL1|]. split; [exact CL2|]. eapply presFA_trans; [exact PR09| exact CL3]. }
    apply WALK.
    - intros NZ. exfalso. apply NZ. reflexivity.
    - (* n = want_n: the line, pass / FAIL by h' *)
      intros m10 _ EN MU WM MI10 STW ST10. apply ExecF.evtF_done.
      destruct (CLOSE m10 MU WM MI10) as (MC10 & SPR10 & PR10).
      replace ((Z.to_N wn =? lengthN acc)%N) with true by (symmetry; apply N.eqb_eq; clear - EN NL; lia). cbn [andb].
      unfold oregsV.
      eapply ImplAKit.implMDA_mono.
      { eapply (T_noteV F K SPE RNG d st m10 T sv c
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_obj _
                  [PL.PA_u slot; PL.PA_u kind; PL.PA_lu wn; PL.PA_lu want; PL.PA_lu (Z.of_N (lengthN acc)); PL.PA_lu hh;
                   PL.PA_s (if negb bt then DslBytes.s " trunc"%string else []);
                   PL.PA_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.pass_fail (want =? hh))]
                  AddrA.d___str__26 (ac_s1 F - 16) A_TR_VOBE
                  [wz (if tr =? 0 then AddrA.d___str__28 else AddrA.d___str__27);
                   wz (if hh =? want then AddrA.d_dsl____str__7 else AddrA.d_dsl____str__8)]
                  (want =? hh));
          [ exact SP | exact FP | exact MC10 | exact SPR10 | exact SINV | exact FRM
          | clear - ESP'; unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A; lia
          | unfold zlength; cbn [Datatypes.length]; clear; lia
          | clear - A32 ESP'; Z.div_mod_to_equations; lia
          | apply stk2_bytesA; exact STW
          | vm_compute; reflexivity
          | cbn [A_nsiteS.args_staticA A_nsiteS.arg_staticA app];
            split; [split; [clear - SR; lia| rewrite unsigned_lit by (clear - SR; lia); apply Z.mod_small; clear - SR; lia]|];
            split; [split; [clear - KR; lia| rewrite unsigned_lit by (clear - KR; lia); apply Z.mod_small; clear - KR; lia]|];
            split; [split; [clear - WNR; lia| rewrite unsigned_lit by (clear - WNR; lia); reflexivity]|];
            split; [split; [clear - WR; lia| rewrite unsigned_lit by (clear - WR; lia); reflexivity]|];
            split; [split; [clear - NL AL1 ACR; lia| rewrite unsigned_lit by (clear - WNR; lia); clear - EN NL; lia]|];
            split; [split; [clear - HHR; lia| rewrite unsigned_lit by (clear - HHR; lia); reflexivity]|];
            split; [rewrite TB; apply sfx_staticV|];
            split; [rewrite (Z.eqb_sym hh want); apply pf_staticV| exact I]
          | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.pass_fail;
            apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_lines.line_expect_obj slot kind wn want (lengthN acc) hh
                     (if negb bt then DslBytes.s " trunc"%string else []) (want =? hh));
            [clear - SR; lia| clear - KR; lia| clear - WNR; lia| clear - WR; lia| clear - NL AL1; lia| clear - HHR; lia
            | destruct bt; cbv; discriminate]
          | apply fpc_objV
          | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.pass_fail; apply (obj_line_lenA slot kind wn want (lengthN acc) hh (negb bt) (want =? hh))
          | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.pass_fail; apply (obj_line_bytesA slot kind wn want (lengthN acc) hh (negb bt) (want =? hh))
          | exact OBR | exact NFR
          | apply ret_pc_even; clear; unfold A_TR_VOBE; lia
          | ].
        (* + 0x5854: add sp,16 ; bne s3,s2 (s2 = want_h, s3 = h') -> the fail tail ; j the join *)
        intros RNG' m'' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Q' FP' SPR' HQ.
        eapply (A_tr_VOBe RNG' Q' (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) want hh m'' FR' fc');
          [exact WR| exact HHR|].
        apply ExecF.evtF_done. rewrite (Z.eqb_sym hh want). destruct (want =? hh); apply HQ. }
      intros r st' RNG' ms' PO. eapply vpost_earlierA; [exact PR10| exact PO].
    - (* n <> want_n: the line, FAIL *)
      intros m10 _ NN MU WM MI10 STW ST10. apply ExecF.evtF_done.
      destruct (CLOSE m10 MU WM MI10) as (MC10 & SPR10 & PR10).
      replace ((Z.to_N wn =? lengthN acc)%N) with false by (symmetry; apply N.eqb_neq; clear - NN NL WNR; lia). cbn [andb].
      unfold oregsV.
      eapply ImplAKit.implMDA_mono.
      { eapply (T_noteV F K SPE RNG d st m10 T sv c
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_obj _
                  [PL.PA_u slot; PL.PA_u kind; PL.PA_lu wn; PL.PA_lu want; PL.PA_lu (Z.of_N (lengthN acc)); PL.PA_lu hh;
                   PL.PA_s (if negb bt then DslBytes.s " trunc"%string else []);
                   PL.PA_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.pass_fail false)]
                  AddrA.d___str__26 (ac_s1 F - 16) A_TR_VOBF
                  [wz (if tr =? 0 then AddrA.d___str__28 else AddrA.d___str__27); wz AddrA.d_dsl____str__8]
                  false);
          [ exact SP | exact FP | exact MC10 | exact SPR10 | exact SINV | exact FRM
          | clear - ESP'; unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A; lia
          | unfold zlength; cbn [Datatypes.length]; clear; lia
          | clear - A32 ESP'; Z.div_mod_to_equations; lia
          | apply stk2_bytesA; exact STW
          | vm_compute; reflexivity
          | cbn [A_nsiteS.args_staticA A_nsiteS.arg_staticA app];
            split; [split; [clear - SR; lia| rewrite unsigned_lit by (clear - SR; lia); apply Z.mod_small; clear - SR; lia]|];
            split; [split; [clear - KR; lia| rewrite unsigned_lit by (clear - KR; lia); apply Z.mod_small; clear - KR; lia]|];
            split; [split; [clear - WNR; lia| rewrite unsigned_lit by (clear - WNR; lia); reflexivity]|];
            split; [split; [clear - WR; lia| rewrite unsigned_lit by (clear - WR; lia); reflexivity]|];
            split; [split; [clear - NL AL1 ACR; lia| rewrite unsigned_lit by (clear - AL1 ACR; lia); clear - NL; lia]|];
            split; [split; [clear - HHR; lia| rewrite unsigned_lit by (clear - HHR; lia); reflexivity]|];
            split; [rewrite TB; apply sfx_staticV|];
            split; [exact (pf_staticV false)| exact I]
          | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.pass_fail;
            apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_lines.line_expect_obj slot kind wn want (lengthN acc) hh
                     (if negb bt then DslBytes.s " trunc"%string else []) false);
            [clear - SR; lia| clear - KR; lia| clear - WNR; lia| clear - WR; lia| clear - NL AL1; lia| clear - HHR; lia
            | destruct bt; cbv; discriminate]
          | apply fpc_objV
          | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.pass_fail; apply (obj_line_lenA slot kind wn want (lengthN acc) hh (negb bt) false)
          | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.pass_fail; apply (obj_line_bytesA slot kind wn want (lengthN acc) hh (negb bt) false)
          | exact OBR | exact NFR
          | apply ret_pc_even; clear; unfold A_TR_VOBF; lia
          | ].
        (* + 0x5814: add sp,16 ; j the fail tail *)
        intros RNG' m'' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Q' FP' SPR' HQ.
        eapply (A_tr_VOBf RNG' Q' (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) m'' FR' fc').
        apply ExecF.evtF_done. apply HQ. }
      intros r st' RNG' ms' PO. eapply vpost_earlierA; [exact PR10| exact PO].
  Qed.

  (** a FAIL line at the frame base s1 (range, dead: ra + 0x4d38; unsupported: + 0x46a0; kind: + 0x56fc), then the restore *)
  Lemma note_failA : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (T : atrsA) (sv : svregs) (c : vmc) (fmt line : list Z) (args : list PL.parg) (A rt : Z)
      (x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x24 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MemInvAc librep hp AI glob_shzA F RNG d st m c -> sprivXA F SPE T sv m ->
    slots_invA F K T -> frm0 fc ->
    (rt = A_TR_VOBX \/ rt = A_TR_VOBU \/ rt = A_TR_VOBJ) ->
    A_nsiteS.fmt_staticA A fmt = true -> A_nsiteS.args_staticA [x12; x13; x14; x15; x16; x17] args ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_lines.renders fmt args line ->
    PL.fp_calls (length fmt) fmt args = [] ->
    1 <= zlength line <= 239 -> Forall (fun ch => 0 <= ch < 256) line ->
    d_out_bytes d + 239 < 2^63 -> d_n_fail d + 1 < 2^63 ->
    ImplA.implMDA RNG
      (bindD (bindD (DslPrimD.dsl_vnote psa_so set_so_psa Lz line) (fun _ => DslPrimD.ret false)) KOKV d) st
      (VPOST F K SPE RNG T sv m)
      (MS (oregsV (ac_s1 F) (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) (wz rt) x5 x6 x7 (wz (V_A F)) (wz A)
                  x12 x13 x14 x15 x16 x17 x18 x19 (wz 1) x21 x22 x24 x28 x29 x30 x31)
          FR (wz AddrA.f_dsl_vnote) fc None m (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m T sv c fmt line args A rt x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x24 x28 x29 x30 x31
      FR fc SP FP MC SPR SINV FRM ER FMTS ARGS REN FPC LL BY OBR NF.
    pose proof SP as (AOK & FK5 & ESP & ES1 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'.
    unfold oregsV.
    eapply (T_noteV F K SPE RNG d st m T sv c fmt line args A (ac_s1 F) rt [] false
              x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x19 (wz 1) x21 x22 (wz (shadow_of (ac_fr F))) x24 (wz (V_A F + 576))
              (wz (V_A F)) (wz (V_A F + 192)) x28 x29 x30 x31 FR fc);
      [ exact SP | exact FP | exact MC | exact SPR | exact SINV | exact FRM
      | clear - ESP'; unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A; lia
      | unfold zlength; cbn [length]; lia
      | clear - A32 ESP'; Z.div_mod_to_equations; lia
      | cbn [u64s]; split; [clear - ALS ALO ESP'; pose proof (@ATOP_lo rc); unfold ARM_STACK_A in *; lia|];
        split; [cbn [length Z.of_nat]; clear - AAB AB47 ESP'; lia|]; intros i Hi; cbn in Hi; clear - Hi; lia
      | exact FMTS | rewrite app_nil_r; exact ARGS | exact REN | exact FPC | exact LL | exact BY | exact OBR | exact NF
      | clear - ER; destruct ER as [-> | [-> | ->]]; apply ret_pc_even; unfold A_TR_VOBX, A_TR_VOBU, A_TR_VOBJ; lia
      | ].
    intros RNG' m' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Q' FP' SPR' HQ.
    change (mkR (wz rt) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz SPE) (wz (ac_s1 F)) a0 a1 a2 a3 a4 a5 a6 a7
                x18 x19 (wz 1) x21 x22 (wz (shadow_of (ac_fr F))) x24 (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192))
                t3 t4 t5 t6)
      with (oregsV (ac_s1 F) (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) (wz rt) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
              x18 x19 (wz 1) x21 x22 x24 t3 t4 t5 t6).
    (* obj_wayXA's HQ also binds s4's word, which T_noteA's fixes at 1 *)
    assert (HQ' : forall y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y28 y29 y30 y31 : word,
               Q' (MS (jregsA F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 (wz 1) y21 y28 y29 y30 y31)
                      FR' (wz A_TR_VF) fc' None m' (seg_rom psegs)))
      by (intros y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 _ y21 y28 y29 y30 y31;
          exact (HQ y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y28 y29 y30 y31)).
    destruct ER as [-> | ER].
    - exact (obj_wayXA F K SPE RNG' T sv m' FR' fc' Q' (wz A_TR_VOBX) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x21 x22 x24
               t3 t4 t5 t6 SP FP' SPR' HQ').
    - apply (A_tr_VOBj RNG' Q' (ac_s1 F) (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) rt m' FR' fc'
               (wz rt) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 (wz 1) x21 x22 x24 t3 t4 t5 t6 ER).
      exact (obj_wayXA F K SPE RNG' T sv m' FR' fc' Q' (wz rt) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x21 x22 x24
               t3 t4 t5 t6 SP FP' SPR' HQ').
  Qed.

  (** dsl_serialize's default case (a0 = 1, S as it was set): the unsupported line, ra + 0x46a0 *)
  Lemma obj_unsuppA : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m9 : mem)
      (T : atrsA) (sv : svregs) (slot kind want b0 b1 b2 b3 : Z)
      (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d st m9 -> sprivXA F SPE T sv m9 ->
    slots_invA F K T -> frm0 fc -> S_cells0A m9 F ->
    rw_cells psegs m9 (ac_s1 F + 424) [C8 (wz b0)] -> rw_cells psegs m9 (ac_s1 F + 248) [C8 (wz want)] ->
    0 <= slot < 16 -> 0 <= kind < 256 -> 0 <= want < 2^64 -> 0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
    d_out_bytes d + 239 < 2^63 -> d_n_fail d + 1 < 2^63 ->
    ImplA.implMDA RNG
      (bindD (bindD (DslPrimD.dsl_vnote psa_so set_so_psa Lz
                (DslBytes.s "expect obj slot="%string ++ udecZ slot ++ DslBytes.s " kind="%string ++ udecZ kind
                 ++ DslBytes.s " unsupported FAIL"%string ++ [10]))
             (fun _ => DslPrimD.ret false)) KOKV d) st
      (VPOST F K SPE RNG T sv m9)
      (MS (oregsV (ac_s1 F) (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)
                  (wz A_TR_VOBS) x5 x6 x7 (wz 1) x11 x12 x13 x14 x15 x16 x17 (wz slot) (wz (256 * b3)) (wz 1) (wz kind)
                  (wz (256 * b1)) (wz b2) x28 x29 x30 x31)
          FR (wz A_TR_VOBS) fc None m9 (seg_rom psegs)).
  Proof.
    intros until fc. intros SP FP MI SPR SINV FRM SC9 SL424 SL248 SR KR WR B0 B1 B2 B3 OBR NFR.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    assert (MC9 : MemInvAc librep hp AI glob_shzA F RNG d st m9 c)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d st m9 c)); exists LA, LBL, errv; exact MO).
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'.
    destruct (frame_ctxA _ _ _ _ SP FP) as (S1L & S1H & RS1).
    destruct (vframe_wordsA F SPE T sv m9 SPR) as (W456 & W520 & W528 & _ & _).
    assert (STK1 : stk psegs m9 (ac_lo F) (ac_s1 F)).
    { destruct STK as (K0 & K1 & K2). split; [exact K0|]. split; [clear - K1 ESP'; lia|]. intros a Ha. apply K2. clear - Ha ESP'. lia. }
    assert (RS2 : ExecF.rng RNG (ac_s1 F - 16) 16)
      by (eapply ExecF.rng_sub'; [exact FP1| clear - TOP ALS ALO AAB AB47 AL ESP'; unfold ARM_STACK_A in *; lia]).
    unfold S_cells0A, S_A, A_S_OFF in SC9.
    apply A_zallocA.implMDA_prefix.
    pose proof (fun Q =>
      A_tr_VOB3 RNG Q (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) (ac_lo F)
        slot kind want b0 b1 b2 b3 fnv_basis 0 0 1 m9 FR fc
        (wz A_TR_VOBS) x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31
        ltac:(clear - SR; lia) KR WR B0 B1 B2 B3 ltac:(unfold fnv_basis; clear; lia) ltac:(clear; lia)
        ltac:(left; reflexivity) ltac:(clear; lia)
        ltac:(clear - ALS ALO AL ESP'; unfold ARM_STACK_A in *; lia) S1H
        SL424 W456 W520 W528 SL248 SC9 STK1 ltac:(clear - ALS ALO AL ESP'; unfold ARM_STACK_A in *; lia) MEMI
        RS1 RS2) as WALK.
    cbv zeta in WALK. apply WALK.
    - intros _. apply ExecF.evtF_done.
      pose proof (udecZ_lenU0 slot) as LN0. pose proof (udecZ_lenU0 kind) as LN1.
      eapply (note_failA F K SPE RNG d st m9 T sv c
                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_obj_unsupported _
                [PL.PA_u slot; PL.PA_u kind] AddrA.d___str__25 A_TR_VOBU);
        [ exact SP | exact FP | exact MC9 | exact SPR | exact SINV | exact FRM | right; left; reflexivity
        | vm_compute; reflexivity
        | cbn [A_nsiteS.args_staticA A_nsiteS.arg_staticA];
          split; [split; [clear - SR; lia| rewrite unsigned_lit by (clear - SR; lia); apply Z.mod_small; clear - SR; lia]|];
          split; [split; [clear - KR; lia| rewrite unsigned_lit by (clear - KR; lia); apply Z.mod_small; clear - KR; lia]| exact I]
        | apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_lines.line_expect_obj_unsupported slot kind);
          [clear - SR; lia| clear - KR; lia]
        | apply fpc_obj_unsuppV
        | unfold zlength; rewrite !length_app; cbn [Datatypes.length DslBytes.s String.length Ascii.N_of_ascii];
          clear - LN0 LN1; lia
        | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
        | exact OBR | exact NFR ].
    - intros m' E. discriminate E.
    - intros m' E. discriminate E.
  Qed.

  (** frame words below sp outside S, across dsl_serialize (ser_postA's ser_frameA) *)
  Lemma rw_cells_serfA : forall F m m' A cs, ser_frameA F m m' -> rw_cells psegs m A cs ->
    ac_s1 F <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F ->
    (A + Z.of_nat (cells_size cs) <= ac_s1 F + A_S_OFF \/ ac_s1 F + A_S_OFF + 20 <= A) -> rw_cells psegs m' A cs.
  Proof.
    intros F m m' A cs SF H L1 L2 L3. eapply A_hsiteA.rw_cells_agreeA; [exact H|].
    intros a Ha. apply (proj1 (SF a ltac:(lia) ltac:(lia))).
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** the row: A_V_stmts.V_check_stmtA 6 (11-15 C_objA): the short line | the six inline bytes and dsl_vop_u64, then
      slot >= 16 -> the range line; a dead slot -> the dead line; the kind differs -> the kind line; else S := (basis,
      0, 0), want_h to 248(s1) and dsl_serialize: no payload -> the unsupported line, else obj_tailA. A refused K_DEF
      stream cannot occur (LR_NOWIN13) *)
  (* ------------------------------------------------------------------ *)
  Theorem A_V5_SUB5_obj_proof :
    A_V_stmts.V_check_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 6.
  Proof.
    unfold A_V_stmts.V_check_stmtA.
    intros F K SPE RNG d st m T sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV DC DI ROOM FRM XK PC1 SUB E11 E13 E14 E15.
    subst x11 x13 x14 x15.
    destruct ROOM as (RM1 & RM2 & RM3).
    pose proof SPR as SPR0.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    assert (MC : MemInvAc librep hp AI glob_shzA F RNG d st m c)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d st m c)); exists LA, LBL, errv; exact MO).
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'.
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog _ WF) as FBP.
    assert (PLP : 0 < zlength (d_prog d)) by (clear - CUR PC1; unfold Prelim.zlength in *; lia).
    pose proof (vrd_factsV F K SPE RNG d st m c SP FP MC PLP)
      as (_ & PRE & PB & SHB0 & SZV & SZP & RVA & RPA & _ & PL0 & PLO & RPG & RPS & SZP0).
    pose proof PRE as (_ & V8 & VP0 & VB & PLEN & PCFE & FEPL & PP & SEP).
    destruct (frame_ctxA _ _ _ _ SP FP) as (S1L & S1H & RS1).
    destruct (vframe_wordsA F SPE T sv m SPR0) as (W456 & W520 & W528 & W536 & (w424 & SL424) & (w248 & SL248) & (hv & sn & sw & SC0)).
    unfold ARM_STACK_A in ALS.
    (* the model: vop_checkD's obj branch *)
    unfold vop_checkD, fr_avail. apply implMDA_bind_assocV. apply implMDA_pure_bindV. cbv beta zeta. cbn [fst snd].
    unfold DSL_VOP_DIGEST, DSL_VOP_COUNT, DSL_VOP_LAST, DSL_VOP_LIVE, DSL_VOP_SLOT, DSL_VOP_OBJ. cbn [Z.eqb Pos.eqb]. cbv iota.
    change (A_V_stmts.A_V_ENTRY 6) with A_TR_VOB0.
    change (lregsA F SPE x1 x5 x6 x7 x10 (wz (ac_pay F)) x12 (wz (d_fe d)) (wz (d_pc d - 1)) (wz (d_pc d)) x16 x17 x18 x19 x20
              x28 x29 x30 x31)
      with (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_tr_J.lregs0 (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)
              x1 x5 x6 x7 x10 (wz (ac_pay F)) x12 (wz (d_fe d))
              (wz (d_pc d - 1)) (wz (d_pc d)) x16 x17 x18 x19 x20 x28 x29 x30 x31).
    replace (wz (ac_pay F)) with (wz (mv_prog c)) by (rewrite E1; reflexivity).
    pose proof (fun Q =>
      A_tr_VOB1 RNG Q (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) c (to_bytes (d_prog d)) m FR fc (wz w424)
        x1 x5 x6 x7 x10 x12 x16 x17 x18 x19 x20 x28 x29 x30 x31
        VIM ltac:(clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE in *; lia) V WFC MEMI PB PLEN PCFE FEPL
        ltac:(clear - PP; lia) ltac:(clear - PLO ALS AAB AB47; lia) SEP SZP0 RVA
        ltac:(clear - ALO ALS AL ESP'; unfold HIGHMEM_LO in *; lia) S1H
        ltac:(clear - ALO ALS AL ESP' S1H; unfold amem_rng, HIGHMEM_LO in *; lia)
        ltac:(left; clear - VF ALS ESP'; unfold VSIZE in *; lia)
        ltac:(left; clear - PLO ALS ESP'; lia)
        W456 SL424 FP6 RPG RPS RS1) as WALK1.
    cbv zeta in WALK1. rewrite E3, E5 in WALK1.
    destruct (Z.le_gt_cases (d_fe d - d_pc d) 13) as [LE13|GT13].
    - (* short: the "expect obj short FAIL" line, ra + 0x2abc (j the fail tail) *)
      replace ((14 <=? Z.to_N (d_fe d - d_pc d))%N) with false by (symmetry; apply N.leb_gt; clear - LE13 CUR; lia).
      cbn [negb]. cbv iota.
      apply A_zallocA.implMDA_prefix. apply WALK1; [| intros m' y11 y12 y13 y14 y15 GT; exfalso; clear - GT LE13; lia].
      intros y12 _. apply ExecF.evtF_done. cbv beta.
      eapply (T_noteV F K SPE RNG d st m T sv c
                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_obj_short _ [] AddrA.d___str__21
                (ac_s1 F) A_TR_VOS [] false);
        [ exact SP | exact FP | exact MC | exact SPR0 | exact SINV | exact FRM
        | clear - ESP'; unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A; lia
        | unfold zlength; cbn [length]; lia
        | clear - A32 ESP'; Z.div_mod_to_equations; lia
        | cbn [u64s]; split; [clear - ALS ALO ESP'; pose proof (@ATOP_lo rc); lia|];
          split; [cbn [length Z.of_nat]; clear - AAB AB47 ESP'; lia|]; intros i Hi; cbn in Hi; clear - Hi; lia
        | vm_compute; reflexivity
        | exact I
        | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_lines.line_expect_obj_short
        | apply fpc_obj_shortV
        | unfold zlength; rewrite ?length_app; cbn [Datatypes.length DslBytes.s String.length Ascii.N_of_ascii]; lia
        | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
        | clear - RM2; lia | clear - RM1; lia
        | apply ret_pc_even; clear; unfold A_TR_VOS; lia
        | ].
      (* + 0x2abc: j the fail tail *)
      intros RNG' m' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Q' FP' SPR' HQ.
      apply A_tr_VOS. apply ExecF.evtF_done.
      exact (HQ (wz A_TR_VOS) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 (wz 1) t3 t4 t5 t6).
    - (* the reads: slot, kind, want_n inline (V.pc stored after each), want_h by dsl_vop_u64 *)
      replace ((14 <=? Z.to_N (d_fe d - d_pc d))%N) with true by (symmetry; apply N.leb_le; clear - GT13 CUR; lia).
      cbn [negb]. cbv iota.
      (* pointwise dsl_*_eval (the dsl_u32/u64_pure equalities use functional_extensionality) *)
      apply implMDA_bind_assocV.
      eapply (implMDA_bind_evalA RNG _ _ d (znth (d_prog d) (d_pc d)) (sd_pc d (d_pc d + 1)) st);
        [rewrite KM.dsl_u8_eval, (KM.u8f_in d) by (clear - GT13 CUR; lia); reflexivity|]. cbv beta.
      apply implMDA_bind_assocV.
      eapply (implMDA_bind_evalA RNG _ _ (sd_pc d (d_pc d + 1)) (znth (d_prog d) (d_pc d + 1)) (sd_pc d (d_pc d + 2)) st);
        [rewrite KM.dsl_u8_eval, (u8f_at_pcV d (d_pc d + 1)) by (clear - GT13; lia);
         replace (d_pc d + 1 + 1) with (d_pc d + 2) by lia; reflexivity|]. cbv beta.
      apply implMDA_bind_assocV.
      eapply (implMDA_bind_evalA RNG _ _ (sd_pc d (d_pc d + 2)) _ (sd_pc d (d_pc d + 6)) st);
        [rewrite KM.dsl_u32_eval, (u32f_at_pcV d (d_pc d + 2) FBP ltac:(clear - CUR; lia) ltac:(clear - GT13; lia));
         replace (d_pc d + 2 + 4) with (d_pc d + 6) by lia; reflexivity|]. cbv beta.
      replace (d_pc d + 2 + 3) with (d_pc d + 5) by lia.
      replace (d_pc d + 2 + 2) with (d_pc d + 4) by lia. replace (d_pc d + 2 + 1) with (d_pc d + 3) by lia.
      apply implMDA_bind_assocV.
      destruct (KM.u64f (sd_pc d (d_pc d + 6))) as [want d14] eqn:E64.
      eapply (implMDA_bind_evalA RNG _ _ (sd_pc d (d_pc d + 6)) want d14 st);
        [rewrite KM.dsl_u64_eval, E64; reflexivity|]. cbv beta.
      set (P := to_bytes (d_prog d)) in *.
      assert (SUBE : zbyte_at P (d_pc d) = znth (d_prog d) (d_pc d)) by (apply zbyte_at_to_bytesA; [exact FBP| clear - CUR; lia]).
      assert (SUBK : zbyte_at P (d_pc d + 1) = znth (d_prog d) (d_pc d + 1))
        by (apply zbyte_at_to_bytesA; [exact FBP| clear - CUR; lia]).
      rewrite <- SUBE, <- SUBK.
      set (slot := zbyte_at P (d_pc d)) in *. set (kind := zbyte_at P (d_pc d + 1)) in *.
      set (b0 := zbyte_at P (d_pc d + 2)) in *. set (b1 := zbyte_at P (d_pc d + 3)) in *.
      set (b2 := zbyte_at P (d_pc d + 4)) in *. set (b3 := zbyte_at P (d_pc d + 5)) in *.
      pose proof (zbyte_at_range P (d_pc d)) as SRg. pose proof (zbyte_at_range P (d_pc d + 1)) as KRg.
      pose proof (zbyte_at_range P (d_pc d + 2)) as B0R. pose proof (zbyte_at_range P (d_pc d + 3)) as B1R.
      pose proof (zbyte_at_range P (d_pc d + 4)) as B2R. pose proof (zbyte_at_range P (d_pc d + 5)) as B3R.
      apply A_zallocA.implMDA_prefix. apply WALK1; [intros y12 LE; exfalso; clear - LE GT13; lia|].
      intros m1 y11 y12 y13 y14 y15 _ V1 SL424' MU1 WM1 MI1.
      (* the close after the inline reads: V.pc and the scratch word 424 (b0) *)
      assert (REL6 : vm_rel hp (ac_pay F) (ac_cfg F) (sd_pc d (d_pc d + 6)) (set_pc c (d_pc d + 6)))
        by (clear - REL; vm_rel_fromA REL).
      assert (WF6 : vm_wf (sd_pc d (d_pc d + 6))) by (clear - WF GT13 CUR; destruct WF; constructor; dvcbnA; try assumption; lia).
      assert (SC1 : rw_cells psegs m1 (S_A F) [C8 hv; C8 sn; C4 sw]).
      { eapply rw_cells_munchD; [exact SC0| exact MU1|]. cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
        unfold S_A, A_S_OFF. clear - VF ALS ESP'. unfold V_A, A_V_OFF in *. lia. }
      assert (CL1 : MemInvAc librep hp AI glob_shzA F RNG (sd_pc d (d_pc d + 6)) st m1 (set_pc c (d_pc d + 6))
                    /\ sprivXA F SPE T sv m1 /\ PRES F SPE m m1).
      { eapply (closeFS424V F K SPE RNG d (sd_pc d (d_pc d + 6)) st m m1 T sv c (set_pc c (d_pc d + 6)) LA LBL errv
                  [(V_A F + 16, V_A F + 24); (ac_s1 F + 424, ac_s1 F + 432)] (ac_s1 F) hv sn sw b0 SP MO SPR0 MU1 WM1 MI1);
          [ constructor; [left; cbn [fst snd]; unfold A_V_SIZE; lia| constructor; [right; right; right; cbn [fst snd]; lia| constructor]]
          | clear - ALO ALS ESP'; lia | lia | exact SC1 | exact SL424' | exact V1 | exact REL6 | exact WF6 | reflexivity.. ]. }
      destruct CL1 as (MC6 & SPR6 & PR6).
      pose proof (proj1 (MemInvAc_iff librep hp AI glob_shzA F RNG _ st m1 _) MC6) as (LA6 & LBL6 & errv6 & MO6).
      pose proof MO6 as (V6 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI6 & STK6 & _).
      assert (PLP6 : 0 < zlength (d_prog (sd_pc d (d_pc d + 6)))) by exact PLP.
      pose proof (vrd_factsV F K SPE RNG _ st m1 _ SP FP MC6 PLP6)
        as (_ & PRE6 & PB6 & SHB6 & SZV6 & SZP6 & RVA6 & RPA6 & _ & PL06 & PLO6 & RPG6 & RPS6 & _).
      assert (STK61 : stk psegs m1 (ac_lo F) (ac_s1 F)).
      { destruct STK6 as (K0 & K1 & K2). split; [exact K0|]. split; [clear - K1 ESP'; lia|]. intros a Ha. apply K2. clear - Ha ESP'. lia. }
      (* dsl_vop_u64 (want_h), ra + 0x45d4 *)
      eapply ExecF.evtF_cut.
      { eapply (VU.A_vop_u64F_spec RNG (ac_s1 F) (V_A F) (set_pc c (d_pc d + 6)) P (ac_lo F) m1 FR fc);
          [ exact V1 | exact PB6 | exact MEMI6 | exact PRE6 | exact STK61
          | clear - ALS ESP'; lia | clear - ALO; lia
          | right; clear - VF ALS ESP'; unfold VSIZE, V_A, A_V_OFF in *; lia
          | exact PLO6 | exact PL06 | exact SHB6 | exact SZV6 | exact SZP6 | exact RVA6 | exact RPA6 | exact VIM
          | eapply ExecF.rng_sub'; [exact FP1| clear - TOP ALS ALO ESP'; lia]
          | exact FP3 | exact FP6 | exact FP7 | exact RPG6 | exact RPS6 ]. }
      intros ms2 (z11 & z12 & z13 & z14 & z15 & z16 & z17 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & SHB2 & SZV2 & SZP2).
      replace (ret_pc (wz A_TR_VOBR)) with (wz A_TR_VOBR) by (symmetry; apply ret_pc_even; clear; unfold A_TR_VOBR; lia).
      pose proof (u64_simA hp (ac_pay F) (ac_cfg F) _ _ REL6 WF6) as (VAL & REL14 & WF14 & ESH14 & WRR).
      rewrite E64 in VAL, REL14, WF14, ESH14, WRR. cbn [fst snd] in VAL, REL14, WF14, ESH14, WRR.
      rewrite <- VAL.
      (* the close after dsl_vop_u64: V.pc and its frame below s1 *)
      assert (SC2 : rw_cells psegs m2 (S_A F) [C8 hv; C8 sn; C4 sw]).
      { eapply rw_cells_munchD; [exact SC1| exact MU2|]. cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
        unfold S_A, A_S_OFF. clear - VF ALS ESP'. unfold V_A, A_V_OFF in *. lia. }
      assert (CL2 : MemInvAc librep hp AI glob_shzA F RNG d14 st m2 (VU.vu4 (set_pc c (d_pc d + 6)) P)
                    /\ sprivXA F SPE T sv m2 /\ PRES F SPE m1 m2).
      { eapply (closeFSV F K SPE RNG (sd_pc d (d_pc d + 6)) d14 st m1 m2 T sv (set_pc c (d_pc d + 6))
                  (VU.vu4 (set_pc c (d_pc d + 6)) P) LA6 LBL6 errv6
                  [(V_A F + 16, V_A F + 24); (ac_s1 F - 48, ac_s1 F)] (ac_s1 F - 48) hv sn sw SP MO6 SPR6 MU2 WM2 MI2);
          [ constructor; [left; cbn [fst snd]; unfold A_V_SIZE; lia| constructor; [right; left; cbn [fst snd]; lia| constructor]]
          | clear - ALO ALS ESP'; lia | lia | exact SC2 | exact V2 | exact REL14 | exact WF14
          | reflexivity | reflexivity | first [reflexivity| rewrite ESH14; reflexivity].. ]. }
      destruct CL2 as (MC14 & SPR14 & PR14).
      (* the D-state after the reads: d with a new pc *)
      assert (D14 : d14 = sd_pc d (d_pc d14)) by (rewrite ESH14 at 1; rewrite KM.sd_pc_sd_pc; reflexivity).
      assert (DI14 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.ArmSpecA.dinv d14).
      { rewrite D14. destruct DI as [Wd Ld Ad H0d HBd HIDd].
        constructor; [rewrite <- D14; exact WF14| ..]; cbn [d_live d_arena d_h d_blocks d_alloc_n sd_pc]; assumption. }
      assert (OB14 : d_out_bytes d14 + 239 < 2^63) by (rewrite D14; cbn [d_out_bytes sd_pc]; clear - RM2; lia).
      assert (NF14 : d_n_fail d14 + 1 < 2^63) by (rewrite D14; cbn [d_n_fail sd_pc]; clear - RM1; lia).
      assert (EH14 : d_h d14 = d_h d) by (rewrite D14; reflexivity).
      assert (PR014 : PRES F SPE m m2) by (eapply presFA_trans; [exact PR6| exact PR14]).
      assert (PLP14 : 0 < zlength (d_prog d14)) by (rewrite D14; exact PLP).
      pose proof (proj1 (MemInvAc_iff librep hp AI glob_shzA F RNG _ st m2 _) MC14) as (LA14 & LBL14 & errv14 & MO14).
      pose proof MO14 as (V14 & REL14' & WF14' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI14 & STK14 & _ & _
                          & _ & _ & SHZV14 & _).
      pose proof REL14' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                            & HS14 & _).
      pose proof (vrd_factsV F K SPE RNG _ st m2 _ SP FP MC14 PLP14)
        as (WFC14 & PRE14 & _ & _ & SZV14 & _ & RVA14 & _).
      pose proof PRE14 as (_ & V814 & _).
      destruct (vframe_wordsA F SPE T sv m2 SPR14) as (W456b & W520b & W528b & W536b & (w424b & SL424b) & (w248b & SL248b) & (u0 & u1 & u2 & SC14)).
      assert (SL424c : rw_cells psegs m2 (ac_s1 F + 424) [C8 (wz b0)]).
      { eapply rw_cells_munchD; [exact SL424'| exact MU2|]. cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
        clear - VF ALS ESP'. unfold V_A, A_V_OFF in *. lia. }
      lazymatch goal with |- context [Z.of_N (DSL_HANDLES ?L)] =>
        replace (Z.of_N (DSL_HANDLES L)) with 16 by reflexivity end.
      unfold S_A, A_S_OFF in SC14.
      apply (A_tr_VOB2 RNG _ (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) slot kind want (VU.vu4 (set_pc c (d_pc d + 6)) P) m2 FR fc
               u0 u1 u2 (wz w248b) (wz A_TR_VOBR) x5 x6 x7 z11 z12 z13 z14 z15 z16 z17 (wz (256 * b3)) (wz 1) (wz (256 * b1))
               (wz b2) x28 x29 x30 x31);
        [ exact VIM | clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE in *; lia | exact V814
        | clear - SRg; lia | clear - KRg; lia | exact WRR | exact V14 | exact WFC14 | exact MEMI14 | exact SZV14 | exact RVA14
        | left; clear - VF ALS ESP'; unfold VSIZE in *; lia
        | clear - ALO ALS AL ESP'; unfold HIGHMEM_LO in *; lia | exact S1H
        | clear - ALO ALS AL ESP' S1H; unfold amem_rng, HIGHMEM_LO in *; lia
        | exact W536b | exact W456b | exact SC14 | exact SL248b | exact FP6 | exact FP7 | exact RS1 | | | | ].
      + (* slot out of range: the range line *)
        intros GE16. apply ExecF.evtF_done.
        replace (16 <=? slot) with true by (symmetry; apply Z.leb_le; exact GE16). cbv iota.
        eapply ImplAKit.implMDA_mono; [| intros r st' RNG' ms' PO; eapply vpost_earlierA; [exact PR014| exact PO]].
        pose proof (udecZ_lenU0 slot) as LN0.
        eapply (note_failA F K SPE RNG d14 st m2 T sv _
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_obj_range _ [PL.PA_u slot]
                  AddrA.d___str__22 A_TR_VOBX);
          [ exact SP | exact FP | exact MC14 | exact SPR14 | exact SINV | exact FRM | left; reflexivity
          | vm_compute; reflexivity
          | cbn [A_nsiteS.args_staticA A_nsiteS.arg_staticA]; rewrite unsigned_lit by (clear - SRg; lia);
            split; [split; [clear - SRg; lia| apply Z.mod_small; clear - SRg; lia]| exact I]
          | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_lines.line_expect_obj_range; clear - SRg; lia
          | apply fpc_obj_rangeV
          | unfold zlength; rewrite !length_app; cbn [Datatypes.length DslBytes.s String.length Ascii.N_of_ascii];
            clear - LN0; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | exact OB14 | exact NF14 ].
      + (* a dead slot *)
        intros p n q14 LT16 NTH. apply ExecF.evtF_done.
        replace (16 <=? slot) with false by (symmetry; apply Z.leb_gt; exact LT16). cbv iota.
        apply implMDA_bind_assocV. unfold handle_at. apply implMDA_pure_bindV. cbv beta zeta. cbn [fst snd].
        pose proof (A_hsiteA.hs_rel_nth_errorA hp _ _ _ _ _ _ HS14 NTH) as (EK & _).
        rewrite <- (A_hsiteA.Z_nat_NA slot) in EK by (clear - SRg; lia). rewrite <- nthN_nth in EK.
        rewrite <- EK. cbn [Z.eqb]. cbv iota.
        eapply ImplAKit.implMDA_mono; [| intros r st' RNG' ms' PO; eapply vpost_earlierA; [exact PR014| exact PO]].
        pose proof (udecZ_lenU0 slot) as LN0.
        eapply (note_failA F K SPE RNG d14 st m2 T sv _
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_obj_dead _ [PL.PA_u slot]
                  AddrA.d___str__23 A_TR_VOBX);
          [ exact SP | exact FP | exact MC14 | exact SPR14 | exact SINV | exact FRM | left; reflexivity
          | vm_compute; reflexivity
          | cbn [A_nsiteS.args_staticA A_nsiteS.arg_staticA]; rewrite unsigned_lit by (clear - SRg; lia);
            split; [split; [clear - SRg; lia| apply Z.mod_small; clear - SRg; lia]| exact I]
          | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_lines.line_expect_obj_dead; clear - SRg; lia
          | apply fpc_obj_deadV
          | unfold zlength; rewrite !length_app; cbn [Datatypes.length DslBytes.s String.length Ascii.N_of_ascii];
            clear - LN0; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | exact OB14 | exact NF14 ].
      + (* the kind differs: the kind line *)
        intros kd p n LT16 NTH KD0 NK. apply ExecF.evtF_done.
        replace (16 <=? slot) with false by (symmetry; apply Z.leb_gt; exact LT16). cbv iota.
        apply implMDA_bind_assocV. unfold handle_at. apply implMDA_pure_bindV. cbv beta zeta. cbn [fst snd].
        pose proof (A_hsiteA.hs_rel_nth_errorA hp _ _ _ _ _ _ HS14 NTH) as (EK & _).
        rewrite <- (A_hsiteA.Z_nat_NA slot) in EK by (clear - SRg; lia). rewrite <- nthN_nth in EK.
        pose proof (proj1 (Forall_forall _ _) (wf_h _ WFC14) _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
        rewrite <- EK. replace (kd =? 0) with false by (symmetry; apply Z.eqb_neq; exact KD0). cbv iota.
        unfold kind_matches_u, m32, ones32. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
        rewrite (Z.mod_small kd) by (clear - EWF; lia).
        replace (kd =? kind) with false by (symmetry; apply Z.eqb_neq; exact NK). cbn [negb]. cbv iota.
        eapply ImplAKit.implMDA_mono; [| intros r st' RNG' ms' PO; eapply vpost_earlierA; [exact PR014| exact PO]].
        pose proof (udecZ_lenU0 slot) as LN0. pose proof (udecZ_lenU0 kind) as LN1. pose proof (sdecZ_lenV kd) as LN2.
        eapply (note_failA F K SPE RNG d14 st m2 T sv _
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_obj_kind _
                  [PL.PA_u slot; PL.PA_u kind; PL.PA_i kd] AddrA.d___str__24 A_TR_VOBJ);
          [ exact SP | exact FP | exact MC14 | exact SPR14 | exact SINV | exact FRM | right; right; reflexivity
          | vm_compute; reflexivity
          | cbn [A_nsiteS.args_staticA A_nsiteS.arg_staticA];
            split; [split; [clear - SRg; lia| rewrite unsigned_lit by (clear - SRg; lia); apply Z.mod_small; clear - SRg; lia]|];
            split; [split; [clear - KRg; lia| rewrite unsigned_lit by (clear - KRg; lia); apply Z.mod_small; clear - KRg; lia]|];
            split; [split; [clear - EWF; lia| rewrite unsigned_lit by (clear - EWF; lia); rewrite !Z.mod_small by (clear - EWF; lia);
                            reflexivity]| exact I]
          | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_lines.line_expect_obj_kind;
            [clear - SRg; lia| clear - KRg; lia| clear - EWF; lia]
          | apply fpc_obj_kindV
          | unfold zlength; rewrite !length_app; cbn [Datatypes.length DslBytes.s String.length Ascii.N_of_ascii];
            clear - LN0 LN1 LN2; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_sdecZ
                         | apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | exact OB14 | exact NF14 ].
      + (* the serializer *)
        clear V6 MC6. (* the names come back for the state at the serializer entry *)
        intros m6 p n q14 LT16 NTH KN0 MU6 WM6 MI6 V6 SC6 SW6.
        assert (CL3 : MemInvAc librep hp AI glob_shzA F RNG d14 st m6 (VU.vu4 (set_pc c (d_pc d + 6)) P)
                      /\ sprivXA F SPE T sv m6 /\ PRES F SPE m2 m6).
        { eapply (closeFS248V F K SPE RNG d14 d14 st m2 m6 T sv (VU.vu4 (set_pc c (d_pc d + 6)) P)
                    (VU.vu4 (set_pc c (d_pc d + 6)) P) LA14 LBL14 errv14
                    [(ac_s1 F + 568, ac_s1 F + 588); (ac_s1 F + 248, ac_s1 F + 256)] (ac_s1 F)
                    (wz 1469598103934665603) (wz 0) (wz 0) want SP MO14 SPR14 MU6 WM6 MI6);
            [ constructor; [right; right; left; cbn [fst snd]; unfold S_A, A_S_OFF; lia|
                            constructor; [right; right; right; cbn [fst snd]; lia| constructor]]
            | clear - ALO ALS ESP'; lia | lia | unfold S_A, A_S_OFF; exact SC6 | exact SW6 | exact V6 | exact REL14' | exact WF14'
            | reflexivity.. ]. }
        destruct CL3 as (MC6 & SPR6' & PR26).
        assert (PR06 : PRES F SPE m m6) by (eapply presFA_trans; [exact PR014| exact PR26]).
        assert (S06 : S_cells0A m6 F) by (unfold S_cells0A, S_A, A_S_OFF; exact SC6).
        assert (PWS : nthN (Z.to_N slot) (pws (VU.vu4 (set_pc c (d_pc d + 6)) P)) 0 = p)
          by (apply (pws_nthA _ slot kind p n NTH); clear - SRg; lia).
        pose proof (proj1 (MemInvAc_iff librep hp AI glob_shzA F RNG d14 st m6 _) MC6) as (LA6' & LBL6' & errv6' & MO6').
        pose proof MO6' as (_ & _ & _ & _ & _ & HP6 & LR6 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ06 & SW06 & _).
        assert (SHZ6 : shz0 psegs m6 (S_A F) 20).
        { unfold stk_shz0 in SZ06. unfold S_A, A_S_OFF.
          eapply (ShadowKitA.shz0_sub psegs m6 (ac_sp F - ARM_STACK_A) ARM_STACK_A); [| | | | | exact SZ06];
            unfold ARM_STACK_A in *; clear - ALO ALS AL ESP' AB47 AAB; lia. }
        assert (SHW6 : shw psegs m6 (S_A F) 20).
        { unfold stk_shw in SW06. unfold S_A, A_S_OFF.
          eapply (ShadowKitA.shw_sub psegs m6 (ac_sp F - ARM_STACK_A) ARM_STACK_A); [| | | | | exact SW06];
            unfold ARM_STACK_A in *; clear - ALO ALS AL ESP' AB47 AAB; lia. }
        assert (WVF : forall a, winVSA F a -> winFA F SPE a).
        { intros a [Ha|Ha]; unfold winFA.
          - right. unfold winVA, V_A, A_V_OFF, A_V_SIZE in Ha.
            change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048. lia.
          - left. unfold S_A, A_S_OFF in Ha. clear - Ha ES1 TS. lia. }
        apply ExecF.evtF_done.
        replace (16 <=? slot) with false by (symmetry; apply Z.leb_gt; exact LT16). cbv iota.
        apply implMDA_bind_assocV. unfold handle_at. apply implMDA_pure_bindV. cbv beta zeta. cbn [fst snd].
        pose proof (vw_h_len _ WF14) as DHL.
        assert (IN : In (nthN (Z.to_N slot) (d_h d14) h_empty) (d_h d14)).
        { rewrite nthN_nth, A_hsiteA.Z_nat_NA by (clear - SRg; lia). apply nth_In. rewrite DHL. clear - LT16 SRg. lia. }
        pose proof (A_hsiteA.hs_rel_nth_errorA hp _ _ _ _ _ _ HS14 NTH) as (EK & EPp & _ & EN).
        rewrite <- (A_hsiteA.Z_nat_NA slot) in EK, EPp, EN by (clear - SRg; lia). rewrite <- nthN_nth in EK, EPp, EN.
        set (e := nthN (Z.to_N slot) (d_h d14) h_empty) in *.
        assert (Ee : nthN (Z.to_N slot) (d_h d14) h_empty = e) by reflexivity. clearbody e.
        pose proof (LR_KINDS m6 d14 _ LA6' LBL6' e LR6 IN) as (KD & KI & _ & _ & KRW & KZB).
        rewrite <- EK. replace (kind =? 0) with false by (symmetry; apply Z.eqb_neq; exact KN0). cbv iota.
        unfold kind_matches_u, m32, ones32. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
        rewrite (Z.mod_small kind) by (clear - KRg; lia). rewrite Z.eqb_refl. cbn [negb]. cbv iota.
        rewrite <- EN.
        assert (EE : e = {| h_kind := kind; h_p := h_p e; h_n := n |}) by (rewrite EK, EN; destruct e; reflexivity).
        apply implMDA_bind_assocV.
        destruct (h_p e) as [o|] eqn:EPo.
        * (* a payload: no refusal (LR_NOWIN13), the stream *)
          assert (RFS : ser_refusesA o = false).
          { destruct o as [bs|bs|z ds|z ist]; try reflexivity. cbn [ser_refusesA].
            eapply (LR_NOWIN13 m6 d14 _ LA6' LBL6' (Z.to_N slot) z ds LR6). rewrite Ee. exact EPo. }
          destruct (z_serD_evalA kind o n d14 st RFS) as (stream & EVAL & SCASES).
          eapply (implMDA_bind_evalA RNG _ _ d14 (Some stream) d14 st); [exact EVAL|]. cbv iota beta zeta.
          change (dtD_limits TGT) with Lz.
          apply A_zallocA.implMDA_prefix.
          eapply ExecF.evtF_cut.
          { destruct SCASES as [(bs & -> & SF)|[(bs & -> & SF)|[(z & ds & -> & SF)|(z & ist & -> & SF)]]].
            - assert (K1 : kind = DslZlib.K_RAW) by (rewrite EK; apply (proj2 KRW); exists bs; first [exact EPo| reflexivity]).
              eapply (SER_RAW F RNG d14 st _ (Z.to_N slot) (DslZlib.ZO_raw bs) n stream);
                [ exact AOK | exact FP | exact MC6 | exact DI14 | exact S06 | exact ESP
                | unfold S_A, A_S_OFF; clear - ES1 TS SAB; lia | unfold S_A, A_S_OFF; clear - ESP' TOP; lia
                | exact SHZ6 | exact SHW6 | clear - LT16 SRg; lia
                | rewrite Ee, EE; try rewrite EPo; rewrite K1; reflexivity | exact SF | reflexivity | reflexivity | reflexivity
                | right; reflexivity | rewrite K1; reflexivity | rewrite PWS; reflexivity | reflexivity
                | unfold S_A, A_S_OFF; reflexivity | exact FRM ].
            - assert (K2 : kind = DslZlib.K_ZBUF) by (rewrite EK; apply (proj2 KZB); exists bs; first [exact EPo| reflexivity]).
              eapply (SER_ZBUF F RNG d14 st _ (Z.to_N slot) (DslZlib.ZO_zbuf bs) n stream);
                [ exact AOK | exact FP | exact MC6 | exact DI14 | exact S06 | exact ESP
                | unfold S_A, A_S_OFF; clear - ES1 TS SAB; lia | unfold S_A, A_S_OFF; clear - ESP' TOP; lia
                | exact SHZ6 | exact SHW6 | clear - LT16 SRg; lia
                | rewrite Ee, EE; try rewrite EPo; rewrite K2; reflexivity | exact SF | reflexivity | reflexivity | reflexivity
                | right; reflexivity | rewrite K2; reflexivity | rewrite PWS; reflexivity | reflexivity
                | unfold S_A, A_S_OFF; reflexivity | exact FRM ].
            - assert (K3 : kind = DslZlib.K_DEF) by (rewrite EK; apply (proj2 KD); exists z, ds; first [exact EPo| reflexivity]).
              eapply (SER_DEF F RNG d14 st _ (Z.to_N slot) (DslZlib.ZO_def z ds) n stream);
                [ exact AOK | exact FP | exact MC6 | exact DI14 | exact S06 | exact ESP
                | unfold S_A, A_S_OFF; clear - ES1 TS SAB; lia | unfold S_A, A_S_OFF; clear - ESP' TOP; lia
                | exact SHZ6 | exact SHW6 | clear - LT16 SRg; lia
                | rewrite Ee, EE; try rewrite EPo; rewrite K3; reflexivity | exact SF | reflexivity | reflexivity | reflexivity
                | right; reflexivity | rewrite K3; reflexivity | rewrite PWS; reflexivity | reflexivity
                | unfold S_A, A_S_OFF; reflexivity | exact FRM ].
            - assert (K4 : kind = DslZlib.K_INF) by (rewrite EK; apply (proj2 KI); exists z, ist; first [exact EPo| reflexivity]).
              eapply (SER_INF F RNG d14 st _ (Z.to_N slot) (DslZlib.ZO_inf z ist) n stream);
                [ exact AOK | exact FP | exact MC6 | exact DI14 | exact S06 | exact ESP
                | unfold S_A, A_S_OFF; clear - ES1 TS SAB; lia | unfold S_A, A_S_OFF; clear - ESP' TOP; lia
                | exact SHZ6 | exact SHW6 | clear - LT16 SRg; lia
                | rewrite Ee, EE; try rewrite EPo; rewrite K4; reflexivity | exact SF | reflexivity | reflexivity | reflexivity
                | right; reflexivity | rewrite K4; reflexivity | rewrite PWS; reflexivity | reflexivity
                | unfold S_A, A_S_OFF; reflexivity | exact FRM ]. }
          intros ms9 (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR9 & fc9 & m9 & -> & FRM9 & MI9 & SC9
                      & PR69 & SHZ9 & SHW9 & SF9).
          replace (ret_pc (wz A_TR_VOBS)) with (wz A_TR_VOBS) by (symmetry; apply ret_pc_even; clear; unfold A_TR_VOBS; lia).
          apply ExecF.evtF_done.
          assert (SPR9 : sprivXA F SPE T sv m9).
          { pose proof SC9 as SC9'. unfold S_cellsNA in SC9'. cbv zeta in SC9'.
            exact (sprivXA_serK AI F K SPE T sv m6 m9 _ _ _ SP SPR6' PR69 SF9 SC9'). }
          assert (PR09 : PRES F SPE m m9) by (eapply presFA_trans; [exact PR06| eapply presFA_weaken; [exact PR69| exact WVF]]).
          assert (SL424d : rw_cells psegs m9 (ac_s1 F + 424) [C8 (wz b0)]).
          { eapply (rw_cells_serfA F m6 m9); [exact SF9| | | |].
            - eapply rw_cells_munchD; [exact SL424c| exact MU6|]. cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. lia.
            - lia.
            - cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. clear - ESP'. lia.
            - cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. unfold A_S_OFF. lia. }
          assert (SL248d : rw_cells psegs m9 (ac_s1 F + 248) [C8 (wz want)]).
          { eapply (rw_cells_serfA F m6 m9); [exact SF9| exact SW6 | lia
            | cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; clear - ESP'; lia
            | cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; unfold A_S_OFF; lia]. }
          eapply (obj_tailA F K SPE RNG d14 st m m9 T sv stream slot kind want b0 b1 b2 b3
                    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR9 fc9);
            [ exact SP | exact FP | exact MI9 | exact SPR9 | exact SINV | exact FRM9 | exact PR09 | exact SC9
            | exact SL424d | exact SL248d | clear - LT16 SRg; lia | clear - KRg; lia | exact WRR
            | exact B0R | exact B1R | exact B2R | exact B3R | exact OB14 | exact NF14 ].
        * (* no payload: dsl_serialize's default case, a0 = 1, the unsupported line *)
          eapply (implMDA_bind_evalA RNG _ _ d14 (@None (list Z)) d14 st); [reflexivity|]. cbv iota beta.
          change (dtD_limits TGT) with Lz.
          apply A_zallocA.implMDA_prefix.
          eapply ExecF.evtF_cut.
          { eapply (SER_NONE F RNG d14 st _ (Z.to_N slot) kind n);
              [ exact AOK | exact FP | exact MC6 | exact DI14 | exact S06 | exact ESP
              | unfold S_A, A_S_OFF; clear - ES1 TS SAB; lia | unfold S_A, A_S_OFF; clear - ESP' TOP; lia
              | exact SHZ6 | exact SHW6 | clear - LT16 SRg; lia
              | rewrite Ee, EE; try rewrite EPo; reflexivity | exact KN0 | reflexivity | reflexivity | reflexivity
              | right; reflexivity | reflexivity | rewrite PWS; reflexivity | reflexivity
              | unfold S_A, A_S_OFF; reflexivity | exact FRM ]. }
          intros ms9 (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR9 & fc9 & m9 & -> & FRM9 & MI9 & SC9
                      & PR69 & SHZ9 & SHW9 & SF9).
          replace (ret_pc (wz A_TR_VOBS)) with (wz A_TR_VOBS) by (symmetry; apply ret_pc_even; clear; unfold A_TR_VOBS; lia).
          apply ExecF.evtF_done.
          assert (SPR9 : sprivXA F SPE T sv m9).
          { pose proof SC9 as SC9'. unfold S_cells0A in SC9'.
            exact (sprivXA_serK AI F K SPE T sv m6 m9 _ _ _ SP SPR6' PR69 SF9 SC9'). }
          assert (PR09 : PRES F SPE m m9) by (eapply presFA_trans; [exact PR06| eapply presFA_weaken; [exact PR69| exact WVF]]).
          assert (SL424d : rw_cells psegs m9 (ac_s1 F + 424) [C8 (wz b0)]).
          { eapply (rw_cells_serfA F m6 m9); [exact SF9| | | |].
            - eapply rw_cells_munchD; [exact SL424c| exact MU6|]. cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. lia.
            - lia.
            - cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. clear - ESP'. lia.
            - cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. unfold A_S_OFF. lia. }
          assert (SL248d : rw_cells psegs m9 (ac_s1 F + 248) [C8 (wz want)]).
          { eapply (rw_cells_serfA F m6 m9); [exact SF9| exact SW6 | lia
            | cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; clear - ESP'; lia
            | cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; unfold A_S_OFF; lia]. }
          eapply ImplAKit.implMDA_mono; [| intros r st' RNG' ms' PO; eapply vpost_earlierA; [exact PR09| exact PO]].
          eapply (obj_unsuppA F K SPE RNG d14 st m9 T sv slot kind want b0 b1 b2 b3
                    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR9 fc9);
            [ exact SP | exact FP | exact MI9 | exact SPR9 | exact SINV | exact FRM9 | exact SC9 | exact SL424d | exact SL248d
            | clear - LT16 SRg; lia | clear - KRg; lia | exact WRR | exact B0R | exact B1R | exact B2R | exact B3R
            | exact OB14 | exact NF14 ].
  Qed.
  (* The proof above follows the 11-15 proof step for step. By walk lemma:
     - VOB1 (+ 0x2a74): short -> T_noteV (FMT_expect_obj_short, .str.21, sp = s1, rt = A_TR_VOS, stw = [], ok = false),
       WAY = + 0x2abc's j into the fail tail (a jump lemma like A_tr_VOBj); reads -> closeFS424V over
       [(V + 16, V + 24); (s1 + 424, s1 + 432)] (z = b0), then VU.A_vop_u64F_spec, then closeFSV over
       [(V + 16, V + 24); (s1 - 48, s1)];
     - VOB2 (+ 0x45d4): range / dead / kind -> T_noteV (rt = A_TR_VOBX / A_TR_VOBX / A_TR_VOBJ) + obj_wayXA (+ A_tr_VOBj);
       the serializer entry -> closeFS248V over [(s1 + 568, s1 + 588); (s1 + 248, s1 + 256)] (z = want, S = basis, 0, 0),
       then SER_* / SER_NONE (ra = A_SER_RA_OBJ = A_TR_VOBS) and sprivXA_serK;
     - VOB3 (+ 0x4680): rc <> 0 -> the unsupported line (rt = A_TR_VOBU, A_tr_VOBj); rc = 0 -> closeFSV over
       [(s1 - 16, s1)] (S kept: no write back), T_noteV with stw = [sfx; pass/FAIL] at sp = s1 - 16, rt = A_TR_VOBE
       (A_tr_VOBe: h' = want_h -> the join, else the fail tail) / A_TR_VOBF (A_tr_VOBf) *)
End FrV5A.
