(*                           (row A_V3_SUB23,                  ; api r2          ASAN, pin             (sha256          of the
   stripped twin), lps         ):                                     = the ASan check arms 3 (last) and 4 (live) of the VM
   frame: A_V_last_proof : A_V_stmts.V_check_stmtA .. 3 and A_V_live_proof : A_V_stmts.V_check_stmtA .. 4 (entries
   target_run+0x2a1c, target_run+0x2a30; exit the join target_run+0x56cc or the fail tail target_run+0x4d40).
   Route: the 11-15         arms D17b/DUA/Sp/A_fr_V1A.v C_lastA (l.621-781) and C_liveA (l.1343-1532), cut from           's
   e7 base by                 (                   , counted rules), over
   - the r2 walks D17b/DUA/Tr2/Pf/A_V3_SUB23_walk (A_tr_VL, A_tr_VLV; mine), D17b/DUA/Tr2/Pf/A_tr_VCMP (A_tr_VCMP,
     A_tr_VCMP3; mine), D17b/DUA/Tr2/Pf/A_S06_VOP_wH (A_tr_VUj, A_TR_VUJ, vop_targetA;              );
   - the shared frame pieces D17b/DUA/Tr2/Pf/A_Vfr_lib (vrd_factsA, vpc_closeA, vpost_earlierA, T_noteA, T_shortA; mine)
     and the image-free helpers D17b/DUA/Tr2/Pf/A_Vchk_lib (             ).
   Section hypotheses = 11-15 A_fr_V0A's (l.150-177; the same as A_Vfr_lib's Section), plus exit_kitA (V_check_stmtA's).
   Local pure helpers by     (11-15 A_fr_V1A l.99-106, 173-174, 183-194, 1312-1336; only these two arms use them).
   r2 edits of the cut text: lregs0's 5th argument is the fake frame base (11-15 passed shadow_of of it); s5 = 1 (11-15's
   0x4010); the live walk reads h at V + 192 (11-15 read the frame word 536: that block and its walk premises go).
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpInv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import ASpPure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpPres. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ArmReadA A_zallocA A_nsiteS ArmKitM2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitF ASpClose.   (* afrag_openA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslRunD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_V_stmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_J.   (* lregs0 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require Import A_S06_VOP_wH A_tr_VCMP A_V3_SUB23_walk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_Vfr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require Import A_Vchk_lib.   (* LAST: the image-free helpers *)
Local Coercion OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le >-> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le.
Module PL := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.
Module UU8 := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.U_u8.
Module KM := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM2A.
Module VFR := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf.A_Vfr_lib.

Section ArmV23.
  Context {rc : runConstT}.
  (* the Section's variables, abbreviations and hypotheses: 11-15 A_fr_V0A l.135-177, as D17b/DUA/Tr2/Pf/A_Vfr_lib's *)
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
  (** the exit path's cells (A_V_stmts' Section variable; the arms do not use it) *)
  Variable exit_kitA : mem -> Prop.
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

  (** A_Vfr_lib's pieces at this Section's variables (the argument lists Rocq kept:       prvfr1 for v0's) *)
  Local Notation VPOST := (A_V_stmts.vpostA librep hp AI glob_shzA).
  Local Notation vrd_factsA := (VFR.vrd_factsA librep hp AI glob_shzA).
  Local Notation vpc_closeA := (VFR.vpc_closeA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF).
  Local Notation vpost_earlierA := (VFR.vpost_earlierA librep hp AI glob_shzA).
  (* v1 (T_shortA, T_noteA) keep all 21 Section hypotheses in 11-15 order, through A_spvnA.sp_vnoteA (             ) *)
  Local Notation T_shortV := (VFR.T_shortA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC
                                ACI_AUXV ACI_FILE ACI_BUF GS_SHO FREL RTMS HSM0 HSM VSN FWR FFLAG).
  Local Notation T_noteV := (VFR.T_noteA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_DSLC ACI_ERRNO ACI_GOTSTD
                               ACI_STDC ACI_AUXV ACI_FILE ACI_BUF GS_SHO FREL RTMS HSM0 HSM VSN FWR FFLAG).
  Local Notation KOKV := (fun ok : bool => if ok then DslPrimD.ret tt else OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.chk_fail).
  (* ---- from 11-15 A_fr_V1A l.99-106 fpc_lastV, fpc_last_unknownV (   ) ---- *)
Lemma fpc_lastV : forall a b s,
  PL.fp_calls (length OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_last)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_last [PL.PA_u a; PL.PA_i b; PL.PA_s s] = [].
Proof. intros a b s. vm_compute. reflexivity. Qed.
Lemma fpc_last_unknownV : forall a,
  PL.fp_calls (length OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_last_unknown)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_last_unknown [PL.PA_u a] = [].
Proof. intros a. vm_compute. reflexivity. Qed.
                                                                
Lemma u8f_at_pcV : forall (d : DS) p, p < d_fe d -> KM.u8f (sd_pc d p) = (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.znth (d_prog d) p, sd_pc d (p + 1)).
Proof. intros d p LT. rewrite (KM.u8f_in (sd_pc d p) LT). rewrite KM.sd_pc_sd_pc. reflexivity. Qed.
  (* ---- from 11-15 A_fr_V1A l.183-194 neqb_zV, fpc_liveV, fpc_live_rangeV (   ) ---- *)
Lemma neqb_zV : forall w (n : N), 0 <= w -> (Z.to_N w =? n)%N = (Z.of_N n =? w).
Proof.
  intros w n W. destruct (N.eqb_spec (Z.to_N w) n) as [E|E]; destruct (Z.eqb_spec (Z.of_N n) w) as [E'|E']; try reflexivity; lia.
Qed.
Lemma fpc_liveV : forall a b c s,
  PL.fp_calls (length OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_live)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_live [PL.PA_u a; PL.PA_u b; PL.PA_u c; PL.PA_s s] = [].
Proof. intros a b c s. vm_compute. reflexivity. Qed.
Lemma fpc_live_rangeV : forall a,
  PL.fp_calls (length OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_live_range)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_live_range [PL.PA_u a] = [].
Proof. intros a. vm_compute. reflexivity. Qed.
  (* ---- from 11-15 A_fr_V1A l.1311-1336 liveA_count_rel, hs_rel_kindsV (   ) ---- *)
  (** the live count, model vs machine (U_fr_vop.live_count_rel); the machine's kinds are not negative *)
  Lemma liveA_count_rel : forall kind (hs : list (handle DslZlib.zobj)) cs, hs_rel hp hs cs ->
    Forall (fun e => 0 <= h_kind e <= 64 /\ 0 <= h_n e < 2^64) hs ->
    Z.of_N (lengthN (filter (fun e => negb (h_kind e =? 0) && ((kind =? 0) || kind_matches_u (h_kind e) kind)) hs))
    = liveA_count kind cs.
  Proof.
    intros kind. induction hs as [|e hs IH]; intros [|[[k p] n] cs] HR HF; cbn [hs_rel] in HR; try contradiction.
    - reflexivity.
    - destruct HR as [HR1 HR']. cbn in HR1. destruct HR1 as (Ek & _ & _ & En).
      pose proof (Forall_inv HF) as [Rk Rn]. pose proof (Forall_inv_tail HF) as HF'. cbn [fst snd] in Rk, Rn.
      specialize (IH cs HR' HF'). rewrite stdpp.list_basics.list.filter_cons. cbn [liveA_count]. subst k.
      assert (EB : (negb (h_kind e =? 0) && ((kind =? 0) || kind_matches_u (h_kind e) kind))%bool = liveA_hit kind (h_kind e, p, n)).
      { unfold kind_matches_u, liveA_hit. rewrite (m32_mod (h_kind e)). change two32 with 4294967296.
        rewrite (Z.mod_small (h_kind e) 4294967296) by lia. reflexivity. }
      rewrite EB. rewrite lengthN_length in IH |- *. destruct (liveA_hit kind (h_kind e, p, n)).
      + destruct (decide (Is_true true)) as [?|NE]; [| exfalso; apply NE; exact I]. cbn [length]. lia.
      + destruct (decide (Is_true false)) as [HFF|?]; [destruct HFF|]. lia.
  Qed.
  Lemma hs_rel_kindsV : forall (hs : list (handle DslZlib.zobj)) cs, hs_rel hp hs cs ->
    Forall (fun e => 0 <= h_kind e <= 64 /\ 0 <= h_n e < 2^64) hs -> Forall (fun e => 0 <= fst (fst e)) cs.
  Proof.
    induction hs as [|e hs IH]; intros [|[[k p] n] cs] HR HF; cbn [hs_rel] in HR; try contradiction; [constructor|].
    destruct HR as [HR1 HR']. cbn in HR1. destruct HR1 as (Ek & _ & _ & En).
    pose proof (Forall_inv HF) as [Rk Rn]. pose proof (Forall_inv_tail HF) as HF'.
    constructor; [cbn; lia| exact (IH cs HR' HF')].
  Qed.
  (* ---- from 11-15 A_fr_V1A l.616-781 C_lastA ---- *)
  (* ------------------------------------------------------------------ *)
  (** ** C_lastA: sub 3, "expect last": short | want = dsl_u8 (inline, after its shadow byte); want > 3 -> the unknown
      line; else got = V.last_rc, the want/got line, the compare (U_fr_vop.V_last). Orig/: the compare site is
      + 0x4b74 (s2 = want, s3 = got); the unknown line returns to + 0x4e44 *)
  (* ------------------------------------------------------------------ *)
  Lemma C_lastA : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (T : atrsA) (sv : svregs)
      (x1 x5 x6 x7 x10 x12 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivXA F SPE T sv m -> slots_invA F K T -> frm0 fc ->
    1 <= d_pc d -> d_out_bytes d + 239 < 2^63 -> d_n_fail d + 1 < 2^63 ->
    ImplA.implMDA RNG (bindD (vop_checkD psa_so set_so_psa TGT 3) KOKV d) st (VPOST F K SPE RNG T sv m)
      (MS (lregsA F SPE x1 x5 x6 x7 x10 (wz (ac_pay F)) x12 (wz (d_fe d)) (wz (d_pc d - 1)) (wz (d_pc d))
                  x16 x17 x18 x19 x20 x28 x29 x30 x31) FR (wz (vop_targetA 3)) fc None m (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m T sv x1 x5 x6 x7 x10 x12 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV FRM PC1 OB NF.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    assert (MC : MemInvAc librep hp AI glob_shzA F RNG d st m c)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d st m c)); exists LA, LBL, errv; exact MO).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E17 & _).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_last_rc _ WF) as LRC.
    pose proof (vw_prog _ WF) as FBP.
    assert (PLP : 0 < zlength (d_prog d)) by (clear - CUR PC1; lia).
    pose proof (vrd_factsA F K SPE RNG d st m c SP FP MC PLP)
      as (_ & PRE & PB & _ & _ & _ & RVA & _ & _ & _ & PLO & RPG & RPS & SZP0).
    pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & PP0 & SEP).
    (* the model: vop_checkD's last branch *)
    unfold vop_checkD, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.fr_avail. apply implMDA_bind_assocV. apply implMDA_pure_bindV. cbv beta zeta. cbn [fst snd].
    unfold DSL_VOP_DIGEST, DSL_VOP_COUNT, DSL_VOP_LAST. cbn [Z.eqb Pos.eqb]. cbv iota.
    (* the walk's register forms *)
    replace (wz (ac_pay F)) with (wz (mv_prog c)) by (rewrite E1; reflexivity).
    replace (wz (d_fe d)) with (wz (mv_frame_end c)) by (rewrite E5; reflexivity).
    replace (wz (d_pc d - 1)) with (wz (mv_pc c - 1)) by (rewrite E3; reflexivity).
    replace (wz (d_pc d)) with (wz (mv_pc c)) by (rewrite E3; reflexivity).
    change (lregsA F SPE x1 x5 x6 x7 x10 (wz (mv_prog c)) x12 (wz (mv_frame_end c)) (wz (mv_pc c - 1)) (wz (mv_pc c))
                   x16 x17 x18 x19 x20 x28 x29 x30 x31)
      with (lregs0 (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)
              x1 x5 x6 x7 x10 (wz (mv_prog c)) x12 (wz (mv_frame_end c)) (wz (mv_pc c - 1)) (wz (mv_pc c))
              x16 x17 x18 x19 x20 x28 x29 x30 x31).
    pose proof (fun Q =>
      A_tr_VL RNG Q (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) c (to_bytes (d_prog d)) m FR fc
        x1 x5 x6 x7 x10 x12 x16 x17 x18 x19 x20 x28 x29 x30 x31
        VIM ltac:(clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia)
        V WFC MEMI PB ltac:(unfold to_bytes; rewrite length_map; rewrite E2; reflexivity)
        ltac:(rewrite E3, E5; clear - CUR; lia) ltac:(rewrite E5, E2; clear - CUR; lia) ltac:(clear - PP0; lia)
        ltac:(clear - PLO ALS AAB AB47; unfold ARM_STACK_A in *; lia) SEP SZP0 RVA ltac:(rewrite E17; exact LRC)
        FP6 RPG RPS FP3) as WALK.
    cbv zeta in WALK.
    assert (SUBE : zbyte_at (to_bytes (d_prog d)) (mv_pc c) = OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d))
      by (rewrite E3; apply zbyte_at_to_bytesA; [exact FBP| lia]).
    destruct (Z.eq_dec (d_fe d) (d_pc d)) as [EQ|NE].
    - (* short: the "expect last short FAIL" line *)
      replace ((1 <=? Z.to_N (d_fe d - d_pc d))%N) with false by (symmetry; apply N.leb_gt; clear - EQ; lia).
      cbn [negb]. cbv iota.
      apply A_zallocA.implMDA_prefix. apply WALK.
      + intros y10 _. apply ExecF.evtF_done. cbv beta.
        eapply (T_shortV F K SPE RNG d st m T sv c OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_last_short
                  _ AddrA.d_dsl____str__12 x1 x5 x6 x7 y10 x12 (wz (mv_frame_end c)) (wz (mv_pc c - 1)) (wz (mv_pc c))
                  x16 x17 x18 x19 x20 (wz 1) x28 x29 x30 x31 FR fc);
          [ exact SP | exact FP | exact MC | exact SPR | exact SINV | exact FRM
          | vm_compute; reflexivity
          | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_lines.line_expect_last_short
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app; cbn [length DslBytes.s String.length Ascii.N_of_ascii]; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | exact OB | exact NF ].
      + intros m' LT. exfalso. rewrite E3, E5 in LT. clear - LT EQ. lia.
      + intros m' LT. exfalso. rewrite E3, E5 in LT. clear - LT EQ. lia.
    - (* the want byte *)
      replace ((1 <=? Z.to_N (d_fe d - d_pc d))%N) with true by (symmetry; apply N.leb_le; clear - NE CUR; lia).
      cbn [negb]. cbv iota.
      apply implMDA_bind_assocV. rewrite KM.dsl_u8_pure. apply implMDA_pure_bindV. cbv beta.
      rewrite (KM.u8f_in d) by (clear - NE CUR; lia).
      rewrite (fst_pairV (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d)) (sd_pc d (d_pc d + 1))),
        (snd_pairV (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d)) (sd_pc d (d_pc d + 1))).
      apply implMDA_bind_assocV. apply A_zallocA.implMDA_getD. cbv beta zeta.
      pose proof (znth_range (d_prog d) (d_pc d) ltac:(exact FBP)) as WRg.
      set (want := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d)) in *.
      set (d1 := sd_pc d (d_pc d + 1)) in *.
      set (got := d_last_rc d1) in *.
      assert (EGOT : mv_last_rc c = got) by (unfold got, d1; cbn [d_last_rc sd_pc]; exact E17).
      assert (GR : 0 <= got <= 3) by (unfold got, d1; cbn [d_last_rc sd_pc]; exact LRC).
      assert (OB1 : d_out_bytes d1 + 239 < 2^63) by (unfold d1; cbn [d_out_bytes sd_pc]; exact OB).
      assert (NF1 : d_n_fail d1 + 1 < 2^63) by (unfold d1; cbn [d_n_fail sd_pc]; exact NF).
      pose proof (udecZ_lenU0 want) as LN1.
      unfold DSL_NONE.
      destruct (Z.le_gt_cases want 3) as [W3|W4].
      + (* want <= 3: got = last_rc, the want/got line *)
        replace (3 <? want) with false by (symmetry; apply Z.ltb_ge; exact W3). cbv iota.
        apply A_zallocA.implMDA_prefix. apply WALK.
        * intros y10 EQ'. exfalso. rewrite E3, E5 in EQ'. clear - EQ' NE. lia.
        * intros m' _ W. exfalso. rewrite SUBE in W. clear - W W3. lia.
        * intros m' LT _ V1 MU1 WM1 MI1. apply ExecF.evtF_done. cbv beta.
          rewrite E3 in V1.
          pose proof (vpc_closeA F K SPE RNG d st m m' T sv c LA LBL errv (d_pc d + 1) SP MO SPR
                        ltac:(clear - NE CUR; lia) V1 MU1 WM1 MI1) as ((c2 & MC2) & SPR2 & PR2).
          fold d1 in MC2.
          rewrite SUBE, EGOT.
          pose proof (sdecZ_lenV got) as LN2.
          destruct (note_s1_premsA F K SPE m' SP) as (NS1 & NS2 & NS3 & NS4).
          unfold lregs0.
          eapply ImplAKit.implMDA_mono.
          { eapply (T_noteV F K SPE RNG d1 st m' T sv c2
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_last
                      _ [PL.PA_u want; PL.PA_i got; PL.PA_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.pass_fail (want =? got))]
                      AddrA.d_dsl____str__14 (ac_s1 F) A_TR_VCMP2 [] (want =? got));
              [ exact SP | exact FP | exact MC2 | exact SPR2 | exact SINV | exact FRM
              | exact NS1 | exact NS2 | exact NS3 | exact NS4
              | vm_compute; reflexivity
              | cbn [A_nsiteS.args_staticA A_nsiteS.arg_staticA app];
                split; [split; [clear - WRg; lia| rewrite unsigned_lit by (clear - WRg; lia); apply Z.mod_small; clear - WRg; lia]|];
                split; [split; [clear - GR; lia| rewrite unsigned_lit by (clear - GR; lia); reflexivity]|];
                split; [apply pf_staticV| exact I]
              | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.pass_fail;
                apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_lines.line_expect_last; clear - WRg GR; lia
              | apply fpc_lastV
              | unfold zlength; rewrite !length_app;
                unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.pass_fail;
                destruct (want =? got); cbn [length DslBytes.s String.length Ascii.N_of_ascii]; clear - LN1 LN2; lia
              | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.pass_fail;
                destruct (want =? got);
                repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_sdecZ
                             | apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
              | exact OB1 | exact NF1
              | apply ret_pc_even; clear; unfold A_TR_VCMP2; lia
              | ].
            (* Orig/: the compare site + 0x4b74: s2 = want, s3 = got *)
            intros RNG' m'' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Q' FP' SPR' HQ.
            eapply (A_tr_VCMP RNG' Q' (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) want got A_TR_VCMP2 m'' FR' fc');
              [right; reflexivity| clear - WRg; lia| clear - GR; lia|].
            apply ExecF.evtF_done. apply HQ. }
          intros r s' RNG' ms' PO. eapply vpost_earlierA; [exact PR2| exact PO].
      + (* want > 3: the unknown line *)
        replace (3 <? want) with true by (symmetry; apply Z.ltb_lt; exact W4). cbv iota.
        apply A_zallocA.implMDA_prefix. apply WALK.
        * intros y10 EQ'. exfalso. rewrite E3, E5 in EQ'. clear - EQ' NE. lia.
        * intros m' LT _ V1 MU1 WM1 MI1. apply ExecF.evtF_done. cbv beta.
          rewrite E3 in V1.
          pose proof (vpc_closeA F K SPE RNG d st m m' T sv c LA LBL errv (d_pc d + 1) SP MO SPR
                        ltac:(clear - NE CUR; lia) V1 MU1 WM1 MI1) as ((c2 & MC2) & SPR2 & PR2).
          fold d1 in MC2.
          rewrite SUBE.
          destruct (note_s1_premsA F K SPE m' SP) as (NS1 & NS2 & NS3 & NS4).
          unfold lregs0.
          eapply ImplAKit.implMDA_mono.
          { eapply (T_noteV F K SPE RNG d1 st m' T sv c2
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_last_unknown
                      _ [PL.PA_u want] AddrA.d_dsl____str__13 (ac_s1 F) A_TR_VUJ [] false);
              [ exact SP | exact FP | exact MC2 | exact SPR2 | exact SINV | exact FRM
              | exact NS1 | exact NS2 | exact NS3 | exact NS4
              | vm_compute; reflexivity
              | cbn [A_nsiteS.args_staticA A_nsiteS.arg_staticA app]; rewrite unsigned_lit by (clear - WRg; lia);
                split; [split; [clear - WRg; lia| apply Z.mod_small; clear - WRg; lia]| exact I]
              | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_lines.line_expect_last_unknown; clear - WRg; lia
              | apply fpc_last_unknownV
              | unfold zlength; rewrite !length_app; cbn [length DslBytes.s String.length Ascii.N_of_ascii]; clear - LN1; lia
              | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
              | exact OB1 | exact NF1
              | apply ret_pc_even; clear; unfold A_TR_VUJ; lia
              | ].
            intros RNG' m'' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Q' FP' SPR' HQ.
            eapply (A_tr_VUj RNG' Q' (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) m'' FR' fc').
            apply ExecF.evtF_done. apply HQ. }
          intros r s' RNG' ms' PO. eapply vpost_earlierA; [exact PR2| exact PO].
        * intros m' _ W. exfalso. rewrite SUBE in W. clear - W W4. lia.
  Qed.
  (* ---- from 11-15 A_fr_V1A l.1338-1364 C_liveA (head) ---- *)
  (* ------------------------------------------------------------------ *)
  (** ** C_liveA: sub 4, "expect live": short | kind, want = dsl_u8 x2; kind > 64 -> the range line; else got = the
      live count over h, the want/got line, the compare at VCMP3 (U_fr_vop.V_live). Orig/: &h is the frame word 536;
      s2 = want, s3 = got *)
  (* ------------------------------------------------------------------ *)
  Lemma C_liveA : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (T : atrsA) (sv : svregs)
      (x1 x5 x6 x7 x10 x12 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivXA F SPE T sv m -> slots_invA F K T -> frm0 fc ->
    1 <= d_pc d -> d_out_bytes d + 239 < 2^63 -> d_n_fail d + 1 < 2^63 ->
    ImplA.implMDA RNG (bindD (vop_checkD psa_so set_so_psa TGT 4) KOKV d) st (VPOST F K SPE RNG T sv m)
      (MS (lregsA F SPE x1 x5 x6 x7 x10 (wz (ac_pay F)) x12 (wz (d_fe d)) (wz (d_pc d - 1)) (wz (d_pc d))
                  x16 x17 x18 x19 x20 x28 x29 x30 x31) FR (wz (vop_targetA 4)) fc None m (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m T sv x1 x5 x6 x7 x10 x12 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV FRM PC1 OB NF.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    assert (MC : MemInvAc librep hp AI glob_shzA F RNG d st m c)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d st m c)); exists LA, LBL, errv; exact MO).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS & _).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_prog _ WF) as FBP.
    pose proof (vw_h _ WF) as VWH. pose proof (vw_h_len _ WF) as VHL.
    pose proof (hs_rel_kindsV _ _ HS VWH) as HNN.
    assert (PLP : 0 < zlength (d_prog d)) by (clear - CUR PC1; lia).
    pose proof (vrd_factsA F K SPE RNG d st m c SP FP MC PLP)
      as (_ & PRE & PB & _ & _ & _ & RVA & _ & _ & _ & PLO & RPG & RPS & SZP0).
    pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & PP0 & SEP).
  (* ---- from 11-15 A_fr_V1A l.1375-1532 C_liveA (body) ---- *)
    (* the model: vop_checkD's live branch *)
    unfold vop_checkD, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.fr_avail. apply implMDA_bind_assocV. apply implMDA_pure_bindV. cbv beta zeta. cbn [fst snd].
    unfold DSL_VOP_DIGEST, DSL_VOP_COUNT, DSL_VOP_LAST, DSL_VOP_LIVE. cbn [Z.eqb Pos.eqb]. cbv iota.
    (* the walk's register forms *)
    replace (wz (ac_pay F)) with (wz (mv_prog c)) by (rewrite E1; reflexivity).
    replace (wz (d_fe d)) with (wz (mv_frame_end c)) by (rewrite E5; reflexivity).
    replace (wz (d_pc d - 1)) with (wz (mv_pc c - 1)) by (rewrite E3; reflexivity).
    replace (wz (d_pc d)) with (wz (mv_pc c)) by (rewrite E3; reflexivity).
    change (lregsA F SPE x1 x5 x6 x7 x10 (wz (mv_prog c)) x12 (wz (mv_frame_end c)) (wz (mv_pc c - 1)) (wz (mv_pc c))
                   x16 x17 x18 x19 x20 x28 x29 x30 x31)
      with (lregs0 (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)
              x1 x5 x6 x7 x10 (wz (mv_prog c)) x12 (wz (mv_frame_end c)) (wz (mv_pc c - 1)) (wz (mv_pc c))
              x16 x17 x18 x19 x20 x28 x29 x30 x31).
    pose proof (fun Q =>
      A_tr_VLV RNG Q (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) c (to_bytes (d_prog d)) m FR fc
        x1 x5 x6 x7 x10 x12 x16 x17 x18 x19 x20 x28 x29 x30 x31
        VIM ltac:(clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia)
        V WFC MEMI PB ltac:(unfold to_bytes; rewrite length_map; rewrite E2; reflexivity)
        ltac:(rewrite E3, E5; clear - CUR; lia) ltac:(rewrite E5, E2; clear - CUR; lia) ltac:(clear - PP0; lia)
        ltac:(clear - PLO ALS AAB AB47; unfold ARM_STACK_A in *; lia) SEP SZP0 RVA HNN
        FP6 RPG RPS FP3) as WALK.
    cbv zeta in WALK.
    assert (SUBE : zbyte_at (to_bytes (d_prog d)) (mv_pc c) = OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d))
      by (rewrite E3; apply zbyte_at_to_bytesA; [exact FBP| lia]).
    assert (SUBK : zbyte_at (to_bytes (d_prog d)) (mv_pc c + 1) = OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d + 1))
      by (rewrite E3; apply zbyte_at_to_bytesA; [exact FBP| lia]).
    destruct (Z.le_gt_cases (d_fe d - d_pc d) 1) as [LE1|GT1].
    - (* short: the "expect live short FAIL" line *)
      replace ((2 <=? Z.to_N (d_fe d - d_pc d))%N) with false by (symmetry; apply N.leb_gt; clear - LE1 CUR; lia).
      cbn [negb]. cbv iota.
      apply A_zallocA.implMDA_prefix. apply WALK.
      + intros y10 _. apply ExecF.evtF_done. cbv beta.
        eapply (T_shortV F K SPE RNG d st m T sv c OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_live_short
                  _ AddrA.d_dsl____str__15 x1 x5 x6 x7 y10 x12 (wz (mv_frame_end c)) (wz (mv_pc c - 1)) (wz (mv_pc c))
                  x16 x17 x18 x19 x20 (wz 1) x28 x29 x30 x31 FR fc);
          [ exact SP | exact FP | exact MC | exact SPR | exact SINV | exact FRM
          | vm_compute; reflexivity
          | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_lines.line_expect_live_short
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app; cbn [length DslBytes.s String.length Ascii.N_of_ascii]; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | exact OB | exact NF ].
      + intros m' y13 y14 GT. exfalso. rewrite E3, E5 in GT. clear - GT LE1. lia.
      + intros m' GT. exfalso. rewrite E3, E5 in GT. clear - GT LE1. lia.
    - (* kind, want *)
      replace ((2 <=? Z.to_N (d_fe d - d_pc d))%N) with true by (symmetry; apply N.leb_le; clear - GT1 CUR; lia).
      cbn [negb]. cbv iota.
      apply implMDA_bind_assocV. rewrite KM.dsl_u8_pure. apply implMDA_pure_bindV. cbv beta.
      rewrite (KM.u8f_in d) by (clear - GT1 CUR; lia).
      rewrite (fst_pairV (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d)) (sd_pc d (d_pc d + 1))),
        (snd_pairV (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d)) (sd_pc d (d_pc d + 1))).
      apply implMDA_bind_assocV. try rewrite KM.dsl_u8_pure. apply implMDA_pure_bindV. cbv beta.
      rewrite (u8f_at_pcV d (d_pc d + 1)) by (clear - GT1; lia).
      replace (d_pc d + 1 + 1) with (d_pc d + 2) by lia.
      rewrite (fst_pairV (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d + 1)) (sd_pc d (d_pc d + 2))),
        (snd_pairV (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d + 1)) (sd_pc d (d_pc d + 2))).
      apply implMDA_bind_assocV. apply A_zallocA.implMDA_getD. cbv beta zeta.
      lazymatch goal with |- context [DSL_KIND_MAX ?L] => replace (DSL_KIND_MAX L) with 64 by reflexivity end.
      pose proof (znth_range (d_prog d) (d_pc d) ltac:(exact FBP)) as KRg.
      pose proof (znth_range (d_prog d) (d_pc d + 1) ltac:(exact FBP)) as WRg.
      set (kind := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d)) in *.
      set (want := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d + 1)) in *.
      set (d2 := sd_pc d (d_pc d + 2)) in *.
      assert (OB1 : d_out_bytes d2 + 239 < 2^63) by (unfold d2; cbn [d_out_bytes sd_pc]; exact OB).
      assert (NF1 : d_n_fail d2 + 1 < 2^63) by (unfold d2; cbn [d_n_fail sd_pc]; exact NF).
      pose proof (udecZ_lenU0 kind) as LN0.
      destruct (Z.le_gt_cases kind 64) as [K64|G64].
      + (* the live count: the want/got line *)
        replace (64 <? kind) with false by (symmetry; apply Z.ltb_ge; exact K64). cbv iota.
        set (got := lengthN (filter (fun e => negb (h_kind e =? 0) && ((kind =? 0) || kind_matches_u (h_kind e) kind)) (d_h d2))).
        assert (EGOT : liveA_count kind (mv_h c) = Z.of_N got).
        { unfold got. assert (EH2 : d_h d2 = d_h d) by reflexivity. rewrite EH2.
          symmetry. apply liveA_count_rel; [exact HS| exact VWH]. }
        assert (GR : 0 <= Z.of_N got <= 16).
        { rewrite <- EGOT. pose proof (liveA_count_range kind (mv_h c)) as LCRg.
          pose proof (hs_rel_length _ _ _ HS) as HSL. rewrite <- HSL, VHL in LCRg. cbn in LCRg. lia. }
        rewrite (neqb_zV want got) by (clear - WRg; lia).
        apply A_zallocA.implMDA_prefix. apply WALK.
        * intros y10 LE. exfalso. rewrite E3, E5 in LE. clear - LE GT1. lia.
        * intros m' y13 y14 _ W. exfalso. rewrite SUBE in W. clear - W K64. lia.
        * intros m' _ _ V1 MU1 WM1 MI1. apply ExecF.evtF_done. cbv beta.
          rewrite E3 in V1.
          pose proof (vpc_closeA F K SPE RNG d st m m' T sv c LA LBL errv (d_pc d + 2) SP MO SPR
                        ltac:(clear - GT1 CUR; lia) V1 MU1 WM1 MI1) as ((c2 & MC2) & SPR2 & PR2).
          fold d2 in MC2.
          rewrite SUBE, SUBK, EGOT, (Z.eqb_sym want (Z.of_N got)).
          pose proof (udecZ_lenU0 want) as LN1. pose proof (udecZ_lenU0 (Z.of_N got)) as LN2.
          destruct (note_s1_premsA F K SPE m' SP) as (NS1 & NS2 & NS3 & NS4).
          unfold lregs0.
          eapply ImplAKit.implMDA_mono.
          { eapply (T_noteV F K SPE RNG d2 st m' T sv c2
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_live
                      _ [PL.PA_u kind; PL.PA_u want; PL.PA_u (Z.of_N got);
                         PL.PA_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.pass_fail (Z.of_N got =? want))]
                      AddrA.d_dsl____str__17 (ac_s1 F) A_TR_VCMP3 [] (Z.of_N got =? want));
              [ exact SP | exact FP | exact MC2 | exact SPR2 | exact SINV | exact FRM
              | exact NS1 | exact NS2 | exact NS3 | exact NS4
              | vm_compute; reflexivity
              | cbn [A_nsiteS.args_staticA A_nsiteS.arg_staticA app];
                split; [split; [clear - KRg; lia| rewrite unsigned_lit by (clear - KRg; lia); apply Z.mod_small; clear - KRg; lia]|];
                split; [split; [clear - WRg; lia| rewrite unsigned_lit by (clear - WRg; lia); apply Z.mod_small; clear - WRg; lia]|];
                split; [split; [clear - GR; lia| rewrite unsigned_lit by (clear - GR; lia); apply Z.mod_small; clear - GR; lia]|];
                split; [apply pf_staticV| exact I]
              | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.pass_fail;
                apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_lines.line_expect_live;
                [clear - KRg; lia| clear - WRg; lia| clear - GR; lia]
              | apply fpc_liveV
              | unfold zlength; rewrite !length_app; unfold udecN;
                unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.pass_fail;
                destruct (Z.of_N got =? want); cbn [length DslBytes.s String.length Ascii.N_of_ascii]; clear - LN0 LN1 LN2; lia
              | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.pass_fail;
                destruct (Z.of_N got =? want);
                repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_udecN
                             | apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
              | exact OB1 | exact NF1
              | apply ret_pc_even; clear; unfold A_TR_VCMP3; lia
              | ].
            (* Orig/: the compare site + 0x4e20: s2 = want, s3 = got *)
            intros RNG' m'' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Q' FP' SPR' HQ.
            eapply (A_tr_VCMP3 RNG' Q' (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) want (Z.of_N got) m'' FR' fc');
              [clear - WRg; lia| clear - GR; lia|].
            apply ExecF.evtF_done. rewrite (Z.eqb_sym want (Z.of_N got)). apply HQ. }
          intros r s' RNG' ms' PO. eapply vpost_earlierA; [exact PR2| exact PO].
      + (* kind > 64: the range line *)
        replace (64 <? kind) with true by (symmetry; apply Z.ltb_lt; exact G64). cbv iota.
        apply A_zallocA.implMDA_prefix. apply WALK.
        * intros y10 LE. exfalso. rewrite E3, E5 in LE. clear - LE GT1. lia.
        * intros m' y13 y14 _ _ V1 MU1 WM1 MI1. apply ExecF.evtF_done. cbv beta.
          rewrite E3 in V1.
          pose proof (vpc_closeA F K SPE RNG d st m m' T sv c LA LBL errv (d_pc d + 2) SP MO SPR
                        ltac:(clear - GT1 CUR; lia) V1 MU1 WM1 MI1) as ((c2 & MC2) & SPR2 & PR2).
          fold d2 in MC2.
          rewrite SUBE.
          destruct (note_s1_premsA F K SPE m' SP) as (NS1 & NS2 & NS3 & NS4).
          unfold lregs0.
          eapply ImplAKit.implMDA_mono.
          { eapply (T_noteV F K SPE RNG d2 st m' T sv c2
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_live_range
                      _ [PL.PA_u kind] AddrA.d_dsl____str__16 (ac_s1 F) A_TR_VUJ [] false);
              [ exact SP | exact FP | exact MC2 | exact SPR2 | exact SINV | exact FRM
              | exact NS1 | exact NS2 | exact NS3 | exact NS4
              | vm_compute; reflexivity
              | cbn [A_nsiteS.args_staticA A_nsiteS.arg_staticA app]; rewrite unsigned_lit by (clear - KRg; lia);
                split; [split; [clear - KRg; lia| apply Z.mod_small; clear - KRg; lia]| exact I]
              | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_lines.line_expect_live_range; clear - KRg; lia
              | apply fpc_live_rangeV
              | unfold zlength; rewrite !length_app; cbn [length DslBytes.s String.length Ascii.N_of_ascii]; clear - LN0; lia
              | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
              | exact OB1 | exact NF1
              | apply ret_pc_even; clear; unfold A_TR_VUJ; lia
              | ].
            intros RNG' m'' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Q' FP' SPR' HQ.
            eapply (A_tr_VUj RNG' Q' (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) m'' FR' fc').
            apply ExecF.evtF_done. apply HQ. }
          intros r s' RNG' ms' PO. eapply vpost_earlierA; [exact PR2| exact PO].
        * intros m' _ W. exfalso. rewrite SUBE in W. clear - W G64. lia.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** the row's tops: the statements' form (A_V_stmts.V_check_stmtA, fixed x11 x13 x14 x15) from the arms' *)
  (* ------------------------------------------------------------------ *)
  Lemma A_V_last_proof :
    A_V_stmts.V_check_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 3.
  Proof.
    intros F K SPE RNG d st m T sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV DC DI ROOM FRM XK PC1 SUB E11 E13 E14 E15.
    subst x11 x13 x14 x15. destruct ROOM as (RM1 & RM2 & RM3).
    change (A_V_stmts.A_V_ENTRY 3) with (vop_targetA 3).
    exact (C_lastA F K SPE RNG d st m T sv x1 x5 x6 x7 x10 x12 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
             SP FP MI SPR SINV FRM PC1
             ltac:(clear - RM2; change (2 ^ 16) with 65536 in RM2; lia) ltac:(clear - RM1; lia)).
  Qed.

  Lemma A_V_live_proof :
    A_V_stmts.V_check_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 4.
  Proof.
    intros F K SPE RNG d st m T sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV DC DI ROOM FRM XK PC1 SUB E11 E13 E14 E15.
    subst x11 x13 x14 x15. destruct ROOM as (RM1 & RM2 & RM3).
    change (A_V_stmts.A_V_ENTRY 4) with (vop_targetA 4).
    exact (C_liveA F K SPE RNG d st m T sv x1 x5 x6 x7 x10 x12 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
             SP FP MI SPR SINV FRM PC1
             ltac:(clear - RM2; change (2 ^ 16) with 65536 in RM2; lia) ltac:(clear - RM1; lia)).
  Qed.
End ArmV23.
