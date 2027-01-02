(*                           (row A_V6_SUB6,                   handed over by               on the     's order of       ;
   api r2          ASAN, pin             (sha256 f60a4cf2 of the stripped twin), lps         ):
   D17b/DUA/Tr2/Seg/A_V6_SUB6_proof.v = the ASan check arm 7 (alloc) of the VM frame: A_V_alloc_proof :
   A_V_stmts.V_check_stmtA .. 7 (entry A_V_ALLOC = target_run+0x2a90; exit the join target_run+0x56cc or the fail tail
   target_run+0x4d40).
   Route: the 11-15         arm D17b/DUA/Sp/A_fr_V1A.v C_allocA (l.783-906), cut from           's e7 base by                
   (                  , counted rules), over
   - the r2 walk D17b/DUA/Tr2/Pf/A_V6_SUB6_walk (A_tr_VAL;              's port of 11-15 A_tr_V2A.A_tr_VAL, with the compare
     label A_tr_VCMP.A_TR_VCMP1), D17b/DUA/Tr2/Pf/A_tr_VCMP (A_tr_VCMP, A_TR_VCMP1);
   - the shared frame pieces D17b/DUA/Tr2/Pf/A_Vfr_lib (vrd_factsA, vpc_closeA, vpost_earlierA, T_noteA, T_shortA) and the
     image-free helpers D17b/DUA/Tr2/Pf/A_Vchk_lib (             ).
   Section hypotheses = 11-15 A_fr_V0A's (l.150-177; the same as A_Vfr_lib's Section), plus exit_kitA (V_check_stmtA's).
   Local pure helpers by     (11-15 A_fr_V1A l.136-157, 195-198: u32_fun_inV, u32f_inV, fpc_allocV).
   r2 edits of the cut text: lregs0's 5th argument is the fake frame base (11-15 passed shadow_of of it); s5 = 1 (11-15's
   0x4010); the short line enters the shared FAIL-note tail A_V_NOTE_FAIL (= A_S06_VOP_wH.A_TR_VS0, target_run+0x2ab4);
   the inline u32 read through ArmKitM2A.dsl_u32_eval and A_Vchk_lib.implMDA_bind_evalA (pointwise; 11-15's dsl_u32_pure
   rewrite used functional extensionality). Symbol plus offset only. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require U_u8 U_u32.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require Import A_S06_VOP_wH A_tr_VCMP A_V6_SUB6_walk.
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
Module U32 := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.U_u32.
Module KM := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM2A.
Module VFR := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf.A_Vfr_lib.

Section ArmV6.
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
                                                                           
Lemma u32_fun_inV : forall fe P pc, 0 <= pc -> pc + 4 <= fe ->
  U32.u32_fun fe P pc = (zbyte_at P pc + 256 * zbyte_at P (pc + 1) + 65536 * zbyte_at P (pc + 2) + 16777216 * zbyte_at P (pc + 3),
                         pc + 4).
Proof.
  intros fe P pc H0 H4. unfold U32.u32_fun, U32.obyte.
  rewrite (proj2 (Z.ltb_lt pc fe)) by lia. cbv beta iota zeta.
  rewrite (proj2 (Z.ltb_lt (pc + 1) fe)) by lia. cbv beta iota zeta.
  rewrite (proj2 (Z.ltb_lt (pc + 1 + 1) fe)) by lia. cbv beta iota zeta.
  rewrite (proj2 (Z.ltb_lt (pc + 1 + 1 + 1) fe)) by lia. cbv beta iota zeta.
  replace (pc + 1 + 1 + 1 + 1) with (pc + 4) by lia. replace (pc + 1 + 1 + 1) with (pc + 3) by lia.
  replace (pc + 1 + 1) with (pc + 2) by lia. reflexivity.
Qed.
Lemma u32f_inV : forall (d : DS), Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d -> d_pc d + 4 <= d_fe d ->
  KM.u32f d = (zbyte_at (to_bytes (d_prog d)) (d_pc d) + 256 * zbyte_at (to_bytes (d_prog d)) (d_pc d + 1)
               + 65536 * zbyte_at (to_bytes (d_prog d)) (d_pc d + 2) + 16777216 * zbyte_at (to_bytes (d_prog d)) (d_pc d + 3),
               sd_pc d (d_pc d + 4)).
Proof.
  intros d FB P0 P4. rewrite (KM.u32f_sim d FB) by lia. rewrite (u32_fun_inV (d_fe d) (to_bytes (d_prog d)) (d_pc d)) by lia.
  set (W := zbyte_at (to_bytes (d_prog d)) (d_pc d) + 256 * zbyte_at (to_bytes (d_prog d)) (d_pc d + 1)
            + 65536 * zbyte_at (to_bytes (d_prog d)) (d_pc d + 2) + 16777216 * zbyte_at (to_bytes (d_prog d)) (d_pc d + 3)).
  rewrite (fst_pairV W (d_pc d + 4)), (snd_pairV W (d_pc d + 4)). reflexivity.
Qed.
  (* ---- from 11-15 A_fr_V1A l.195-198 fpc_allocV (   ) ---- *)
Lemma fpc_allocV : forall a b s,
  PL.fp_calls (length OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_alloc)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_alloc [PL.PA_lu a; PL.PA_lu b; PL.PA_s s] = [].
Proof. intros a b s. vm_compute. reflexivity. Qed.
  (* ---- from 11-15 A_fr_V1A l.783-906 C_allocA ---- *)
  (* ------------------------------------------------------------------ *)
  (** ** C_allocA: sub 7, "expect alloc": got = alloc_this_repeat (                - alloc_base); short | want = dsl_u32
      (inline), the want/got line, the compare (U_fr_vop.V_alloc). Orig/: the compare site is + 0x4a50 (s2 = got,
      s3 = want) *)
  (* ------------------------------------------------------------------ *)
  Lemma C_allocA : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (T : atrsA) (sv : svregs)
      (x1 x5 x6 x7 x10 x12 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivXA F SPE T sv m -> slots_invA F K T -> frm0 fc ->
    1 <= d_pc d -> d_out_bytes d + 239 < 2^63 -> d_n_fail d + 1 < 2^63 ->
    ImplA.implMDA RNG (bindD (vop_checkD psa_so set_so_psa TGT 7) KOKV d) st (VPOST F K SPE RNG T sv m)
      (MS (lregsA F SPE x1 x5 x6 x7 x10 (wz (ac_pay F)) x12 (wz (d_fe d)) (wz (d_pc d - 1)) (wz (d_pc d))
                  x16 x17 x18 x19 x20 x28 x29 x30 x31) FR (wz (vop_targetA 7)) fc None m (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m T sv x1 x5 x6 x7 x10 x12 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV FRM PC1 OB NF.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    assert (MC : MemInvAc librep hp AI glob_shzA F RNG d st m c)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d st m c)); exists LA, LBL, errv; exact MO).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E21 & _).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_prog _ WF) as FBP.
    pose proof (vw_alloc_n _ WF) as RAN. pose proof (vw_alloc_base _ WF) as RAB.
    pose proof AEF as (_ & AEF2 & _).
    assert (PLP : 0 < zlength (d_prog d)) by (clear - CUR PC1; lia).
    pose proof (vrd_factsA F K SPE RNG d st m c SP FP MC PLP)
      as (_ & PRE & PB & _ & _ & _ & RVA & _ & _ & _ & PLO & RPG & RPS & SZP0).
    pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & PP0 & SEP).
    (* the model: vop_checkD's alloc branch, got from the D-state *)
    unfold vop_checkD, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.fr_avail. apply implMDA_bind_assocV. apply implMDA_pure_bindV. cbv beta zeta. cbn [fst snd].
    unfold DSL_VOP_DIGEST, DSL_VOP_COUNT, DSL_VOP_LAST, DSL_VOP_LIVE, DSL_VOP_SLOT, DSL_VOP_OBJ, DSL_VOP_ALLOC.
    cbn [Z.eqb Pos.eqb]. cbv iota.
    apply implMDA_bind_assocV. apply A_zallocA.implMDA_getD. cbv beta zeta.
    assert (EGOT : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.alloc_this_repeat d = (d_alloc_n d - d_alloc_base d) mod 4294967296).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.alloc_this_repeat, m32, ones32. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. reflexivity. }
    assert (GR : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.alloc_this_repeat d < 2^64) by (rewrite EGOT; pose proof (Z.mod_pos_bound (d_alloc_n d - d_alloc_base d) 4294967296); lia).
    change (lregsA F SPE x1 x5 x6 x7 x10 (wz (ac_pay F)) x12 (wz (d_fe d)) (wz (d_pc d - 1)) (wz (d_pc d))
                   x16 x17 x18 x19 x20 x28 x29 x30 x31)
      with (lregs0 (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)
              x1 x5 x6 x7 x10 (wz (ac_pay F)) x12 (wz (d_fe d)) (wz (d_pc d - 1)) (wz (d_pc d))
              x16 x17 x18 x19 x20 x28 x29 x30 x31).
    pose proof (fun Q =>
      A_tr_VAL RNG Q (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) (d_alloc_n d) c
        (to_bytes (d_prog d)) (wz (d_sched32 d)) m FR fc
        x1 x5 x6 x7 x10 (wz (ac_pay F)) x12 (wz (d_fe d)) (wz (d_pc d - 1)) (wz (d_pc d)) x16 x17 x18 x19 x20 x28 x29 x30 x31
        VIM ltac:(clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia) RAN
        V WFC MEMI PB ltac:(unfold to_bytes; rewrite length_map; rewrite E2; reflexivity)
        ltac:(rewrite E3, E5; clear - CUR; lia) ltac:(rewrite E5, E2; clear - CUR; lia) ltac:(clear - PP0; lia)
        ltac:(clear - PLO ALS AAB AB47; unfold ARM_STACK_A in *; lia) SEP SZP0 RVA AEF2
        FP6 RPG RPS FP3) as WALK.
    cbv zeta in WALK.
    destruct (Z.le_gt_cases (d_fe d - d_pc d) 3) as [LE3|GT3].
    - (* short: the "expect alloc short FAIL" line *)
      replace ((4 <=? Z.to_N (d_fe d - d_pc d))%N) with false by (symmetry; apply N.leb_gt; clear - LE3 CUR; lia).
      cbn [negb]. cbv iota.
      apply A_zallocA.implMDA_prefix. apply WALK.
      + intros y10 y12 y13 y14 _. apply ExecF.evtF_done. cbv beta.
        eapply (T_shortV F K SPE RNG d st m T sv c OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_alloc_short
                  _ A_STR29 (wz A_TR_VALC) x5 x6 x7 y10 y12 y13 y14 (wz (d_pc d))
                  x16 x17 x18 x19 x20 (wz 1) x28 x29 x30 x31 FR fc);
          [ exact SP | exact FP | exact MC | exact SPR | exact SINV | exact FRM
          | vm_compute; reflexivity
          | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_lines.line_expect_alloc_short
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app; cbn [length DslBytes.s String.length Ascii.N_of_ascii]; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | exact OB | exact NF ].
      + intros m' y15 y16 y17 GT. exfalso. rewrite E3, E5 in GT. clear - GT LE3. lia.
    - (* want = the inline u32, the want/got line *)
      replace ((4 <=? Z.to_N (d_fe d - d_pc d))%N) with true by (symmetry; apply N.leb_le; clear - GT3 CUR; lia).
      cbn [negb]. cbv iota.
      apply implMDA_bind_assocV.
      (* r2: the inline u32 read pointwise (ArmKitM2A.dsl_u32_eval + A_Vchk_lib.implMDA_bind_evalA; 11-15's dsl_u32_pure
         rewrite used functional extensionality) *)
      eapply implMDA_bind_evalA;
        [ rewrite KM.dsl_u32_eval, (u32f_inV d FBP ltac:(clear - CUR; lia) ltac:(clear - GT3; lia)); reflexivity |].
      cbv beta.
      set (want := zbyte_at (to_bytes (d_prog d)) (d_pc d) + 256 * zbyte_at (to_bytes (d_prog d)) (d_pc d + 1)
                   + 65536 * zbyte_at (to_bytes (d_prog d)) (d_pc d + 2) + 16777216 * zbyte_at (to_bytes (d_prog d)) (d_pc d + 3)).
      assert (WR : 0 <= want < 2^32).
      { unfold want. pose proof (zbyte_at_range (to_bytes (d_prog d)) (d_pc d)) as Z0.
        pose proof (zbyte_at_range (to_bytes (d_prog d)) (d_pc d + 1)) as Z1.
        pose proof (zbyte_at_range (to_bytes (d_prog d)) (d_pc d + 2)) as Z2.
        pose proof (zbyte_at_range (to_bytes (d_prog d)) (d_pc d + 3)) as Z3. clear - Z0 Z1 Z2 Z3. lia. }
      set (got := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.alloc_this_repeat d) in *.
      apply A_zallocA.implMDA_prefix. apply WALK.
      + intros y10 y12 y13 y14 LE. exfalso. rewrite E3, E5 in LE. clear - LE GT3. lia.
      + intros m' y15 y16 y17 _ V1 MU1 WM1 MI1. apply ExecF.evtF_done. cbv beta.
        rewrite E3 in V1.
        pose proof (vpc_closeA F K SPE RNG d st m m' T sv c LA LBL errv (d_pc d + 4) SP MO SPR
                      ltac:(clear - GT3 CUR; lia) V1 MU1 WM1 MI1) as ((c2 & MC2) & SPR2 & PR2).
        rewrite E3, E21. fold want. rewrite <- EGOT. fold got.
        assert (OB1 : d_out_bytes (sd_pc d (d_pc d + 4)) + 239 < 2^63) by (cbn [d_out_bytes sd_pc]; exact OB).
        assert (NF1 : d_n_fail (sd_pc d (d_pc d + 4)) + 1 < 2^63) by (cbn [d_n_fail sd_pc]; exact NF).
        pose proof (udecZ_lenU0 want) as LN1. pose proof (udecZ_lenU0 got) as LN2.
        destruct (note_s1_premsA F K SPE m' SP) as (NS1 & NS2 & NS3 & NS4).
        unfold lregs0.
        eapply ImplAKit.implMDA_mono.
        { eapply (T_noteV F K SPE RNG (sd_pc d (d_pc d + 4)) st m' T sv c2
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_alloc
                    _ [PL.PA_lu want; PL.PA_lu got; PL.PA_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.pass_fail (want =? got))]
                    A_STR30 (ac_s1 F) A_TR_VCMP1 [] (want =? got));
            [ exact SP | exact FP | exact MC2 | exact SPR2 | exact SINV | exact FRM
            | exact NS1 | exact NS2 | exact NS3 | exact NS4
            | vm_compute; reflexivity
            | cbn [A_nsiteS.args_staticA A_nsiteS.arg_staticA app];
              split; [split; [clear - WR; lia| apply unsigned_lit; clear - WR; lia]|];
              split; [split; [exact GR| apply unsigned_lit; exact GR]|];
              split; [apply pf_staticV| exact I]
            | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.pass_fail;
              apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_lines.line_expect_alloc; [clear - WR; lia| exact GR]
            | apply fpc_allocV
            | unfold zlength; rewrite !length_app;
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.pass_fail;
              destruct (want =? got); cbn [length DslBytes.s String.length Ascii.N_of_ascii]; clear - LN1 LN2; lia
            | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.pass_fail;
              destruct (want =? got);
              repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
            | exact OB1 | exact NF1
            | apply ret_pc_even; clear; unfold A_TR_VCMP1; lia
            | ].
          (* Orig/: the compare site + 0x4a50: s2 = got, s3 = want *)
          intros RNG' m'' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Q' FP' SPR' HQ.
          eapply (A_tr_VCMP RNG' Q' (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) got want A_TR_VCMP1 m'' FR' fc');
            [left; reflexivity| exact GR| clear - WR; lia|].
          apply ExecF.evtF_done. rewrite (Z.eqb_sym got want). apply HQ. }
        intros r s' RNG' ms' PO. eapply vpost_earlierA; [exact PR2| exact PO].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** the row's top: the statement's form (A_V_stmts.V_check_stmtA, fixed x11 x13 x14 x15) from the arm's *)
  (* ------------------------------------------------------------------ *)
  Lemma A_V_alloc_proof :
    A_V_stmts.V_check_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 7.
  Proof.
    intros F K SPE RNG d st m T sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV DC DI ROOM FRM XK PC1 SUB E11 E13 E14 E15.
    subst x11 x13 x14 x15. destruct ROOM as (RM1 & RM2 & RM3).
    change (A_V_stmts.A_V_ENTRY 7) with (vop_targetA 7).
    exact (C_allocA F K SPE RNG d st m T sv x1 x5 x6 x7 x10 x12 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
             SP FP MI SPR SINV FRM PC1
             ltac:(clear - RM2; change (2 ^ 16) with 65536 in RM2; lia) ltac:(clear - RM1; lia)).
  Qed.
End ArmV6.
