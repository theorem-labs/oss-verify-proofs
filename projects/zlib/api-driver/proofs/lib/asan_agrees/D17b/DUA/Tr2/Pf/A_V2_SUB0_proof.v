(*                          (                ; api r2          ASAN, pin                     , lps         ): the PROOF of row
   A_V2_SUB0 = A_V_stmts.V_check_stmtA 1 (the VM check "digest", entry target_run+0xacc; statement D17b/DUA/Tr2/Seg/A_V_stmts.v
   of              ,         ). Module OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf.A_V2_SUB0_proof.
   Over               's A_Vfr_lib v1 (33721701: T_noteA, T_shortA over A_SegBase.jregsA with s4 = 1; vrd_factsA, closeVS,
   vpost_earlierA) and my ArmKitM2A (          u32_simA, u32f_range, u64f, dsl_u64_eval).
   Route: the 11-15 ASan         D17b/DUA/Sp/A_fr_V1A.v (replay 0): the image-free helpers l.77-133 and u64_simA l.200-233
   (only C_digestA uses u64_simA, so it lives here,                  ), C_digestA l.481-614; the r2 changes:
   - the walks: my D17b/DUA/Tr2/Pf/A_V2_SUB0_wF (A_tr_VDG / A_tr_VDGr),               's A_tr_VCMP (the compare site
     A_TR_VCMP1 = +0x47a8),              's A_S06_VOP_wH (the short tail A_TR_VS0 / A_TR_VSJ, the fail tail A_TR_VF);
   - the register file A_tr_J.lregs0 takes the fake frame's base (11-15: its shadow); the arm sets s4 := 1 (the r2 fail
     tail stores s4 as V.failed), so the short / note states carry (wz 1) at x20;
   - dsl_u64 is read by KM.dsl_u64_eval and A_Vchk_lib.implMDA_bind_evalA (pointwise; 11-15 rewrote with the function
     equality dsl_u64_pure, which rests on functional_extensionality);
   - the statement: V_check_stmtA's premises (dconstA, dinv, aroomA, exit_kitA, the sub byte, x11 / x13 / x14 / x15 fixed)
     are those of 11-15 arm_okV 1 plus facts this arm does not use; aroomA gives the two headroom bounds.
   Section hypotheses: A_Vfr_lib's = the 11-15 A_fr_V0A.v l.150-177 list (frame laws LR_FRAME / LR_VM / GS_FRAME, the
   heap / runtime cells ACI_*, GS_SHO, the note site's callee contracts FREL RTMS HSM0 HSM VSN FWR FFLAG), nothing else.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2 SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface MonadF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA ImplAKit FrameA FrameOccA Callee6a CalleeSnp6a CalleeFw6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Printf_model Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require U_u8 U_u32 H_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpInv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import ASpPure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpPres. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpClose.   (* afrag_openA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_nsiteS A_vop_u64F ArmKitM2A A_zallocA.   (* A_zallocA: implMDA_prefix / implMDA_getD *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslRunD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_J.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require Import A_S06_VOP_wH A_tr_VCMP A_V2_SUB0_wF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_V_stmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require Import A_Vchk_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_Vfr_lib.   (* LAST: the shared VM-frame pieces *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Module PL := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.
Module HU := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.H_u16.
Module U32 := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.U_u32.
Module VU := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_vop_u64F.
Module KM := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM2A.
Module AVF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf.A_Vfr_lib.

(* ------------------------------------------------------------------ *)
(** ** image-free helpers (11-15 A_fr_V1A.v l.77-133, the digest arm's) *)
(* ------------------------------------------------------------------ *)
Lemma hex_aux_lenV : forall k v acc, length (hex_aux k v acc) = (k + length acc)%nat.
Proof. induction k as [|k IH]; intros v acc; cbn [hex_aux]; [reflexivity|]. rewrite IH. cbn [length]. lia. Qed.
Lemma hex16_lenV : forall v, length (hex16 v) = 16%nat.
Proof. intros v. unfold hex16. rewrite hex_aux_lenV. reflexivity. Qed.

(** the pass / FAIL argument of the want/got line: its slot holds .str.7 / .str.8 *)
Lemma pf_staticV : forall ok : bool,
  A_nsiteS.strs_hasA (bv_unsigned (Z_to_bv 64 (if ok then AddrA.d_dsl____str__7 else AddrA.d_dsl____str__8)))
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.pass_fail ok) = true.
Proof. intros [|]; vm_compute; reflexivity. Qed.

(** the want/got line calls no float conversion, whatever the values *)
Lemma fpc_digestV : forall a b s,
  PL.fp_calls (length OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_digest)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_digest [PL.PA_lu a; PL.PA_lu b; PL.PA_s s] = [].
Proof. intros a b s. vm_compute. reflexivity. Qed.

(** a u32 read as two u16 reads *)
Lemma u32_fun_u16V : forall fe P pc,
  U32.u32_fun fe P pc = (fst (HU.u16_fun fe P pc) + 65536 * fst (HU.u16_fun fe P (snd (HU.u16_fun fe P pc))),
                         snd (HU.u16_fun fe P (snd (HU.u16_fun fe P pc)))).
Proof.
  intros fe P pc. unfold U32.u32_fun, HU.u16_fun.
  destruct (U32.obyte fe P pc) as [a p1]. cbn [fst snd].
  destruct (U32.obyte fe P p1) as [b p2]. cbn [fst snd].
  destruct (U32.obyte fe P p2) as [c p3]. cbn [fst snd].
  destruct (U32.obyte fe P p3) as [e p4]. cbn [fst snd].
  f_equal. lia.
Qed.

(** the model's u64 read as its two u32 reads, through the pair (11-15 l.121-133) *)
Lemma u64f_eqV : forall (d : DS),
  KM.u64f d = (fst (KM.u32f d) + 4294967296 * fst (KM.u32f (snd (KM.u32f d))), snd (KM.u32f (snd (KM.u32f d)))).
Proof. intros d. reflexivity. Qed.
Lemma u64f_fstV : forall (d : DS), fst (KM.u64f d) = fst (KM.u32f d) + 4294967296 * fst (KM.u32f (snd (KM.u32f d))).
Proof. intros d. rewrite (u64f_eqV d). exact (fst_pairV _ _). Qed.
Lemma u64f_sndV : forall (d : DS), snd (KM.u64f d) = snd (KM.u32f (snd (KM.u32f d))).
Proof. intros d. rewrite (u64f_eqV d). exact (snd_pairV _ _). Qed.

(** dsl_vop_u64's value and record (four u16 reads) vs the model's dsl_u64 (two u32 reads) (11-15 l.200-233) *)
Lemma u64_simA : forall (hp : option DslZlib.zobj -> Z -> Prop) PAY CFG (d : DS) c,
  vm_rel hp PAY CFG d c -> vm_wf d ->
  fst (KM.u64f d) = VU.u64_val4 c (to_bytes (d_prog d))
  /\ vm_rel hp PAY CFG (snd (KM.u64f d)) (VU.vu4 c (to_bytes (d_prog d))) /\ vm_wf (snd (KM.u64f d))
  /\ snd (KM.u64f d) = sd_pc d (d_pc (snd (KM.u64f d))) /\ 0 <= fst (KM.u64f d) < 2^64.
Proof.
  intros hp PAY CFG d c REL WF.
  pose proof (vw_prog _ WF) as FB. pose proof (vw_cur _ WF) as CUR.
  pose proof (KM.u32f_range d FB ltac:(lia)) as (_ & PR1 & ES1).
  pose proof (KM.u32_simA hp PAY CFG d c REL WF) as (V1 & R1 & W1 & _ & _ & B1).
  assert (EP : d_prog (snd (KM.u32f d)) = d_prog d) by (rewrite ES1; cbn [d_prog sd_pc]; reflexivity).
  pose proof (vw_cur _ W1) as CUR1.
  pose proof (KM.u32f_range (snd (KM.u32f d)) ltac:(rewrite EP; exact FB) ltac:(lia)) as (_ & PR2 & ES2).
  pose proof (KM.u32_simA hp PAY CFG _ _ R1 W1) as (V2 & R2 & W2 & _ & _ & B2).
  rewrite EP in V2, R2.
  assert (EV4 : VU.vu4 c (to_bytes (d_prog d))
                = set_pc (set_pc c (U32.u32_pc c (to_bytes (d_prog d))))
                         (U32.u32_pc (set_pc c (U32.u32_pc c (to_bytes (d_prog d)))) (to_bytes (d_prog d)))).
  { unfold VU.vu4, VU.vu3, VU.vu2, VU.vu1, HU.u16_pc, U32.u32_pc. vmcbn. rewrite !u32_fun_u16V. reflexivity. }
  assert (EW : VU.u64_val4 c (to_bytes (d_prog d))
               = U32.u32_val c (to_bytes (d_prog d))
                 + 4294967296 * U32.u32_val (set_pc c (U32.u32_pc c (to_bytes (d_prog d)))) (to_bytes (d_prog d))).
  { unfold VU.u64_val4, VU.vu3, VU.vu2, VU.vu1, HU.u16_val, HU.u16_pc, U32.u32_val, U32.u32_pc. vmcbn.
    rewrite !u32_fun_u16V. cbn [fst snd]. lia. }
  rewrite (u64f_fstV d), (u64f_sndV d).
  split; [rewrite EW, V1, V2; reflexivity|].
  split; [rewrite EV4; exact R2|].
  split; [exact W2|].
  split.
  { transitivity (sd_pc (snd (KM.u32f d)) (d_pc (snd (KM.u32f (snd (KM.u32f d)))))); [exact ES2|].
    generalize (d_pc (snd (KM.u32f (snd (KM.u32f d))))). intros q. rewrite ES1. apply KM.sd_pc_sd_pc. }
  clear - B1 B2. lia.
Qed.

Section ProofA.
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
  (** the exit path's cells: a Variable of V_check_stmtA, unused by this arm *)
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation TGT := (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation MINV := (MemInvA librep hp AI glob_shzA).
  #[local] Abbreviation PRES F SPE := (presFA AI F (winFA F SPE)).
  (* the 11-15 A_fr_V0A.v l.150-177 list, word for word in A_Vfr_lib's r2 form *)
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

  (* A_Vfr_lib v1's closed-Section argument lists (                     ): T_noteA / T_shortA take all the hypotheses
     in 11-15 order; closeVS the frame laws; vrd_factsA / vpost_earlierA the four variables *)
  #[local] Abbreviation VPOST := (vpostA librep hp AI glob_shzA).
  #[local] Abbreviation T_shortV := (AVF.T_shortA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_DSLC ACI_ERRNO ACI_GOTSTD
                                ACI_STDC ACI_AUXV ACI_FILE ACI_BUF GS_SHO FREL RTMS HSM0 HSM VSN FWR FFLAG).
  #[local] Abbreviation T_noteV := (AVF.T_noteA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_DSLC ACI_ERRNO ACI_GOTSTD
                               ACI_STDC ACI_AUXV ACI_FILE ACI_BUF GS_SHO FREL RTMS HSM0 HSM VSN FWR FFLAG).
  #[local] Abbreviation closeVSV := (AVF.closeVS librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF).
  #[local] Abbreviation vrd_factsV := (AVF.vrd_factsA librep hp AI glob_shzA).
  #[local] Abbreviation KOKV := (fun ok : bool => if ok then DslPrimD.ret tt else OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.chk_fail).

  (* ------------------------------------------------------------------ *)
  (** ** C_digestA (11-15 l.481-614): sub 1, "expect digest": short | want = dsl_vop_u64, got = V.digest, the
      hex16/hex16 line, the compare at A_TR_VCMP1 (s2 = got, s3 = want) *)
  (* ------------------------------------------------------------------ *)
  Lemma C_digestA : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (T : atrsA) (sv : svregs)
      (x1 x5 x6 x7 x10 x12 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivXA F SPE T sv m -> slots_invA F K T -> frm0 fc ->
    d_out_bytes d + 239 < 2^63 -> d_n_fail d + 1 < 2^63 ->
    ImplA.implMDA RNG (bindD (vop_checkD psa_so set_so_psa TGT 1) KOKV d) st (VPOST F K SPE RNG T sv m)
      (MS (lregsA F SPE x1 x5 x6 x7 x10 (wz (ac_pay F)) x12 (wz (d_fe d)) (wz (d_pc d - 1)) (wz (d_pc d))
                  x16 x17 x18 x19 x20 x28 x29 x30 x31) FR (wz (vop_targetA 1)) fc None m (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m T sv x1 x5 x6 x7 x10 x12 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV FRM OB NF.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    assert (MC : MemInvAc librep hp AI glob_shzA F RNG d st m c)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d st m c)); exists LA, LBL, errv; exact MO).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E24 & _).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN.
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'.
    (* the stack below the frame base (dsl_vop_u64's) *)
    assert (STK1 : stk psegs m (ac_lo F) (ac_s1 F)).
    { destruct STK as (K0 & K1 & K2). split; [exact K0|]. split; [clear - K1 ESP'; lia|]. intros a Ha. apply K2. clear - Ha ESP'. lia. }
    (* the model: vop_checkD's digest branch *)
    unfold vop_checkD, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.fr_avail. apply implMDA_bind_assocV. apply implMDA_pure_bindV. cbv beta zeta. cbn [fst snd].
    unfold DSL_VOP_DIGEST. cbn [Z.eqb Pos.eqb]. cbv iota.
    change (lregsA F SPE x1 x5 x6 x7 x10 (wz (ac_pay F)) x12 (wz (d_fe d)) (wz (d_pc d - 1)) (wz (d_pc d))
                   x16 x17 x18 x19 x20 x28 x29 x30 x31)
      with (lregs0 (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)
              x1 x5 x6 x7 x10 (wz (ac_pay F)) x12 (wz (d_fe d)) (wz (d_pc d - 1)) (wz (d_pc d))
              x16 x17 x18 x19 x20 x28 x29 x30 x31).
    destruct (Z.le_gt_cases (d_fe d - d_pc d) 7) as [LE7|GT7].
    - (* short: the "expect digest short FAIL" line *)
      replace ((8 <=? Z.to_N (d_fe d - d_pc d))%N) with false by (symmetry; apply N.leb_gt; clear - LE7 CUR; lia).
      cbn [negb]. cbv iota.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
      apply (A_tr_VDG RNG _ (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) (d_fe d) (d_pc d) c m FR fc);
        [ exact VIM
        | clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia
        | clear - CUR; lia | clear - CUR PLEN; unfold zlength in *; lia
        | exact V | exact FP6 | exact FP3 | | ].
      2:{ intros GT. exfalso. clear - LE7 GT. lia. }
      intros y10 _. apply ExecF.evtF_done. cbv beta.
      (* T_shortA v1: x20 is vacuous (s4 = wz 1 in its state), x21 = wz 1 (lregs0's s5) *)
      eapply (T_shortV F K SPE RNG d st m T sv c OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_digest_short
                _ AddrA.d_dsl____str__5 x1 x5 x6 x7 y10 x12 (wz (d_fe d - d_pc d)) (wz (d_pc d - 1)) (wz (d_pc d))
                x16 x17 x18 x19 (wz 1) (wz 1) x28 x29 x30 x31 FR fc);
        [ exact SP | exact FP | exact MC | exact SPR | exact SINV | exact FRM
        | vm_compute; reflexivity
        | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_lines.line_expect_digest_short
        | vm_compute; reflexivity
        | unfold zlength; rewrite !length_app; cbn [length DslBytes.s String.length Ascii.N_of_ascii]; lia
        | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
        | exact OB | exact NF ].
    - (* the u64 want, V.digest, the line, the compare *)
      replace ((8 <=? Z.to_N (d_fe d - d_pc d))%N) with true by (symmetry; apply N.leb_le; clear - GT7 CUR; lia).
      cbn [negb]. cbv iota.
      apply implMDA_bind_assocV.
      (* r2: the u64 read pointwise (no function equality) *)
      eapply (implMDA_bind_evalA RNG _ _ d (fst (KM.u64f d)) (snd (KM.u64f d)) st);
        [ rewrite KM.dsl_u64_eval; destruct (KM.u64f d); reflexivity | ].
      apply implMDA_bind_assocV. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_getD. cbv beta zeta.
      assert (PLP : 0 < zlength (d_prog d)) by (clear - CUR GT7; lia).
      pose proof (vrd_factsV F K SPE RNG d st m c SP FP MC PLP)
        as (_ & PRE & PB & SHB0 & SZV & SZP & RVA & RPA & _ & PL0 & PLO & RPG & RPS & _).
      pose proof (u64_simA hp (ac_pay F) (ac_cfg F) d c REL WF) as (EW & R4 & W4 & ES4 & WR).
      assert (EG : mv_digest c = d_digest (snd (KM.u64f d))) by (rewrite ES4; cbn [d_digest sd_pc]; exact E24).
      pose proof (vw_digest _ W4) as GR.
      (* the machine: the arm's entry, dsl_vop_u64 *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
      apply (A_tr_VDG RNG _ (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) (d_fe d) (d_pc d) c m FR fc);
        [ exact VIM
        | clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia
        | clear - CUR; lia | clear - CUR PLEN; unfold zlength in *; lia
        | exact V | exact FP6 | exact FP3 | | ].
      { intros y10 LE. exfalso. clear - LE GT7. lia. }
      intros _. unfold lregs0.
      eapply ExecF.evtF_cut.
      { change (Z_to_bv 64 AddrA.f_dsl_vop_u64) with (Z_to_bv 64 VU.A_DSL_VOP_U64).
        apply (VU.A_vop_u64F_spec RNG (ac_s1 F) (V_A F) c (to_bytes (d_prog d)) (ac_lo F) m FR fc);
          [ exact V | exact PB | exact MEMI | exact PRE | exact STK1
          | clear - ALS ESP'; unfold ARM_STACK_A in *; lia
          | clear - ALO; lia
          | right; clear - VF ALS ESP'; unfold VSIZE, ARM_STACK_A in *; lia
          | exact PLO | exact PL0 | exact SHB0 | exact SZV | exact SZP | exact RVA | exact RPA | exact VIM
          | eapply ExecF.rng_sub'; [exact FP1| clear - TOP ALS ESP'; unfold ARM_STACK_A in *; lia]
          | exact FP3 | exact FP6 | exact FP7 | exact RPG | exact RPS ]. }
      intros ms2 (y11 & y12 & y13 & y14 & y15 & y16 & y17 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & SHB2 & SZV2 & SZP2).
      replace (ret_pc (Z_to_bv 64 A_TR_VDGR)) with (Z_to_bv 64 A_TR_VDGR)
        by (symmetry; apply ret_pc_even; clear; unfold A_TR_VDGR; lia).
      rewrite <- EW, EG.
      apply (A_tr_VDGr RNG _ (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)
               (fst (KM.u64f d)) (d_digest (snd (KM.u64f d))) m2 FR fc); [exact WR| exact GR|].
      apply ExecF.evtF_done. cbv beta.
      (* the invariant at the read's end *)
      assert (CL : MINV F RNG (snd (KM.u64f d)) st m2 /\ sprivXA F SPE T sv m2 /\ PRES F SPE m m2).
      { eapply (closeVSV F K SPE RNG d (snd (KM.u64f d)) st m m2 T sv c (VU.vu4 c (to_bytes (d_prog d))) LA LBL errv 16 24 48
                  SP MO SPR MU2 WM2 MI2 ST2);
          [ lia | lia | lia | lia | exact V2 | exact R4 | exact W4
          | unfold VU.vu4, VU.vu3, VU.vu2, VU.vu1; vmcbn; reflexivity
          | unfold VU.vu4, VU.vu3, VU.vu2, VU.vu1; vmcbn; reflexivity
          | rewrite ES4; dvcbnA; reflexivity.. ]. }
      destruct CL as ((c2 & MC2) & SPR2 & PR2).
      assert (OB1 : d_out_bytes (snd (KM.u64f d)) + 239 < 2^63) by (rewrite ES4; cbn [d_out_bytes sd_pc]; exact OB).
      assert (NF1 : d_n_fail (snd (KM.u64f d)) + 1 < 2^63) by (rewrite ES4; cbn [d_n_fail sd_pc]; exact NF).
      destruct (note_s1_premsA F K SPE m2 SP) as (NS1 & NS2 & NS3 & NS4).
      unfold lregs0.
      eapply ImplAKit.implMDA_mono.
      { eapply (T_noteV F K SPE RNG (snd (KM.u64f d)) st m2 T sv c2
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_digest
                  _ [PL.PA_lu (fst (KM.u64f d)); PL.PA_lu (d_digest (snd (KM.u64f d)));
                     PL.PA_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.pass_fail
                                (fst (KM.u64f d) =? d_digest (snd (KM.u64f d))))]
                  AddrA.d_dsl____str__6 (ac_s1 F) A_TR_VCMP1 []
                  (fst (KM.u64f d) =? d_digest (snd (KM.u64f d))));
          [ exact SP | exact FP | exact MC2 | exact SPR2 | exact SINV | exact FRM
          | exact NS1 | exact NS2 | exact NS3 | exact NS4
          | vm_compute; reflexivity
          | cbn [A_nsiteS.args_staticA A_nsiteS.arg_staticA app];
            split; [split; [exact WR| apply unsigned_lit; exact WR]|];
            split; [split; [exact GR| apply unsigned_lit; exact GR]|];
            split; [apply pf_staticV| exact I]
          | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.pass_fail;
            apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_lines.line_expect_digest; [exact WR| exact GR]
          | apply fpc_digestV
          | unfold zlength; rewrite !length_app, !hex16_lenV;
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.pass_fail;
            destruct (fst (KM.u64f d) =? d_digest (snd (KM.u64f d))); cbn [length DslBytes.s String.length Ascii.N_of_ascii]; lia
          | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.pass_fail;
            destruct (fst (KM.u64f d) =? d_digest (snd (KM.u64f d)));
            repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_hex16| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | exact OB1 | exact NF1
          | apply ret_pc_even; clear; unfold A_TR_VCMP1; lia
          | ].
        (* the compare site + 0x47a8: s2 = got, s3 = want (T_noteA v1's WAY: no y20 binder, s4 = wz 1) *)
        intros RNG' m' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Q' FP' SPR' HQ.
        (* A_tr_VCMP v2 (        , 11-15 form over A_tr_J.lregs0; the 5th argument is the fake frame base ac_fr F) *)
        eapply (A_tr_VCMP RNG' Q' (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)
                  (d_digest (snd (KM.u64f d))) (fst (KM.u64f d)) A_TR_VCMP1 m' FR' fc');
          [left; reflexivity| exact GR| exact WR|].
        apply ExecF.evtF_done. rewrite (Z.eqb_sym (d_digest (snd (KM.u64f d))) (fst (KM.u64f d))). apply HQ. }
      intros r s' RNG' ms' PO. eapply (AVF.vpost_earlierA librep hp AI glob_shzA); [exact PR2| exact PO].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** the row: V_check_stmtA 1 *)
  (* ------------------------------------------------------------------ *)
  Theorem A_V2_SUB0_proof : V_check_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 1.
  Proof.
    unfold V_check_stmtA.
    intros F K SPE RNG d st m T sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV DC DI ROOM FRM XK PC1 SUB E11 E13 E14 E15.
    subst x11 x13 x14 x15.
    destruct ROOM as (RM1 & RM2 & RM3).
    apply (C_digestA F K SPE RNG d st m T sv x1 x5 x6 x7 x10 x12 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc);
      [ exact SP | exact FP | exact MI | exact SPR | exact SINV | exact FRM | clear - RM2; lia | clear - RM1; lia ].
  Qed.
End ProofA.
