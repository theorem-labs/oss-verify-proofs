(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzBoundS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ShzHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA ShadowA SASpFrame StackA StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShzArithA ArmReadLemA A_minvA ASpKitSA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpPresSA A_zsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A05_proof_0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LocalCursorA ProgramInputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Section Reader.
Context {rc : runConstT}.
Variable RESV : list (Z * Z).
Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
Variable hp : option zobj -> Z -> Prop.
Variable AI : AMalloc_iface.AMallocIface.

Definition read_facts05 := ProgramInputA.facts hp.

Lemma read_pre05 : forall F FB RNG d0 k d s m c sv,
  ctx05 RESV F FB sv -> state05 librep hp AI F FB RNG d s m c sv -> room05 d0 k d ->
  read_facts05 F RNG d m c.
Proof.
  intros F FB RNG d0 k d s m c sv (AOK & SP & FBK & _) (FP & MC & _) ((AR & LEN) & _ & MF & _).
  pose proof (ArmKitPA.mf_progA _ _ _ MF) as EP.
  assert (LP : 0 < zlength (d_prog d)) by (rewrite EP; exact LEN).
  exact (ProgramInputA.available librep hp AI F FB RNG d s m c AOK SP FBK FP MC LP).
Qed.

Definition read_writes05 (F : actxA) := [(V_A F + 16,V_A F + 24); (ac_s1 F - 16,ac_s1 F)].

Lemma read_choice_writes05 F m m' : munch [(V_A F + 16,V_A F + 24)] m m' -> munch (read_writes05 F) m m'.
Proof. intros H a Ha. apply H. cbn [read_writes05 outside] in *. tauto. Qed.

Local Lemma read_room05 d0 k d pc' : room05 d0 k d -> d_pc d <= pc' <= d_fe d ->
  vm_wf (sd_pc d pc') -> room05 d0 k (sd_pc d pc').
Proof.
  intros (AR & GZ & MF & DI) B WF'. split; [exact AR|]. split; [exact GZ|]. split.
  - destruct MF; constructor; dvcbnA; first [assumption | lia].
  - destruct DI; constructor; first [exact WF' | assumption].
Qed.

Hypothesis LR_FRAME05 : forall m m' d ps LA LBL, librep m d ps LA LBL ->
  (forall a, 0 <= a < 2^64 ->
     ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
      \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
      \/ A_DSLC_LO <= a < A_DSLC_HI
      \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)
                      \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b))
                     /\ a = shadow_of a')) ->
     m' (Mem.wa a) = m (Mem.wa a) /\
     (wview psegsAS m (Mem.wa a) <> None -> wview psegsAS m' (Mem.wa a) <> None)) ->
  arena_blocks_ofA d LA -> librep m' d ps LA LBL.
Hypothesis LR_VM05 : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
  d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
Hypothesis GS_FRAME05 : forall m m', glob_shzSA m ->
  (forall a, ABase.in_ranges (AMalloc_iface.aci AI) a ->
    m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a)) /\
    (wview psegsAS m (Mem.wa (shadow_of a)) <> None -> wview psegsAS m' (Mem.wa (shadow_of a)) <> None)) -> glob_shzSA m'.
Hypothesis ACI_FILE05 : exists iv, In iv (AMalloc_iface.aci AI) /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
Hypothesis ACI_BUF05 : exists iv, In iv (AMalloc_iface.aci AI) /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

Lemma read_advance05 : forall F FB RNG d0 k d s m m' c sv w pv pc',
  ctx05 RESV F FB sv -> state05 librep hp AI F FB RNG d s m c sv -> room05 d0 k d -> handle05 w pv d c ->
  d_pc d <= pc' <= d_fe d -> VAT psegsAS m' (V_A F) (set_pc c pc') ->
  munch (read_writes05 F) m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
  state05 librep hp AI F FB RNG (sd_pc d pc') s m' (set_pc c pc') sv /\ room05 d0 k (sd_pc d pc')
  /\ handle05 w pv (sd_pc d pc') (set_pc c pc') /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'.
Proof.
  intros F FB RNG d0 k d s m m' c sv w pv pc' (AOK & SP & FBK & LEN & _) (FP & MC & (lo & mid & DF) & FK)
         ROOM HND PC VAT' MU WM MI'.
  destruct (LocalCursorA.advance librep hp AI LR_FRAME05 LR_VM05 GS_FRAME05 ACI_FILE05 ACI_BUF05
    F FB RNG d s m m' c sv lo mid pc' 16 AOK SP FBK LEN MC DF FK ltac:(lia) PC VAT' MU WM MI')
    as (MC' & DF' & FK' & PR).
  pose proof MC' as (LA & LBL & er & _ & _ & WF' & _).
  split; [exact (conj FP (conj MC' (conj (ex_intro _ lo (ex_intro _ mid DF')) FK')))|].
  split; [exact (read_room05 d0 k d pc' ROOM PC WF')|]. split; [|exact PR].
  destruct w as [[[[slot hn] z] ds]|]; exact HND.
Qed.
End Reader.
