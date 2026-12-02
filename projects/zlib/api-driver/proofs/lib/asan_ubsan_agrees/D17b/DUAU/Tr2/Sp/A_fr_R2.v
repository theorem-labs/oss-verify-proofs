(*              published path D17b/DUAU/Tr2/Sp/A_fr_R2.v (module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_fr_R2); generated from my src/AU_fr_R2.v by               (re-root from the private root only: Require lines, qualified names, file names in comments) *)
(*                        (api r2         , ASAN+UBSAN pin                     , lps         ):                           ,                
   11-15 ASan+UBSan text D17b/Both/DUA/Sp/A_fr_R2.v (            unreplayed edition, md5                                 ) by                                e1 (           
   copy: Both/DUA/Sp -> DUAU/Tr2/Sp): module paths first (D17b/Both -> D17b/DUAU/Tr2, AddrA -> AddrAU, DAImg -> DAUImg,
   DU/Sp/USpFrame, USpInv -> DU/Tr2/PSpFrame, PSpInv); the r2 frame changes are by hand, listed below. *)
(*                             (      ): over                                                              2 border Require(s) re-pointed at the twin's D17b/ texts, 2 line(s) changed; nothing else differs *)
(* b6 (                ), seat of               the both twin of                  (template md5 of the      tree's                 ): A NEW SHAPE (OLD / NEW row 34, ruled YES): the state at a dsl_zalloc entry of dsl_begin (RentA) and the three step lemmas r_step1A .. 3A, each: r_zallocA (A_fr_R), then my walk A_tr_Rblk (the store of the scratch static and the next call). The template's fresh_blockA has no both form (the block walk's premises are dsl_zalloc's own). TWO heads more than the template: rstab_scA (RstabA, the heap list and presFA across the one-cell store of a scratch static) and r_stepkA (the three steps as one lemma over k = 1, 2, 3; r_step1A .. 3A are its instances) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Stdio_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpInv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpKitB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpKitR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrags.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_zalloc_specA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_tr_R A_fr_R.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmReadA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts DslMonad VmCells VmRepA ArmSpecA DslRunD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Local Notation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng.
Local Notation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le.
Local Notation rd_keep := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs).
Local Notation wz z := (Z_to_bv 64 z).

(**     local copies (same names; 11-15 texts whose AU twins are not placed yet): A_sitesA.v l.78-92 zgrowA_c / zgrowA_rel /
    zgrowA_wf (               ), ASpKitE0.v l.106 fpA_monoA (               ) *)
Definition zgrowA_c (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (A t : Z) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_arena c A (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_live c + t).

Lemma zgrowA_rel : forall hp PAY CFG (d : DS) c p A t,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vm_rel hp PAY CFG d c -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vm_rel hp PAY CFG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA d p t) (zgrowA_c c A t).
Proof.
  intros hp PAY CFG d c p A t REL. pose proof REL as RR. unfold vm_rel in RR |- *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA, zgrowA_c. dvcbnA_in RR. dvcbnA. vmcbn_in RR. vmcbn.
  repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. repeat split; try assumption. lia.
Qed.

Lemma zgrowA_wf : forall (d : DS) p t, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vm_wf d -> 0 <= t -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_live d + t <= 4194304 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vm_wf (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA d p t).
Proof.
  intros d p t WF T0 TL. destruct WF; constructor;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA; dvcbnA; try assumption. lia.
Qed.

(** ASpKitW.v l.61 stk_wmono_hi (            ; its published AU text          does not build over l0bh yet) *)
Lemma stk_wmono_hi {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} : forall m m' lo hi, stk psegs m lo hi -> wmono psegs m m' -> AddrAU.img_hi <= lo -> stk psegs m' lo hi.
Proof.
  intros m m' lo hi (S0 & S1 & S2) WM HI. split; [exact S0|]. split; [exact S1|].
  intros a Ha. destruct (S2 a Ha) as (WV & b & Hb). pose proof (WM _ WV) as WV'.
  split; [exact WV'|].
  rewrite ref_mrd_overlay by (rewrite Mem.wa_unsigned by lia; lia).
  rewrite ref_wview_overlay in WV' by (rewrite Mem.wa_unsigned by lia; lia).
  destruct (m' (Mem.wa a)) as [b'|]; [eexists; reflexivity| contradiction].
Qed.

Lemma fpA_monoA : forall F RNG RNG', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG RNG' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.fpA F RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.fpA F RNG'.
Proof.
  intros F RNG RNG' LE (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
  split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; eassumption|].
  split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; eassumption|].
  split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; eassumption|].
  split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; eassumption|].
  split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.afake_rng_mono; eassumption|].
  split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; eassumption|].
  split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; eassumption|].
  split; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; eassumption.
Qed.

Section FrR2A.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> Prop.
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Hypothesis dsl_zalloc_specA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_zalloc_specA_r2.dsl_zalloc_specA_r2_stmt AI RESV.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a))
       /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis GS_SPINE : forall m, glob_shzA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.SpineStmtA.glob_shzS m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO).
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.RAUXV_CELL /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis PENV_ZK : forall F LB sp m m' L RNG st LB0 L' RNG' st' LB',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actx_siteA F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zpresA AI LB sp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F) m m' ->
    AHEAPa L RNG st LB0 m -> AHEAPa L' RNG' st' LB' m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_m m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_m m'.

  #[local] Abbreviation RSTAB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitR.RstabA glob_shzA).

  Lemma implMDA_put_bindA : forall {B} RNG (d' : DS) (k : unit -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj B) (d : DS) s Q ms,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (k tt d') s Q ms -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.putD d') k d) s Q ms.
  Proof.
    intros B RNG d' k d s Q ms H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.putD.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_bind RNG _ _ s (fun p s' RNG' ms' => p = (tt, d') /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. auto.
    - intros p s' RNG' ms' (-> & -> & -> & ->). exact H.
  Qed.

  (** a dsl_zalloc entry of dsl_begin: ra and the request n in a1; the spine's state with [LA] granted, V's record, the
      sc_* cells, the heap list, presFA from the fragment's entry [m0] *)
  Definition RentA (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actxA) (K : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.spconst) (SPE : Z) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.trslotsA) (sv : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.svregs) (m0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) (RNG0 : footprint)
      (ra n L : Z) (LA : list ablk3) (w1 w2 w3 w4 armed : Z) (d : DS) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (RNG : footprint)
      (ms : machine_state) : Prop :=
    fp_le RNG0 RNG /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.fpA F RNG /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_live d = L
    /\ exists (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (y5 y6 y7 y12 y13 y14 y15 y16 y17 x18 x19 x20 x22 x25 y28 y29 y30 y31 : word) (FR : bvmap 5 word) (fc : bv 32)
              (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem),
      ms = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_fr_R.rzregs F SPE ra n y5 y6 y7 y12 y13 y14 y15 y16 y17 x18 x19 x20 x22 x25 y28 y29 y30 y31) FR
              (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_tr_R.A_TR_ZALLOC) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc
      /\ RSTAB F SPE RNG d st m s sv LA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_arena c) armed
      /\ (forall b, In b LA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b)
                               /\ 16 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F) c /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc_wf c /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vm_rel hp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_pay F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_cfg F) d c /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vm_wf d
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_in [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz w1)] /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_out [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz w2)]
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_dict [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz w3)] /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_win [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz w4)]
      /\ AHEAPa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m st) (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lb F ++ LA) ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) m
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.presFA AI F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.winFA F SPE) m0 m.

  Lemma set_arena_wfA : forall v a l, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc_wf v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.zu64 a -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.zu64 l -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc_wf (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_arena v a l).
  Proof. intros v a l WF ZA ZL. destruct WF; split; cbn; assumption. Qed.

  (** the spine's state, the heap list and presFA across the store of one scratch static (a cell of dsl.c's data) *)
  Lemma rstab_scA : forall F K SPE RNG (d : DS) st (m m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) s sv LA head armed (SC : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.spctx_okA F K SPE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_in <= SC -> SC <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_win ->
    (forall b, In b LA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b)
                          /\ 16 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b) ->
    RSTAB F SPE RNG d st m s sv LA head armed ->
    AHEAPa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m st) (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lb F ++ LA) ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(SC, SC + 8)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' ->
    RSTAB F SPE RNG d st m' s sv LA head armed
    /\ AHEAPa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m st) (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lb F ++ LA) ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) m'
    /\ (forall m0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.presFA AI F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.winFA F SPE) m0 m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.presFA AI F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.winFA F SPE) m0 m').
  Proof.
    intros F K SPE RNG d st m m' s sv LA head armed SC SP SCL SCH BLA RS HP MU WM MI'.
    pose proof SP as (AOK & FK5 & ES1 & ESP & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3b & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (SPA : 1024 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    unfold ARM_STACK_A in ALS.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKF.
    pose proof RS as (CH & PZ & AR & ARMC & FAR & IH & SZV & BASE & VHU & SPR).
    pose proof BASE as (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB
                        & GLOBS & SHWD & PENV).
    set (LB := map to_ablock (ac_lb F ++ LA) ++ ac_fk F) in *.
    (* every address outside the cell keeps its byte and its writability *)
    assert (KO : forall x, 0 <= x < 2^64 -> (x < SC \/ SC + 8 <= x) -> rd_keep m m' x).
    { intros x Hx O. apply A_zallocA.rd_keep_eq; [apply MU; rewrite Mem.wa_unsigned by lia; cbn [outside]; split; [lia| exact I]
                                                 | apply WM]. }
    assert (KSH : forall a', 0 <= a' < 2^47 -> rd_keep m m' (shadow_of a')).
    { intros a' Ha'. pose proof (div8_bounds a') as D8. apply KO; rewrite shadow_of_div; unfold SHB; lia. }
    assert (KS : forall x, ac_sp F <= x < 2^47 -> rd_keep m m' x) by (intros x Hx; apply KO; lia).
    assert (KI : forall iv x, In iv CI -> fst iv <= x < snd iv -> ~ (AddrAU.d_sc_in <= x < AddrAU.d_sc_win + 8) -> rd_keep m m' x).
    { intros iv x IN Hx NS. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as H0.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as H1.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in H1. apply KO; lia. }
    assert (KF : forall x, ac_fr F <= x < ac_fr F + 2048 -> ~ (V_A F + 176 <= x < V_A F + 192) -> rd_keep m m' x)
      by (intros x Hx NV; apply KO; lia).
    assert (BLO : forall b, In b (ac_lb F ++ LA) -> AddrAU.img_hi <= ab3_addr b /\ 0 <= ab3_size b /\ ab3_addr b + ab3_size b <= ATOP).
    { intros b Hb. assert (IN : In (to_ablock b) LB) by (subst LB; apply in_or_app; left; apply in_map; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (BB0 & BB2 & BB1).
      destruct b as [[q A0] n0]. unfold ab3_addr, ab3_size. cbn [to_ablock fst snd
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in *.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BB0. lia. }
    assert (KB : forall b x, In b (ac_lb F ++ LA) -> ab3_addr b <= x < ab3_addr b + ab3_size b -> rd_keep m m' x)
      by (intros b x Hb Hx; pose proof (BLO b Hb); apply KO; lia).
    assert (KHS : forall a', ac_sp F <= a' < 2^47 -> rd_keep m m' (shadow_of a')) by (intros a' Ha'; apply KSH; lia).
    assert (KHF : forall a', ac_fr F <= a' < ac_fr F + 2048 -> rd_keep m m' (shadow_of a')) by (intros a' Ha'; apply KSH; lia).
    assert (KHI : forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
              m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
              /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)).
    { intros a (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as H1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as H0.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in H1.
      pose proof (div8_bounds a) as D8.
      split; [| apply WM]. apply MU. rewrite Mem.wa_unsigned by (rewrite shadow_of_div; unfold SHB; lia).
      cbn [outside]. rewrite shadow_of_div. unfold SHB. split; [lia| exact I]. }
    assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)) by (eapply stk_wmono_hi; [exact STK| exact WM| lia]).
    (* the heap list at m': the cell is a client range (dsl.c's data) *)
    assert (HP' : AHEAPa (ac_L F) RNG (psa_m st) LB m').
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI (ac_L F) RNG (psa_m st) _ m m'
                [(SC, SC + 8)] HP MU WM _).
      destruct ACI_DSLC as (iv & IN & I1 & I2).
      constructor; [| constructor]. left. right. left. exists iv.
      split; [exact IN| cbn [fst snd]; unfold A_DSLC_LO, A_DSLC_HI in *; lia]. }
    (* r2: the runtime cells from the heap invariant at m' (RtCellsHeapA.rt_cellsA_heap); the placed A_hclearA.rt_cellsA_munch
       (window [seg2_lo, seg3_hi)) does not exclude dsl.c's statics *)
    assert (RT' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m')
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HP HP' RTC).
    assert (SZ0' : stk_shz0 psegs m' (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0, ARM_STACK_A in *. eapply shz0_keepA; [exact SZ0| lia| lia|]. intros a' Ha'. apply KSH. lia. }
    assert (SW' : stk_shw psegs m' (ac_sp F) ARM_STACK_A) by (unfold stk_shw, shw in *; eapply wr_at_transport; [exact SW| exact WM]).
    assert (PEN' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_m m').
    { eapply penvA_m_munchA; [exact PENV| exact MU| exact WM| | | | | |];
        [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.ashsafe; repeat split| ..];
        (* r2 ASpKitB's premises name got_ssp / ssp_guard: unfold them for lia *)
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.got_ssp,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.ssp_guard in *;
        cbn [disjoint_from]; repeat split; try exact I; lia. }
    assert (RR' : (forall i, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_LO <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_HI -> m' (Mem.wa i) = None)).
    { intros i Hi. pose proof Hi as Hi0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_HI in Hi0.
      rewrite MU; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP i Hi)|].
      rewrite Mem.wa_unsigned by lia. cbn [outside]. repeat split; try exact I; lia. }
    pose proof (rstab_keepA AI glob_shzA GS_FRAME GS_SPINE ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF
                  F SPE RNG RNG d st st m m' s sv LA head armed AOK FK5 ES1 ltac:(lia) SAB BLA RS KS KI KF KB KHS KHF KHI
                  MI' ST' RT' RR' PEN' SZ0' SW' eq_refl (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_refl RNG))
      as RS'.
    split; [exact RS'|]. split.
    - (* the heap list: the cell is a client range (dsl.c's data) *)
      exact HP'.
    - (* presFA: no client address of F is the cell *)
      intros m0 PR0. eapply presFA_trans; [exact PR0|].
      intros a Ha HC. split; [| intros X; apply WM; exact X].
      apply MU. rewrite Mem.wa_unsigned by lia. cbn [outside]. split; [| exact I].
      unfold aclientA, winFA, alib_w in HC.
      destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NW)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
      + lia.
      + pose proof (BLO b ltac:(apply in_or_app; left; exact Hb)) as BB. lia.
      + pose proof (FKA _ Hb) as FKb.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKb. lia.
      + destruct Hi as (iv & Hiv & Hr).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as H1.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, A_DSLC_LO, A_DSLC_HI in *. lia.
      + assert (A47 : 0 <= a' < 2^47).
        { destruct Ha' as [X|(b & Hb & Hr)]; [lia|]. pose proof (FKA _ Hb) as FK.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FK. lia. }
        pose proof (div8_bounds a') as D8. rewrite shadow_of_div. unfold SHB. lia.
  Qed.

  (** steps 1 .. 3 as one lemma: dsl_zalloc(V, n) from its entry (r_zallocA), then the store of the k-th scratch
      static and the next dsl_zalloc's entry (A_tr_Rblk) *)
  Lemma r_stepkA : forall (k : Z) F K SPE (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.trslotsA) sv m0 RNG0 armed (d : DS) st RNG ms L LA w1 w2 w3 w4 (n : Z)
      (Q1 : bool * DS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> footprint -> machine_state -> Prop),
    k = 1 \/ k = 2 \/ k = 3 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.spctx_okA F K SPE ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RESV -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.slots_invA F K s ->
    0 <= n <= 65536 -> 0 <= L -> L + (16 + n) <= 4194304 ->
    RentA F K SPE s sv m0 RNG0 (if k =? 1 then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_tr_R.A_TR_RZ1 else if k =? 2 then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_tr_R.A_TR_RZ2 else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_tr_R.A_TR_RZ3) n L LA w1 w2 w3 w4 armed
          d st RNG ms ->
    (forall (p : aptrA) A st' RNG' ms',
       RentA F K SPE s sv m0 RNG0 (if k =? 1 then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_tr_R.A_TR_RZ2 else if k =? 2 then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_tr_R.A_TR_RZ3 else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_tr_R.A_TR_RZ4)
             (if k =? 1 then 16384 else 32768) (L + (16 + n)) ((p, A, 16 + n) :: LA)
             (if k =? 1 then A + 16 else w1) (if k =? 2 then A + 16 else w2) (if k =? 3 then A + 16 else w3) w4 armed
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA d p (16 + n)) st' RNG' ms' ->
       Q1 (true, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA d p (16 + n)) st' RNG' ms') ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz (Z.to_N n) d) st Q1 ms.
  Proof.
    intros k F K SPE s sv m0 RNG0 armed d st RNG ms L LA w1 w2 w3 w4 n Q1 HK SP RSV SLI NR L0 LOK RE KQ.
    destruct RE as (LE0 & FP & DL & c & y5 & y6 & y7 & y12 & y13 & y14 & y15 & y16 & y17 & x18 & x19 & x20 & x22 & x25 & y28 & y29 & y30 & y31
                    & FR & fc & m & -> & FRM & RS & BLA & V & WFC & REL & WF & SC1 & SC2 & SC3 & SC4 & HP & PR).
    pose proof SP as (AOK & FK5 & ES1 & ESP & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3b & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (SPA : 1024 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    assert (TOP2 : ac_s1 F + 512 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F)).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top, page_round_up_Z.
      rewrite <- SP0. Z.div_mod_to_equations. lia. }
    unfold ARM_STACK_A in ALS.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ELIVE & _).
    set (ra := if k =? 1 then A_TR_RZ1 else if k =? 2 then A_TR_RZ2 else A_TR_RZ3) in *.
    assert (RAB : 4096 <= ra < 2^47 /\ ra mod 2 = 0)
      by (subst ra; destruct HK as [-> | [-> | ->]]; cbn [Z.eqb Pos.eqb]; unfold A_TR_RZ1, A_TR_RZ2, A_TR_RZ3; (split; [lia| reflexivity])).
    set (SC := if k =? 1 then AddrAU.d_sc_in else if k =? 2 then AddrAU.d_sc_out else AddrAU.d_sc_dict) in *.
    assert (SCB : AddrAU.d_sc_in <= SC /\ SC <= AddrAU.d_sc_win)
      by (subst SC; destruct HK as [-> | [-> | ->]]; cbn [Z.eqb Pos.eqb]; lia).
    eapply (r_zallocA RESV AI glob_shzA MSETF dsl_zalloc_specA_r2 GS_FRAME GS_SPINE ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF
              PENV_ZK F K SPE RNG d st m m0 s sv c LA armed w1 w2 w3 w4 n ra
              y5 y6 y7 y12 y13 y14 y15 y16 y17 x18 x19 x20 x22 x25 y28 y29 y30 y31 FR fc Q1 SP FP RSV);
      [exact (proj1 RAB)| exact (proj2 RAB)| exact NR| lia| lia| exact RS| exact BLA| exact V| exact WFC| exact ELIVE
      | exact SC1| exact SC2| exact SC3| exact SC4| exact HP| exact PR|].
    intros p A st1 RNG1 m1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 LE1 SOE RS1 BLA1 V1 S1 S2 S3 S4 HP1 PR1 MI1.
    (* the walk: the static's store and the next call *)
    pose proof (fpA_monoA F RNG RNG1 LE1 FP) as FP1'. pose proof FP1' as (FS1 & FSS1 & FI1 & FIS1 & FAK1 & FV1 & FVS1 & FFR1 & FFRS1).
    pose proof RS1 as (CH1 & PZ1 & AR1 & ARMC1 & FAR1 & IH1 & SZV1 & BASE1 & VHU1 & SPR1).
    (* r2: the four base slots are in sprivA's slot run 4 (s1 + 368): scw / scd / sco at s1 + 408 (run 4's 6th .. 8th),
       sci at s1 + 440 (its 10th); slots_ctxA (slots_invA's first part) names them A_SC*_BASE (its 34th .. 37th) *)
    pose proof SPR1 as ((_ & _ & _ & R4) & _).
    pose proof (rw_cells_takeB _ _ _ 3 (rw_cells_skipB _ _ _ 5 R4)) as SLB.
    pose proof (rw_cells_takeB _ _ _ 1 (rw_cells_skipB _ _ _ 9 R4)) as SLI4.
    unfold wcells, slotsA_run4, A_SLOT_RUN4 in SLB, SLI4.
    cbn [firstn skipn map cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in SLB, SLI4.
    replace (ac_s1 F + 368 + 40) with (ac_s1 F + 408) in SLB by lia.
    replace (ac_s1 F + 368 + 72) with (ac_s1 F + 440) in SLI4 by lia.
    pose proof SLI as (SCX & _).
    pose proof SCX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                       & _ & _ & _ & _ & _ & _ & ESCW & ESCD & ESCO & ESCI & _).
    rewrite ESCW, ESCD, ESCO in SLB. rewrite ESCI in SLI4.
    assert (CWk : rw_cells psegs m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_tr_R.sc_of k) [C8 (wz (if k =? 1 then w1 else if k =? 2 then w2 else w3))])
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_tr_R.sc_of; destruct HK as [-> | [-> | ->]]; cbn [Z.eqb Pos.eqb]; assumption).
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_tr_R.A_tr_Rblk k RNG1 _ F SPE (A + 16)
             (wz (if k =? 1 then w1 else if k =? 2 then w2 else w3)) m1 FR fc
             (wz ra) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x22 x25 t3 t4 t5 t6).
    - exact HK.
    - lia.
    - lia.
    - eapply ExecF.rng_sub'; [exact FS1| lia].
    - exact FI1.
    - exact SLB.
    - exact SLI4.
    - exact CWk.
    - exact MI1.
    - intros m' CW' MU' WM' MI'. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_tr_R.sc_of in CW', MU'. fold SC in CW', MU'. apply ExecF.evtF_done.
      destruct (rstab_scA F K SPE RNG1 (A_zallocA.zgrantA d p (16 + n)) st1 m1 m' s sv ((p, A, 16 + n) :: LA) A armed SC
                  SP (proj1 SCB) (proj2 SCB) BLA1 RS1 HP1 MU' WM' MI') as (RS2 & HP2 & PR2).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_fr_R.zgrantA_fields d p (16 + n)) as (_ & _ & _ & _ & _ & _ & ELV).
      pose proof (BLA1 (p, A, 16 + n) (or_introl eq_refl)) as (BKA & _).
      unfold ab3_addr, ab3_size in BKA. cbn [fst snd] in BKA.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BKA.
      assert (DJ : forall A0, (A0 + 8 <= SC \/ SC + 8 <= A0) -> disjoint_from [(SC, SC + 8)] A0 8)
        by (intros A0 H0; cbn [disjoint_from]; split; [lia| exact I]).
      apply (KQ p A). split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_trans; eassumption|].
      split; [exact FP1'|]. split; [rewrite ELV, DL; reflexivity|].
      exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_arena c A (mv_live c + (16 + n))),
        t0, t1, t2, a2, a3, a4, a5, a6, a7, x18, x19, x20, x22, x25, t3, t4, t5, t6, FR, fc, m'.
      split; [reflexivity|]. split; [exact FRM|]. split; [exact RS2|]. split; [exact BLA1|].
      split.
      { unfold VAT in *. eapply rw_cells_munchD; [exact V1| exact MU'|]. rewrite vcells_size.
        cbn [disjoint_from]. unfold VSIZE. split; [lia| exact I]. }
      split; [apply set_arena_wfA; [exact WFC| unfold zu64; lia| unfold zu64; lia]|].
      split.
      { pose proof (zgrowA_rel hp _ _ d c p A (16 + n) REL) as R2. unfold zgrowA_c in R2. exact R2. }
      split; [apply zgrowA_wf; [exact WF| lia| lia]|].
      subst SC.
      destruct HK as [-> | [-> | ->]]; cbn [Z.eqb Pos.eqb] in CW', MU', DJ |- *.
      all: (split; [first [exact CW' | (eapply rw_cells_munchD; [eassumption| exact MU'| apply DJ; lia])]|]).
      all: (split; [first [exact CW' | (eapply rw_cells_munchD; [eassumption| exact MU'| apply DJ; lia])]|]).
      all: (split; [first [exact CW' | (eapply rw_cells_munchD; [eassumption| exact MU'| apply DJ; lia])]|]).
      all: (split; [eapply rw_cells_munchD; [eassumption| exact MU'| apply DJ; lia]|]).
      all: (split; [exact HP2| exact (PR2 m0 PR1)]).
  Qed.

  (** block 1: dsl_zalloc(V, 8192), sc_in, to the second call *)
  Lemma r_step1A : forall F K SPE (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.trslotsA) sv m0 RNG0 armed (d : DS) st RNG ms
      (Q1 : bool * DS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> footprint -> machine_state -> Prop),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.spctx_okA F K SPE ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RESV -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.slots_invA F K s ->
    RentA F K SPE s sv m0 RNG0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_tr_R.A_TR_RZ1 8192 0 [] 0 0 0 0 armed d st RNG ms ->
    (forall (p : aptrA) A st' RNG' ms',
       RentA F K SPE s sv m0 RNG0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_tr_R.A_TR_RZ2 16384 8208 [(p, A, 8208)] (A + 16) 0 0 0 armed (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA d p 8208)
             st' RNG' ms' ->
       Q1 (true, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA d p 8208) st' RNG' ms') ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.SC_IN d) st Q1 ms.
  Proof.
    intros F K SPE s sv m0 RNG0 armed d st RNG ms Q1 SP RSV SLI RE KQ.
    change DslZlib.SC_IN with (Z.to_N 8192).
    exact (r_stepkA 1 F K SPE s sv m0 RNG0 armed d st RNG ms 0 [] 0 0 0 0 8192 Q1 (or_introl eq_refl) SP RSV SLI
             ltac:(lia) ltac:(lia) ltac:(lia) RE KQ).
  Qed.

  (** block 2: dsl_zalloc(V, 16384), sc_out, to the third call *)
  Lemma r_step2A : forall F K SPE (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.trslotsA) sv m0 RNG0 armed (d : DS) st RNG ms (p1 : aptrA) A1
      (Q1 : bool * DS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> footprint -> machine_state -> Prop),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.spctx_okA F K SPE ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RESV -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.slots_invA F K s ->
    RentA F K SPE s sv m0 RNG0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_tr_R.A_TR_RZ2 16384 8208 [(p1, A1, 8208)] (A1 + 16) 0 0 0 armed d st RNG ms ->
    (forall (p : aptrA) A st' RNG' ms',
       RentA F K SPE s sv m0 RNG0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_tr_R.A_TR_RZ3 32768 24608 [(p, A, 16400); (p1, A1, 8208)] (A1 + 16) (A + 16) 0 0 armed
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA d p 16400) st' RNG' ms' ->
       Q1 (true, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA d p 16400) st' RNG' ms') ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.SC_OUT d) st Q1 ms.
  Proof.
    intros F K SPE s sv m0 RNG0 armed d st RNG ms p1 A1 Q1 SP RSV SLI RE KQ.
    change DslZlib.SC_OUT with (Z.to_N 16384).
    exact (r_stepkA 2 F K SPE s sv m0 RNG0 armed d st RNG ms 8208 [(p1, A1, 8208)] (A1 + 16) 0 0 0 16384 Q1
             (or_intror (or_introl eq_refl)) SP RSV SLI ltac:(lia) ltac:(lia) ltac:(lia) RE KQ).
  Qed.

  (** block 3: dsl_zalloc(V, 32768), sc_dict, to the fourth call *)
  Lemma r_step3A : forall F K SPE (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.trslotsA) sv m0 RNG0 armed (d : DS) st RNG ms (p1 p2 : aptrA) A1 A2
      (Q1 : bool * DS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> footprint -> machine_state -> Prop),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.spctx_okA F K SPE ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RESV -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.slots_invA F K s ->
    RentA F K SPE s sv m0 RNG0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_tr_R.A_TR_RZ3 32768 24608 [(p2, A2, 16400); (p1, A1, 8208)] (A1 + 16) (A2 + 16) 0 0 armed d st RNG
          ms ->
    (forall (p : aptrA) A st' RNG' ms',
       RentA F K SPE s sv m0 RNG0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_tr_R.A_TR_RZ4 32768 57392 [(p, A, 32784); (p2, A2, 16400); (p1, A1, 8208)] (A1 + 16) (A2 + 16)
             (A + 16) 0 armed (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA d p 32784) st' RNG' ms' ->
       Q1 (true, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA d p 32784) st' RNG' ms') ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.SC_DICT d) st Q1 ms.
  Proof.
    intros F K SPE s sv m0 RNG0 armed d st RNG ms p1 p2 A1 A2 Q1 SP RSV SLI RE KQ.
    change DslZlib.SC_DICT with (Z.to_N 32768).
    exact (r_stepkA 3 F K SPE s sv m0 RNG0 armed d st RNG ms 24608 [(p2, A2, 16400); (p1, A1, 8208)] (A1 + 16) (A2 + 16) 0 0
             32768 Q1 (or_intror (or_intror eq_refl)) SP RSV SLI ltac:(lia) ltac:(lia) ltac:(lia) RE KQ).
  Qed.
End FrR2A.
