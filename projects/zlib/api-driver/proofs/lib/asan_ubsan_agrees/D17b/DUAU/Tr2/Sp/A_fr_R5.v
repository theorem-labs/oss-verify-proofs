(*              published path D17b/DUAU/Tr2/Sp/A_fr_R5.v (module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_fr_R5); generated from my src/AU_fr_R5.v by               (re-root from the private root only: Require lines, qualified names, file names in comments) *)
(*                        (api r2          ASAN+UBSAN, pin         , lps         ): frag R part 5 for row AU_S02_R:
   r_preA (the repeat initialisation by my walk A_tr_Rpre to the first dsl_zalloc entry, closed by rpre_closeA) and
   frag_R_proofA (the AU frag_R_stmtA: rinitD, then z_beginD's four dsl_zalloc calls r_step1A .. r_step4A, then the statics'
   tput). Port of 11-15 Both/DUA/Sp/A_fr_R5.v l.92-325 over the r2 AU vocabulary (lregsA / hregsA register files, the 50-slot
   record, ASpFrags.A_TR_LOOP / A_TR_TD, flags_slotsA with one argument). implMDA_bindDA is proved here from ImplAKit.implMDA_bind
   (11-15 took it from A_fr_FL). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFake_iface AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit RtCellsHeapA RtCellsA CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrame ASpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpPres A_minvA ASpKit ASpKitB ASpKitR.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrags.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require memsetA_spec_r2 dsl_zalloc_specA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_tr_R A_fr_R A_fr_R2 A_fr_R3 A_fr_R4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts DslMonad VmCells VmRepA ArmSpecA DslPrimD DslRunD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DslZlibDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Local Notation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng.
Local Notation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le.
Local Notation wz z := (Z_to_bv 64 z).

(** bindD at implMDA (11-15 A_fr_FL.implMDA_bindDA, here from ImplAKit.implMDA_bind) *)
Lemma implMDA_bindDA {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} : forall {A B} RNG
    (ma : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj A)
    (k : A -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj B)
    (d : DS) s (Q1 : A * DS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> footprint -> machine_state -> Prop) Q ms,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (ma d) s Q1 ms ->
  (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG' (k a d') s' Q ms') ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD ma k d) s Q ms.
Proof.
  intros A B RNG ma k d s Q1 Q ms H K. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD.
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_bind; [exact H|].
  intros [a d'] s' RNG' ms' H'. cbn [fst snd]. exact (K a d' s' RNG' ms' H').
Qed.

(* vm_wf does not read d_t: proved over a variable state, so the use below is one cheap exact (   ) *)
Lemma vm_wf_sd_tA {T H : Type} (d : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA T H) (x : T) :
  vm_wf d -> vm_wf (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_t d x).
Proof. destruct 1; constructor; assumption. Qed.

Section FrR5.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z.
  Variable zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> list Z.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> Prop.
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  (** the walk's memset (11-15 MSETR, R3 site), dsl_zalloc's memset (MSETF) and contract (the AU site) *)
  Hypothesis memsetA_spec_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.memsetA_spec_r2.memsetA_spec_r2_stmt.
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
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.

  #[local] Abbreviation TGT := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibDA.zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation RSTAB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitR.RstabA glob_shzA).
  #[local] Abbreviation RENT := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_fr_R2.RentA hp AI glob_shzA).

  (** the repeat initialisation, A_tr_Rpre: from the repeat head to dsl_begin's first dsl_zalloc entry *)
  Lemma r_preA : forall F K SPE RNG (d : DS) st m s sv rep
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32)
      (Q : machine_state -> Prop),
    spctx_okA F K SPE -> fpA F RNG -> RepHeadA AI glob_shzA F RNG d st m -> sprivA F SPE s sv m -> slots_invA F K s ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d = k_prog K -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d = k_cfg K ->
    vm_wf (fresh_dstate TGT (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K)
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena_calls d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d)) ->
    0 <= rep < k_repeats K -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    (forall armed ms,
       RENT F K SPE (set_repA s rep) sv m RNG A_TR_RZ1 8192 0 [] 0 0 0 0 armed
            (fresh_dstate TGT (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K)
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena_calls d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d)) st RNG ms ->
       Q ms) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (hregsA F SPE rep x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31) FR
          (wz A_TR_REP) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m s sv rep x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 FR fc Q
      SP FP RH SPR SLI DP DCF VMWF RR FRM KQ.
    pose proof RH as ((vjunk & VJ & VJS) & SZV & S0 & HP & BASE & VHU).
    destruct S0 as ((armed & ARB & ARMC) & FAR & IH & SCI & SCO & SCD & SCW).
    pose proof SP as (AOK & FK5 & ES1 & ESP & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3b & _).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (SPA : 1024 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    assert (SPB : ac_sp F + 640 <= SPE <= ac_sp F + 656) by (rewrite ESP; destruct TS as [TS|TS]; rewrite TS; lia). clear TS.
    unfold ARM_STACK_A in ALS.
    pose proof BASE as (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB
                        & GLOBS & SHWD & PENV).
    pose proof AEF as (AE1 & AE2 & AE3 & _).
    pose proof GLOBS as (_ & _ & SZI0 & _).
    pose proof SPR as ((R1 & R2 & R3 & R4) & _).
    unfold A_SLOT_RUN3, A_SLOT_RUN4 in R3, R4.
    destruct (slots_splitA _ _ _ R4) as (SLP & SLR & SLS).
    replace (ac_s1 F + 368 + 64) with (ac_s1 F + 432) in SLR by lia.
    replace (ac_s1 F + 368 + 72) with (ac_s1 F + 440) in SLS by lia.
    pose proof SLI as (SCX & EPLEN & ECL & EREP & ERL & ETER & ESM & ERNG).
    pose proof SCX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EVPC & ECFG & EPAY & EIH
                       & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EFNVB).
    destruct (v_region_splitA _ _ _ VJ VJS) as (j0 & j1 & VC).
    pose proof VHU as (VHW & VHR).
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKF.
    (* the buffer block (payload, config) *)
    assert (INBb : In (to_ablock (ac_buf F)) (map to_ablock (ac_lb F) ++ ac_fk F)) by (apply in_or_app; left; apply in_map; exact INB).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INBb) as (BB0 & BB2 & BB1).
    destruct (ac_buf F) as [[qb Ab] nb] eqn:EB.
    cbn [to_ablock fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in BB0, BB1, BB2.
    unfold ab3_addr, ab3_size in IB1, IB2, IB3. cbn [fst snd] in IB1, IB2, IB3.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BB0.
    pose proof (vw_prog_len _ VMWF) as WPL. pose proof (vw_cfg_len _ VMWF) as WCL. pose proof (vw_repeats _ VMWF) as WRP.
    pose proof (vw_step_max _ VMWF) as WSM. pose proof (vw_rng _ VMWF) as WRN. pose proof (vw_alloc_n _ VMWF) as WAN.
    cbn [fresh_dstate OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_repeats OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_step_max
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_rng OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n] in WPL, WCL, WRP, WSM, WRN, WAN.
    assert (ZB : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.zb (k_terse K) < 2) by (destruct (k_terse K); cbn; lia).
    assert (TOP2 : ac_s1 F + 512 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F))
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top, page_round_up_Z; rewrite <- SP0;
          Z.div_mod_to_equations; lia).
    (* the walk *)
    unfold hregsA.
    apply (A_tr_Rpre memsetA_spec_r2 RNG Q F SPE rep (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) s (wz (ta_rep s))
             (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d)) j0 j1 (repeat (Z_to_bv 8 0) 48) m FR fc
             x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31).
    all: try first [ exact SLP | exact SLR | exact SLS | exact R3 | exact EVPC | exact EIH | exact VC | exact SZV
                   | exact VHW | exact IH | exact SZI0 | exact AE2 | exact RTC | exact MEMI | exact VIM | exact FP3 ].
    (* the side goals, one sentence per shape (   ): bounds first, then the footprint, shadow and stack facts *)
    clear RV.
    all: try (lazymatch goal with |- 0 <= ta_pay _ < _ => rewrite EPAY; unfold zlength in *; lia end).
    all: try (lazymatch goal with |- 0 <= ta_pay_len _ < _ => rewrite EPLEN; unfold zlength in *; lia end).
    all: try (lazymatch goal with |- 0 <= ta_cfg _ < _ => rewrite ECFG; unfold zlength in *; lia end).
    all: try (lazymatch goal with |- 0 <= ta_cfg_len _ < _ => rewrite ECL; unfold zlength in *; lia end).
    all: try (lazymatch goal with |- 0 <= ta_fnvb _ < _ => rewrite EFNVB; unfold A_FNV_BASIS; lia end).
    all: try (lazymatch goal with |- 0 <= ta_repeats _ < _ => rewrite EREP; lia end).
    all: try (lazymatch goal with |- 0 <= ta_terse _ < _ => rewrite ETER; lia end).
    all: try (lazymatch goal with |- 0 <= ta_step_max _ < _ => rewrite ESM; lia end).
    all: try (lazymatch goal with |- 0 <= ta_rng _ < _ => rewrite ERNG; lia end).
    all: try (lazymatch goal with |- rng _ (V_A _) _ =>
                eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FP6| unfold A_V_SIZE; lia] end).
    all: try (lazymatch goal with |- rng _ (ac_s1 _) _ =>
                eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FP1| lia] end).
    all: try (lazymatch goal with |- rng _ (ac_sp _ - _) _ =>
                eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FP1| lia] end).
    all: try (lazymatch goal with |- _ mod 8 = 0 => unfold V_A, A_V_OFF; clear - FR32; Z.div_mod_to_equations; lia end).
    all: try (lazymatch goal with |- amem_rng _ _ =>
                unfold amem_rng, V_A, A_V_OFF, SHB, HIGHMEM_LO; destruct FKF as [FK|FK]; [left| right]; lia end).
    all: try (lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng _ (_ + 16) _ =>
                unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng;
                eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact VHR| |];
                unfold vhullA_lo, vhullA_hi, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, VSIZE, V_A, A_V_OFF;
                rewrite !Z.shiftr_div_pow2 by (clear - FR32 FKF; Z.div_mod_to_equations; lia); change (2 ^ 3) with 8;
                clear - FR32 FKF; Z.div_mod_to_equations; lia end).
    all: try (lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng _ _ _ =>
                unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng;
                eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FP4| |];
                unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF,
                  shadow_of, SHB;
                rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear; Z.div_mod_to_equations; lia end).
    all: try (lazymatch goal with |- shw _ _ _ _ =>
                eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shw_sub; [| | | | | exact SHWD];
                unfold A_DSLC_LO, A_DSLC_HI; lia end).
    all: try (lazymatch goal with |- stk_shz0 _ _ _ _ =>
                unfold stk_shz0, ARM_STACK_A in *;
                eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ0]; lia end).
    all: try (lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped _ _ _ =>
                eapply A_zallocA.stk_mapped; [exact STK| lia| lia| lia] end).
    all: try (lazymatch goal with |- HIGHMEM_LO + _ <= _ => unfold HIGHMEM_LO; lia end).
    all: try (lazymatch goal with |- V_A _ + _ <= _ => unfold V_A, A_V_OFF; lia end).
    all: try (lazymatch goal with |- _ <= _ < _ => unfold zlength in *; lia end).
    all: try (lazymatch goal with |- _ <= _ => lia end).
    (* the state at the first dsl_zalloc entry *)
    intros m' y5 y6 y7 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 VZ SL3' SL4a' SLR' SL4b' IHC' AEF' MU WM MI' SZS' MAP'.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    destruct (rpre_closeA RESV zstepD zkill_def zkill_inf zser_def zser_inf hp AI glob_shzA GS_FRAME GS_SPINE ACI_DSLC ACI_ERRNO
                ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF LR_HP_NONE F K SPE RNG d st m m' s sv rep
                y5 y6 y7 y12 y13 y14 y15 y16 y17 x18 x19 x20 x22 x25 y28 y29 y30 y31 FR fc
                SP FP RH SPR SLI DP DCF VMWF ltac:(lia) FRM VZ SL3' SL4a' SLR' SL4b' IHC' MU WM MI' SZS') as (armed' & RT).
    exact (KQ armed' _ RT).
  Qed.

  (** frag_R: rinitD = the fresh D-state, then z_beginD's four dsl_zalloc calls and the statics' tput (A_fr_R5.v l.228) *)
  Lemma frag_R_proofA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.frag_R_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf hp AI glob_shzA.
  Proof.
    unfold frag_R_stmtA.
    intros F K SPE RNG d st m s sv rep x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 FR fc
      SP FP RH SPR SLI UW RSV DP DCF DA VMWF RR FRM.
    set (dF := fresh_dstate TGT (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena_calls d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d)) in *.
    set (s' := set_repA s rep).
    assert (SLI' : slots_invA F K s') by exact SLI.
    unfold rinitD. apply A_zallocA.implMDA_getD. apply implMDA_put_bindA.
    cbn [dtD_begin OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibDA.zlib_targetDA zlib_targetD]. unfold z_beginD.
    (* block 1, after the repeat initialisation *)
    eapply (implMDA_bindDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz DslZlib.SC_IN) _ dF st
              (fun r st' RNG' ms' => fst r = true /\ exists armed (p1 : aptrA) A1, snd r = A_zallocA.zgrantA dF p1 8208
                 /\ RENT F K SPE s' sv m RNG A_TR_RZ2 16384 8208 [(p1, A1, 8208)] (A1 + 16) 0 0 0 armed (snd r) st' RNG' ms')).
    { apply A_zallocA.implMDA_prefix.
      apply (r_preA F K SPE RNG d st m s sv rep x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 FR fc _
               SP FP RH SPR SLI DP DCF VMWF RR FRM).
      intros armed ms RE.
      apply (r_step1A RESV hp AI glob_shzA MSETF dsl_zalloc_specA_r2 GS_FRAME GS_SPINE ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV
               ACI_FILE ACI_BUF PENV_ZK F K SPE s' sv m RNG armed dF st RNG ms _ SP RSV SLI' RE).
      intros p A st' RNG' ms' RE'. split; [reflexivity|]. exists armed, p, A. split; [reflexivity| exact RE']. }
    intros a1 d1 st1 RNG1 ms1 (EA1 & armed & p1 & A1 & ED1 & RE1). cbn [fst snd] in *. subst a1 d1.
    (* block 2 *)
    eapply (implMDA_bindDA RNG1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz DslZlib.SC_OUT) _ _ st1
              (fun r st' RNG' ms' => fst r = true /\ exists (p2 : aptrA) A2,
                 snd r = A_zallocA.zgrantA (A_zallocA.zgrantA dF p1 8208) p2 16400
                 /\ RENT F K SPE s' sv m RNG A_TR_RZ3 32768 24608 [(p2, A2, 16400); (p1, A1, 8208)] (A1 + 16) (A2 + 16) 0 0
                         armed (snd r) st' RNG' ms')).
    { apply (r_step2A RESV hp AI glob_shzA MSETF dsl_zalloc_specA_r2 GS_FRAME GS_SPINE ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV
               ACI_FILE ACI_BUF PENV_ZK F K SPE s' sv m RNG armed _ st1 RNG1 ms1 p1 A1 _ SP RSV SLI' RE1).
      intros p A st' RNG' ms' RE'. split; [reflexivity|]. exists p, A. split; [reflexivity| exact RE']. }
    intros a2 d2 st2 RNG2 ms2 (EA2 & p2 & A2 & ED2 & RE2). cbn [fst snd] in *. subst a2 d2.
    (* block 3 *)
    eapply (implMDA_bindDA RNG2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz DslZlib.SC_DICT) _ _ st2
              (fun r st' RNG' ms' => fst r = true /\ exists (p3 : aptrA) A3,
                 snd r = A_zallocA.zgrantA (A_zallocA.zgrantA (A_zallocA.zgrantA dF p1 8208) p2 16400) p3 32784
                 /\ RENT F K SPE s' sv m RNG A_TR_RZ4 32768 57392 [(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]
                         (A1 + 16) (A2 + 16) (A3 + 16) 0 armed (snd r) st' RNG' ms')).
    { apply (r_step3A RESV hp AI glob_shzA MSETF dsl_zalloc_specA_r2 GS_FRAME GS_SPINE ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV
               ACI_FILE ACI_BUF PENV_ZK F K SPE s' sv m RNG armed _ st2 RNG2 ms2 p1 p2 A1 A2 _ SP RSV SLI' RE2).
      intros p A st' RNG' ms' RE'. split; [reflexivity|]. exists p, A. split; [reflexivity| exact RE']. }
    intros a3 d3 st3 RNG3 ms3 (EA3 & p3 & A3 & ED3 & RE3). cbn [fst snd] in *. subst a3 d3.
    (* block 4, to the first loop test *)
    set (d3 := A_zallocA.zgrantA (A_zallocA.zgrantA (A_zallocA.zgrantA dF p1 8208) p2 16400) p3 32784) in *.
    eapply (implMDA_bindDA RNG3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz DslZlib.SC_WIN) _ d3 st3
              (fun r st' RNG' ms' => fst r = true /\
                 exists (p4 : aptrA) A4 (c' : vmc)
                        (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x22 x25 y28 y29 y30 y31 : word)
                        (FR' : bvmap 5 word) (fc' : bv 32) (m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem),
                 snd r = A_zallocA.zgrantA d3 p4 32784
                 /\ ms' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (lregsA F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x22 x25 y28 y29 y30 y31)
                             FR' (wz (if 0 <? zlength (k_prog K) then A_TR_LOOP else A_TR_TD)) fc' None m'
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)
                 /\ fp_le RNG RNG' /\ fpA F RNG' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc'
                 /\ RSTAB F SPE RNG' (A_zallocA.zgrantA d3 p4 32784) st' m' s' sv
                          [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] A4 armed
                 /\ VAT psegs m' (V_A F) c' /\ mv_arena c' = A4
                 /\ vm_rel hp (ac_pay F) (ac_cfg F) (A_zallocA.zgrantA d3 p4 32784) c' /\ vm_wf (A_zallocA.zgrantA d3 p4 32784)
                 /\ rw_cells psegs m' AddrAU.d_sc_in [C8 (wz (A1 + 16))] /\ rw_cells psegs m' AddrAU.d_sc_out [C8 (wz (A2 + 16))]
                 /\ rw_cells psegs m' AddrAU.d_sc_dict [C8 (wz (A3 + 16))] /\ rw_cells psegs m' AddrAU.d_sc_win [C8 (wz (A4 + 16))]
                 /\ AHEAPa (ac_L F) RNG' (psa_m st')
                      (map to_ablock (ac_lb F ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]) ++ ac_fk F) m'
                 /\ presFA AI F (winFA F SPE) m m')).
    { apply (r_step4A RESV hp AI glob_shzA MSETF dsl_zalloc_specA_r2 GS_FRAME GS_SPINE ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV
               ACI_FILE ACI_BUF PENV_ZK F K SPE s' sv m RNG armed d3 st3 RNG3 ms3 p1 p2 p3 A1 A2 A3 _ SP RSV SLI' ltac:(reflexivity)
               ltac:(reflexivity) RE3).
      intros p A st' RNG' c' y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 x18' x19' x20' x22' x25' y28 y29 y30 y31 FR' fc' m' LE FP' FRM'
        RS' V' EAR REL WF S1 S2 S3 S4 HP' PR'.
      split; [reflexivity|].
      exists p, A, c', y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, x18', x19', x20', x22', x25', y28, y29, y30, y31,
        FR', fc', m'.
      split; [reflexivity|]. split; [reflexivity|]. repeat (split; [assumption|]). exact PR'. }
    intros a4 d4 st4 RNG4 ms4 (EA4 & p4 & A4 & c' & y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & x18' & x19'
                               & x20' & x22' & x25' & y28 & y29 & y30 & y31 & FR' & fc' & m' & ED4 & EMS & LE & FP' & FRM' & RS4 & V4
                               & EAR4 & REL4 & WF4 & SC1 & SC2 & SC3 & SC4 & HP4 & PR4).
    cbn [fst snd] in *. subst a4 d4 ms4.
    (* the statics' tput, then the fragment's post *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tput, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify, modifyD.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
    split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le; exact LE|].
    exists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, x18', x19', x20', x22', x25',
      y28, y29, y30, y31, FR', fc', m', s'.
    split; [reflexivity|]. split; [exact FRM'|].
    pose proof RS4 as (CH4 & PZ4 & AR4 & ARMC4 & FAR4 & IH4 & SZV4 & BASE4 & VHU4 & SPR4).
    split.
    { exists c', [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)], armed, p1, p2, p3, p4, A1, A2, A3, A4.
      inversion PZ4 as [|? ? Z4 PZ3]. inversion PZ3 as [|? ? Z3 PZ2]. inversion PZ2 as [|? ? Z2 PZ1].
      inversion PZ1 as [|? ? Z1 _].
      split; [exact V4|]. split; [exact REL4|].
      split; [exact (vm_wf_sd_tA _ _ WF4)|].
      split; [rewrite EAR4; exact CH4|].
      split; [reflexivity|]. split; [reflexivity|]. split; [exact HP4|].
      split; [exact Z1|]. split; [exact Z2|]. split; [exact Z3|]. split; [exact Z4|].
      split; [exact AR4|]. split; [exact ARMC4|]. split; [exact FAR4|]. split; [exact IH4|].
      split; [exact SC1|]. split; [exact SC2|]. split; [exact SC3|]. split; [exact SC4|].
      split; [exact SZV4|]. split; [exact BASE4| exact VHU4]. }
    split; [exact SPR4|]. split; [exact SLI'|]. split; [reflexivity|].
    split; [intros af FS; exact FS| exact PR4].
  Qed.
End FrR5.
(* end of A_fr_R5 *)
