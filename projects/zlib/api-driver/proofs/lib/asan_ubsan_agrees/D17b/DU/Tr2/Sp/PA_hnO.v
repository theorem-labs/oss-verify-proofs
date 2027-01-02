(*                             for        (piece              ,            ,    ; claim                             ):
   D17b/DU/Tr2/Sp/PA_hnO.v =          's D17b/DP/Tr2/Sp/PA_hnO.v (                                                                ,
   itself the 11-15 D17b/DP/Sp/PA_hnO.v retargeted to r2) carried to the r2 UBSAN vocabulary D17b/DU/Tr2/{PSpFrame, ArmStmtP}
   (as           did for DU PA_minv). Same module and lemma names (   ). Changes, all forced by the UBSan vocabulary:
     - imports: the DU image modules (AddrU, DUImg, DU F_syscalls / RMalloc* / StdioFiles / RDriver_iface / RMalloc_ifaceP),
       DU Tr2 PSpFrame / ArmStmtP, and D17b/DU/Sp/USpPres (rpres, rpres_rw_cells) for D17b/DP/Sp/PSpPres;
     - pactx_ok has SIX conjuncts on r2 UBSan (                   C1 changed the plain file only): presP_storeO's destruct
       pattern has six names, as 11-15;
     - pconsts_rpresO: the r2 UBSan constant band is THREE cell runs (D17b/DU/Tr2/PSpFrame.PCONSTS: band C [SPF+P_BANDC_OFF,
       +16), band A [SPF+P_BAND_OFF, +48), band B [SPF+P_BANDB_OFF, +112), the prime its last word), so the band premise is
       one premise per run (      's instruction,       ) and the bound on the callee's sp is SPF + P_BANDC_OFF.
   presP_weakenO, presP_storeO, rw_cells_presP_keepO: statements unchanged. Every proof is closed by Qed. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg F_syscalls RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section HnO.
  Context {rc : runConstT}.

  (** a [presP] window may grow *)
  Lemma presP_weakenO : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presP F W m m' -> presP F W' m m'.
  Proof.
    intros F W W' m m' HW PR a Ha HC. apply PR; [exact Ha|].
    destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; exact (H2 (HW a X))]| right; exact HC].
  Qed.

  (** a store to [l, h) at/above SPF, inside the window W, keeps [presP F W]: the caller's heap blocks and the image data
      lie below the stack floor *)
  Lemma presP_storeO : forall F st (L : list block) m m' (W : Z -> Prop) l h,
    RHEAP st (ac_lb F ++ L) m -> pactx_ok F -> ac_sp F <= l ->
    munch [(l, h)] m m' -> wmono psegs m m' -> (forall a, l <= a < h -> W a) ->
    presP F W m m'.
  Proof.
    intros F st L m m' W l h HP AOK SPL MU WM HW a Ha HC.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold ARM_STACK_P in ALO.
    split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. cbn. split; [| exact I]. intros Hin.
    unfold pclient, GLOBALS_TOP in HC. destruct HC as [[H1 H2]|[HC|[HC _]]].
    - exact (H2 (HW a Hin)).
    - destruct HC as (b & Hb & Hr).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _). lia.
    - lia.
  Qed.

  (** cells at/above SPF outside the window ride across a [presP] (P_fr_vobj.rw_cells_presP_keep, restated) *)
  Lemma rw_cells_presP_keepO : forall F (Wn : Z -> Prop) m m' A cs,
    rw_cells psegs m A cs -> presP F Wn m m' -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ Wn a) -> rw_cells psegs m' A cs.
  Proof.
    intros F Wn m m' A cs [[Hwf HB] HW0] PR LoA HiA NW. split; [split; [exact Hwf|]|].
    - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
      rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
      destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
    - destruct HW0 as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|]. intros i Hi.
      destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2. exact Hi.
  Qed.

  (** the constant band rides across a callee's [rpres] whose sp is at or below the band, when the callee's exclusion
      set misses its three cell runs (r2 UBSan: band C [SPF+P_BANDC_OFF, +16), band A [SPF+P_BAND_OFF, +48), band B
      [SPF+P_BANDB_OFF, +112)) *)
  Lemma pconsts_rpresO : forall F LB SP (X : Z -> Prop) m m',
    PCONSTS_any F m -> rpres LB SP X m m' -> SP <= ac_sp F + P_BANDC_OFF ->
    (forall a, ac_sp F + P_BANDC_OFF <= a < ac_sp F + P_BANDC_OFF + 16 -> ~ X a) ->
    (forall a, ac_sp F + P_BAND_OFF <= a < ac_sp F + P_BAND_OFF + 48 -> ~ X a) ->
    (forall a, ac_sp F + P_BANDB_OFF <= a < ac_sp F + P_BANDB_OFF + 112 -> ~ X a) -> PCONSTS_any F m'.
  Proof.
    intros F LB SP X m m' (af & rp & PCC & PCA & PCB) PR SPL NXC NXA NXB. exists af, rp. unfold PCONSTS in *.
    unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF in *.
    split; [| split].
    - eapply rpres_rw_cells; [exact PR| exact PCC| left; exact SPL|].
      intros a Ha. apply NXC. cbn [const_cellsC cells_size csize Nat.add] in Ha. change (Z.of_nat 16) with 16 in Ha. lia.
    - eapply rpres_rw_cells; [exact PR| exact PCA| left; lia|].
      intros a Ha. apply NXA. cbn [const_cells cells_size csize Nat.add] in Ha. change (Z.of_nat 48) with 48 in Ha. lia.
    - eapply rpres_rw_cells; [exact PR| exact PCB| left; lia|].
      rewrite const_cellsB_size. intros a Ha. apply NXB. change (Z.of_nat 112) with 112 in Ha. lia.
  Qed.
End HnO.
