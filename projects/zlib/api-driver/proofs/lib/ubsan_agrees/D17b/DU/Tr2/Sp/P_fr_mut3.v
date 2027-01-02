(*                          for        (                      ;            ,    ,    ): D17b/DU/Tr2/Sp/P_fr_mut3.v = the UBSan
   twin of       's                            (md5                                 ), by                        the imports only
   (D17b/DU/Tr2/{PSpFrame, PSpInv, ArmStmtP}, D17b/DU/Sp/USpPres, the DU Tr2/Sp twins incl.             's DU PA_model 363bff19
   for vnote_d,       's DU Tr2/Sp/P_fr_lib for the DP Tr2/Pf/P_fr_lib, the UBSan image modules). No statement changed; same
   names, same proofs.
        fnv64_range has an 11-15 UBSan original with the same statement (D17b/DU/Sp/H_serbytes.v l.49); it imports the 11-15
   UBSan frame (                ) and is not built on r2 (                built no), so it is restated as in the DP twin. *)
(*                   (api r2         , lps         ): D17b/DP/Tr2/Sp/P_fr_mut3.v = the GENERIC part of the 11-15
   D17b/DP/Sp/P_fr_mut3.v (md5                                 ) over the r2 vocabulary D17b/DP/Tr2/{PSpFrame, ArmStmtP, PSpInv}.
   Kept verbatim (11-15 lines 44-77): vnote_d_ob, dinv_note, bytes_ok_repeatN, dinv_sd_rng, mf_sd_rng, nthN_byte,
   fnv64_range (vnote_d is Tr2/Sp/PA_model's, the one constant:    ). NOT here: the Section FrMut3 (mut_ph2b,
   presP_of_grow, mut_ph2, NOTEX): arm 27 only (         's segment files). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_u16_u64 P_aflag.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_vop_lib P_mut_lib P_tr_M P_mut_model PA_fr_lib PA_model.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad DslPrimD DslRunD DslZlibD SpinePure ArmKitP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** small D-state facts about a note *)
Lemma vnote_d_ob : forall b l (d : DS), d_out_bytes (vnote_d b l d) = d_out_bytes d + zlength l.
Proof. intros b l d. unfold vnote_d. destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; dvcbn; reflexivity. Qed.

Lemma dinv_note : forall (d : DS) b l, dinv d -> vm_wf (vnote_d b l d) -> dinv (vnote_d b l d).
Proof.
  intros d b l DI WF.
  pose proof (vnote_d_same b l d) as (EA & EH & ET & EB & EP & EC & ES & EN & EPC & EFE & EL).
  destruct DI as [W L A H0 HB HID]. constructor; [exact WF| rewrite EL, EA; exact L| rewrite EA; exact A| rewrite EH; exact H0| rewrite EH; exact HB| rewrite EB, EN; exact HID].
Qed.

Lemma bytes_ok_repeatN : forall k b, 0 <= b < 256 -> Forall (fun c => 0 <= c < 256) (repeatN k b).
Proof. intros k b Hb. rewrite KitFacts.repeatN_repeat. apply Forall_forall. intros x Hx. apply repeat_spec in Hx. lia. Qed.

Lemma dinv_sd_rng : forall (d : DS) x, dinv d -> 0 <= x < 2^64 -> dinv (sd_rng d x).
Proof.
  intros d x DI HX. destruct DI as [W L A H0 HB HID]. constructor; dvcbn; try assumption.
  destruct W; constructor; dvcbn; try assumption.
Qed.
Lemma mf_sd_rng : forall k (d d1 : DS) x, mf k d d1 -> mf k d (sd_rng d1 x).
Proof. intros k d d1 x MF. destruct MF; constructor; dvcbn; assumption. Qed.

Lemma nthN_byte : forall (l : list Z) i, Forall (fun b => 0 <= b < 256) l -> 0 <= nthN i l 0 < 256.
Proof.
  intros l i FB. rewrite nthN_nth. destruct (Nat.lt_ge_cases (N.to_nat i) (length l)) as [LT|GE].
  - apply (proj1 (Forall_forall _ _) FB). apply nth_In. exact LT.
  - rewrite nth_overflow by lia. lia.
Qed.

Lemma fnv64_range : forall l, 0 <= DslBytes.fnv64 l < 2^64.
Proof. intros l. unfold DslBytes.fnv64. apply KitFacts.fnv_fold_range. unfold DslBytes.fnv_basis. lia. Qed.

