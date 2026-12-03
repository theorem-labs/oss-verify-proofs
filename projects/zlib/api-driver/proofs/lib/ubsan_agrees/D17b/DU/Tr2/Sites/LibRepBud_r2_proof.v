(*                       UBSan (DU) TWIN (   ) of my plain proof                             the proof of                        
   (         , md5         ) at the DU Tr2/LibRepP (         ,         ) / hpP. Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.
   Tr2.Sites.LibRepBud_r2_proof. The text is the plain twin's word for word except the image modules (AddrU, DUImg, DU RMalloc*,
   DU StdioFiles, DU RDriver_iface, D17b/DU/Tr2/{PSpFrame, ArmStmtP, LibRepP}, sites/du/LibRepBud_r2): the DU Tr2/LibRepP's
   zt_slot_ok, slot_rep and lux lemmas have the plain text (         's header: only the deflate block invariant differs, which
   this proof does not read). 11-15 UBSan                                 MPS_U (l.45; its body is in replay form, not read);
   the hypotheses keep the plain twin's names (the readable 11-15 texts name these laws only with the P suffix). The plain
   twin's header follows. *)
(*                      (piece               for                ,            ,    ;       's offer       ): the PROOF of the theme
   site                              (         , md5         ), LR_PSD_stmt, at the concrete representation
   Tr2/LibRepP.librepP srep_def srep_inf trep tfp / LibRepP.hpP (Plan A: LibRepP's Section variables + exactly the srep-level
   hypotheses the 11-15 proof used). Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites.LibRepBud_r2_proof (   ).
   ROUTE: the 11-15 D17b/DP/Zd/ZdBudLiftP.v l.68-89 (MPS_P), word for word over the r2 Tr2/LibRepP (        ), with the two
   projections of the concrete ZdRepP.srep_def it read off made Section hypotheses under their 11-15 names:
   - SREP_DEF_R4Z_P (ZdBudLiftP.v l.13-15 / l.50: "the discharge of the plain tops' Section law SREP_DEF_R4Z_P", proved there by
     srep_def_r4z_P at ZdRepP.srep_def): rdi_r4 and the total_in / total_out / data_type ranges;
   - SREP_DEF_RDI_P (11-15 D17b/DP/Sp/A6PO.v l.126; MPS_P l.82 read it off ZdRepP.srep_def_hz): dsk_rdi;
   - BYX (ZdBudLiftP.v l.64, the LiftP Section hypothesis, word for word).
   The header facts come from LibRepP's zt_slot_ok (lux_slot_ok), as in 11-15. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface GzHeader DeflateState InflateState Deflate.
Import -(notations) ZIface GzHeader DeflateState InflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdRdiDefU ZdRdiStmtU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require BudKeepC.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import LibRepBud_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation mem := (word -> option byte).

Section LibRepBudProof.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : zt -> list block -> (Z -> option Z) -> Z -> Prop.
  (** ZdBudLiftP.v l.50 / l.13-15 (the plain tops' Section law, discharged at ZdRepP.srep_def by srep_def_r4z_P) *)
  Hypothesis SREP_DEF_R4Z_P : forall m L HA pv z ds, srep_def m L HA pv z ds ->
    ZdRdiStmtU.rdi_r4 ds /\ 0 <= zs_total_in z < 2^64 /\ 0 <= zs_total_out z < 2^64 /\ -2^31 <= zs_data_type z < 2^31.
  (** A6PO.v l.126 (MPS_P l.82 read it off ZdRepP.srep_def_hz) *)
  Hypothesis SREP_DEF_RDI_P : forall m L HA pv z ds, srep_def m L HA pv z ds -> ZdRdiDefU.dsk_rdi ds z.
  (** ZdBudLiftP.v l.64, word for word *)
  Hypothesis BYX : forall (m : word -> option byte) (t : zt) (LA : list block) HA g, trep m t LA HA ->
    Forall (fun b => 0 <= b < 256) (match gzh_extra (hd_lookup (zt_heads t) g) with Some l => l | None => [] end).
  #[local] Abbreviation LIBP := (librepP srep_def srep_inf trep tfp).

  (** every def slot's stream has its facts (11-15 ZdBudLiftP.MPS_P) *)
  Theorem LR_PSD_r2_proof : LR_PSD_stmt LIBP hpP.
  Proof.
    unfold LR_PSD_stmt. intros F d s m [c MI].
    destruct MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & [HA LX] & _).
    intros i z ds Hs.
    assert (Hi : (N.to_nat i < 16)%nat).
    { destruct (Nat.lt_ge_cases (N.to_nat i) 16) as [H|H]; [exact H|]. exfalso.
      rewrite nthN_nth, nth_overflow in Hs by (rewrite (vw_h_len _ WF); exact H). discriminate Hs. }
    pose proof (lux_slot_rep LX (N.to_nat i) Hi) as SR. pose proof Hs as Hs'. rewrite nthN_nth in Hs'. unfold slot_rep in SR. rewrite Hs' in SR.
    destruct SR as (_ & _ & _ & SD).
    pose proof (lux_slot_ok srep_def srep_inf trep tfp m d (pws c) LA LBL HA (N.to_nat i) LX Hi) as ZOK.
    unfold zt_slot_ok in ZOK. rewrite Hs' in ZOK. destruct ZOK as (GZ & DH).
    pose proof (lux_trep LX) as TR.
    pose proof (SREP_DEF_R4Z_P _ _ _ _ _ _ SD) as (R4Z & TI & TO & DT).
    pose proof (SREP_DEF_RDI_P _ _ _ _ _ _ SD) as RD.
    unfold BudKeepC.Pdef. split; [exact R4Z|].
    split; [exact RD|]. split; [exact TI|]. split; [exact TO|]. split; [exact DT|].
    split; [exact (proj1 DH)|].
    unfold BudKeepC.hdrfacts. split.
    - intros NZ. destruct GZ as [G0|(_ & (N1 & N2) & XL & _)]; [contradiction|]. exact (conj N1 (conj N2 XL)).
    - intros _. exact (BYX m (d_t d) LA HA (ds_gzhead ds) TR).
  Qed.
End LibRepBudProof.
