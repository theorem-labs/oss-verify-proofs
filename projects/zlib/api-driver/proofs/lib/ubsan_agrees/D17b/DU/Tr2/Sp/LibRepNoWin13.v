(*                     (claim            ; the     's           assignment;             /     /    ): the arm_machP field
   lr_ser_nowin13 (D17b/DU/Tr2/ArmStmtP.v l.424) over the r2 UBSan library representation D17b/DU/Tr2/LibRepP.librepP (        ).
   The DU twin of                                 ROUTE: the 11-15                                     (not built), the same
   proof through the DU Tr2 LibRepP's lux_slot_rep / lux_h16: srep_def carries ZdRdiDefU.dsk_rdi, and ZdNoGuardU.rdi_win13_false.
   - lr_ser_nowin13_U: the field at librepP srep_def srep_inf trep tfp, from the Section hypothesis srep_def_rdi;
   - srep_def_rdi_U: that hypothesis for the concrete UBSan srep_def (D17b/DU/Zd/ZdRepU.srep_def, its last conjunct);
   - lr_ser_nowin13_Uc: the field at librepP ZdRepU.srep_def srep_inf trep tfp, for       's arm_machP_of. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdRdiDefU ZdNoGuardU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD.   (* LAST *)
Open Scope Z_scope.

Section NoWin13U.
  Context {rc : runConstT}.
  Variable srep_def : (word -> option byte) -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : (word -> option byte) -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : (word -> option byte) -> zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis srep_def_rdi : forall m L HA pv z ds, srep_def m L HA pv z ds -> ZdRdiDefU.dsk_rdi ds z.

  (** (11-15 D17b/DslSpec/LibRepPNoWin13.v lr_ser_nowin13_P, over the DU Tr2 LibRepP) *)
  Lemma lr_ser_nowin13_U : forall m (d : dstate bptr zt zobj) ps LA LBL i z ds,
    librepP srep_def srep_inf trep tfp m d ps LA LBL ->
    h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) -> dslp_win13 ds = false.
  Proof.
    intros m d ps LA LBL i z ds [HA LRX] E.
    rewrite nthN_nth in E.
    destruct (Nat.lt_ge_cases (N.to_nat i) 16) as [Hi|Hi].
    - pose proof (LibRepP.lux_slot_rep LRX (N.to_nat i) Hi) as SR. unfold slot_rep in SR. destruct SR as (_ & _ & SR).
      rewrite E in SR. destruct SR as (_ & SD).
      exact (ZdNoGuardU.rdi_win13_false ds z (srep_def_rdi _ _ _ _ _ _ SD)).
    - rewrite nth_overflow in E by (rewrite (LibRepP.lux_h16 LRX); lia). discriminate E.
  Qed.
End NoWin13U.

(** (11-15 D17b/DslSpec/LibRepPNoWin13.v srep_def_rdi_P, over the UBSan carrier) the concrete UBSan srep_def carries the RDI
    invariant (its last conjunct) *)
Lemma srep_def_rdi_U : forall m L HA pv z ds,
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.srep_def m L HA pv z ds -> ZdRdiDefU.dsk_rdi ds z.
Proof.
  intros m L HA pv z ds H. unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.srep_def,
    OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.srep_def_hz in H.
  destruct H as (ds' & _ & _ & _ & _ & _ & R). exact R.
Qed.

(** the field at the concrete UBSan srep_def (for       's arm_machP_of) *)
Lemma lr_ser_nowin13_Uc {rc : runConstT} : forall srep_inf trep tfp m (d : dstate bptr zt zobj) ps LA LBL i z ds,
  librepP OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.srep_def srep_inf trep tfp m d ps LA LBL ->
  h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) -> dslp_win13 ds = false.
Proof.
  intros srep_inf trep tfp. exact (lr_ser_nowin13_U _ srep_inf trep tfp srep_def_rdi_U).
Qed.
