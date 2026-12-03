



















From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AddrAStr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflCallC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AdlNullF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CkNullPfA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClMa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflArmLib6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflArmLib6b. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflDict6h.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenF4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflArmT6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzLibA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflG1LibA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflG1TdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflG1TdA6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflG1DiA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflG1DiA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflG1DiA3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflArmN6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflArms6.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac mst lem := rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.abind_run; rewrite lem; cbv beta iota.



Lemma arm_DICT_run0 : forall iv fl s c r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_havedict s = 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_DICT iv fl (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r)
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARet OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_NEED_DICT (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_hold s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArms6.InflA_Dict2.dict_c c r) r).
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArms6.InflA_Dict2.arm_DICT_run. Qed.

Lemma arm_DICTID_runD : forall iv fl s c r r1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.NEEDBITS 32 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun tt (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_DICTID iv fl (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r)
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_DICT iv fl (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_check s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ZSWAP32 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1))) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DICT) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icset_adler c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ZSWAP32 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1)))
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_hold r1 0) 0)).
Proof.
  intros iv fl s c r r1 HN. unfold arm_DICTID. rewrite abind_run, HN. cbv beta iota.
  mst OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.HOLD_eq. mst OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.set_adler_check_eq. mst OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.INITBITS_eq.
  mst OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.set_mode_eq. reflexivity.
Qed.

Lemma arm_DICTID_leave : forall iv fl s c r w1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.NEEDBITS 32 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ALeave w1 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_DICTID iv fl (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ALeave w1.
Proof. intros iv fl s c r w1 HN. unfold arm_DICTID. rewrite abind_run, HN. reflexivity. Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Lemma disp_DICT : forall flush w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DICT -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.dispatch OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush w = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_DICT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush w.
Proof. intros flush w H. cbv beta iota zeta delta [dispatch abind gs]. rewrite H. reflexivity. Qed.

Lemma disp_DICTID : forall flush w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DICTID -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.dispatch OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush w = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_DICTID OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush w.
Proof. intros flush w H. cbv beta iota zeta delta [dispatch abind gs]. rewrite H. reflexivity. Qed.

Lemma idc_A_eq : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DICT = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1DiA2.idc_A. Proof. reflexivity. Qed.
Lemma idi_A_eq : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DICTID = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1DiA1.idi_A. Proof. reflexivity. Qed.

Local Ltac mfw :=
  first [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; right; right; left; lia]
        | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; left; lia]
        | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; right; right; right; lia] ].

Section P4.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v). Local Abbreviation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v).
  Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FK := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_FK v). Local Abbreviation R0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_R0 v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).
  Local Abbreviation flush := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_flush v).



  Definition DREGA (R : bvmap 5 word) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw CSP /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ZP /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw NF /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 4.
  Lemma DREGA_of : forall R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v R -> DREGA R.
  Proof.
    intros R (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
    repeat split; assumption.
  Qed.

  Local Ltac cwo := apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_other; [| lia | cbn; lia | lia | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.length_Z_to_le_bytes'; cbn; lia
                                             | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.length_Z_to_le_bytes'; cbn; lia].


  Lemma lmemA_tin : forall s c r (M : word -> option byte) (x : Z), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r <= NO ->
    0 <= x < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icset_total_in c x) r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (ZP + 16)) (Z_to_le_bytes 8 x)).
  Proof using C.
    intros s c r M x HM Hput Hx.
    pose proof (ia_sep_facts v C)
      as (DZF & DSF & DZS & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    pose proof (la_zs _ _ _ HM) as (Y0 & Y8 & Y16 & Y24 & Y32 & Y40 & (ma & Ym & Yok) & Y56 & Y64 & Y72 & Y80 & Y96 & Y88).
    cbn [w_c] in Y0, Y8, Y16, Y24, Y32, Y40, Ym, Y56, Y64, Y72, Y80, Y96, Y88.
    set (M' := wbytes M (zw (ZP + 16)) (Z_to_le_bytes 8 x)).
    assert (HZ : izsA v M' (icset_total_in c x)).
    { unfold izsA. subst M'. destruct c.
      cbn [icset_total_in] in *.
      split; [cwo; exact Y0|]. split; [cwo; exact Y8|]. split; [apply cell_write_same; [lia | cbn; lia]|].
      split; [cwo; exact Y24|]. split; [cwo; exact Y32|]. split; [cwo; exact Y40|].
      split; [exists ma; split; [cwo; exact Ym | exact Yok]|].
      split; [cwo; exact Y56|]. split; [cwo; exact Y64|]. split; [cwo; exact Y72|]. split; [cwo; exact Y80|].
      split; [cwo; exact Y96 | cwo; exact Y88]. }
    pose proof (lmemA_zw v (mkW s c r) (icset_total_in c x) M M' C HM
                  ltac:(intros y Hy; subst M'; rewrite wbytes_inside by (rewrite ?length_Z_to_le_bytes'; cbn; lia);
                        reflexivity)
                  ltac:(intros y Hy; subst M'; apply wbytes_grows; exact Hy)
                  ltac:(cbn [w_r]; exact Hput) ltac:(destruct c; reflexivity) ltac:(destruct c; reflexivity) HZ) as K.
    cbn [wset_c] in K. exact K.
  Qed.



  Lemma di_ckad : forall (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (M : word -> option byte) (A : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r <= NO -> 0 <= A < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_check s A) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icset_adler c A) r)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 40)) (Z_to_le_bytes 8 A)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (ZP + 96)) (Z_to_le_bytes 8 A)).
  Proof using C.
    intros s c r M A HM Hput HA.
    pose proof (ia_sep_facts v C)
      as (DZF & DSF & DZS & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    pose proof (lmemA_upd_check v (mkW s c r) M A C HM ltac:(cbn [w_r]; exact Hput)) as Q1.
    cbn [wset_s w_s w_c w_r] in Q1.
    pose proof (icset_adler_fieldsA c A) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
    pose proof (la_zs _ _ _ Q1) as (Y0 & Y8 & Y16 & Y24 & Y32 & Y40 & (ma & Ym & Yok) & Y56 & Y64 & Y72 & Y80 & Y96 & Y88).
    cbn [w_c] in Y0, Y8, Y16, Y24, Y32, Y40, Ym, Y56, Y64, Y72, Y80, Y96, Y88.
    assert (HZq : izsA v (wbytes (wbytes M (zw (S + 40)) (Z_to_le_bytes 8 A)) (zw (ZP + 96)) (Z_to_le_bytes 8 A))
                    (icset_adler c A)).
    { unfold izsA. rewrite E1, E2, E3, E4, E7, E8, E10, E11.
      split; [cwo; exact Y0|]. split; [cwo; exact Y8|]. split; [cwo; exact Y16|]. split; [cwo; exact Y24|].
      split; [cwo; exact Y32|]. split; [cwo; exact Y40|]. split; [exists ma; split; [cwo; exact Ym | exact Yok]|].
      split; [cwo; exact Y56|]. split; [cwo; exact Y64|]. split; [cwo; exact Y72|]. split; [cwo; exact Y80|].
      split; [apply cell_write_same; [lia | cbn; lia] | cwo; exact Y88]. }
    assert (HOq : forall x : word, ~ (ZP <= bv_unsigned x < ZP + 112) ->
                 wbytes (wbytes M (zw (S + 40)) (Z_to_le_bytes 8 A)) (zw (ZP + 96)) (Z_to_le_bytes 8 A) x
                 = wbytes M (zw (S + 40)) (Z_to_le_bytes 8 A) x).
    { intros x Hx. rewrite wbytes_inside by (rewrite ?length_Z_to_le_bytes'; cbn; lia). reflexivity. }
    pose proof (lmemA_zw v (mkW (iset_check s A) c r) (icset_adler c A) _ _ C Q1
                  HOq ltac:(intros x Hx; apply wbytes_grows; exact Hx)
                  ltac:(cbn [w_r]; exact Hput) ltac:(cbn [w_c]; exact E5) ltac:(cbn [w_c]; exact E6) HZq) as Q2.
    cbn [wset_c w_s w_r] in Q2. exact Q2.
  Qed.



  Lemma dict_core : forall (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M0 : word -> option byte) s c r R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.RGA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DICT ->
    - 2 ^ 31 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_last s < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_total_in c < 2 ^ 64 -> DREGA R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LVARSA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) R ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.same_blocksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w0) s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r) M0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0) ->
    exists R' M' pc',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1DiA2.idc_A) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v w0 M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_DICT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r)) R' M' pc'.
  Proof using C FP.
    intros w0 M0 s c r R M HM HX RG Hm HL Htin HD HV SB0 MF0 Ep0.
    pose proof HV as (V17 & V23 & V5). cbn [w_r] in V17, V23, V5.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HD as (D2 & D8 & D9 & D18 & D21 & D27 & D24 & D3 & D4).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_CShi v C) as CHi.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rnf & Rcs & Rimg & Rzsh & Rsh & Rns).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
    pose proof HX as (_ & _ & _ & _ & Xin & Xret & Xmsg & Xhd & _). cbn [w_s w_c w_r] in Xin, Xret, Xmsg, Xhd.
    assert (Hput : 0 <= ir_put r <= NO) by lia.
    assert (Hh64 : 0 <= ir_hold r < 2 ^ 64)
      by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r) 64 ltac:(lia) ltac:(lia)); lia).
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _ & _ & _ & _ & _ & _ & _ & Stk).
    pose proof (isl_havedict s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ (la_sc _ _ _ HM)) as C20.
    cbn [is_havedict iset_head w_s] in C20.
    pose proof (ia_fs v _ _ 112 _ HM ltac:(unfold ia_fslots; ia_inl)) as C112.
    pose proof (la_map_f _ _ _ HM) as MF. unfold mapped in MF.
    pose proof (la_map_S _ _ _ HM) as MS. unfold mapped in MS.
    pose proof (la_map_Z _ _ _ HM) as MZ. unfold mapped in MZ.
    destruct Xhd as [Hd0 | Hd1].
    -
      rewrite (arm_DICT_run0 ivar_16 flush s c r Hd0).
      rewrite Hd0 in C20.
      pose proof (ia_fs v _ _ 416 _ HM ltac:(unfold ia_fslots; ia_inl)) as C416.
      pose proof (ia_fs v _ _ 312 _ HM ltac:(unfold ia_fslots; ia_inl)) as C312.
      pose proof (ia_fs v _ _ 280 _ HM ltac:(unfold ia_fslots; ia_inl)) as C280.
      pose proof (ia_fs v _ _ 304 _ HM ltac:(unfold ia_fslots; ia_inl)) as C304.
      pose proof (ia_fs v _ _ 288 _ HM ltac:(unfold ia_fslots; ia_inl)) as C288.
      pose proof (ia_fs v _ _ 392 _ HM ltac:(unfold ia_fslots; ia_inl)) as C392.
      pose proof (ia_fs v _ _ 296 _ HM ltac:(unfold ia_fslots; ia_inl)) as C296.
      pose proof (ia_fs v _ _ 256 _ HM ltac:(unfold ia_fslots; ia_inl)) as C256.
      pose proof (ia_fs v _ _ 376 _ HM ltac:(unfold ia_fslots; ia_inl)) as C376.
      pose proof (ia_fs v _ _ 384 _ HM ltac:(unfold ia_fslots; ia_inl)) as C384.
      pose proof (ia_fs v _ _ 408 _ HM ltac:(unfold ia_fslots; ia_inl)) as C408.
      pose proof (la_putc _ _ _ HM) as C464. cbn [w_r] in C464.
      pose proof (la_leftc _ _ _ HM) as C496. cbn [w_r] in C496.
      pose proof (la_nextc _ _ _ HM) as C536. cbn [w_r] in C536.


      pose proof (ia_fs v _ _ 344 _ HM ltac:(unfold ia_fslots; ia_inl)) as Cin.
      pose proof (la_zs _ _ _ HM) as (_ & _ & Z16 & _). cbn [w_c] in Z16.
      destruct (idc_nd M R FA ZP S FK (P0 + ir_put r) (ir_left r) (I0 + ir_next r) (ir_have r) (ir_hold r) (ir_bits r)
                  (ic_total_in c) (NI - 4)
                  RNG D9 D18 D21 V17 V23 V5 HFA HFAa HZ HZa HS HSa (ia_FK _ C) ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(lia) Hh64 ltac:(lia) Htin ltac:(lia) DZF DS DZS AmF AmZ AmS Zz Zs C112 C20
                  C416 C312 C464 C280 C496 C304 C536 C288 C392 C296 C256 C376 C384 Z16 Cin C408
                  ltac:(intros x Hx; apply MZ; lia) ltac:(intros x Hx; apply MS; lia)
                  FpF FpZ FpS FpZs FpSs)
        as (R1 & MS1 & R1_26 & R1_1 & FR1).
      pose proof (lmemA_restore v s c r M C HM Hput ltac:(lia) ltac:(lia) ltac:(lia)) as HM2.
      unfold RESTORE in HM2. cbv zeta in HM2. cbn [w_s w_c w_r] in HM2.

      set (tin' := wrap64 (ic_total_in c + wrap32 (NI - 4 - ir_have r))).
      assert (Htin' : 0 <= tin' < 2 ^ 64).
      { unfold tin', wrap64. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
        apply Z.mod_pos_bound. lia. }
      assert (B1 : Z_to_le_bytes 8 (ic_total_in c + (NI - 4 - ir_have r) mod 2 ^ 32) = Z_to_le_bytes 8 tin').
      { unfold tin', wrap64, wrap32. change 18446744073709551615 with (Z.ones 64). change 4294967295 with (Z.ones 32).
        rewrite !Z.land_ones by lia. rewrite Z_to_le_bytes_mod64 by lia. reflexivity. }
      rewrite B1 in MS1.
      pose proof (lmemA_tin _ _ r _ tin' HM2 Hput Htin') as HM3.


      assert (Ew : InflCallC.lfix (SRet Z_NEED_DICT)
                     (mkW (iset_bits (iset_hold s (ir_hold r)) (ir_bits r)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArms6.InflA_Dict2.dict_c c r) r)
                   = mkW (iset_bits (iset_hold s (ir_hold r)) (ir_bits r))
                         (icset_total_in (icset_avail_in (icset_next_in (icset_avail_out (icset_next_out c (ir_put r))
                                                                           (ir_left r)) (ir_next r)) (ir_have r)) tin') r).
      { cbn [InflCallC.lfix]. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArms6.InflA_Dict2.ndfix_dict.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArms6.InflA_Dict2.dict_cm, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArms6.InflA_Dict2.restore_c. subst tin'.
        rewrite Xin. reflexivity. }
      exists R1, (wbytes (lf_mem1 M ZP S (I0 + ir_next r) (ir_have r) (P0 + ir_put r) (ir_left r) (ir_hold r) (ir_bits r))
                         (zw (ZP + 16)) (Z_to_le_bytes 8 tin')),
        pca_ret.
      split; [exact MS1|].
      cbn [arm_postA]. split; [reflexivity|].
      split.
      + unfold loop_postA.
        split; [rewrite Ew; exact (LMEMANS_of v _ _ (LMEMAN_of v _ _ HM3))|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArms6.InflA_Dict2.dict_c, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArms6.InflA_Dict2.restore_c.
        split.
        { cbn [w_s w_c w_r].
          apply (LXA_chg v s c r _ _ r HX ltac:(rewrite Hm; unfold DICT, HEAD; lia) ltac:(rewrite Hm; unfold DICT, BAD; lia));
            cbn [iset_bits iset_hold is_wrap is_wbits is_flags is_havedict is_mode is_back icset_avail_in icset_next_in
                 icset_avail_out icset_next_out icset_total_in ic_msg];
            try reflexivity.
          - rewrite Hm. unfold live_modeA, DICT, SYNC. lia.
          - rewrite Hm. unfold bk_okA, DICT, LENEXT, DIST. split; intros E; discriminate E.
          - rewrite Hm. unfold DICT, FLAGS. discriminate.
          - exact Xret.
          - exact Xmsg. }
        split.
        { unfold same_blocksA in SB0 |- *.
          cbn [w_s iset_bits iset_hold is_self_blk is_window_blk is_wbits] in SB0 |- *. exact SB0. }
        cbn [w_s w_c w_r ic_next_out icset_avail_in icset_next_in icset_avail_out icset_next_out icset_total_in].
        split; [unfold LREGA_ret; iaA_keepr; repeat split; first [exact R1_26 | exact R1_1 | assumption]|].
        split; [unfold Z_NEED_DICT, Z_OK; lia|].
        split; [unfold Z_NEED_DICT; lia | reflexivity].
      + cbn [w_r].
        eapply MFRAMEA_trans; [exact MF0|].
        unfold lf_mem1.
        do 6 (eapply MFRAMEA_trans; [| mfw]).
        mfw.
    -
      assert (Hd1' : is_havedict s <> 0) by lia.
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflDict6h.arm_DICT_run1 ivar_16 flush s c r Hd1').
      rewrite Hd1 in C20.

      destruct (idc_hd M R FA S (ir_bits r) (ir_have r) RNG D9 D21 V5 V17 HFA HFAa HS HSa ltac:(lia) ltac:(lia)
                  DS AmF AmS Zs C112 C20 FpF FpS FpSs)
        as (R1 & MS1 & B1 & B10 & B11 & B12 & B20 & B19 & FR1).

      assert (Hm8 : CSP mod 8 = 0) by (Z.div_mod_to_equations; lia).
      assert (H16 : 16384 <= CSP) by (unfold IA_CSTK, HIGHMEM_LO in *; lia).
      destruct (CkNullPfA.adler32_null_run6aF_ok RNG M R1 CSP (zw idc_RA)
                  ltac:(unfold ADLER_FR6A, IA_CSTK, HIGHMEM_LO in *; lia) ltac:(lia)
                  ltac:(intros x Hx; apply (la_map_cs _ _ _ HM); unfold ADLER_FR6A, IA_CSTK in *; lia)
                  (la_inv _ _ _ HM) (proj1 (la_rt _ _ _ HM))
                  ltac:(unfold ADLER_FR6A; exact (proj2 (stkk_split M CSP 22 Hm8 H16 ltac:(lia) Stk)))
                  ltac:(apply ret_ok_even; reflexivity) B1
                  ltac:(change (reg_get R1 2) with (getr R1 2); iaA_keepr; exact D2) B11 B12 Rimg
                  ltac:(eapply rng_sub; [exact Rcs | unfold ADLER_FR6A, IA_CSTK in *; lia
                                        | unfold ADLER_FR6A, IA_CSTK in *; lia]))
        as (R2 & M2 & MS2 & A10 & A2 & FR2 & AG2 & GR2 & INV2 & STK2).
      pose proof (lmemA_stk v (mkW s c r) M M2 22 C HM ltac:(lia) AG2 GR2 INV2 STK2 Hput) as HM2.
      pose proof (mfA_stk v C (ir_put r) M M2 22 ltac:(lia) AG2 GR2) as MF2.

      pose proof (la_sh _ _ _ HM2) as (Zs2 & Zz2 & _).
      pose proof (ia_fs v _ _ 352 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as C352.
      pose proof (ia_fs v _ _ 328 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as C328.
      pose proof (ia_fs v _ _ 408 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as C408.
      pose proof (ia_fs v _ _ 480 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as C480.
      pose proof (ia_fs v _ _ 504 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as C504.
      rewrite ShadowSym.shadow_of_div in C504.
      pose proof (ia_fs v _ _ 488 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as C488.
      pose proof (la_map_S _ _ _ HM2) as MS2'. unfold mapped in MS2'.
      pose proof (la_map_Z _ _ _ HM2) as MZ2. unfold mapped in MZ2.
      destruct (idc_after M2 R2 FA S ZP FK (ir_bits r) (ir_have r) RNG
                  ltac:(iaA_keepr; exact D9) ltac:(iaA_keepr; exact D21)
                  ltac:(change (getr R2 10) with (reg_get R2 10); exact A10)
                  ltac:(iaA_keepr; exact B20) ltac:(iaA_keepr; exact B19)
                  HFA HFAa HS HSa HZ HZa (ia_FK _ C) ltac:(lia) ltac:(lia) DS DZS DZF AmS AmF AmZ Zs2 Zz2
                  C352 C328 C408 C480 C504 C488
                  ltac:(intros y Hy; apply MS2'; lia) ltac:(intros y Hy; apply MZ2; lia) FpF FpS FpSs FpZ FpZs)
        as (R3 & MS3 & E1 & E15 & E17 & E5 & FR3).
      pose proof (di_ckad s c r M2 1 HM2 Hput ltac:(lia)) as K1.
      pose proof (lmemA_upd_mode v (mkW (iset_check s 1) (icset_adler c 1) r) _ TYPE C K1 Hput) as K2.
      cbn [wset_s w_s] in K2.
      set (s' := iset_mode (iset_check s iadler32_init) TYPE).
      set (c' := icset_adler c iadler32_init).
      set (M3 := wbytes (wbytes (wbytes M2 (zw (S + 40)) (Z_to_le_bytes 8 1)) (zw (ZP + 96)) (Z_to_le_bytes 8 1))
                        (zw (S + 8)) (Z_to_le_bytes 4 16191)) in MS3.
      assert (HM3 : LMEMA v (mkW s' c' r) M3) by exact K2.
      assert (HX3 : LXA v (mkW s' c' r)).
      { apply (LXA_chg v s c r s' c' r HX ltac:(rewrite Hm; unfold DICT, HEAD; lia)
                 ltac:(rewrite Hm; unfold DICT, BAD; lia));
          subst s' c'; cbn [iset_mode iset_check is_wrap is_wbits is_flags is_havedict is_mode is_back icset_adler ic_msg];
          try reflexivity.
        - unfold live_modeA, TYPE, SYNC. lia.
        - unfold bk_okA, TYPE, LENEXT, DIST. split; intros E; discriminate E.
        - unfold TYPE, FLAGS. discriminate.
        - exact Xret.
        - exact Xmsg. }
      assert (RG3 : RGA v (mkW s' c' r)).
      { exact RG. }
      assert (HF3 : LFIXA v R3).
      { unfold LFIXA. rewrite E1, E15.
        split; [iaA_keepr; first [exact A2 | exact D2]|].
        iaA_keepr. repeat split; first [assumption | reflexivity]. }
      assert (HV3 : LVARSA v (mkW s' c' r) R3).
      { unfold LVARSA. cbv zeta. cbn [w_r]. rewrite E17, E5.
        iaA_keepr. repeat split; first [assumption | reflexivity]. }
      destruct (ity_core v C RNG FP w0 M0 s' c' r R3 M3 HM3 HX3 RG3 eq_refl HL HF3 HV3
                  ltac:(unfold same_blocksA in SB0 |- *; subst s';
                        cbn [iset_mode iset_check is_self_blk is_window_blk is_wbits] in SB0 |- *; exact SB0)
                  ltac:(eapply MFRAMEA_trans; [exact MF0|]; subst M3;
                        eapply MFRAMEA_trans; [| mfw]; eapply MFRAMEA_trans; [| mfw];
                        eapply MFRAMEA_trans; [exact MF2 | mfw])
                  Ep0)
        as (R4 & M4 & pc4 & MS4 & POST).
      exists R4, M4, pc4. split; [| exact POST].
      exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2
               (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4))).
  Qed.
End P4.

Theorem arm_DICT_simA_N : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmN6a.arm_stmtAN OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DICT.
Proof.
  unfold InflArmN6a.arm_stmtAN. intros v RNG w R M NPw C FP Hm HE PI.
  pose proof NPw as N4. unfold InflArmN6a.NPA in N4.
  destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite (disp_DICT (ca_flush v) (mkW s c r) Hm).
  pose proof HE as (HM & HX & (HF & HV & H26 & H10) & C512 & _).
  pose proof (RGA_of_pinvc v _ PI N4) as RG.
  assert (HL : - 2 ^ 31 <= is_last s < 2 ^ 31).
  { pose proof PI as PI'. unfold pinvc in PI'. destruct PI' as (_ & PL & _).
    pose proof (proj1 (LRNGq_iff _ _ _ _ _ _ _) PL) as (SR & _).
    unfold SRNGq in SR. cbn [w_s] in SR. destruct SR as (_ & Hl & _). exact Hl. }

  assert (Htin : 0 <= ic_total_in c < 2 ^ 64).
  { pose proof PI as PI'. unfold pinvc in PI'. destruct PI' as (_ & PL & _).
    pose proof (proj1 (LRNGq_iff _ _ _ _ _ _ _) PL) as (_ & CI & _).
    unfold CINV in CI. cbn [w_c] in CI. destruct CI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ht & _). exact Ht. }
  rewrite idc_A_eq.
  exact (dict_core v C RNG FP (mkW s c r) M s c r R M HM HX RG Hm HL Htin (DREGA_of v R HF) HV
           (same_blocksA_refl s) (MFRAMEA_refl v _ M) eq_refl).
Qed.

Theorem arm_DICT_simAT_N : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmN6a.arm_stmtATN OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DICT.
Proof. exact (InflArmN6a.arm_stmtATN_of_N DICT arm_DICT_simA_N). Qed.

Theorem arm_DICTID_simA_N : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmN6a.arm_stmtAN OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DICTID.
Proof.
  unfold InflArmN6a.arm_stmtAN. intros v RNG w R M NPw C FP Hm HE PI.
  pose proof NPw as N4. unfold InflArmN6a.NPA in N4.
  destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite (disp_DICTID (ca_flush v) (mkW s c r) Hm).
  pose proof HE as (HM & HX & (HF & HV & H26 & H10) & C512 & _).
  pose proof (RGA_of_pinvc v _ PI N4) as RG.
  pose proof RG as (_ & _ & _ & _ & _ & _ & Rput & _). cbn [w_s w_c w_r] in Rput.
  assert (HL : - 2 ^ 31 <= is_last s < 2 ^ 31).
  { pose proof PI as PI'. unfold pinvc in PI'. destruct PI' as (_ & PL & _).
    pose proof (proj1 (LRNGq_iff _ _ _ _ _ _ _) PL) as (SR & _).
    unfold SRNGq in SR. cbn [w_s] in SR. destruct SR as (_ & Hl & _). exact Hl. }

  assert (Htin : 0 <= ic_total_in c < 2 ^ 64).
  { pose proof PI as PI'. unfold pinvc in PI'. destruct PI' as (_ & PL & _).
    pose proof (proj1 (LRNGq_iff _ _ _ _ _ _ _) PL) as (_ & CI & _).
    unfold CINV in CI. cbn [w_c] in CI. destruct CI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ht & _). exact Ht. }
  assert (Hput : 0 <= ir_put r <= ca_NO v) by lia.
  pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                              & HI0 & I47 & HNI & AmI).
  pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
  destruct (idi_nb v C RNG FP s c r R M HM HF HV RG)
    as (R1 & r1 & [(HN & MS1 & HH) | (HN & MS1 & LR)] & Ep & Eo & Er & Ei & El).
  - rewrite (arm_DICTID_runD ivar_16 (ca_flush v) s c r r1 HN).
    destruct HH as (HF1 & G12 & G23 & G13 & RG1 & B32).
    cbn [w_r] in G12, G23, G13, B32.
    pose proof RG1 as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput1 & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput1, Rin.
    pose proof HF1 as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F3 & F4 & F1).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
    pose proof (lmemA_rset v (mkW s c r) (irset_next r1 (ir_next r)) M HM eq_refl Ep Eo Er El) as HM1.
    cbn [wset_r] in HM1.
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    pose proof (ia_fs v _ _ 352 _ HM ltac:(unfold ia_fslots; ia_inl)) as C352.
    pose proof (ia_fs v _ _ 328 _ HM ltac:(unfold ia_fslots; ia_inl)) as C328.
    pose proof (ia_fs v _ _ 480 _ HM ltac:(unfold ia_fslots; ia_inl)) as C480.
    pose proof (ia_fs v _ _ 504 _ HM ltac:(unfold ia_fslots; ia_inl)) as C504.
    rewrite ShadowSym.shadow_of_div in C504.
    pose proof (ia_fs v _ _ 488 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488.
    pose proof (la_map_f _ _ _ HM) as MF. unfold mapped in MF.
    pose proof (la_map_S _ _ _ HM) as MS. unfold mapped in MS.
    pose proof (la_map_Z _ _ _ HM) as MZ. unfold mapped in MZ.
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
      by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia).

    destruct (idi_tail M R1 (fa_ofA (ca_sp v)) (ca_S v) (ca_ZP v) (ir_hold r1) (ca_I0 v + ir_next r1) (ir_have r1)
                F9 F21 G13 G12 G23 HFA HFAa HS HSa HZ HZa Hh64 ltac:(lia) ltac:(lia) DS DZS DZF AmS AmZ AmF Zs Zz
                C352 C328 C480 C504 C488
                ltac:(intros y Hy; apply MF; lia) ltac:(intros y Hy; apply MS; lia) ltac:(intros y Hy; apply MZ; lia)
                RNG FpF FpS FpSs FpZ FpZs)
      as (R2 & MS2 & E23 & E5 & E17 & FR2).
    set (Zc := ZSWAP32 (ir_hold r1)).
    assert (HZc : 0 <= Zc < 2 ^ 64).
    { subst Zc. rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6b.zswap_exec (ir_hold r1)).
      pose proof (Z.mod_pos_bound (Z.lor (Z.lor (ir_hold r1 * 2 ^ 24) (Z.land (ir_hold r1) 65280 * 2 ^ 8))
                                         (Z.lor (Z.land (ir_hold r1 / 2 ^ 8) 65280) (ir_hold r1 mod 2 ^ 32 / 2 ^ 24)))
                    (2 ^ 32) ltac:(lia)). lia. }
    pose proof (di_ckad v C s c (irset_next r1 (ir_next r)) M Zc HM1 ltac:(cbn [ir_put irset_next]; lia) HZc) as K1.
    pose proof (lmemA_upd_mode v (mkW (iset_check s Zc) (icset_adler c Zc) (irset_next r1 (ir_next r))) _ DICT C K1
                  ltac:(cbn [w_r ir_put irset_next]; lia)) as K2.
    cbn [wset_s w_s] in K2.
    pose proof (lmemA_next v _ r1 _ C K2 eq_refl eq_refl eq_refl eq_refl ltac:(cbn; lia)) as K2n.
    cbn [wset_r] in K2n.
    set (r2 := irset_bits (irset_hold r1 0) 0).
    pose proof (lmemA_rset v _ r2 _ K2n eq_refl eq_refl eq_refl eq_refl eq_refl) as K3.
    cbn [wset_r] in K3.
    set (s1 := iset_mode (iset_check s Zc) DICT) in K3. set (c1 := icset_adler c Zc) in K3.
    assert (HX1 : LXA v (mkW s1 c1 r2)).
    { apply (LXA_chg v s c r s1 c1 r2 HX ltac:(rewrite Hm; unfold DICTID, HEAD; lia)
               ltac:(rewrite Hm; unfold DICTID, BAD; lia));
        subst s1 c1 r2; cbn [iset_mode iset_check is_wrap is_wbits is_flags is_havedict is_mode is_back icset_adler ic_msg
                             irset_bits irset_hold ir_in ir_ret];
        try reflexivity.
      - unfold live_modeA, DICT, SYNC. lia.
      - unfold bk_okA, DICT, LENEXT, DIST. split; intros E; discriminate E.
      - unfold DICT, FLAGS. discriminate.
      - exact Ei.
      - pose proof HX as (_ & _ & _ & _ & _ & Xret & _). cbn [w_r] in Xret. rewrite Er. exact Xret.
      - pose proof HX as (_ & _ & _ & _ & _ & _ & Xmsg & _). cbn [w_c] in Xmsg. exact Xmsg. }
    assert (RG2 : RGA v (mkW s1 c1 r2)).
    { pose proof RG1 as RG1'. unfold RGA in RG1' |- *. cbv zeta in RG1' |- *. subst c1 r2.
      cbn [w_r w_c icset_adler ic_input irset_bits irset_hold ir_next ir_have ir_bits ir_hold ir_left ir_put] in RG1' |- *.
      destruct RG1' as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
      refine (conj A1 (conj A2 (conj A3 (conj _ (conj _ (conj A6 (conj A7 A8))))))); change (2 ^ 0) with 1; lia. }
    assert (Htin1 : 0 <= ic_total_in c1 < 2 ^ 64) by (subst c1; destruct c; exact Htin).
    destruct (dict_core v C RNG FP (mkW s c r) M s1 c1 r2 R2 _ K3 HX1 RG2 eq_refl HL Htin1
                ltac:(unfold DREGA; iaA_keepr; repeat split; assumption)
                ltac:(unfold LVARSA; cbv zeta; subst r2; cbn [w_r ir_next ir_have ir_hold ir_bits ir_left irset_bits
                                                                irset_hold];
                      repeat split; assumption)
                ltac:(cbn [w_s]; unfold same_blocksA; subst s1; cbn [iset_mode iset_check is_self_blk is_window_blk is_wbits];
                      repeat split; reflexivity)
                ltac:(cbn [w_r]; subst r2; cbn [ir_put irset_bits irset_hold]; rewrite Ep;
                      do 3 (eapply MFRAMEA_trans; [| mfw]); mfw)
                ltac:(cbn [w_r]; subst r2; cbn [ir_put irset_bits irset_hold]; exact Ep))
      as (R3 & M3 & pc3 & MS3 & POST).
    exists R3, M3, pc3. split; [| exact POST].
    rewrite idi_A_eq. exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3)).
  -
    rewrite (arm_DICTID_leave ivar_16 (ca_flush v) s c r (mkW s c r1) HN).
    pose proof (lmemA_next v (mkW s c r) r1 M C HM Ep Eo Er El Hput) as HML. cbn [wset_r] in HML.
    exists R1, (wbytes M (zw (fa_ofA (ca_sp v) + 536)) (Z_to_le_bytes 8 (ca_I0 v + ir_next r1))), pca_leave.
    split; [rewrite idi_A_eq; exact MS1|].
    cbn [arm_postA]. split; [reflexivity|].
    split; [| cbn [w_r]; rewrite Ep; mfw].
    unfold loop_postA. cbv beta iota.
    split; [exists (ir_ret r1); cbn [InflCallC.lfix wset_r w_r]; destruct r1; exact HML|].
    split; [exact (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El)|].
    split; [apply same_blocksA_refl | exact LR].
Qed.

Theorem arm_DICTID_simAT_N : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmN6a.arm_stmtATN OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DICTID.
Proof. exact (InflArmN6a.arm_stmtATN_of_N DICTID arm_DICTID_simA_N). Qed.

Theorem arm_DICT_simA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_stmtA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DICT.
Proof. exact (InflArmN6a.arm_stmtA_of_N DICT arm_DICT_simA_N). Qed.
Theorem arm_DICT_simAT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmT6a.arm_stmtAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DICT.
Proof. exact (InflArmN6a.arm_stmtAT_of_N DICT arm_DICT_simAT_N). Qed.
Theorem arm_DICTID_simA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_stmtA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DICTID.
Proof. exact (InflArmN6a.arm_stmtA_of_N DICTID arm_DICTID_simA_N). Qed.
Theorem arm_DICTID_simAT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmT6a.arm_stmtAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DICTID.
Proof. exact (InflArmN6a.arm_stmtAT_of_N DICTID arm_DICTID_simAT_N). Qed.
End FXG.
