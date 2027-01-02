
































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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflArmLib6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflNeed6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_Type2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require MsgA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflArmT6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflG1LibA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflG1TdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflG1TdA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflG1TdA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflG1TdA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflG1TdA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflG1TdA7.


From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6A Require Import IvA.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflArmN6a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end; lia) | lia ].
Local Ltac nia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end; nia) | nia ].
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Lemma disp_TYPE : forall flush w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TYPE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.dispatch OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush w = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_TYPE OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush w.
Proof. intros flush w H. cbv beta iota zeta delta [dispatch abind gs]. rewrite H. reflexivity. Qed.

Lemma disp_TYPEDO : forall flush w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TYPEDO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.dispatch OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush w = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_TYPEDO OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush w.
Proof. intros flush w H. cbv beta iota zeta delta [dispatch abind gs]. rewrite H. reflexivity. Qed.

Lemma ity_A_eq : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TYPE = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1TdA1.ity_A. Proof. reflexivity. Qed.
Lemma itd_D_eq : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TYPEDO = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1TdA1.itd_D. Proof. reflexivity. Qed.


Lemma t2_eq : forall h, 0 <= h -> h mod 2 ^ 3 / 2 ^ 1 = (h / 2 ^ 1) mod 2 ^ 2.
Proof.
  intros h Hh. rewrite <- !Z.land_ones by lia. rewrite <- !Z.shiftr_div_pow2 by lia.
  rewrite Z.shiftr_land. reflexivity.
Qed.

Section P23.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v). Local Abbreviation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v).
  Local Abbreviation TOT0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_TOT0 v). Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FK := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_FK v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).
  Local Abbreviation flush := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_flush v).



  Lemma disp_anyG : forall (pc0 : Z) (w0 w' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M0 : word -> option byte) R M R1 M1,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc0) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_disp) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w' M1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v w' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v R1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w')) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w')) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w')) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.HEAD <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w') <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.MEM -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w') <= NO -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w') <= NI ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.same_blocksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w') -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w') = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0)) M0 M1 ->
    exists R' M' pc',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc0) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v w0 M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun tt w') R' M' pc'.
  Proof using C FP.
    intros pc0 w0 w' M0 R M R1 M1 MS1 HM1 HX1 HF1 G17 G23 G5 Hmd Hput Hnx SB Ep MF1.
    destruct (ia_head_entry v C RNG w' R1 M1 FP HM1 HX1 HF1 G17 G23 G5 Hmd Hput Hnx) as (R2 & M2 & MS2 & HE2 & MF2).
    exists R2, M2, (pca_arm (is_mode (w_s w'))).
    split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
    cbn [arm_postA]. split; [reflexivity|]. split; [exact HE2|]. split; [exact SB|].
    rewrite Ep. eapply MFRAMEA_trans; [exact MF1 | rewrite <- Ep; exact MF2].
  Qed.


  Lemma LXA_td : forall s c r s' r', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TYPE \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TYPEDO) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_flags s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_flags s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_havedict s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_havedict s ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.live_modeA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s') -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.bk_okA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s') (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_back s') -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s' <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.FLAGS ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_in r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_in r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s' c r').
  Proof.
    intros s c r s' r' HX Hm E1 E2 E3 E4 Hl Hb Nf Ei Er.
    pose proof HX as (_ & _ & _ & _ & _ & X6 & X7 & _). cbn [w_s w_c w_r] in X6, X7.
    apply (LXA_chg v s c r s' c r' HX); try assumption.
    - destruct Hm as [Hm|Hm]; rewrite Hm; unfold TYPE, TYPEDO, HEAD; discriminate.
    - destruct Hm as [Hm|Hm]; rewrite Hm; unfold TYPE, TYPEDO, BAD; discriminate.
    - rewrite Er. exact X6.
  Qed.

  Local Ltac sbt SB0 :=
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR8a.sbA_trans; [exact SB0 |]; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.same_blocksA;
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_last OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.fixedtables OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_lencode OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_lenbits OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_distcode OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_distbits
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_self_blk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window_blk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits];
    repeat split; reflexivity.
  Local Ltac mfw :=
    first [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; right; right; left; lia]
          | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; left; lia]
          | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; right; right; right; lia] ].

  Local Ltac mfw_cs :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK in *;
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; right; left; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK in *; lia].



  Lemma lmemA_csp8 : forall (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M : word -> option byte) (x : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w M -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) <= NO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (CSP - 8)) (Z_to_le_bytes 8 x)).
  Proof using C.
    intros w M x HM Hput.
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_CShi v C) as CHi.
    pose proof (ia_am v C) as (Am_C & _).
    assert (Hm8 : CSP mod 8 = 0) by (Z.div_mod_to_equations; lia).
    assert (H16 : 16384 <= CSP) by (unfold IA_CSTK, HIGHMEM_LO in *; lia).
    set (M' := wbytes M (zw (CSP - 8)) (Z_to_le_bytes 8 x)).
    assert (HA8 : agree_out [(CSP - 8, 8)] M M').
    { subst M'. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; lia |].
      intros y Hy. cbn [in_franges]. rewrite length_Z_to_le_bytes' in Hy. lia. }
    assert (HA : agree_out (StackA.stk_out CSP (8 * 1)) M M').
    { apply (agree_out_weaken _ _ _ _ HA8). intros y Hy. cbn [in_franges] in Hy.
      unfold StackA.stk_out. cbn [in_franges]. left. lia. }
    pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
    assert (StkT : StackA.stk_shz0 s6a_segs M' CSP IA_CSTK).
    { eapply stk_shz0_agree; [exact HA8 | | exact Stk].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      exact (no_shadow_inS (CSP - IA_CSTK) IA_CSTK (CSP - IA_CSTK) IA_CSTK y Am_C Am_C
               ltac:(unfold IA_CSTK; lia) ltac:(unfold IA_CSTK; lia) Hy). }
    apply (lmemA_stk v w M M' 1 C HM ltac:(lia) HA (fun y Hy => wbytes_grows _ _ _ y Hy)); [| | exact Hput].
    - subst M'. apply mem_inv_wbytes; [exact (la_inv _ _ _ HM) | lia | rewrite length_Z_to_le_bytes'; lia |].
      intros y Hy. rewrite length_Z_to_le_bytes' in Hy. apply (la_map_cs _ _ _ HM).
      cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy. unfold IA_CSTK. lia.
    - exact (proj2 (stkk_split M' CSP 1 Hm8 H16 ltac:(lia) StkT)).
  Qed.


  Local Ltac feed_done W :=
    lazymatch type of W with @ex _ _ => idtac | ?T => idtac "FEED-LEFT" T; fail 1 end.




  Lemma lmemA_bad_last : forall s c r n0 r' (M : word -> option byte) (lv m a : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_next r n0)) M -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r <= NO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.MsgA.msgA_ok m a ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_last s lv) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icset_msg c m) r')
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 12)) (Z_to_le_bytes 4 lv)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (ZP + 48)) (Z_to_le_bytes 8 a))
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD))
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r'))).
  Proof using C.
    intros s c r n0 r' M lv m a HM Hput OK Ep Eo Er El.
    pose proof (lmemA_upd_last v _ M lv C HM Hput) as K1.
    pose proof (lmemA_msg v _ _ m a C K1 Hput OK) as K2.
    pose proof (lmemA_upd_mode v _ _ BAD C K2 Hput) as K3.
    exact (lmemA_next v _ r' _ C K3 Ep Eo Er El Hput).
  Qed.





  Lemma itd_tail : forall (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M0 : word -> option byte) s c r1 n0 R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_next r1 n0)) M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.RGA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TYPE \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TYPEDO) -> 3 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r1) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 12) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 12) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.same_blocksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w0) s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r1) M0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0) ->
    exists R' M' pc',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1TdA1.itd_J) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v w0 M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Type2.InflA_Type.typedo_B flush (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1)) R' M' pc'.
  Proof using C FP.
    intros w0 M0 s c r1 n0 R M HM HX RG Hmd B3 HF G19 G17 G23 G5 H11 H10 SB0 MF0 Ep0.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS6 & AmF6 & AmS & HZ & HZa & Z47 & DZS & DZF6
                                & AmZ & HI0 & I47 & HNI & AmI).
    assert (DS : S + 7176 <= FA \/ FA + 544 <= S) by lia.
    assert (DZF : ZP + 112 <= FA \/ FA + 544 <= ZP) by lia.
    assert (AmF : LayoutA.amem_rng FA 544) by (unfold LayoutA.amem_rng, SHB in *; lia).
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_flush v C) as Cfl.
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    pose proof (la_map_S _ _ _ HM) as MSm. unfold mapped in MSm.
    pose proof (la_map_Z _ _ _ HM) as MZm. unfold mapped in MZm.
    pose proof (la_map_f _ _ _ HM) as MFm. unfold mapped in MFm.
    pose proof (ia_fs v _ _ 224 _ HM ltac:(unfold ia_fslots; ia_inl)) as C224.
    pose proof (ia_fs v _ _ 504 _ HM ltac:(unfold ia_fslots; ia_inl)) as C504.
    assert (WF : forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> M y <> None) by (intros y Hy; apply MFm; lia).
    assert (WS : forall y : word, S <= bv_unsigned y < S + 7176 -> M y <> None) by (intros y Hy; apply MSm; lia).
    assert (WZ : forall y : word, ZP + 48 <= bv_unsigned y < ZP + 56 -> M y <> None) by (intros y Hy; apply MZm; lia).
    assert (FpF : rng RNG FA 544) by (apply (rng_sub RNG FA 672); [exact (ia_fpF v RNG FP C) | lia | lia]).
    pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
      by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia).
    assert (Hx64 : 0 <= I0 + ir_next r1 < 2 ^ 64) by lia.
    assert (Hput : 0 <= ir_put (irset_next r1 n0) <= NO) by (cbn [ir_put irset_next]; lia).
    rewrite Ep0 in MF0.
    set (t := ir_hold r1 mod 2 ^ 3 / 2 ^ 1).
    assert (Ht : (ir_hold r1 / 2 ^ 1) mod 2 ^ 2 = t) by (unfold t; symmetry; apply t2_eq; lia).
    assert (Tr : 0 <= t < 4).
    { rewrite <- Ht. pose proof (Z.mod_pos_bound (ir_hold r1 / 2 ^ 1) (2 ^ 2) ltac:(lia)). lia. }
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Type2.InflA_Type.typedo_B. cbv zeta. cbn [w_s w_c w_r]. rewrite Ht.
    set (lv := ir_hold r1 mod 2 ^ 1).
    set (r2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Type2.InflA_Type.r_drop3 r1).
    pose proof (lmemA_upd_last v (mkW s c (irset_next r1 n0)) M lv C HM Hput) as K1.
    cbn [wset_s wset_r wset_c w_s w_r w_c] in K1.
    assert (MF1 : MFRAMEA v (ir_put (w_r w0)) (ir_put (w_r w0)) M0 (wbytes M (zw (S + 12)) (Z_to_le_bytes 4 lv)))
      by (eapply MFRAMEA_trans; [exact MF0 | mfw]).
    assert (Pr2 : ir_put r2 = ir_put r1 /\ ir_next r2 = ir_next r1 /\ ir_have r2 = ir_have r1 /\ ir_left r2 = ir_left r1)
      by (unfold r2; repeat split; reflexivity).
    destruct Pr2 as (Pp & Pn & Ph & Pl).
    assert (Ep2 : ir_put (w_r (mkW s c r2)) = ir_put (w_r w0)) by (cbn; exact Ep0).
    assert (HX2 : forall s', is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> is_flags s' = is_flags s ->
                             is_havedict s' = is_havedict s -> live_modeA (is_mode s') ->
                             bk_okA (is_mode s') (is_back s') -> is_mode s' <> FLAGS -> LXA v (mkW s' c r2))
      by (intros s' E1 E2 E3 E4 Hl Hb Nf; exact (LXA_td s c r1 s' r2 HX Hmd E1 E2 E3 E4 Hl Hb Nf eq_refl eq_refl)).
    assert (G23r : zw (ir_hold r1 / 2 ^ 3) = zw (ir_hold r2)) by reflexivity.
    assert (G5r : zw (ir_bits r1 - 3) = zw (ir_bits r2)) by reflexivity.
    destruct (Z.eq_dec t 0) as [T0|T0].
    {
      rewrite (proj2 (Z.eqb_eq _ _) T0).
      assert (T0' : ir_hold r1 mod 2 ^ 3 / 2 ^ 1 = 0) by exact T0.
      pose proof (itd_st M R FA S ZP (I0 + ir_next r1) (ir_hold r1) (ir_bits r1)) as W.
      iaA_feedq W. feed_done W.
      destruct W as (R1 & MS1 & A5 & A23 & FR1).
      pose proof (lmemA_upd_mode v _ _ STORED C K1 ltac:(cbn; lia)) as K2. cbn [wset_s wset_r wset_c w_s w_r w_c] in K2.
      pose proof (lmemA_next v _ r2 _ C K2 eq_refl eq_refl eq_refl eq_refl ltac:(cbn; lia)) as K3.
      cbn [wset_s wset_r wset_c w_s w_r w_c] in K3.
      apply (disp_anyG itd_J w0 _ M0 R M R1 _ MS1 K3).
      - apply HX2; cbn [wset_s wset_r wset_c w_s w_r w_c iset_mode iset_last is_wrap is_wbits is_flags is_havedict
                        is_mode is_back]; try reflexivity.
        + unfold live_modeA, STORED, SYNC. lia.
        + unfold bk_okA, STORED, LENEXT, DIST. split; intros E; discriminate E.
        + unfold STORED, FLAGS. discriminate.
      - unfold LFIXA; iaA_keepr; repeat split; assumption.
      - iaA_keepr; exact G17.
      - rewrite A23; exact G23r.
      - rewrite A5; exact G5r.
      - cbn [wset_s wset_r wset_c w_s w_r w_c is_mode iset_mode]. unfold HEAD, STORED, MEM. first [lia | match goal with |- ?G => idtac "GMD" G end; fail].
      - cbn [wset_s wset_r wset_c w_s w_r w_c]. first [lia | match goal with |- ?G => idtac "GPUT" G end; fail].
      - cbn [wset_s wset_r wset_c w_s w_r w_c]. lia.
      - sbt SB0.
      - exact Ep2.
      - do 2 (eapply MFRAMEA_trans; [| mfw]). exact MF1. }
    destruct (Z.eq_dec t 1) as [T1|T1].
    {

      rewrite (proj2 (Z.eqb_neq _ _) T0), (proj2 (Z.eqb_eq _ _) T1).
      assert (T1' : ir_hold r1 mod 2 ^ 3 / 2 ^ 1 = 1) by exact T1.
      pose proof (ia_fs v _ _ 360 _ HM ltac:(unfold ia_fslots; ia_inl)) as C360.
      pose proof (ia_fs v _ _ 488 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488b.
      assert (C488 : cell s6a_segs M (FA + 488) 8 16209) by exact C488b.
      pose proof (ia_fs v _ _ 480 _ HM ltac:(unfold ia_fslots; ia_inl)) as C480.
      pose proof (ia_fs v _ _ 408 _ HM ltac:(unfold ia_fslots; ia_inl)) as C408.
      pose proof (ia_fs v _ _ 368 _ HM ltac:(unfold ia_fslots; ia_inl)) as C368.
      pose proof (ia_FK v C) as HFK.
      pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_CShi v C) as CHi.
      pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2).
      pose proof (ia_o_S v C) as OS.
      assert (OF : AddrAU.img_hi <= FA) by (unfold IA_SAVE in *; lia).
      assert (HC : HIGHMEM_LO + 16 <= CSP) by (unfold IA_CSTK in *; lia).
      assert (HC2 : CSP <= 2 ^ 47) by lia.
      assert (DCF : CSP <= FA \/ FA + 544 <= CSP - 16)
        by (pose proof (ia_d_fC v C) as DFC; unfold IA_CSTK, IA_SAVE in *; lia).
      assert (DCS : CSP <= S \/ S + 7176 <= CSP - 16).
      { destruct (Z_le_gt_dec CSP S) as [L|L]; [left; exact L|].
        destruct (Z_le_gt_dec (S + 7176) (CSP - 16)) as [L'|L']; [right; exact L'|]. exfalso.
        destruct (ia_d_sS v C (Z.max S (CSP - 16)) ltac:(lia_nd)) as (N1 & _). apply N1. unfold IA_CSTK. lia_nd. }
      pose proof (proj1 (la_rt _ _ _ HM)) as HSB.
      pose proof (la_map_cs _ _ _ HM) as MCs. unfold mapped in MCs.
      assert (WC : forall y : word, CSP - 8 <= bv_unsigned y < CSP -> M y <> None)
        by (intros y Hy; apply MCs; unfold IA_CSTK; lia).
      pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rnf & Rcs & Rimg & Rzsh & Rsh & Rns).
      assert (FpC : rng RNG (CSP - 16) 16) by (eapply rng_sub; [exact Rcs | unfold IA_CSTK in *; lia | lia]).
      assert (FpI : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)) by (eapply rng_sub; [exact Rimg | lia | lia]).
      assert (Hhv : 0 <= ir_have r1 < 2 ^ 64) by lia_nd.
      pose proof (lmemA_csp8 _ _ itd_FXR K1 ltac:(cbn [wset_s wset_r wset_c w_s w_r w_c ir_put irset_next]; lia)) as K2.
      pose proof (lmemA_upd_lencode v _ _ CLenfix C K2 ltac:(cbn; lia)) as K3. cbn [wset_s wset_r wset_c w_s w_r w_c] in K3.
      pose proof (lmemA_upd_lenbits v _ _ 9 C K3 ltac:(cbn; lia)) as K4. cbn [wset_s wset_r wset_c w_s w_r w_c] in K4.
      pose proof (lmemA_upd_distcode v _ _ CDistfix C K4 ltac:(cbn; lia)) as K5. cbn [wset_s wset_r wset_c w_s w_r w_c] in K5.
      pose proof (lmemA_upd_distbits v _ _ 5 C K5 ltac:(cbn; lia)) as K6. cbn [wset_s wset_r wset_c w_s w_r w_c] in K6.
      pose proof (lmemA_upd_mode v _ _ LEN_ C K6 ltac:(cbn; lia)) as K7. cbn [wset_s wset_r wset_c w_s w_r w_c] in K7.
      pose proof (lmemA_next v _ r2 _ C K7 eq_refl eq_refl eq_refl eq_refl ltac:(cbn; lia)) as K8.
      cbn [wset_s wset_r wset_c w_s w_r w_c] in K8.
      destruct (Z.eq_dec flush Z_TREES) as [F6|F6].
      - rewrite (proj2 (Z.eqb_eq _ _) F6).
        assert (F6' : flush = 6) by (unfold Z_TREES in F6; lia_nd).
        pose proof (ia_fs v _ _ 416 _ HM ltac:(unfold ia_fslots; ia_inl)) as C416.
        pose proof (la_retc _ _ _ HM) as C264r. cbn [w_r ir_ret irset_next] in C264r.
        assert (C264 : cell s6a_segs M (FA + 264) 8 (ir_ret r1 mod 2 ^ 64)).
        { eapply cell_mod; [exact C264r | cbn; rewrite Z.mod_mod by lia; reflexivity]. }
        assert (Hret : 0 <= ir_ret r1 mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
        pose proof (itd_fxt M R FA S ZP (I0 + ir_next r1) (ir_hold r1) (ir_bits r1) (ir_have r1) (ir_ret r1 mod 2 ^ 64)
                      flush CSP FK) as W.
        iaA_feedq W. feed_done W.
        destruct W as (R1 & MS1 & A5 & A23 & A17 & A26 & A1 & A15 & A2 & FR1).
        exists R1. eexists. exists pca_leave. split; [exact MS1|].
        cbn [arm_postA]. split; [reflexivity|].
        split.
        + unfold loop_postA.
          split; [exists (ir_ret r2); exact K8|].
          split; [apply HX2; cbn [wset_s wset_r wset_c w_s w_r w_c iset_mode iset_last InflateArms.fixedtables iset_lencode iset_lenbits iset_distcode
                                  iset_distbits is_wrap is_wbits is_flags is_havedict is_mode is_back]; try reflexivity;
                  [unfold live_modeA, LEN_, SYNC; lia | unfold bk_okA, LEN_, LENEXT, DIST; split; intros E; discriminate E
                  | unfold LEN_, FLAGS; discriminate]|].
          split; [sbt SB0|].
          unfold LREGA_leave. split; [apply LFIXLA_of; unfold LFIXA; iaA_keepr; repeat split; assumption|].
          split; [unfold LVARSA; cbv zeta; cbn [w_r];
                  split; [exact A17|]; split; [rewrite A23; exact G23r | rewrite A5; exact G5r]|].
          cbn [w_r]. rewrite A26, zw_mod. reflexivity.
        + cbn [w_r]. rewrite Pp, Ep0. eapply MFRAMEA_trans. 2: apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.MFRAMEA_w. 4: (intros x' Hx'; cbn in Hx'; left; lia_nd). 3: (cbn; lia_nd). 2: lia_nd. eapply MFRAMEA_trans; [| mfw].
          eapply MFRAMEA_trans; [| mfw]. eapply MFRAMEA_trans; [| mfw].
          eapply MFRAMEA_trans; [| mfw]. eapply MFRAMEA_trans; [| mfw].
          eapply MFRAMEA_trans; [| mfw_cs].
          exact MF1.
      - rewrite (proj2 (Z.eqb_neq _ _) F6).
        assert (F6' : flush <> 6) by (unfold Z_TREES in F6; lia_nd).
        pose proof (itd_fx M R FA S ZP (I0 + ir_next r1) (ir_hold r1) (ir_bits r1) (ir_have r1) flush CSP FK) as W.
        iaA_feedq W. feed_done W.
        destruct W as (R1 & MS1 & A5 & A23 & A17 & A1 & A15 & A2 & FR1).
        apply (disp_anyG itd_J w0 _ M0 R M R1 _ MS1 K8).
        + apply HX2; cbn [wset_s wset_r wset_c w_s w_r w_c iset_mode iset_last InflateArms.fixedtables iset_lencode iset_lenbits iset_distcode
                          iset_distbits is_wrap is_wbits is_flags is_havedict is_mode is_back]; try reflexivity.
          * unfold live_modeA, LEN_, SYNC. lia.
          * unfold bk_okA, LEN_, LENEXT, DIST. split; intros E; discriminate E.
          * unfold LEN_, FLAGS. discriminate.
        + unfold LFIXA; iaA_keepr; repeat split; assumption.
        + exact A17.
        + rewrite A23; exact G23r.
        + rewrite A5; exact G5r.
        + cbn [wset_s wset_r wset_c w_s w_r w_c is_mode iset_mode]. unfold HEAD, LEN_, MEM. first [lia | match goal with |- ?G => idtac "GMD" G end; fail].
        + cbn [wset_s wset_r wset_c w_s w_r w_c]. lia_nd.
        + cbn [wset_s wset_r wset_c w_s w_r w_c]. lia_nd.
        + sbt SB0.
        + exact Ep2.
        + eapply MFRAMEA_trans. 2: apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.MFRAMEA_w. 4: (intros x' Hx'; cbn in Hx'; left; lia_nd). 3: (cbn; lia_nd). 2: lia_nd. eapply MFRAMEA_trans; [| mfw].
          eapply MFRAMEA_trans; [| mfw]. eapply MFRAMEA_trans; [| mfw].
          eapply MFRAMEA_trans; [| mfw]. eapply MFRAMEA_trans; [| mfw].
          eapply MFRAMEA_trans; [| mfw_cs]. exact MF1. }
    destruct (Z.eq_dec t 2) as [T2|T2].
    {
      rewrite (proj2 (Z.eqb_neq _ _) T0), (proj2 (Z.eqb_neq _ _) T1), (proj2 (Z.eqb_eq _ _) T2).
      assert (T2' : ir_hold r1 mod 2 ^ 3 / 2 ^ 1 = 2) by exact T2.
      pose proof (itd_tb M R FA S ZP (I0 + ir_next r1) (ir_hold r1) (ir_bits r1)) as W.
      iaA_feedq W. feed_done W.
      destruct W as (R1 & MS1 & A5 & A23 & FR1).
      pose proof (lmemA_upd_mode v _ _ TABLE C K1 ltac:(cbn; lia)) as K2. cbn [wset_s wset_r wset_c w_s w_r w_c] in K2.
      pose proof (lmemA_next v _ r2 _ C K2 eq_refl eq_refl eq_refl eq_refl ltac:(cbn; lia)) as K3.
      cbn [wset_s wset_r wset_c w_s w_r w_c] in K3.
      apply (disp_anyG itd_J w0 _ M0 R M R1 _ MS1 K3).
      - apply HX2; cbn [wset_s wset_r wset_c w_s w_r w_c iset_mode iset_last is_wrap is_wbits is_flags is_havedict
                        is_mode is_back]; try reflexivity.
        + unfold live_modeA, TABLE, SYNC. lia.
        + unfold bk_okA, TABLE, LENEXT, DIST. split; intros E; discriminate E.
        + unfold TABLE, FLAGS. discriminate.
      - unfold LFIXA; iaA_keepr; repeat split; assumption.
      - iaA_keepr; exact G17.
      - rewrite A23; exact G23r.
      - rewrite A5; exact G5r.
      - cbn [wset_s wset_r wset_c w_s w_r w_c is_mode iset_mode]. unfold HEAD, TABLE, MEM. first [lia | match goal with |- ?G => idtac "GMD" G end; fail].
      - cbn [wset_s wset_r wset_c w_s w_r w_c]. lia.
      - cbn [wset_s wset_r wset_c w_s w_r w_c]. lia.
      - sbt SB0.
      - exact Ep2.
      - do 2 (eapply MFRAMEA_trans; [| mfw]). exact MF1. }

    assert (T3 : t = 3) by lia.
    rewrite (proj2 (Z.eqb_neq _ _) T0), (proj2 (Z.eqb_neq _ _) T1), (proj2 (Z.eqb_neq _ _) T2).
    assert (T3' : ir_hold r1 mod 2 ^ 3 / 2 ^ 1 = 3) by exact T3.
    pose proof (itd_bd M R FA S ZP (I0 + ir_next r1) (ir_hold r1) (ir_bits r1)) as W.
    iaA_feedq W. feed_done W.
    destruct W as (R1 & MS1 & A5 & A23 & FR1).
    assert (OK : MsgA.msgA_ok MSG_invalid_block_type AddrAStr.d_inflate__str_6)
      by (right; vm_compute; repeat (first [left; reflexivity | right])).
    pose proof (lmemA_bad_last s c r1 n0 r2 M lv _ _ HM ltac:(lia) OK eq_refl eq_refl eq_refl eq_refl) as K4.
    apply (disp_anyG itd_J w0 _ M0 R M R1 _ MS1 K4).
    - apply (LXA_hbad v (iset_last s lv) c r2 MSG_invalid_block_type); [| unfold MSG_invalid_block_type; lia].
      apply HX2; cbn [iset_last is_wrap is_wbits is_flags is_havedict is_mode is_back]; try reflexivity.
      + destruct Hmd as [Hm|Hm]; rewrite Hm; unfold live_modeA, TYPE, TYPEDO, SYNC; lia.
      + destruct Hmd as [Hm|Hm]; rewrite Hm; unfold bk_okA, TYPE, TYPEDO, LENEXT, DIST; split; intros E; discriminate E.
      + destruct Hmd as [Hm|Hm]; rewrite Hm; unfold TYPE, TYPEDO, FLAGS; discriminate.
    - unfold LFIXA; iaA_keepr; repeat split; assumption.
    - iaA_keepr; exact G17.
    - rewrite A23; exact G23r.
    - rewrite A5; exact G5r.
    - cbn [wset_s wset_r wset_c w_s w_r w_c is_mode iset_mode]. unfold HEAD, BAD, MEM. first [lia | match goal with |- ?G => idtac "GMD" G end; fail].
    - cbn [wset_s wset_r wset_c w_s w_r w_c]. lia.
    - cbn [wset_s wset_r wset_c w_s w_r w_c]. lia.
    - sbt SB0.
    - exact Ep2.
    - do 3 (eapply MFRAMEA_trans; [| mfw]). exact MF1.
  Qed.


  Lemma land_m8 : forall b, 0 <= b < 64 -> Z.land b (-8) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap32 (b - Z.land b 7).
  Proof.
    intros b Hb. assert (L7 : Z.land b 7 = b mod 2 ^ 3) by (change 7 with (Z.ones 3); apply Z.land_ones; lia).
    rewrite L7.
    pose proof (Z.mod_pos_bound b (2 ^ 3) ltac:(lia)) as Bm.
    pose proof (Z.div_mod b (2 ^ 3) ltac:(lia)) as Dm.
    pose proof (Z.div_pos b (2 ^ 3) ltac:(lia) ltac:(lia)) as Dp.
    rewrite wrap32_id by lia.
    change (-8) with (Z.lnot (Z.ones 3)). rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia.
    rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia. lia.
  Qed.




  Lemma itd_core : forall (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M0 : word -> option byte) s c r R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.RGA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TYPE \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TYPEDO) -> - 2 ^ 31 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_last s < 2 ^ 31 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LVARSA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) R ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.same_blocksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w0) s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r) M0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0) ->
    exists R' M' pc',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1TdA1.itd_D) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v w0 M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_TYPEDO OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r)) R' M' pc'.
  Proof using C FP.
    intros w0 M0 s c r R M HM HX RG Hmd HL HF HV SB0 MF0 Ep0.
    pose proof HV as (V17 & V23 & V5). cbn [w_r] in V17, V23, V5.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS6 & AmF6 & AmS & HZ & HZa & Z47 & DZS & DZF6
                                & AmZ & HI0 & I47 & HNI & AmI).
    assert (DS : S + 7176 <= FA \/ FA + 544 <= S) by lia.
    assert (DZF : ZP + 112 <= FA \/ FA + 544 <= ZP) by lia.
    assert (AmF : LayoutA.amem_rng FA 544) by (unfold LayoutA.amem_rng, SHB in *; lia).
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & Zi & _).
    pose proof (la_map_S _ _ _ HM) as MSm. unfold mapped in MSm.
    pose proof (ia_fs v _ _ 336 _ HM ltac:(unfold ia_fslots; ia_inl)) as C336.
    pose proof (ia_fs v _ _ 488 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488b.
    assert (C488 : cell s6a_segs M (FA + 488) 8 16209) by exact C488b.
    pose proof (ia_fs v _ _ 504 _ HM ltac:(unfold ia_fslots; ia_inl)) as C504.
    pose proof (ia_fs v _ _ 416 _ HM ltac:(unfold ia_fslots; ia_inl)) as C416.
    pose proof (ia_fs v _ _ 480 _ HM ltac:(unfold ia_fslots; ia_inl)) as C480.
    pose proof (la_retc _ _ _ HM) as C264r. cbn [w_r] in C264r.
    assert (C264 : cell s6a_segs M (FA + 264) 8 (ir_ret r mod 2 ^ 64)).
    { eapply cell_mod; [exact C264r | cbn; rewrite Z.mod_mod by lia; reflexivity]. }
    assert (Hret : 0 <= ir_ret r mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
    pose proof (la_nextc _ _ _ HM) as C536. cbn [w_r] in C536.
    pose proof (isl_last s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ (la_sc _ _ _ HM)) as C12.
    cbn [is_last iset_head w_s] in C12.
    assert (WS : forall y : word, S <= bv_unsigned y < S + 7176 -> M y <> None) by (intros y Hy; apply MSm; lia).
    assert (FpF : rng RNG FA 544) by (apply (rng_sub RNG FA 672); [exact (ia_fpF v RNG FP C) | lia | lia]).
    pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
    assert (Hh64 : 0 <= ir_hold r < 2 ^ 64)
      by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r) 64 ltac:(lia) ltac:(lia)); lia).
    assert (Hx64 : 0 <= I0 + ir_next r < 2 ^ 64) by lia.
    destruct (Z.eq_dec (is_last s) 0) as [L0|L0].
    2: {
      iv16; rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Type2.InflA_Type.arm_TYPEDO_last flush s c r L0).
      set (r' := irset_bits (irset_hold r (Z.shiftr (ir_hold r) (Z.land (ir_bits r) 7)))
                            (wrap32 (ir_bits r - Z.land (ir_bits r) 7))).

      assert (Pp' : ir_put r' = ir_put r) by reflexivity. assert (Pn' : ir_next r' = ir_next r) by reflexivity.
      assert (MS : exists R1, mstepsF s6a_segs RNG (mkst R (zw itd_D) M s6a_rom)
                     (mkst R1 (zw pca_disp) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 16206)) s6a_rom)
                     /\ getr R1 5 = zw (Z.land (ir_bits r) (-8))
                     /\ getr R1 23 = zw (Z.shiftr (ir_hold r) (Z.land (ir_bits r) 7))
                     /\ (forall q, reg_in q [5; 10; 11; 12; 23]%bv = false -> getr R1 q = getr R q)).
      { destruct (Z_lt_le_dec 0 (is_last s)) as [Lp|Ln].
        - pose proof (itd_last M R FA S ZP (I0 + ir_next r) (ir_hold r) (ir_bits r) (ir_ret r mod 2 ^ 64) (is_last s))
            as W.
          iaA_feedq W. feed_done W. exact W.
        - assert (C12n : cell s6a_segs M (S + 12) 4 (is_last s + 2 ^ 32)).
          { eapply cell_mod; [exact C12|]. cbn. rewrite Z.add_mod, Z.mod_same, Z.add_0_r, Z.mod_mod by lia.
            reflexivity. }
          pose proof (itd_lastn M R FA S ZP (ir_hold r) (ir_bits r) (is_last s + 2 ^ 32)) as W.
          iaA_feedq W. feed_done W. exact W. }
      destruct MS as (R1 & MS1 & A5 & A23 & FR1).
      pose proof (lmemA_rset v (mkW s c r) r' M HM eq_refl eq_refl eq_refl eq_refl eq_refl) as K1.
      cbn [wset_s wset_r wset_c w_s w_r w_c] in K1.
      pose proof (lmemA_upd_mode v _ _ CHECK C K1 ltac:(cbn; lia)) as K2.
      cbn [wset_s wset_r wset_c w_s w_r w_c] in K2.
      rewrite Ep0 in MF0.
      apply (disp_anyG itd_D w0 _ M0 R M R1 _ MS1 K2).
      - apply (LXA_td s c r _ r' HX Hmd); cbn [iset_mode is_wrap is_wbits is_flags is_havedict is_mode is_back];
          try reflexivity.
        + unfold live_modeA, CHECK, SYNC. lia.
        + unfold bk_okA, CHECK, LENEXT, DIST. split; intros E; discriminate E.
        + unfold CHECK, FLAGS. discriminate.
      - unfold LFIXA; iaA_keepr; repeat split; assumption.
      - iaA_keepr; exact V17.
      - rewrite A23. reflexivity.
      - rewrite A5, land_m8 by lia. reflexivity.
      - cbn [wset_s wset_r wset_c w_s w_r w_c is_mode iset_mode]. unfold HEAD, CHECK, MEM. lia.
      - cbn [wset_s wset_r wset_c w_s w_r w_c]. lia.
      - cbn [wset_s wset_r wset_c w_s w_r w_c]. lia.
      - sbt SB0.
      - cbn. exact Ep0.
      - eapply MFRAMEA_trans; [exact MF0 | mfw]. }

    destruct (Z_lt_le_dec (ir_bits r) 3) as [B2|B3].
    - destruct (Z.eq_dec (ir_have r) 0) as [V0|V0].
      +
        iv16; rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Type2.InflA_Type.arm_TYPEDO_leave flush s c r (mkW s c r) L0
                   (nb_leave 7 3 (mkW s c r) ltac:(cbn [w_r]; lia) V0)).
        pose proof (itd_dry M R FA S ZP (I0 + ir_next r) (ir_hold r) (ir_bits r) (ir_have r) (ir_ret r mod 2 ^ 64)
                      (is_last s)) as W.
        iaA_feedq W. feed_done W.
        destruct W as (R1 & MS1 & A26 & FR1).
        exists R1, M, pca_leave. split; [exact MS1|].
        cbn [arm_postA]. split; [reflexivity|].
        split; [| cbn [w_r]; rewrite Ep0 in MF0; rewrite Ep0; exact MF0].
        unfold loop_postA.
        split; [exists (ir_ret r); destruct r; exact HM|]. split; [exact HX|]. split; [exact SB0|].
        unfold LREGA_leave. split; [apply LFIXLA_of; unfold LFIXA; iaA_keepr; repeat split; assumption|].
        split; [unfold LVARSA; cbv zeta; cbn [w_r]; iaA_keepr; repeat split; assumption|].
        cbn [w_r]. rewrite A26, zw_mod. reflexivity.
      +
        pose proof (lmemA_in_at v _ M (ir_next r) HM ltac:(lia)) as Cb0. cbn [w_c] in Cb0.
        destruct (RGA_pull1 v C (mkW s c r) RG ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia))
          as (RG1 & Ehold & Ebits & Ehave & Enext & Hbyte).
        cbn [w_r w_c] in Ehold, Ebits, Ehave, Enext, Hbyte.
        set (r1 := w_r (pull1 (mkW s c r))) in *.
        assert (Ep : pull1 (mkW s c r) = mkW s c r1) by reflexivity.
        assert (HN : NEEDBITS 3 (mkW s c r) = ARun tt (mkW s c r1)).
        { rewrite <- Ep. unfold NEEDBITS. apply (nb_pull 7 3 (mkW s c r)); cbn [w_r]; [lia | exact V0 | fold r1; lia]. }
        destruct (ia_in4 v RNG FP C _ _ HM ltac:(lia)) as (ZpI & AmPI & FpP & FpPs).
        assert (Hhv : 0 < ir_have r < 2 ^ 31) by lia.
        pose proof (itd_pull M R FA S (I0 + ir_next r) (ir_hold r) (ir_bits r) (ir_have r)
                      (arr_get (ic_input c) (ir_next r)) I0 NI (is_last s)) as W.
        iaA_feedq W. feed_done W.
        destruct W as (R1 & MS1 & A23 & A5 & A17 & A19 & A11 & A10 & A15 & FR1).
        assert (P0b : 0 < 2 ^ ir_bits r) by (apply Z.pow_pos_nonneg; lia).
        iv16; rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Type2.InflA_Type.arm_TYPEDO_run flush s c r s c r1 L0 HN ltac:(rewrite Ebits; lia_nd)
                   ltac:(rewrite Ehold, Ebits, Z.pow_add_r by lia; nia_nd)).
        pose proof (lmemA_rset v (mkW s c r) (irset_next r1 (ir_next r)) M HM eq_refl eq_refl eq_refl eq_refl eq_refl)
          as HM1. cbn [wset_s wset_r wset_c w_s w_r w_c] in HM1.
        destruct (itd_tail w0 M0 s c r1 (ir_next r) R1 M HM1 (LXA_rset v (mkW s c r) r1 HX eq_refl eq_refl eq_refl eq_refl)
                    RG1 Hmd ltac:(lia) ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                    ltac:(rewrite A19, Enext; f_equal; lia) ltac:(rewrite A17, Ehave; reflexivity)
                    ltac:(rewrite A23, Ehold; reflexivity) ltac:(rewrite A5, Ebits; reflexivity)
                    A11 A10 SB0 MF0 Ep0)
          as (R2 & M2 & pc2 & MS2 & POST).
        exists R2, M2, pc2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact POST].
    -
      iv16; rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Type2.InflA_Type.arm_TYPEDO_run flush s c r s c r L0
                 (needbits_k_done 8 3 (mkW s c r) B3) ltac:(lia) ltac:(lia)).
      pose proof (itd_skip M R FA S ZP (I0 + ir_next r) (ir_hold r) (ir_bits r) (ir_ret r mod 2 ^ 64) (is_last s)) as W.
      iaA_feedq W. feed_done W.
      destruct W as (R1 & MS1 & A11 & A10 & A19 & FR1).
      pose proof (lmemA_rset v (mkW s c r) (irset_next r (ir_next r)) M HM eq_refl eq_refl eq_refl eq_refl eq_refl)
        as HM1. cbn [wset_s wset_r wset_c w_s w_r w_c] in HM1.
      destruct (itd_tail w0 M0 s c r (ir_next r) R1 M HM1 HX RG Hmd B3
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                  A19 ltac:(iaA_keepr; exact V17) ltac:(iaA_keepr; exact V23) ltac:(iaA_keepr; exact V5)
                  A11 A10 SB0 MF0 Ep0)
        as (R2 & M2 & pc2 & MS2 & POST).
      exists R2, M2, pc2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact POST].
  Qed.



  Lemma ity_core : forall (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M0 : word -> option byte) s c r R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.RGA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TYPE ->
    - 2 ^ 31 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_last s < 2 ^ 31 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LVARSA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) R ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.same_blocksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w0) s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r) M0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0) ->
    exists R' M' pc',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1TdA1.ity_A) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v w0 M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_TYPE OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r)) R' M' pc'.
  Proof using C FP.
    intros w0 M0 s c r R M HM HX RG Hm HL HF HV SB0 MF0 Ep0.
    pose proof HV as (V17 & V23 & V5). cbn [w_r] in V17, V23, V5.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS6 & AmF6 & AmS & HZ & HZa & Z47 & DZS & DZF6
                                & AmZ & HI0 & I47 & HNI & AmI).
    assert (DS : S + 7176 <= FA \/ FA + 544 <= S) by lia.
    assert (DZF : ZP + 112 <= FA \/ FA + 544 <= ZP) by lia.
    assert (AmF : LayoutA.amem_rng FA 544) by (unfold LayoutA.amem_rng, SHB in *; lia).
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_flush v C) as Cfl.
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    pose proof (ia_fs v _ _ 176 _ HM ltac:(unfold ia_fslots; ia_inl)) as C176.
    pose proof (ia_fs v _ _ 416 _ HM ltac:(unfold ia_fslots; ia_inl)) as C416.
    pose proof (ia_fs v _ _ 504 _ HM ltac:(unfold ia_fslots; ia_inl)) as C504.
    pose proof (la_retc _ _ _ HM) as C264r. cbn [w_r] in C264r.
    assert (C264 : cell s6a_segs M (FA + 264) 8 (ir_ret r mod 2 ^ 64)).
    { eapply cell_mod; [exact C264r | cbn; rewrite Z.mod_mod by lia; reflexivity]. }
    assert (Hret : 0 <= ir_ret r mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
    assert (FpF : rng RNG FA 544) by (apply (rng_sub RNG FA 672); [exact (ia_fpF v RNG FP C) | lia | lia]).
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
    assert (Hh64 : 0 <= ir_hold r < 2 ^ 64)
      by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r) 64 ltac:(lia) ltac:(lia)); lia).
    assert (Hx64 : 0 <= I0 + ir_next r < 2 ^ 64) by lia.
    unfold arm_TYPE. cbn [iv_flush_exits ivar_16 andb].
    destruct (Z_le_gt_dec 5 flush) as [F5|Fl4].
    -
      assert (EB : ((flush =? Z_BLOCK) || (flush =? Z_TREES))%bool = true).
      { unfold Z_BLOCK, Z_TREES. destruct (Z.eq_dec flush 5) as [->|N5]; [reflexivity|].
        rewrite (proj2 (Z.eqb_neq _ _) N5). replace flush with 6 by lia. reflexivity. }
      rewrite EB.
      pose proof (ity_lv M R FA S ZP (I0 + ir_next r) (ir_hold r) (ir_bits r) (ir_ret r mod 2 ^ 64) flush 0) as W.
      iaA_feedq W. feed_done W.
      destruct W as (R1 & MS1 & A26 & FR1).
      exists R1, M, pca_leave. split; [exact MS1|].
      cbn [aleave arm_postA]. split; [reflexivity|].
      split; [| cbn [w_r]; rewrite Ep0 in MF0; rewrite Ep0; exact MF0].
      unfold loop_postA.
      split; [exists (ir_ret r); destruct r; exact HM|]. split; [exact HX|]. split; [exact SB0|].
      unfold LREGA_leave. split; [apply LFIXLA_of; unfold LFIXA; iaA_keepr; repeat split; assumption|].
      split; [unfold LVARSA; cbv zeta; cbn [w_r]; iaA_keepr; repeat split; assumption|].
      cbn [w_r]. rewrite A26, zw_mod. reflexivity.
    -
      assert (EB : ((flush =? Z_BLOCK) || (flush =? Z_TREES))%bool = false).
      { unfold Z_BLOCK, Z_TREES. rewrite (proj2 (Z.eqb_neq flush 5) ltac:(lia)), (proj2 (Z.eqb_neq flush 6) ltac:(lia)).
        reflexivity. }
      rewrite EB.
      assert (C176' : cell s6a_segs M (FA + 176) 8 (flush + (2 ^ 64 - 5))).
      { eapply cell_mod; [exact C176|]. change (8 * Z.of_nat 8) with 64.
        replace (flush + (2 ^ 64 - 5)) with ((flush - 5) + 1 * 2 ^ 64) by lia. rewrite Z.mod_add by lia.
        reflexivity. }
      pose proof (ity_go M R FA S ZP (I0 + ir_next r) (ir_hold r) (ir_bits r) (ir_ret r mod 2 ^ 64) flush 0) as W.
      iaA_feedq W. feed_done W.
      destruct W as (R1 & MS1 & FR1).
      destruct (itd_core w0 M0 s c r R1 M HM HX RG (or_introl Hm) HL
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                  ltac:(unfold LVARSA; cbv zeta; cbn [w_r]; iaA_keepr; repeat split; assumption) SB0 MF0 Ep0)
        as (R2 & M2 & pc2 & MS2 & POST).
      exists R2, M2, pc2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact POST].
  Qed.
End P23.

Theorem arm_TYPE_simA_N : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmN6a.arm_stmtAN OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TYPE.
Proof.
  unfold InflArmN6a.arm_stmtAN. intros v RNG w R M NPw C FP Hm HE PI.
  pose proof (NPw : 0 <= ir_next (w_r w)) as N4.
  destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite (disp_TYPE (ca_flush v) (mkW s c r) Hm).
  pose proof HE as (HM & HX & (HF & HV & H26 & H10) & C512 & H29).
  pose proof (RGA_of_pinvc v _ PI N4) as RG.
  assert (HL : - 2 ^ 31 <= is_last s < 2 ^ 31).
  { pose proof PI as PI'. unfold pinvc in PI'. destruct PI' as (_ & PL & _).
    pose proof (proj1 (LRNGq_iff _ _ _ _ _ _ _) PL) as (SR & _).
    unfold SRNGq in SR. cbn [w_s] in SR. destruct SR as (_ & Hl & _). exact Hl. }
  rewrite ity_A_eq.
  exact (ity_core v C RNG FP (mkW s c r) M s c r R M HM HX RG Hm HL HF HV (sbA_refl s) (mfA_refl v _ M) eq_refl).
Qed.

Theorem arm_TYPE_simA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_stmtA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TYPE.
Proof. exact (InflArmN6a.arm_stmtA_of_N TYPE arm_TYPE_simA_N). Qed.

Theorem arm_TYPE_simAT_N : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmN6a.arm_stmtATN OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TYPE.
Proof. exact (InflArmN6a.arm_stmtATN_of_N TYPE arm_TYPE_simA_N). Qed.

Theorem arm_TYPE_simAT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmT6a.arm_stmtAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TYPE.
Proof. exact (InflArmN6a.arm_stmtAT_of_N TYPE arm_TYPE_simAT_N). Qed.

Theorem arm_TYPEDO_simA_N : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmN6a.arm_stmtAN OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TYPEDO.
Proof.
  unfold InflArmN6a.arm_stmtAN. intros v RNG w R M NPw C FP Hm HE PI.
  pose proof (NPw : 0 <= ir_next (w_r w)) as N4.
  destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite (disp_TYPEDO (ca_flush v) (mkW s c r) Hm).
  pose proof HE as (HM & HX & (HF & HV & H26 & H10) & C512 & H29).
  pose proof (RGA_of_pinvc v _ PI N4) as RG.
  pose proof RG as (_ & _ & _ & _ & _ & _ & Rput & _). cbn [w_s w_c w_r] in Rput.
  assert (HL : - 2 ^ 31 <= is_last s < 2 ^ 31).
  { pose proof PI as PI'. unfold pinvc in PI'. destruct PI' as (_ & PL & _).
    pose proof (proj1 (LRNGq_iff _ _ _ _ _ _ _) PL) as (SR & _).
    unfold SRNGq in SR. cbn [w_s] in SR. destruct SR as (_ & Hl & _). exact Hl. }
  rewrite itd_D_eq.
  exact (itd_core v C RNG FP (mkW s c r) M s c r R M HM HX RG (or_intror Hm) HL HF HV (sbA_refl s) (mfA_refl v _ M)
           eq_refl).
Qed.

Theorem arm_TYPEDO_simA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_stmtA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TYPEDO.
Proof. exact (InflArmN6a.arm_stmtA_of_N TYPEDO arm_TYPEDO_simA_N). Qed.

Theorem arm_TYPEDO_simAT_N : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmN6a.arm_stmtATN OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TYPEDO.
Proof. exact (InflArmN6a.arm_stmtATN_of_N TYPEDO arm_TYPEDO_simA_N). Qed.

Theorem arm_TYPEDO_simAT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmT6a.arm_stmtAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TYPEDO.
Proof. exact (InflArmN6a.arm_stmtAT_of_N TYPEDO arm_TYPEDO_simAT_N). Qed.
End FXG.
