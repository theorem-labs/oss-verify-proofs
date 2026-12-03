(*         TRIAL            (ZI_INFLATE_P converter route): J6S/InflArms6 carried to the dsl plain image by        's pipeline
   (tablify value mode against                      +                         ). Scratch only. *)
(* P2-A (pc-inflate): the Arms section rebuilt on J6U/InflArms6's (E9p / E12 / E13): arm_stmt0, the gzip header arms
   FLAGS .. HCRC and HEAD under every wrap (       's P2-C,        's            ), CRC / CRCN, CBC, LL1C / LL2C,
   and DISPATCH to inf_loop_sim. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
(* tablify: table AddrEP.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import CalleeAny6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p InflLoop6p Callee6ip InflA_LITp InflA_Termp InflA_Type2p InflA_Copyp InflA_Storedp InflA_Head3p InflA_Check3p InflA_Dict2p InflA_Lengthp InflA_Match5p InflA_Distext3p InflA_Dist7p InflA_Lenext3p InflA_Len7p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InffastSafe IfSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import IfSpec6p InflA_LenFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflA_Cl2p InflA_Cl3p InflA_Llp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflInvC.   (* P2-A (J6U's E9p): dispatch_okc_stmt *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import Callee6cp.   (* P2-A (J6U's E12): crc32_run6pj / crc32_null_run6pj *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require InflGzHcrc3p InflGzCom3p InflGzName3p InflGzExt4p InflGzExl5p InflGzOs3p InflGzTm3p InflGzFl3p InflGzHd3p.   (* P2-A (J6U's E12): HEAD under every wrap, and the gzip header arms FLAGS .. HCRC *)
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Lemma zrange32 : forall (P : Z -> Prop) (lo : Z),
  (forall i : nat, (i < 32)%nat -> P (lo + Z.of_nat i)) -> forall m, lo <= m <= lo + 31 -> P m.
Proof.
  intros P lo H m Hm. replace m with (lo + Z.of_nat (Z.to_nat (m - lo))) by lia. apply H. lia.
Qed.

Section Arms.
  Hypothesis MEMCPY : memcpy_run6p.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis ADLER : adler32_any_run6p ROM.
  Hypothesis CRC : crc32_run6pj ROM.   (* P2-A (J6U's E12): the gzip check *)
  Hypothesis CRCN : crc32_null_run6pj ROM.   (* P2-A (J6U's E12): crc32(0, NULL, 0), HCRC's (and HEAD's gzip) check reset *)
  Hypothesis ITABLE : itable_run6p.
  (* [comment removed for export] *)
  Hypothesis IFAST : inflate_fast_spec6p.
  Hypothesis FFOK : ffok_stmt.
  Hypothesis FASTOK : fastok_stmt.
  Hypothesis GFOB : gfast_ob_stmt.
  Hypothesis FFRAME : fframe_stmt.
  Hypothesis CLPINV : InflA_Cl1p.InflA_Codelens5.cl_pinv_stmt.
  Hypothesis CBC : InflA_Cl3p.InflA_Codelens10.cb_c_stmt.
  (* P2-A (J6U's E9p): the model facts over pinvc taken as named hypotheses *)
  Hypothesis LL1C : InflA_ClSp.InflA_LenlensS.ll1_stepc_stmt.
  Hypothesis LL2C : InflA_ClSp.InflA_LenlensS.ll2c_stmt.
  Hypothesis DISPATCH : InflInvC.dispatch_okc_stmt.

  Theorem arms6p : forall m, HEAD <= m <= SYNC -> arm_stmt0 m.   (* P2-A (J6U's E13): no gz_header *)
  Proof.
    apply (zrange32 arm_stmt0 HEAD). intros i Hi.
    do 32 (destruct i as [|i];
      [ first [ exact (InflGzHd3p.arm_HEAD_sim ROM ROMok CRC CRCN)
              | apply arm_stmt0_of; apply arm_dead_sim; unfold HEAD, SYNC; cbn; lia
              | exact (InflGzHcrc3p.arm_HCRC_sim ROM ROMok CRCN)
              | exact (InflGzCom3p.arm_COMMENT_sim ROM ROMok CRC CRCN)
              | exact (InflGzName3p.arm_NAME_sim ROM ROMok CRC CRCN)
              | exact (InflGzExt4p.arm_EXTRA_sim ROM ROMok CRC CRCN)
              | exact (InflGzExl5p.arm_EXLEN_sim ROM ROMok CRC CRCN)
              | exact (InflGzOs3p.arm_OS_sim ROM ROMok CRC CRCN)
              | exact (InflGzTm3p.arm_TIME_sim ROM ROMok CRC CRCN)
              | exact (InflGzFl3p.arm_FLAGS_sim ROM ROMok CRC CRCN)
              | apply arm_stmt0_of; first [ exact arm_DICTID_sim | exact arm_DICT_sim | exact arm_TYPE_sim | exact arm_TYPEDO_sim
              | exact (arm_STORED_sim MEMCPY) | exact (arm_COPY__sim MEMCPY) | exact (arm_COPY_sim MEMCPY)
              | exact (arm_TABLE_sim (lenlens_core_ok ITABLE IFAST FFOK FASTOK GFOB FFRAME CLPINV CBC LL1C LL2C))
              | exact (arm_LENLENS_sim ITABLE IFAST FFOK FASTOK GFOB FFRAME CLPINV CBC LL1C LL2C) | exact (arm_CODELENS_sim ITABLE IFAST FFOK FASTOK GFOB FFRAME CLPINV CBC)
              | exact (arm_LEN__sim IFAST FFOK FASTOK GFOB FFRAME) | exact (arm_LEN_sim IFAST FFOK FASTOK GFOB FFRAME) | exact arm_LENEXT_sim | exact arm_DIST_sim | exact arm_DISTEXT_sim
              | exact arm_MATCH_sim | exact arm_LIT_sim | exact (arm_CHECK_sim ROM ROMok ADLER CRC) | exact arm_LENGTH_sim
              | exact arm_DONE_sim | exact arm_BAD_sim | exact arm_MEM_sim ] ]
      |]).
    cbn in Hi. lia.
  Qed.

  Theorem loop6p : loop_stmt.
  Proof. exact (inf_loop_sim arms6p DISPATCH). Qed.
End Arms.
End FXG.
