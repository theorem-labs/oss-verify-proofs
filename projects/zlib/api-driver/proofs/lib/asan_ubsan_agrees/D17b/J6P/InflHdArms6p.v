(*         (P2-E13,           ): the P twin of                   (          , E13 (b)): the loop with a gz_header,
   closed over the arms. Beside pc-inflate's InflArms6p.arms6p / loop6p (which stay as they are, cv_hd v = 0): the plain
   modes as arm_stmt (the same arm theorems arms6p uses, the header modes left out), the header modes as harm_stmt
   (InflHdArmsp), and InflHdLoopp.hloop_sim over them. The Section's hypotheses are InflArms6p's, in its order. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import Callee6cp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArms6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateHmBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdSp InflHdArmsp InflHdLoopp.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Arms.
  Hypothesis MEMCPY : memcpy_run6p.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis ADLER : adler32_any_run6p ROM.
  Hypothesis CRC : crc32_run6pj ROM.
  Hypothesis CRCN : crc32_null_run6pj ROM.
  Hypothesis ITABLE : itable_run6p.
  Hypothesis IFAST : inflate_fast_spec6p.
  Hypothesis FFOK : ffok_stmt.
  Hypothesis FASTOK : fastok_stmt.
  Hypothesis GFOB : gfast_ob_stmt.
  Hypothesis FFRAME : fframe_stmt.
  Hypothesis CLPINV : InflA_Cl1p.InflA_Codelens5.cl_pinv_stmt.
  Hypothesis CBC : InflA_Cl3p.InflA_Codelens10.cb_c_stmt.
  Hypothesis LL1C : InflA_ClSp.InflA_LenlensS.ll1_stepc_stmt.
  Hypothesis LL2C : InflA_ClSp.InflA_LenlensS.ll2c_stmt.
  Hypothesis DISPATCH : InflInvC.dispatch_okc_stmt.

  (** the plain modes: arms6p's theorems, as arm_stmt (any cv_hd) *)
  Theorem arms6n : forall m, HEAD <= m <= SYNC -> InflateHmBridge.is_hdr m = false -> arm_stmt m.
  Proof.
    apply (zrange32 (fun m => InflateHmBridge.is_hdr m = false -> arm_stmt m) HEAD). intros i Hi.
    do 32 (destruct i as [|i];
      [ intros Eh;
        first [ exfalso; vm_compute in Eh; discriminate Eh
              | apply arm_dead_sim; unfold HEAD, SYNC; cbn; lia
              | exact arm_DICTID_sim | exact arm_DICT_sim | exact arm_TYPE_sim | exact arm_TYPEDO_sim
              | exact (arm_STORED_sim MEMCPY) | exact (arm_COPY__sim MEMCPY) | exact (arm_COPY_sim MEMCPY)
              | exact (arm_TABLE_sim (lenlens_core_ok ITABLE IFAST FFOK FASTOK GFOB FFRAME CLPINV CBC LL1C LL2C))
              | exact (arm_LENLENS_sim ITABLE IFAST FFOK FASTOK GFOB FFRAME CLPINV CBC LL1C LL2C)
              | exact (arm_CODELENS_sim ITABLE IFAST FFOK FASTOK GFOB FFRAME CLPINV CBC)
              | exact (arm_LEN__sim IFAST FFOK FASTOK GFOB FFRAME) | exact (arm_LEN_sim IFAST FFOK FASTOK GFOB FFRAME)
              | exact arm_LENEXT_sim | exact arm_DIST_sim | exact arm_DISTEXT_sim
              | exact arm_MATCH_sim | exact arm_LIT_sim | exact (arm_CHECK_sim ROM ROMok ADLER CRC) | exact arm_LENGTH_sim
              | exact arm_DONE_sim | exact arm_BAD_sim | exact arm_MEM_sim ]
      |]).
    cbn in Hi. lia.
  Qed.

  (** the header modes with a gz_header (E13 (a)) *)
  Theorem harms6 : forall m, InflateHmBridge.is_hdr m = true -> harm_stmt m.
  Proof.
    intros m Eh. unfold InflateHmBridge.is_hdr in Eh. rewrite !Bool.orb_true_iff in Eh.
    destruct Eh as [[[[[[[[E|E]|E]|E]|E]|E]|E]|E]|E]; apply Z.eqb_eq in E; subst m;
      first [ eapply harm_HEAD_ok | eapply harm_FLAGS_ok | eapply harm_TIME_ok | eapply harm_OS_ok | eapply harm_EXLEN_ok
            | eapply harm_EXTRA_ok | eapply harm_NAME_ok | eapply harm_COMMENT_ok | eapply harm_HCRC_ok ];
      eassumption.
  Qed.

  Theorem hloop6 : hloop_stmt.
  Proof. exact (hloop_sim arms6n harms6 DISPATCH). Qed.
End Arms.
End FXG.
