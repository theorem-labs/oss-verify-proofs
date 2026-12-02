(*            (P2-E13,           ): the P twin of                  (          , E13), from        's rename draft
   (                  ), by                      EXTRA with a gz_header on the dsl plain image, closed.        's
   InflHdExt5p.ext_core_h (under NAMEh) with NAMEh discharged by        's InflHdName3p.name_core_h (its statement
   word for word), and harm_EXTRA_sim. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvKit InflateInvRun InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import IS6hp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArmLib6bp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflNeed6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import Callee6cp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzHcrc3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdCom3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdName3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdExt5p.
Import ListNotations.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section ArmEXTRAs.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis CRC : crc32_run6pj ROM.
  Hypothesis CRCN : crc32_null_run6pj ROM.
  Hypothesis MEMCPY : memcpy_run6p.

  Lemma extra_core_h : forall v s c r R M hb g, ictx v ->
    is_mode s = EXTRA -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g -> is_head s = 0 ->
    0 <= is_check s < 2 ^ 64 -> 0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ harm_post v (mkW s c r) hb g M (harm_EXTRA (mkW (iset_head s (cv_hd v)) c r, g)) R' M' pc'.
  Proof. exact (ext_core_h ROM ROMok CRC MEMCPY (name_core_h ROM ROMok CRC CRCN)). Qed.

  Lemma dispatch_h_EXTRA : forall v s c r g, is_mode s = EXTRA ->
    dispatch_h ivar_16 (cv_flush v) (whd (mkW s c r) (cv_hd v), g) = harm_EXTRA (mkW (iset_head s (cv_hd v)) c r, g).
  Proof.
    intros v s c r g Hm. unfold dispatch_h, hbind, hgs. unfold whd. cbn [fst w_s].
    replace (is_mode (iset_head s (cv_hd v))) with EXTRA by (destruct s; cbn in *; symmetry; exact Hm).
    reflexivity.
  Qed.

  Theorem harm_EXTRA_sim : harm_stmt EXTRA.
  Proof.
    intros v w R M hb g C Hhd HC Hmode HE HP HR. destruct w as [s c r]. cbn [w_s] in Hmode.
    rewrite dispatch_h_EXTRA by exact Hmode.
    change (arm6p_pc EXTRA) with (addr! (AddrP.f_inflate + 0xf6c)).
    destruct HE as (HM & HRC & HX & (HF & HV & G26)).
    open_pinv HP.
    exact (extra_core_h v s c r R M hb g C Hmode Hhd HC HR (hc_sr_head s SR) (hc_sr_check s SR) (hc_sr_length_h s SR) HM HRC HX
             HF HV RI CI).
  Qed.
End ArmEXTRAs.
End FXG.
