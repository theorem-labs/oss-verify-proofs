(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (H3, inflate() on ASan, EXTRA with the header record,           ):               's record EXTRA core
   `harm_EXTRA_coreAT_ok : InflGzRecA2.harm_EXTRA_coreAT` (       's statement, which the record forms of EXLEN / OS /
   TIME / FLAGS take as a hypothesis) by InflHdExtA4.hext_coreAh, its memcpy source window shadow being IAFP r11's
   field fa_wsh_in; EXTRA's arm with the record (InflArmT6a.harm_stmtAT EXTRA); and the four record corollaries,
   InflGzRecA5-8's *_simAT_of applied to the core.
   zlib 1.4 (                 , hand-off J6A-hd-cores from        ): InflGzRecA2.harm_EXTRA_coreAT's 1.4 premises (the
   frame-504 cell, next past the pad); the entry's frame-488 / frame-504 cells; InflA_LlLib in place of InflA_ClR11a. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflArmT6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdComA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdExtA4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmN6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflGzRecA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflGzRecA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflGzRecA6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflGzRecA7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflGzRecA8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflArmLib6 InflGzHcrc3.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(**               's record EXTRA core (InflGzRecA2,        ) *)
Lemma harm_EXTRA_coreAT_ok : InflGzRecA2.harm_EXTRA_coreAT.
Proof.
  intros v RNG s c r R M hb g T C FP HH0 HC Hm HM HX HF HV H1 PI N4 HR.
  rewrite (InflGzRecA2.dispatch_h_EXTRA' (ca_flush v) s c r g (ca_hd v) Hm).
  pose proof (InflA_LlLib.RGA_of_pinvc v _ PI N4) as RG. InflArmLib6.open_pinv PI.
  assert (Hhd0 : is_head s = 0) by (clear - SR; unfold SRNGq in SR; tauto).
  exact (hext_coreAh v C RNG FP (fa_wsh_in v RNG FP) s c r R M hb g HH0 HC HR Hm T HM HX HF HV H1 RG
           (InflGzHcrc3.hc_sr_check s SR) Hhd0 (hc_sr_length_hA s SR)).
Qed.

(** EXTRA's arm with the gz_header record, crc32's tables' shadow at its entry (InflArmT6a,           route (a)) *)
Theorem harm_EXTRA_simAT : harm_stmtAT EXTRA.
Proof.
  intros v RNG w R M hb g TB C FP HH0 HC Hm HE HP HR. destruct w as [s c r]. cbn [w_s] in Hm.
  destruct HE as (HM & HX & (HF & HV & _ & _) & C488 & C504).
  (* zlib 1.4 (driver world): next past the pad is pinvc's own bound (InflArmN6a.NPA_of_pinvc) *)
  pose proof (InflArmN6a.NPA_of_pinvc _ _ _ _ _ HP) as N4. unfold InflArmN6a.NPA in N4. cbn [w_r] in N4.
  exact (harm_EXTRA_coreAT_ok v RNG s c r R M hb g TB C FP HH0 HC Hm (conj (LMEMAN_of v _ M HM) C488) HX HF HV C504 HP
           N4 HR).
Qed.

(** the record forms of the arms that fall into EXTRA (              's        ) *)
Theorem harm_EXLEN_simAT : harm_stmtAT EXLEN.
Proof. exact (InflGzRecA5.harm_EXLEN_simAT_of harm_EXTRA_coreAT_ok). Qed.

Theorem harm_OS_simAT : harm_stmtAT OS.
Proof. exact (InflGzRecA6.harm_OS_simAT_of harm_EXTRA_coreAT_ok). Qed.

Theorem harm_TIME_simAT : harm_stmtAT TIME.
Proof. exact (InflGzRecA7.harm_TIME_simAT_of harm_EXTRA_coreAT_ok). Qed.

Theorem harm_FLAGS_simAT : harm_stmtAT FLAGS.
Proof. exact (InflGzRecA8.harm_FLAGS_simAT_of harm_EXTRA_coreAT_ok). Qed.
End FXG.
