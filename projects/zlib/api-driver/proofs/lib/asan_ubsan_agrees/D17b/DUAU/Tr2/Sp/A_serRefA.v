(*                         (                   ; SerKindsA r4's ser_refuse_A_stmt, approved): the K_DEF refuse top.
   Tree path D17b/DUAU/Tr2/Sp/A_serRefA.v. NEW.
   - ser_refuse_A: ser_refuse_stmtA at LIB is vacuous. Its slot is a K_DEF slot (ZO_def z ds), so MemInvAc's librepA gives
     the slot's srep_defA (LibRepA.slot_repA), whose LAST conjunct is ZdRdiDefU.dsk_rdi ds z (ZdRepA l.178). That
     contains DeflateDeqLz.HWI ds, whose first clause is ds_strstart ds + ds_lookahead ds <= ds_high_water ds. The
     statement's premise DslZlibD.dslp_win13 ds = true says ds_high_water ds <? ds_strstart ds + ds_lookahead ds. No walk. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require KitFacts DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateDeqLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA SerKindsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Open Scope Z_scope.

Section SerRefA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.

  Theorem ser_refuse_A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.SerKindsA.ser_refuse_A_stmt AI glob_shzA exit_kitA.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.SerKindsA.ser_refuse_A_stmt, ser_refuse_stmtA.
    intros F RNG d s c i z ds n ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           FR fc m AOK SM2 SM1 FP MC DI SC0 S1E SAB STOP SZS SWS Hi NTH W13 _ _ _ _ _ _ _ _ _ _.
    exfalso.
    destruct MC as (LA & LBL & errv & V & REL & WF & CH & SCR & HP & LR & _).
    destruct LR as (HA & _ & (_ & SLR) & _).
    pose proof (SLR (N.to_nat i) ltac:(lia)) as SRi.
    rewrite <- !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.nthN_nth in SRi. rewrite NTH in SRi.
    destruct SRi as (_ & _ & _ & SD).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_hz in SD.
    destruct SD as (ds' & _ & _ & _ & _ & _ & RDI).
    destruct RDI as (_ & _ & _ & (HW & _) & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.dslp_win13 in W13. apply Z.ltb_lt in W13. lia.
  Qed.
End SerRefA.
