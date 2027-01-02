(*            (shared C5               , rules                ):                          ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                             1 border Require(s) re-pointed at the twin's D17b/ texts, 3 line(s) changed; nothing else differs *)
(* BOTH-image text                      (mmap-port,           ; my owner row): the both twin of the ASan
   DUA/Zi/A_isdA.v, whose header follows. Module paths moved to Both where the both text exists
   (                 ); judged by hand: the stack budget below sp, 240 on ASan, is 256 on both (the both
   A_isdF re-states it: 80 + Both CkAIface.CK_ADLER32Z_STACK = 80 + 176); 0 such place(s) here.
   HELD AND BUILT by b6 (                ), seat of             , since             's marker of                   
   mmap-port's draft          byte for byte but for this note; first compile green in my twin over mmap-port's laid
   lower six. The head isd_A is the template's: the laid A_irwStmt.inflateSetDictionary_stmtA by name. *)
(*         (ASan arm 16's contract A_irwStmt.inflateSetDictionary_stmtA r2, r0           ;          ): THE PROOF of
   inflateSetDictionary_stmtA AI RESV, by case on the model's path (U's ZiSetdictUProof.zi_setdict9 split):
   - the state check fails: never (the representation's mode is a valid one);
   - wrap <> 0 and mode <> DICT: Z_STREAM_ERROR (A_isdA1.isd_case_seA);
   - mode = DICT and the dictionary's adler32 differs from the check: Z_DATA_ERROR (A_isdA1.isd_case_badA);
   - otherwise the window present: the copy, Z_OK (A_isdA2.isd_case_winA); the window unset and its zalloc refused:
     Z_MEM_ERROR (A_isdA3.isd_case_denA); granted: the new window, the copy, Z_OK (A_isdA4.isd_case_grantA). NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateIeq.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_isdKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_isdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_isdA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_isdA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_isdA4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiSetdictU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiSeqR.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Section IsdA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable RESV : list (Z * Z).

  Theorem isd_A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.inflateSetDictionary_stmtA AI RESV.
  Proof.
    unfold A_irwStmt.inflateSetDictionary_stmtA.
    intros L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc lo pv dp dc z ist PRE AU1 AU2 SR PVB APT FPS BY BR DL DP0 DBLK DAP DX SLD CAR.
    (* the state check passes: the twin's mode is a valid one *)
    assert (CHK : Inflate.inflateStateCheck ist = false).
    { pose proof SR as (s' & SQ & S & W & h & SAt).
      pose proof (seq_coreA _ _ (ZiSeqR.seqr_seq _ _ SQ)) as (EM & _).
      pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & RG & _). destruct RG as (MR0 & _).
      clear - EM MR0. unfold Inflate.inflateStateCheck. rewrite <- EM. apply orb_false_iff.
      split; apply Z.ltb_ge; lia. }
    destruct (Z.eq_dec (is_mode ist) DICT) as [MD|MND].
    - destruct (Z.eq_dec (iadler32_upd iadler32_init dc) (is_check ist)) as [CK|CKN].
      + assert (P : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiSetdictU.isd_pass ist dc) by (split; [exact CHK| split; [right; exact MD| intros _; exact CK]]).
        destruct (is_window_blk ist) as [wb|] eqn:WBI.
        * eapply A_isdA2.isd_case_winA; eassumption.
        * destruct (aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d)) eqn:AB.
          -- eapply A_isdA3.isd_case_denA; eassumption.
          -- eapply A_isdA4.isd_case_grantA; eassumption.
      + eapply A_isdA1.isd_case_badA; eassumption.
    - destruct (Z.eq_dec (is_wrap ist) 0) as [W0|WN].
      + assert (P : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiSetdictU.isd_pass ist dc)
          by (split; [exact CHK| split; [left; exact W0| intros MD; exfalso; exact (MND MD)]]).
        destruct (is_window_blk ist) as [wb|] eqn:WBI.
        * eapply A_isdA2.isd_case_winA; eassumption.
        * destruct (aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d)) eqn:AB.
          -- eapply A_isdA3.isd_case_denA; eassumption.
          -- eapply A_isdA4.isd_case_grantA; eassumption.
      + eapply A_isdA1.isd_case_seA; eassumption.
  Qed.
End IsdA.
