(* E24b, IbA_DistCopy (       ): dcopy_arm, IbA_DistS.dcopy_arm_stmt: MATCH's copy loop, from its head (dc_pre) to
   the dispatch (length 0, mode LEN) or to inf_leave (out() said stop in a ROOM), against dcopy_k. dcopy_k is the
   loop's first turn (IbA_DistCopy0.dcopy_k_eq), and the loop is IbA_DistCopy9.dc_loop with 258 trips at most. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbA_DistS IbA_DistCopy0 IbA_DistCopy5 IbA_DistCopy9.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
Section Arm.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Lemma dcopy_arm : dcopy_arm_stmt v.
  Proof.
    intros b I0 R M HP.
    pose proof (dc_pre_DI v b I0 R M HP) as HD.
    destruct HP as [HM HF HV Hm Clen Coff Hlen Hoff Hfar _].
    rewrite (dcopy_k_eq b ltac:(lia)).
    destruct (dc_loop v C 258 260 b I0 R M HM HF HV HD Clen Coff ltac:(lia) ltac:(lia)) as (R' & M' & pc' & MS & P).
    exists R', M', pc'. split; [exact MS|].
    unfold dc_arm_post, dc_out_post in P. unfold ib_arm_post.
    destruct (bwhile 260 dc_cond dc_body b) as [u b' | b'].
    - exact P.
    - destruct P as (MF & Epc & HM' & HF' & Q10 & Q19 & Q23 & Q18).
      split; [exact MF|]. split; [exact Epc|]. split; [exact HM'|]. split; [exact HF'|].
      split; [split; [exact Q10 | exact Q19]|]. split; [exact Q23 | exact Q18].
  Qed.
End Arm.
End FXG.
