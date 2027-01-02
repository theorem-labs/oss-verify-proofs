(* ZIB_A, arm group LEN (g-residue,           ): dcopy_armA, IbA_DistSa.dcopy_arm_stmtA (the twin of                   ):
   MATCH's copy loop on the dsl ASan image, from its head dist_M (a1 := put from frame 288, IbA_DistCopy1a.dk_enter) to
   the dispatch (length 0, mode LEN) or to inf_leave (out() said stop in a ROOM), against dcopy_k. dcopy_k is the
   loop's first turn (J6BP/IbA_DistCopy0p.dcopy_k_eq), and the loop is IbA_DistCopy8a.dk_loop with 258 trips at
   most.
   zlib 1.4 (G, subagent of           ,           ): dist_M = + 0x2018; dk_enter loads put into a2 from its spill slot,
   frame 296, which dkc_pre carries (dkc_f296); s4 comes from dkc_s4; the registers are IbA_Sto6a.IBVARS3S. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require IbA_DistSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbA_DistCopy0p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbFp6a IbA_Sto6a IbA_DistFar1a IbA_DistSa IbA_DistCopy1a IbA_DistCopy5a IbA_DistCopy6a IbA_DistCopy8a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Section Arm.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.

  (** dkc_pre gives the loop's invariant *)
  Lemma dkc_pre_DI : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    dkc_pre v b I0 R M -> DI v b.
  Proof.
    intros b I0 R M [HM HF H25 HV H22 Hm Clen Coff C336 G20 C296 Hlen Hoff Hfar
                     [Hin Hh Hb Hwl Hwb Hput Hlf Hpl Hws Hwh Hn Hz (Ht & Hc & Hhh) Hct]].
    unfold DI, DI0. split; [lia|]. split; [exact Hm|]. split; [exact Hoff|]. split; [exact Hfar|].
    split; [exact Hput|]. split; [exact Hlf|]. split; [exact Hpl|]. split; [lia|]. split; [lia|].
    split; [exact Hwh|]. split; [exact Hwl|]. split; [exact Hwb|]. split; [exact Ht|]. split; [lia | exact Hhh].
  Qed.

  Lemma dcopy_armA : dcopy_arm_stmtA v RNG.
  Proof using C FP.
    intros b I0 R M HP.
    pose proof (dkc_pre_DI b I0 R M HP) as HD.
    destruct HP as [HM HF H25 HV H22 Hm Clen Coff C336 G20 C296 Hlen Hoff Hfar HFa].
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4 & F20).
    pose proof HD as (_ & _ & _ & _ & D4 & D5 & D6 & D7 & D8 & _).
    destruct (dk_enter RNG M R (fa_of (bc_sp v)) (bc_W v + ir_put (w_r (b_w b))) F9 ltac:(lia) ltac:(lia)
                C296 (fp_frame472 v RNG FP C))
      as (R1 & MS1 & R1_12 & FR1).
    assert (HK : DKH v b I0 R1 M).
    { apply DKHI; [exact HM | unfold IBFIX; rewrite !FR1 by reflexivity; exact HF
                  | rewrite FR1 by reflexivity; exact H25
                  | unfold IBVARS3S; rewrite !FR1 by reflexivity; exact HV
                  | rewrite FR1 by reflexivity; exact H22 | exact R1_12 | exact Clen | exact Coff | exact C336
                  | rewrite FR1 by reflexivity; exact G20 | exact HD]. }
    rewrite (dcopy_k_eq b ltac:(lia)).
    destruct (dk_loop v C RNG FP 258 260 b I0 R1 M HK ltac:(lia) ltac:(lia)) as (R' & M' & pc' & MS & P).
    exists R', M', pc'. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS) | exact P].
  Qed.
End Arm.
End FXG.
