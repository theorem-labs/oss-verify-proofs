(* ZIB_A, arm group LEN (g-residue,           ): MATCH's copy loop by the trips left, over the walk's relation on the
   dsl ASan image (the twin of                    ): a trip from dk_H (IbA_DistCopy6a.dk_trip_left with room left,
   IbA_DistCopy7a.dk_trip_room without), until length is 0 (the dispatch) or out() says stop (inf_leave), against the
   model's bwhile over dc_body. ib_arm_post (IbCtx6a) is the arm's end on both.
   zlib 1.4 (G, subagent of           ,           ): the dispatch end passes on dk_post's frame 392 cell (left), which
   ib_arm_post's BOk asks at 1.4; the leave end is the IBFIX form (IbA_DistCopy7a). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbA_DistCopy0p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbFp6a IbPull6a IbA_DistCopy1a IbA_DistCopy5a IbA_DistCopy6a IbA_DistCopy7a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Section Loop.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.

  Lemma ib_arm_post_pre : forall (res : @bres ZArmsGen.ib_inst ZArmsGen.ib_outst unit) (M M1 : word -> option byte) R' M' pc',
    ib_mframe v M M1 -> ib_arm_post v res M1 R' M' pc' -> ib_arm_post v res M R' M' pc'.
  Proof.
    intros res M M1 R' M' pc' MF (MF' & P). split; [exact (ib_mframe_trans v _ _ _ MF MF') | exact P].
  Qed.

  (** one trip from dk_H *)
  Lemma dk_trip : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    DKH v b I0 R M ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw dk_H) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ match dc_body b with
         | BOk _ _ b2 => dk_post v b b2 M R' M' pc'
         | BOut _ b2 => ib_arm_post v (BOut unit b2) M R' M' pc'
         end.
  Proof using C FP.
    intros b I0 R M HK.
    pose proof (dkh_di v b I0 R M HK) as (_ & _ & _ & _ & D4 & D5 & _).
    destruct (Z.eq_dec (ir_left (w_r (b_w b))) 0) as [L0|L1].
    - exact (dk_trip_room v C RNG FP b I0 R M HK L0).
    - rewrite dc_body_eq, (room_left b L1). cbv beta iota.
      exact (dk_trip_left v C RNG FP b I0 R M HK ltac:(lia)).
  Qed.

  (** the loop, by the trips left *)
  Lemma dk_loop : forall (n : nat) (F : Z) (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    DKH v b I0 R M -> is_length (w_s (b_w b)) <= Z.of_nat n -> Z.of_nat n < F ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw dk_H) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ ib_arm_post v (bwhile F dc_cond dc_body b) M R' M' pc'.
  Proof using C FP.
    induction n as [|n IH]; intros F b I0 R M HK Hn HFn.
    { exfalso. pose proof (dkh_di v b I0 R M HK) as (HL & _). lia. }
    pose proof (dkh_di v b I0 R M HK) as (HL & _).
    rewrite (dbwhile_trip F b ltac:(lia) ltac:(lia)).
    destruct (dk_trip b I0 R M HK) as (R1 & M1 & pc1 & MS1 & P1).
    destruct (dc_body b) as [[] b2 | b2] eqn:EB.
    - destruct P1 as (MF1 & Hlt & Pm & Pd).
      destruct (Z.eq_dec (is_length (w_s (b_w b2))) 0) as [Z0|NZ].
      + rewrite (dbwhile_done (F - 1) b2 Z0). destruct (Pd Z0) as (-> & HM2 & HH2 & HV2 & C392).
        exists R1, M1, pcb_disp. split; [exact MS1|].
        split; [exact MF1|]. split; [reflexivity|]. split; [exact HM2|]. split; [exact HH2|].
        split; [exact HV2 | exact C392].
      + destruct (Pm NZ) as (-> & I2 & HK2).
        destruct (IH (F - 1) b2 I2 R1 M1 HK2 ltac:(lia) ltac:(lia)) as (R' & M' & pc' & MS' & P').
        exists R', M', pc'. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS')|].
        exact (ib_arm_post_pre _ _ _ _ _ _ MF1 P').
    - exists R1, M1, pc1. split; [exact MS1 | exact P1].
  Qed.
End Loop.
End FXG.
