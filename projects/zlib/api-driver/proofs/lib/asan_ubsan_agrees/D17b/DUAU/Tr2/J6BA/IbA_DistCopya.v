(*            (shared C5               , rules                ):                                   ,                 11-15 text                                (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                  2 border Require(s) re-pointed at the twin's D17b/ texts, 2 line(s) changed; nothing else differs *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                      (md5         ) with the patch list                                (3 patches). MATCH's copy loop composed over       's laid both DIST heads: dkc_pre's sixteen both fields give DKH's twelve at dist_M = dk_M (the both loop's cut point; put is loaded from IBMEM's cell FA + 328 inside every trip, so the composition has no dk_enter step of its own), and the loop is IbA_DistCopy8a.dk_loop. dkc_pre_DI and dcopy_armA are the template's statements, word for word. The header's words are the template's and STALE. *)
(* ZIB_A, arm group LEN (g-residue,           ): dcopy_armA, IbA_DistSa.dcopy_arm_stmtA (the twin of                   ):
   MATCH's copy loop on the dsl ASan image, from its head dist_M (a1 := put from frame 288, IbA_DistCopy1a.dk_enter) to
   the dispatch (length 0, mode LEN) or to inf_leave (out() said stop in a ROOM), against dcopy_k. dcopy_k is the
   loop's first turn (J6BP/IbA_DistCopy0p.dcopy_k_eq), and the loop is IbA_DistCopy8a.dk_loop with 258 trips at
   most.
   zlib 1.4 (G, subagent of           ,           ): dist_M = + 0x2018; dk_enter loads put into a2 from its spill slot,
   frame 296, which dkc_pre carries (dkc_f296); s4 comes from dkc_s4; the registers are IbA_Sto6a.IBVARS3S. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require IbA_DistSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbA_DistCopy0p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistFar1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistSa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistCopy1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistCopy5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistCopy6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistCopy8a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Arm.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibcv.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibctx v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbFp6a.IBFP v RNG.

  (** dkc_pre gives the loop's invariant *)
  Lemma dkc_pre_DI : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistSa.dkc_pre v b I0 R M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistCopy5a.DI v b.
  Proof using.
    intros b I0 R M [HM HF G17 G28 HV CL Hm Clen Coff G18 G20 C272 Hlen Hoff Hfar
                     [Hin Hh Hb Hwl Hwb Hput Hlf Hpl Hws Hwh Hn Hz (Ht & Hc & Hhh) Hct]].
    unfold DI, DI0. split; [lia|]. split; [exact Hm|]. split; [exact Hoff|]. split; [exact Hfar|].
    split; [exact Hput|]. split; [exact Hlf|]. split; [exact Hpl|]. split; [lia|]. split; [lia|].
    split; [exact Hwh|]. split; [exact Hwl|]. split; [exact Hwb|]. split; [exact Ht|]. split; [lia | exact Hhh].
  Qed.

  Lemma dcopy_armA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistSa.dcopy_arm_stmtA v RNG.
  Proof using C FP.
    intros b I0 R M HP.
    pose proof (dkc_pre_DI b I0 R M HP) as HD.
    destruct HP as [HM HF G17 G28 HV CL Hm Clen Coff G18 G20 C272 Hlen Hoff Hfar HFa].
    (* BOTH (b3): the loop's cut point is dist_M = dk_M itself (      's DKH): no dk_enter step here; every trip
       loads put from IBMEM's cell FA + 328 *)
    assert (HK : DKH v b I0 R M).
    { apply DKHI; [exact HM | exact HF | exact G17 | exact G28 | exact HV | exact CL | exact Clen | exact Coff
                  | exact G18 | exact G20 | exact C272 | exact HD]. }
    rewrite (dcopy_k_eq b ltac:(lia)).
    destruct (dk_loop v C RNG FP 258 260 b I0 R M HK ltac:(lia) ltac:(lia)) as (R' & M' & pc' & MS & P).
    exists R', M', pc'. split; [exact MS | exact P].
  Qed.
End Arm.
End FXG.
