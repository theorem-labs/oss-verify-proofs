(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import MainExport. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Mem Cells Step Frame Arr InitMem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ARep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AHeapP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pBase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pStk. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pFldC. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pRep1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pRep2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pRep4.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section JR5.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Hypothesis HAT : ATOP = bv_unsigned (en_sp en) - 8388608.
  Variable U : list (list Z).
  Let usp := bv_unsigned (en_sp en).
  Let L := jL usp V U.

   
  Lemma j_space_ok : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_space_beg L mod K_ALIGN = 0 /\ (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.K_HIGH_MEM)) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_space_beg L
                     /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP.
  Proof.
    pose proof (j_space en V U) as SB. fold usp L in SB. rewrite SB.
    pose proof (j_v208 en inp w V m mo J) as (B208 & B209).
    pose proof (pfact_find V _ (PRange (ZAdd (ZMul (ZLit (-4096)) (ZV 209)) (ZAnd (ZMul (ZLit 4096) (ZV 208)) (ZLit 65535)))
                                  0 0) (j_pfc en inp w V m mo J) ltac:(vm_compute; reflexivity)) as AL.
    pose proof (pfact_find V _ (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104
                                  (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608)))
                                  140737496743936) (j_pfc en inp w V m mo J) ltac:(vm_compute; reflexivity)) as DS.
    cbn [pfact_ok zv] in AL, DS. unfold two64 in AL.
    pose proof (j_Vsp _ _ _ _ _ _ J) as SP. pose proof (j_usp en inp w V m mo J) as (R & M16). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KEND in R.
    pose proof (j_V _ _ _ _ _ _ J 6%nat) as B6. pose proof (j_V _ _ _ _ _ _ J 0%nat) as B0.
    pose proof (j_V _ _ _ _ _ _ J 10%nat) as B10.
    change 65535 with (Z.ones 16) in AL. rewrite Z.land_ones in AL by lia. change (2 ^ 16) with 65536 in AL.
    unfold K_ALIGN, K_SPACE_SIZE, K_SPACE_EXTRA. rewrite HAT. change (2 ^ 37) with 137438953472.
    change (2 ^ 64) with 18446744073709551616 in AL.
    assert (B6' : 16 * V 6%nat <= 4095).
    { rewrite (j_V6 _ _ _ _ _ _ J). Z.div_mod_to_equations. lia. }
    clear - AL DS SP R B208 B209 B6 B6' B0 B10.
    Z.div_mod_to_equations. lia.
  Qed.

   
  Lemma j_awf : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ARep.awf L (jst L) jX.
  Proof.
    pose proof j_space_ok as (S1 & S2 & S3).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ARep.awf, jst, ainit, get_cls. cbn [a_space_beg a_ptr_array a_cls a_live a_next jX OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ARep.x_cls OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ARep.x_busy
                                               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ARep.xc_free OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ARep.xc_cache].
    repeat (match goal with |- _ /\ _ => split end); try reflexivity; try assumption.
    - intros c Hc. rewrite lookup_empty. cbn [default aclass0 c_mapped_user c_allocated_user c_num_freed
                                                c_mapped_free_array c_count].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ARep.busy_slots, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ARep.ndist, max_count, get_cls. cbn [a_cinit a_cls jX OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ARep.x_busy filter map app].
      rewrite lookup_empty. cbn [default aclass0 c_allocated_user].
      unfold K_FREEARR_OFF, UWIN, K_FREEARR_MAX. rewrite ?Zmod_0_l.
      repeat (match goal with |- _ /\ _ => split end); try lia; try constructor.
      all: try (let kk := fresh "kk" in let HH := fresh "HH" in intros kk HH; inversion HH).
      all: try (match goal with H : In _ _ |- _ => inversion H end).
    - intros b Hb. inversion Hb.
    - intros p c n Hp. try rewrite lookup_empty in Hp. discriminate.
    - intros p ch Hp. try rewrite lookup_empty in Hp. discriminate.
    - intros b1 b2 Hb. inversion Hb.
    - intros NE. exfalso. apply NE. reflexivity.    
  Qed.

  Lemma j_ablocks : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AHeapP.ablocks L (jst L) jX [].
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AHeapP.ablocks. repeat (match goal with |- _ /\ _ => split end).
    - intros p A n H. inversion H.
    - intros cls A n H. inversion H.
    - constructor.
    - constructor.
  Qed.
End JR5.
