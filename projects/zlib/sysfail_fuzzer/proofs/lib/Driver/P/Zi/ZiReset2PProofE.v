(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate ZiReset2PProofE to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/AInstanceM.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq Prog.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zi Require Import ZiResetU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZRepP AddrPS RMalloc_ifaceP ZRepLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMap. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import LibRepP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require IS6P.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import HookRawP ZiRepP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import ZiStmtDP ZiStmt2DP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require HookRawPProof. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require HookP.        
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zi Require HookUProof.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Sp Require A_closeL.       
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zi Require Import H_reset2U.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import H_reset2P H_ir2RunP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zi Require ZiReset2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zi Require Import ZiReset2Rep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zi Require ZiReset2Mem. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiSeqR.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateSync InflateInvW InflateCarReq.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import ZiReset2KitP ZiReset2RepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import ZiResetHkKitP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import H_ir2RunHkP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZiStmt2DPE.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require BrkKeep BrkKeepMalloc BrkKeepD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.


Local Ltac clear_disj :=
  repeat match goal with
         | H : _ \/ _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         | H : ?A -> ?B |- _ =>
             lazymatch B with False => fail | _ => idtac end;
             lazymatch type of A with Prop => idtac | _ => fail end;
             lazymatch type of B with Prop => idtac | _ => fail end;
             clear H
         end.
Local Ltac dlia := first [ solve [ clear_disj; lia ] | lia ].
Local Ltac dlia1 H := first [ solve [ revert H; clear_disj; intros H; lia ] | lia ].
Local Ltac dlia2 H1 H2 := first [ solve [ revert H1 H2; clear_disj; intros H1 H2; lia ] | lia ].
Local Ltac dlia3 H1 H2 H3 := first [ solve [ revert H1 H2 H3; clear_disj; intros H1 H2 H3; lia ] | lia ].

#[local] Definition hideP (P : Prop) : Prop := P.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation MDZ := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PState bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Section LP.
  Context {rc : runConstT}.
  Lemma implM_prefix' : forall {A} (c : Monad.M PState A) s Q ms,
    evt psegsS (fun ms' => implM psegsS c s Q ms') ms -> implM psegsS c s Q ms.
  Proof. intros A c s Q ms H0. eapply implM_evt; [exact H0|]. intros ms' H'; exact H'. Qed.
  Lemma implM_getD' : forall {A} (f : DS -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PState bptr DslZlibS.zt DslZlibS.zobj A) d s Q ms,
    implM psegsS (f d d) s Q ms -> implM psegsS (bindD getD f d) s Q ms.
  Proof.
    intros A f d s Q ms H0. unfold bindD, getD.
    eapply implM_bind with (Q1 := fun a s' ms' => a = (d, d) /\ s' = s /\ ms' = ms).
    - apply implM_ret. apply evt_done. auto.
    - intros a s' ms' (-> & -> & ->). cbn [fst snd]. exact H0.
  Qed.
  Lemma implM_ret_then : forall {B} (X : unit -> MDZ B) d s Q ms,
    implM psegsS (X tt d) s Q ms -> implM psegsS (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret tt) X d) s Q ms.
  Proof.
    intros B X d s Q ms H0.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = (tt, d) /\ s' = s /\ ms' = ms).
    - apply implMD_ret. apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
  Qed.
  Lemma implM_modify_ret' : forall {B} (f : DS -> DS) (b : B) d s (Q : B * DS -> PState -> machine_state -> Prop) ms,
    evt psegsS (Q (b, f d) s) ms -> implM psegsS (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify f) (fun _ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret b) d) s Q ms.
  Proof.
    intros B f b d s Q ms H0. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = (tt, f d) /\ s' = s /\ ms' = ms).
    - apply implMD_modify. apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). inversion E; subst. apply implMD_ret. exact H0.
  Qed.
  Lemma sd_alloc_n_self0 : forall (d : DS), sd_alloc_n d (d_alloc_n d) = sd_alloc_n (sd_blocks d ([] ++ d_blocks d)) (d_alloc_n (sd_alloc_n d (d_alloc_n d))).
  Proof. intros []; reflexivity. Qed.
  Lemma d_alloc_n_sd : forall (d : DS) x, d_alloc_n (sd_alloc_n d x) = x.
  Proof. intros [] x; reflexivity. Qed.
  Lemma rw_cells_transport_n : forall W (m m' : mem) A cs n, Z.of_nat (cells_size cs) = n ->
    rw_cells psegsS m A cs -> munch W m m' -> wmono psegsS m m' -> disjoint_from W A n -> rw_cells psegsS m' A cs.
  Proof. intros W m m' A cs n E H MU WM D. eapply rw_cells_transport; [exact H| exact MU| exact WM|]. rewrite E. exact D. Qed.
  Lemma implMD_bind_cps : forall {A B} (mm : MDZ A) (k : A -> MDZ B) d s Q ms,
    implM psegsS (mm d) s (fun pr s' ms' => implM psegsS (k (fst pr) (snd pr)) s' Q ms') ms -> implM psegsS (bindD mm k d) s Q ms.
  Proof. intros A B mm k d s Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H'. exact H'. Qed.
  Lemma implM_modify_seq : forall {B} (f : DS -> DS) (X : unit -> MDZ B) d s Q ms,
    implM psegsS (X tt (f d)) s Q ms -> implM psegsS (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify f) X d) s Q ms.
  Proof.
    intros B f X d s Q ms H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = (tt, f d) /\ s' = s /\ ms' = ms).
    - apply implMD_modify. apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). inversion E; subst. exact H.
  Qed.
End LP.

Lemma seq_blks : forall a b, InflateIeq.SEQ a b -> is_self_blk b = is_self_blk a /\ is_window_blk b = is_window_blk a.
Proof. intros a b (E & _). unfold InflateIeq.icoreq in E. injection E. intros. split; assumption. Qed.

Lemma nodup_map_same : forall {A B} (f : A -> B) (l : list A) x y, List.NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
Proof.
  intros A B f l. induction l as [|a l IH]; intros x y ND Hx Hy E; [destruct Hx|].
  cbn in ND. inversion ND as [|? ? NI ND']; subst.
  destruct Hx as [<-|Hx]; destruct Hy as [<-|Hy]; [reflexivity| | |].
  - exfalso. apply NI. rewrite E. apply in_map. exact Hy.
  - exfalso. apply NI. rewrite <- E. apply in_map. exact Hx.
  - exact (IH x y ND' Hx Hy E).
Qed.

Section ZiR2.
  Context {rc : runConstT}.
   
   
  Variable hk : ZRepP.hook_kind.
  Variable req : Z -> Z -> Z.
  Hypothesis HZA : 0 < ZRepP.hk_za hk < 2^64.
  Hypothesis HZF : 0 < ZRepP.hk_zf hk < 2^64.
  Hypothesis HHDR : 0 <= ZRepP.hk_hdr hk <= 32.
  Hypothesis HZF2 : ZRepP.hk_zf hk mod 2 = 0.    
  

  Hypothesis ZFR : forall (st : PState) (LB : list block) (m : mem)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (FR : bvmap 5 word) (fc : bv 32) (lo ab : Z) (errv : word) (p : bptr) (A n : Z),
    RHEAP st LB m -> In (p, A, n) LB ->
    rw_cells psegsS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsS m ->
    stk psegsS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + HookP.HOOK_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab ->
    ab <= 2^47 -> tp = Z_to_bv 64 RATP ->
    implM psegsS (raw_free p) st
      (fun _ st' ms' => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
         ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7'
                     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                  FR (ret_pc ra) fc None m' (seg_rom psegsS)
         /\ RHEAP st' (lb_remove p LB) m' /\ ps_so st' = ps_so st
         /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 errv] /\ rauxv_ok m' ab
         /\ rpres (lb_remove p LB) (bv_unsigned sp) (fun _ => False) m m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 (A + ZRepP.hk_hdr hk)) a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 (ZRepP.hk_zf hk)) fc None m (seg_rom psegsS)).

  

  Lemma zi_hook_post_mono : forall (X : Z -> Prop) (d : DS) (st : PState) (LB LBL : list block) (m : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo ab rcv : Z) (d' : DS) (st' : PState)
      (P P' : mem -> (N -> option block) -> list (N * (bptr * Z)) -> list N -> Prop) (ms' : machine_state),
    (forall m' L' nb fr, P m' L' nb fr -> P' m' L' nb fr) ->
    zi_hook_post X d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P ms' ->
    zi_hook_post X d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P' ms'.
  Proof.
    intros X d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P P' ms' IMP H.
    unfold zi_hook_post in *.
    destruct H as (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3' & t4' & t5' & t6' & FR' & fc' & m' & errv'
                   & nb & NL & fr & LBL' & H).
    exists t0', t1', t2', a1, a2, a3, a4, a5, a6, a7, t3', t4', t5', t6', FR', fc', m', errv', nb, NL, fr, LBL'.
    repeat match type of H with ?A /\ ?B => let H1 := fresh "H1" in destruct H as [H1 H]; split; [exact H1|] end.
    apply IMP. exact H.
  Qed.

  

  Definition zi_hook_post_w (ew : word) (X : Z -> Prop) (d : DS) (st : PState) (LB LBL : list block) (m : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo ab rcv : Z) (d' : DS) (st' : PState)
      (P : mem -> (N -> option block) -> list (N * (bptr * Z)) -> list N -> Prop) (ms' : machine_state) : Prop :=
    exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
           (nb : list (N * (bptr * Z))) (NL : list block) (fr : list N) (LBL' : list block),
      ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               FR' (ret_pc ra) fc' None m' (seg_rom psegsS)
      /\ frm0 fc' /\ -2^31 <= rcv < 2^31
      /\ d' = sd_alloc_n (sd_blocks d (nb ++ fold_right blk_remove (d_blocks d) fr)) (d_alloc_n d')
      /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI2_TICKS
      /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
      /\ lbl_rel nb NL /\ lbl_rel (fold_right blk_remove (d_blocks d) fr) LBL'
      /\ match fr with
         | [] => LBL' = LBL
         | [b] => exists blk, bmap (d_blocks d) LBL b = Some blk /\ LBL' = lb_remove (blk_id blk) LBL
         | _ => False
         end
      /\ RHEAP st' (LB ++ NL ++ LBL') m' /\ ps_so st' = ps_so st
      /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d'
      /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 ew] /\ rauxv_ok m' ab
      /\ rpres (LB ++ LBL') (bv_unsigned sp) X m m'
      /\ P m' (bmap (d_blocks d') (NL ++ LBL')) nb fr.

  Lemma zi_hook_post_w_mono : forall (ew : word) (X : Z -> Prop) (d : DS) (st : PState) (LB LBL : list block) (m : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo ab rcv : Z) (d' : DS) (st' : PState)
      (P P' : mem -> (N -> option block) -> list (N * (bptr * Z)) -> list N -> Prop) (ms' : machine_state),
    (forall m' L' nb fr, P m' L' nb fr -> P' m' L' nb fr) ->
    zi_hook_post_w ew X d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P ms' ->
    zi_hook_post_w ew X d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P' ms'.
  Proof.
    intros ew X d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P P' ms' IMP H.
    unfold zi_hook_post_w in *.
    destruct H as (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3' & t4' & t5' & t6' & FR' & fc' & m'
                   & nb & NL & fr & LBL' & H).
    exists t0', t1', t2', a1, a2, a3, a4, a5, a6, a7, t3', t4', t5', t6', FR', fc', m', nb, NL, fr, LBL'.
    repeat match type of H with ?A /\ ?B => let H1 := fresh "H1" in destruct H as [H1 H]; split; [exact H1|] end.
    apply IMP. exact H.
  Qed.

  Lemma zi_hook_post_of_w : forall (ew : word) (X : Z -> Prop) (d : DS) (st : PState) (LB LBL : list block) (m : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo ab rcv : Z) (d' : DS) (st' : PState)
      (P : mem -> (N -> option block) -> list (N * (bptr * Z)) -> list N -> Prop) (ms' : machine_state),
    zi_hook_post_w ew X d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P ms' ->
    zi_hook_post X d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P ms'.
  Proof.
    intros ew X d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P ms' H.
    unfold zi_hook_post_w in H. unfold zi_hook_post.
    destruct H as (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3' & t4' & t5' & t6' & FR' & fc' & m'
                   & nb & NL & fr & LBL' & H).
    exists t0', t1', t2', a1, a2, a3, a4, a5, a6, a7, t3', t4', t5', t6', FR', fc', m', ew, nb, NL, fr, LBL'.
    exact H.
  Qed.

  

  Definition zi_hook_pre_c (d : DS) (st : PState) (LB LBL : list block) (m : mem) (errv ra sp tp : word) (fc : bv 32)
      (lo ab : Z) : Prop :=
    RHEAP st (LB ++ LBL) m /\ lbl_rel (d_blocks d) LBL /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m d
    /\ rw_cells psegsS m RERRNO [C4 errv] /\ rauxv_ok m ab /\ mem_inv psegsS m
    /\ stk psegsS m lo (bv_unsigned sp) /\ ATOP <= lo /\ lo + (ZI_STACK_P - 128) <= bv_unsigned sp /\ bv_unsigned sp <= ab
    /\ ab <= 2^47 /\ bv_unsigned sp mod 16 = 0 /\ tp = Z_to_bv 64 RATP /\ bv_unsigned ra mod 2 = 0 /\ frm0 fc
    /\ 0 <= d_sched32 d < 2^32 /\ 0 <= d_alloc_n d /\ d_alloc_n d + ZI2_TICKS < 2^31 /\ Forall (fun b => 0 <= b < 256) (d_cfg d)
    /\ ids_ok (d_blocks d) (d_alloc_n d).

  Lemma zi_hook_pre_c_of : forall d st LB LBL m errv ra sp tp fc lo ab,
    zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab -> zi_hook_pre_c d st LB LBL m errv ra sp tp fc lo ab.
  Proof.
    intros d st LB LBL m errv ra sp tp fc lo ab
      (HP & LBR & AEF & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM & SCH & AN0 & AN1 & CFG & IDS).
    unfold zi_hook_pre_c. unfold ZI_STACK_P in *.
    repeat (split; [first [assumption | dlia]|]). assumption.
  Qed.

  Section Case.
    Variables (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
              (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
              (FR : bvmap 5 word) (fc : bv 32) (lo ab pv wb : Z) (errv : word) (z : zstrm) (ist : inflate_state)
              (s' : inflate_state) (S W h : Z).
    Hypothesis PRE : zi_hook_pre_c d st LB LBL m errv ra sp tp fc lo ab.
    Hypothesis SQ : InflateIeq.SEQ ist s'.
    Hypothesis RQ : ZiSeqR.rqp s' = ZiSeqR.rqp ist.    
    Hypothesis SAt : (ZiRepP.srep_inf_at_h hk) m (bmap (d_blocks d) LBL) HA pv z s' S W h.
    Hypothesis PAB : pv + ZSTRM_SIZE' <= ab.
    Hypothesis WBR : -2^31 <= wb < 2^31.
    Hypothesis PVB : exists b, In b LB /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b.

    Let L := bmap (d_blocks d) LBL.

    

    

    Definition cur_keep (m' : mem) : Prop :=
      forall x, pv <= x < pv + 16 \/ pv + 24 <= x < pv + 40 \/ pv + 56 <= x < pv + 64 -> m' (wa x) = m (wa x).

    Lemma cur_keep_agree : forall (m' : mem),
      (forall x, pv <= x < pv + 16 \/ pv + 24 <= x < pv + 40 \/ pv + 56 <= x < pv + 64 -> m' (wa x) = m (wa x)) -> cur_keep m'.
    Proof. intros m' AG. exact AG. Qed.

    Lemma cur_keep_cursors : forall (m' : mem), cur_keep m' ->
      forall inp n no ao, ZiStmt2DP.zi_cursors m pv inp n no ao -> ZiStmt2DP.zi_cursors m' pv inp n no ao.
    Proof.
      intros m' AG inp n no ao (C0 & C8 & C24 & C32). unfold ZiStmt2DP.zi_cursors.
      split; [eapply ZRepLawsP.rw_cells_agree; [exact C0|]; intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply AG; dlia|].
      split; [eapply ZRepLawsP.rw_cells_agree; [exact C8|]; intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply AG; dlia|].
      split; [eapply ZRepLawsP.rw_cells_agree; [exact C24|]; intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply AG; dlia|].
      eapply ZRepLawsP.rw_cells_agree; [exact C32|]; intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply AG; dlia.
    Qed.

    

    Definition srepS (m' : mem) (L' : N -> option block) (z' : zstrm) (ist' : inflate_state) : Prop :=
      exists st3 W3 h3, ZiSeqR.SEQr ist' st3 /\ (ZiRepP.srep_inf_at_h hk) m' L' HA pv z' st3 S W3 h3 /\ is_check st3 = is_check s'.

    Lemma srepS_srep : forall m' L' z' ist', srepS m' L' z' ist' -> (ZiRepP.srep_inf_h hk) m' L' HA pv z' ist'.
    Proof.
      intros m' L' z' ist' (st3 & W3 & h3 & SQR & SA & _). exists st3. split; [exact SQR|]. exists S, W3, h3. exact SA.
    Qed.

     
    Definition ir2_goal : Prop :=
      implM psegsS (zliftD raw_malloc raw_free req G0 (fun hk => InflateApi2.inflateReset2_m hk ist z wb) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist_z, rcv) := res in let '(ist', z') := ist_z in
           zi_hook_post_w errv (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st'
             (fun m' L' nb fr => nb = []
                /\ fr = match is_window_blk ist, is_window_blk ist' with Some bw, None => [bw] | _, _ => [] end
                /\ Permutation (inf_blks ist) (fr ++ inf_blks ist')
                /\ (ZiRepP.srep_inf_h hk) m' L' HA pv z' ist')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 wb) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATERESET2) fc None m (seg_rom psegsS)).

     
     
     
    Lemma F_core : is_mode s' = is_mode ist /\ is_wrap s' = is_wrap ist /\ is_window_blk s' = is_window_blk ist
                   /\ is_self_blk s' = is_self_blk ist /\ is_wbits s' = is_wbits ist.
    Proof. destruct SQ as (E & _). unfold InflateIeq.icoreq in E. injection E. intros. repeat split; assumption. Qed.

    Lemma F_wdw : InflateIeq.WDW ist.
    Proof. destruct SQ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & WD & _). exact WD. Qed.

    Ltac open_pre := pose proof PRE as (HP & LBR & AEF & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM
                                        & SCH & AN0 & AN1 & CFG & IDS).

    Lemma F_S : 0 < S /\ S mod 8 = 0 /\ S + 7176 <= ATOP /\ (S + 7176 <= AddrPS.img_lo \/ AddrPS.img_hi <= S) /\ S + 7176 <= 2^47.
    Proof.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & IV).
      destruct BLK as ((blk & LB0 & ES & EN) & _).
      pose proof (bmap_In _ _ _ _ LB0) as IN.
      open_pre.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP (in_or_app _ _ _ (or_intror IN))) as (R1 & R2 & R3 & R4 & R5).
      destruct IV as (S8 & SLO & SHI & _).
      unfold IS_SIZE, ISLayout.isl_SIZE in *. repeat split; dlia.
    Qed.

     
    Lemma F_pv : 0 < pv /\ pv mod 8 = 0 /\ pv + 256 <= 2^64 /\ pv + 112 <= ATOP
                 /\ (pv + 112 <= AddrPS.img_lo \/ AddrPS.img_hi <= pv) /\ (pv + 112 <= S \/ S + 7176 <= pv).
    Proof.
      pose proof SAt as (ZS & _ & _ & _ & _ & _ & _ & _ & APt & _).
      pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
      destruct PVB as (b & INb & B1 & B2). open_pre.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP (in_or_app _ _ _ (or_introl INb))) as (R1 & R2 & R3 & R4 & R5).
      destruct APt as (AP1 & _). unfold IS_SIZE, ISLayout.isl_SIZE in AP1. unfold ZSTRM_SIZE' in B2.
      repeat split; dlia.
    Qed.

    Lemma F_W : W <> 0 ->
      0 < W /\ 0 <= is_wbits s' <= 23 /\ arr_len (is_window s') = 2 ^ is_wbits s' /\ W + 2 ^ is_wbits s' <= ATOP
      /\ (pv + 112 <= W \/ W + 2 ^ is_wbits s' <= pv) /\ (S + 7176 <= W \/ W + 2 ^ is_wbits s' <= S)
      /\ (exists b blk, is_window_blk s' = Some b /\ L b = Some blk /\ W = blk_addr blk + (ZRepP.hk_hdr hk)
                        /\ W + 2 ^ is_wbits s' <= blk_addr blk + blk_size blk).
    Proof.
      intros WNZ.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & APt & IV).
      pose proof IV as (S8 & SLO & SHI & WE & WP & _).
      destruct (WP WNZ) as (WB1 & WLEN & WLO & WHI).
      destruct APt as (_ & AP2). destruct (AP2 WNZ) as (AP3 & AP4).
      destruct BLK as (_ & OG).
      destruct (is_window_blk s') as [b|] eqn:EB; [| exfalso; apply WNZ; apply WE; reflexivity].
      destruct OG as (blk & LBb & EW & EN).
      pose proof (bmap_In _ _ _ _ LBb) as IN.
      open_pre.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP (in_or_app _ _ _ (or_intror IN))) as (R1 & R2 & R3 & R4 & R5).
      pose proof F_wdw as (WD1 & _).
      pose proof F_core as (_ & _ & _ & _ & EWB).
      rewrite WLEN in *. unfold IS_SIZE, ISLayout.isl_SIZE in *.
      split; [dlia|]. split; [rewrite EWB; exact WD1|]. split; [reflexivity|]. split; [dlia|]. split; [dlia|]. split; [dlia|].
      exists b, blk. split; [reflexivity|]. split; [exact LBb|]. split; dlia.
    Qed.

    Lemma F_chk : Inflate.inflateStateCheck ist = false.
    Proof.
      pose proof SAt as (_ & _ & _ & _ & _ & RG & _). pose proof F_core as (EM & _).
      unfold Inflate.inflateStateCheck. destruct RG as (MR & _). rewrite <- EM.
      apply orb_false_iff. split; apply Z.ltb_ge; dlia.
    Qed.

     
    Lemma F_ipre : ir2_pre (bv_unsigned sp) lo pv S m (ZRepP.hk_za hk) (ZRepP.hk_zf hk) (is_mode s').
    Proof.
      pose proof SAt as (ZS & _ & SC & _ & _ & RG & _ & WRb & _ & _).
      pose proof ZS as (C56 & C64 & C72 & _).
      pose proof F_S as (S0 & S8 & SAT & SIMG & SH).
      destruct WRb as (WS & _).
      pose proof (IS6P.is6_strm _ _ _ _ SC) as CSTRM. pose proof (IS6P.is6_mode _ _ _ _ SC) as CMODE.
      cbn [ISLayout.q_strm is_mode iset_head] in CSTRM, CMODE.
      unfold IS_SIZE, ISLayout.isl_SIZE in WS.
      unfold isk_ranges, HEAD, SYNC in RG. destruct RG as (MR & _).
      open_pre.
      unfold ir2_pre. split; [exact ST|]. split; [exact MI|].
      split; [exact C56|]. split; [exact C64|]. split; [exact C72|].
      split; [apply strm_mode_splitP; split;
              [eapply cell_rw_C8P; [rewrite Z.add_0_r in CSTRM; exact CSTRM| exact WS| dlia| dlia]
              | eapply cell_rw_C4P; [exact CMODE| exact WS| dlia| dlia]]|].
      dlia.
    Qed.

     
    Lemma post_bad : forall (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
      stk psegsS m' lo (bv_unsigned sp) ->
      zi_hook_post_w errv (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab Z_STREAM_ERROR (sd_alloc_n d (d_alloc_n d)) st
        (fun m' L' nb fr => nb = []
           /\ fr = match is_window_blk ist, is_window_blk ist with Some bw, None => [bw] | _, _ => [] end
           /\ Permutation (inf_blks ist) (fr ++ inf_blks ist) /\ (ZiRepP.srep_inf_h hk) m' L' HA pv z ist)
        (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 Z_STREAM_ERROR) a1' a2' a3' a4' a5' a6' a7'
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
            FR (ret_pc ra) fc None m' (seg_rom psegsS)).
    Proof.
      intros m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' MU WM MI' ST'.
      pose proof F_S as (S0 & S8 & SAT & SIMG & SH).
      pose proof F_pv as (PV0 & PV8 & PVH & PVT & PIMG & PVS).
      open_pre.
      pose proof (@ATOP_lo rc) as AL. unfold ZI_STACK_P in LOSP.
      assert (AGx : forall x, 0 <= x < 2^64 -> (x < bv_unsigned sp - 48 \/ bv_unsigned sp <= x) -> m' (wa x) = m (wa x)).
      { intros x Hx Ho. apply MU. rewrite wa_unsigned by dlia. cbn [outside]. split; [dlia| exact I]. }
      destruct AEF as (AR & NC & EL & (rest & RL & EXT)).
      unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR.
      unfold zi_hook_post_w.
      do 17 eexists. exists (@nil (N * (bptr * Z))), (@nil block), (@nil N), LBL.
      split; [reflexivity|]. split; [exact FRM|]. split; [unfold Z_STREAM_ERROR; dlia|].
      split; [cbn [fold_right]; exact (sd_alloc_n_self0 d)|].
      split; [rewrite d_alloc_n_sd; unfold ZI2_TICKS; dlia|].
      split; [intros b []|]. split; [constructor|]. split; [exact I|].
      split; [cbn [fold_right]; exact LBR|]. split; [reflexivity|].
      split; [cbn [app]; eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM| constructor; [left; cbn [fst]; dlia| constructor]]|].
      split; [reflexivity|].
      split.
      { unfold aef_cells, PAEF_BLOCK, PAEF_EXT. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n].
        split; [eapply rw_cells_transport; [exact AR| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add]; dlia]|].
        split; [eapply rw_cells_transport; [exact NC| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add]; dlia]|].
        split; [eapply rw_cells_transport; [exact EL| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add]; dlia]|].
        exists rest. split; [exact RL|].
        eapply (rw_cells_transport_n _ _ _ _ _ 4096); [reflexivity| exact EXT| exact MU| exact WM| cbn [disjoint_from]; dlia]. }
      split; [exact MI'|]. split; [exact ST'|].
      split; [unfold RERRNO; eapply rw_cells_transport; [exact ERR| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add]; dlia]|].
      split; [eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM| unfold RAUXV_CELL; constructor; [cbn [fst snd]; dlia| constructor]]|].
      split; [eapply (PSpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo);
                [exact HP| exact MU| exact WM| constructor; [right; cbn [fst snd]; split; dlia| constructor]| exact ATL| dlia]|].
      split; [reflexivity|]. split; [destruct (is_window_blk ist); reflexivity|]. split; [apply Permutation_refl|].
      exists s'. split; [exact (conj SQ RQ)|]. exists S, W, h.
      cbn [d_blocks sd_alloc_n app].
      eapply (@srep_inf_at_agreeH hk); [exact SAt| | |].
      - intros x Hx. apply AGx; dlia.
      - intros x Hx. apply AGx; unfold IS_SIZE, ISLayout.isl_SIZE in Hx; dlia.
      - intros WNZ x Hx. destruct (F_W WNZ) as (W0 & _ & WLEN & WAT & _). rewrite WLEN in Hx. apply AGx; dlia.
    Qed.

    Lemma ir2_case_bad : ~ ir2_ok wb -> ir2_goal.
    Proof.
      intros NOK. unfold ir2_goal.
      pose proof F_S as (S0 & S8 & SAT & SIMG & SH).
      pose proof F_pv as (PV0 & PV8 & PVH & PVT & PIMG & PVS).
      pose proof F_ipre as IPRE.
      open_pre.
      pose proof (@ATOP_lo rc) as AL. unfold ZI_STACK_P in LOSP.
      unfold zliftD. apply implM_getD'. cbv beta.
      rewrite (ZiReset2U.ir2_run_bad req G0 ist z wb _ F_chk NOK).
      cbv beta iota. cbn [zg_log rev replayD zg_tick].
      apply implM_prefix'.
      rewrite <- (Z_to_bv_bv_unsigned sp). set (SP := bv_unsigned sp) in *.
      unfold P_INFLATERESET2. change AddrPS.f_inflateReset2 with P_IR2.
      eapply (ir2_run_bad FR fc SP lo pv S ltac:(first [solve [clear - LOSP; lia] | dlia]) ltac:(first [solve [clear - SPAB AB; lia] | dlia])
                ltac:(first [solve [clear - PV0 PV8 PVH; lia] | dlia]) ltac:(first [solve [clear - S0 S8 SH; lia] | dlia])
                ltac:(first [solve [clear - PVT ATL; lia] | dlia]) ltac:(first [solve [clear - SAT ATL; lia] | dlia]) ltac:(first [solve [clear - ATL AL; lia] | dlia])
                ltac:(first [exact SIMG | dlia]) ltac:(first [exact PIMG | dlia]) ltac:(first [exact PVS | dlia])); [exact IPRE| exact WBR| exact NOK|].
      intros m' z11 z12 z13 z14 MU WM MI' ST'.
      apply implM_ret_then. apply implM_modify_ret'. apply evt_done.
      subst SP. rewrite Z_to_bv_bv_unsigned.
      apply post_bad; [exact MU| exact WM| exact MI'| exact ST'].
    Qed.

     
     
     
    

    Lemma F_cells : ir_old pv S m (Z_to_bv 64 (zs_adler z))
      /\ (exists v, rw_cells psegsS m (S + 16) [C4 v]) /\ (exists v, rw_cells psegsS m (S + 20) [C4 v])
      /\ (exists v, rw_cells psegsS m (S + 64) [C4 v])
      /\ rw_cells psegsS m (S + 68) [C4 (Z_to_bv 64 (is_wbits s'))] /\ rw_cells psegsS m (S + 88) [C8 (Z_to_bv 64 W)]
      /\ rw_cells psegsS m (pv + 80) [C8 (Z_to_bv 64 0)].
    Proof.
      pose proof SAt as (ZS & _ & SC & _ & _ & _ & _ & WRb & _ & _).
      pose proof F_S as (S0 & S8 & SAT & SIMG & SH).
      destruct WRb as (WS & _). unfold IS_SIZE, ISLayout.isl_SIZE in WS.
      pose proof ZS as (_ & _ & _ & COP & ZTI & ZTO & ZDT & ZAD & (ma & EMA & ZMS) & _).
      assert (C4of : forall A v, MemRel.cell psegsS m A 4 v -> S <= A -> A + 4 <= S + 7176 -> exists x, rw_cells psegsS m A [C4 x])
        by (intros A v C A1 A2; eexists; eapply cell_rw_C4P; [exact C| exact WS| dlia| dlia]).
      assert (C8of : forall A v, MemRel.cell psegsS m A 8 v -> S <= A -> A + 8 <= S + 7176 -> exists x, rw_cells psegsS m A [C8 x])
        by (intros A v C A1 A2; eexists; eapply cell_rw_C8P; [exact C| exact WS| dlia| dlia]).
      assert (C44of : forall A A' v1 v2, MemRel.cell psegsS m A 4 v1 -> MemRel.cell psegsS m A' 4 v2 -> A' = A + 4 ->
                        S <= A -> A + 8 <= S + 7176 -> exists x, rw_cells psegsS m A [C8 x]).
      { intros A A' v1 v2 C1 C2 EA A1 A2. subst A'. eexists. apply rw_cells_join44P.
        apply (proj2 (rw_cells_cons2P _ _ _ _ _)). split; [eapply cell_rw_C4P; [exact C1| exact WS| dlia| dlia]|].
        cbn [csize]. replace (A + Z.of_nat 4) with (A + 4) by dlia. eapply cell_rw_C4P; [exact C2| exact WS| dlia| dlia]. }
      pose proof (IS6P.is6_wbits _ _ _ _ SC) as CWB. pose proof (IS6P.is6_window _ _ _ _ SC) as CWN.
      cbn [is_wbits iset_head ISLayout.q_window] in CWB, CWN.
      split.
      { unfold ir_old.
        split; [eapply C44of; [exact (IS6P.is6_mode _ _ _ _ SC)| exact (IS6P.is6_last _ _ _ _ SC)| dlia| dlia| dlia]|].
        split; [eapply C44of; [exact (IS6P.is6_havedict _ _ _ _ SC)| exact (IS6P.is6_flags _ _ _ _ SC)| dlia| dlia| dlia]|].
        split; [eapply C4of; [exact (is6_dmaxP _ _ _ _ SC)| dlia| dlia]|].
        split; [eapply C8of; [exact (IS6P.is6_total _ _ _ _ SC)| dlia| dlia]|].
        split; [eapply C8of; [exact (IS6P.is6_head _ _ _ _ SC)| dlia| dlia]|].
        split; [eapply C44of; [exact (IS6P.is6_wsize _ _ _ _ SC)| exact (IS6P.is6_whave _ _ _ _ SC)| dlia| dlia| dlia]|].
        split; [eapply C4of; [exact (IS6P.is6_wnext _ _ _ _ SC)| dlia| dlia]|].
        split; [eapply C8of; [exact (IS6P.is6_hold _ _ _ _ SC)| dlia| dlia]|].
        split; [eapply C4of; [exact (IS6P.is6_bits _ _ _ _ SC)| dlia| dlia]|].
        split; [eapply C8of; [exact (IS6P.is6_lencode _ _ _ _ SC)| dlia| dlia]|].
        split; [eapply C8of; [exact (IS6P.is6_distcode _ _ _ _ SC)| dlia| dlia]|].
        split; [eapply C8of; [exact (IS6P.is6_next _ _ _ _ SC)| dlia| dlia]|].
        split; [eapply C44of; [exact (IS6P.is6_sane _ _ _ _ SC)| exact (IS6P.is6_back _ _ _ _ SC)| dlia| dlia| dlia]|].
        split; [eexists; exact ZTI|]. split; [eexists; exact ZTO|]. split; [eexists; exact ZMS|].
        split; [eexists; exact ZDT| exact ZAD]. }
      split; [eapply C4of; [exact (IS6P.is6_wrap _ _ _ _ SC)| dlia| dlia]|].
      split; [eapply C4of; [exact (is6_reqwrap_cellP _ _ _ _ SC)| dlia| dlia]|].
      split; [eapply C4of; [exact (is6_reqbits_cellP _ _ _ _ SC)| dlia| dlia]|].
      split; [eapply cell_rw_C4P; [exact CWB| exact WS| dlia| dlia]|].
      split; [eapply cell_rw_C8P; [exact CWN| exact WS| dlia| dlia]|].
      exact COP.
    Qed.

    Local Ltac hidec H := let T := type of H in change (hideP T) in H.

     
     
    Lemma F_zrk : forall wr w, let z' := zrk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zi.ZiReset2Rep.ir2_set ist wr w) z in
      zs_total_in z' = 0 /\ zs_total_out z' = 0 /\ zs_msg z' = MSG_NULL /\ zs_data_type z' = 0
      /\ zs_adler z' = (if wr =? 0 then zs_adler z else Z.land wr 1).
    Proof.
      intros wr w z'. subst z'. unfold zrk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zi.ZiReset2Rep.ir2_set. cbn [is_wrap iset_wbits iset_wrap iset_reqwrap iset_reqbits].
      destruct (wr =? 0); cbn [negb]; repeat split; reflexivity.
    Qed.

    

    Ltac ir2_kcells NEW :=
      let N8 := fresh "N8" in let N12 := fresh "N12" in let N16 := fresh "N16" in
      let N24 := fresh "N24" in let N28 := fresh "N28" in let N32 := fresh "N32" in let N48 := fresh "N48" in
      let N56 := fresh "N56" in let N72 := fresh "N72" in let N76 := fresh "N76" in let N80 := fresh "N80" in
      let N96 := fresh "N96" in let N104 := fresh "N104" in let N120 := fresh "N120" in let N128 := fresh "N128" in
      let N160 := fresh "N160" in let N7160 := fresh "N7160" in let N7164 := fresh "N7164" in
      let Q16 := fresh "Q16" in let Q40 := fresh "Q40" in let Q48 := fresh "Q48" in let Q88 := fresh "Q88" in
      let Q96 := fresh "Q96" in
      destruct NEW as (N8 & N16 & N24 & N32 & N48 & N56 & N72 & N80 & N96 & N104 & N120 & N128 & N160 & N7160
                       & Q16 & Q40 & Q48 & Q88 & Q96);
      apply rw_cells_split8P in N8, N24, N72, N7160;
      apply (proj1 (rw_cells_cons2P _ _ _ _ _)) in N8; destruct N8 as (N8 & N12); cbn [csize] in N12;
      apply (proj1 (rw_cells_cons2P _ _ _ _ _)) in N24; destruct N24 as (N24 & N28); cbn [csize] in N28;
      apply (proj1 (rw_cells_cons2P _ _ _ _ _)) in N72; destruct N72 as (N72 & N76); cbn [csize] in N76;
      apply (proj1 (rw_cells_cons2P _ _ _ _ _)) in N7160; destruct N7160 as (N7160 & N7164); cbn [csize] in N7164;
      replace (S + 8 + Z.of_nat 4) with (S + 12) in N12 by dlia; replace (S + 24 + Z.of_nat 4) with (S + 28) in N28 by dlia;
      replace (S + 72 + Z.of_nat 4) with (S + 76) in N76 by dlia; replace (S + 7160 + Z.of_nat 4) with (S + 7164) in N7164 by dlia.

     
    Lemma post_keep : forall (wr w : Z) (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      0 <= wr <= 7 -> 0 <= w <= 15 -> (W <> 0 -> is_wbits s' = w) -> InflateIeq.WDW (ir2_post ist wr w) ->
      munch ((bv_unsigned sp - 48, bv_unsigned sp) :: ZiReset2Mem.ir2_set_W pv S) m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
      stk psegsS m' lo (bv_unsigned sp) ->
      rw_cells psegsS m' (S + 20) [C4 (Z_to_bv 64 wr)] -> rw_cells psegsS m' (S + 64) [C4 (Z_to_bv 64 w)] ->
      rw_cells psegsS m' (S + 68) [C4 (Z_to_bv 64 w)] -> ir_new pv S m' wr (Z_to_bv 64 (zs_adler z)) ->
      zi_hook_post_w errv (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab Z_OK (sd_alloc_n d (d_alloc_n d)) st
        (fun m' L' nb fr => nb = []
           /\ fr = match is_window_blk ist, is_window_blk (ir2_post ist wr w) with Some bw, None => [bw] | _, _ => [] end
           /\ Permutation (inf_blks ist) (fr ++ inf_blks (ir2_post ist wr w))
           /\ srepS m' L' (zrk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zi.ZiReset2Rep.ir2_set ist wr w) z) (ir2_post ist wr w)
           /\ cur_keep m')
        (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 Z_OK) a1' a2' a3' a4' a5' a6' a7'
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
            FR (ret_pc ra) fc None m' (seg_rom psegsS)).
    Proof.
      intros wr w m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' WRR WR KW WD' MU WM MI' ST' P20 P64 P68 NEW.
      pose proof F_core as (EM & EW & EWB & ESB & EWBI).
      pose proof F_S as (S0 & S8 & SAT & SIMG & SH).
      pose proof F_pv as (PV0 & PV8 & PVH & PVT & PIMG & PVS).
      pose proof (F_zrk wr w) as (ZTI' & ZTO' & ZMS' & ZDT' & ZAD'). cbv zeta in ZTI', ZTO', ZMS', ZDT', ZAD'.
      pose proof SAt as (ZS & GZ & SC & ARR & WN & RG & BLK & WRb & APt & IV).
      pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RAD0 & _).
      pose proof BLK as ((blkS & LBS & ES & ENS) & _).
      pose proof (bmap_In _ _ _ _ LBS) as INS.
      destruct PVB as (bp & INP & BP1 & BP2).
      open_pre.
      pose proof (@ATOP_lo rc) as ATL'. unfold ZI_STACK_P in LOSP.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkS HP (in_or_app _ _ _ (or_intror INS))) as (RS1 & RS2 & RS3 & RS4 & RS5).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ bp HP (in_or_app _ _ _ (or_introl INP))) as (RP1 & RP2 & RP3 & RP4 & RP5).
      unfold IS_SIZE, ISLayout.isl_SIZE, ZSTRM_SIZE' in *.
      set (SP := bv_unsigned sp) in *.
      assert (AG : forall x, 0 <= x < 2^64 -> outside ((SP - 48, SP) :: ZiReset2Mem.ir2_set_W pv S) x -> m' (wa x) = m (wa x))
        by (intros x Hx Ho; apply MU; rewrite wa_unsigned by dlia; exact Ho).
      unfold ZiReset2Mem.ir2_set_W, ir_body_W in MU.
      destruct AEF as (AR & NC & EL & (rest & RL & EXT)).
      unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR.
      assert (XS : forall a, S <= a < S + 7176 -> fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a).
      { intros a Ha. exists (is_self_blk ist), blkS. split; [left; reflexivity|]. split; [rewrite <- ESB; exact LBS| dlia]. }
      assert (XP : forall a, pv <= a < pv + 112 -> fp_strm pv a).
      { intros a Ha. unfold fp_strm, DslZlib.SIZEOF_z_stream. cbn. dlia. }
      hidec RS5. hidec RP5. hidec APt. hidec IV.
      unfold zi_hook_post_w.
      do 17 eexists. exists (@nil (N * (bptr * Z))), (@nil block), (@nil N), LBL.
      split; [reflexivity|]. split; [exact FRM|]. split; [unfold Z_OK; dlia|].
      split; [cbn [fold_right]; exact (sd_alloc_n_self0 d)|].
      split; [rewrite d_alloc_n_sd; unfold ZI2_TICKS; dlia|].
      split; [intros b []|]. split; [constructor|]. split; [exact I|].
      split; [cbn [fold_right]; exact LBR|]. split; [reflexivity|].
      split.
      { cbn [app]. eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]. unfold ZiReset2Mem.ir2_set_W, ir_body_W.
        

         
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; dlia]]|].
        apply Forall_nil. }
      split; [reflexivity|].
      split.
      { unfold aef_cells, PAEF_BLOCK, PAEF_EXT. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n]. unfold ZiReset2Mem.ir2_set_W, ir_body_W.
        split; [eapply rw_cells_transport; [exact AR| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add]; dlia]|].
        split; [eapply rw_cells_transport; [exact NC| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add]; dlia]|].
        split; [eapply rw_cells_transport; [exact EL| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add]; dlia]|].
        exists rest. split; [exact RL|].
        eapply (rw_cells_transport_n _ _ _ _ _ 4096); [reflexivity| exact EXT| exact MU| exact WM| cbn [disjoint_from]; dlia]. }
      split; [exact MI'|]. split; [exact ST'|].
      split; [unfold RERRNO, ZiReset2Mem.ir2_set_W, ir_body_W; eapply rw_cells_transport; [exact ERR| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add]; dlia]|].
      split; [eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM| unfold RAUXV_CELL, ZiReset2Mem.ir2_set_W, ir_body_W;
                repeat (apply Forall_cons; [cbn [fst snd]; first [solve [clear - SIMG PIMG SAT PVT ATL ATL' LOSP SPAB; lia] | dlia]|]);
                apply Forall_nil]|].    
      split.
      { eapply (PSpPres.rpres_of_munch st (LB ++ LBL) SP lo); [exact HP| exact MU| exact WM| | exact ATL| dlia].
        unfold ZiReset2Mem.ir2_set_W, ir_body_W.
        apply Forall_cons; [right; cbn [fst snd]; split; dlia|].
        repeat (apply Forall_cons; [left; cbn [fst snd]; intros a Ha; first [right; apply XS; solve [clear - Ha; lia]| left; apply XP; solve [clear - Ha; lia]| right; apply XS; dlia| left; apply XP; dlia]|]).
        apply Forall_nil. }
      split; [reflexivity|].
      split; [ir2p; destruct (is_window_blk ist); reflexivity|].
      split; [cbn [app]; unfold inf_blks; ir2p; apply Permutation_refl|].
       
      split; [| apply cur_keep_agree; intros x Hx;
                apply AG; [first [solve [clear - Hx PV0 PVH; lia] | dlia1 Hx]
                          | unfold ZiReset2Mem.ir2_set_W, ir_body_W; cbn [outside];
                            first [solve [clear - Hx PVS PVT ATL LOSP; lia] | dlia2 Hx PVS]]].    
      exists (ir2_post s' wr w), W, 0. split; [split; [apply ir2_seq; [exact SQ| exact WD']| reflexivity]|].
      split; [| reflexivity]. cbn [d_blocks sd_alloc_n app].
      ir2_kcells NEW.
      eapply ((@srep_inf_at_updWH hk) m m' (bmap (d_blocks d) LBL) HA pv z _ s' (ir2_post s' wr w) S W h 0
                ((SP - 48, SP) :: ZiReset2Mem.ir2_set_W pv S));
        [exact SAt| exact AG| exact WM| | | | | | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
        | apply ir2_rangesP; [exact RG| dlia| dlia]| apply ir2_invP; [unfold hideP in IV; exact IV| dlia| exact KW]].
      - intros x Hx. unfold ZiReset2Mem.ir2_set_W, ir_body_W. cbn [outside]. dlia2 Hx PVS.    
      - intros WNZ x Hx. destruct (F_W WNZ) as (W0 & _ & WLEN & WAT & WPV & WSA & _). rewrite WLEN in Hx.
        unfold ZiReset2Mem.ir2_set_W, ir_body_W. cbn [outside]. first [solve [clear - Hx WPV WSA WAT ATL LOSP; lia] | dlia3 Hx WPV WSA].
      - eapply ((@zsrep_updH hk) m m' pv S z _ ((SP - 48, SP) :: ZiReset2Mem.ir2_set_W pv S));
          [exact ZS| exact AG| intros x Hx; unfold ZiReset2Mem.ir2_set_W, ir_body_W; cbn [outside];
                                 first [solve [clear - Hx PVS PVT ATL LOSP; lia] | dlia2 Hx PVS]
          | rewrite ZTI'; exact Q16| rewrite ZTO'; exact Q40| exists 0; split; [rewrite ZMS'; reflexivity| exact Q48]
          | rewrite ZDT'; exact Q88
          | rewrite ZAD'; destruct (wr =? 0); exact Q96| first [solve [clear - ZTI'; lia] | dlia]| first [solve [clear - ZTO'; lia] | dlia]
          | rewrite ZAD'; destruct (wr =? 0); [exact RAD0| change (Z.land wr 1) with (Z.land wr (Z.ones 1));
              rewrite (Z.land_ones wr 1) by (first [solve [clear - WRR; lia] | dlia]); pose proof (Z.mod_pos_bound wr (2^1) ltac:(first [solve [clear - WRR; lia] | dlia])) as ZMB_;
              change (2^1) with 2 in ZMB_ |- *; first [solve [clear - ZMB_; lia] | dlia]]
          | rewrite ZDT'; dlia].
      - ir2p. unfold ZRepP.gzh_addr. reflexivity.
      - pose proof (CellBridge.rw_cells_C4_cell psegsS _ _ _ N8) as K8. pose proof (CellBridge.rw_cells_C4_cell psegsS _ _ _ N12) as K12.
        pose proof (CellBridge.rw_cells_C4_cell psegsS _ _ _ N16) as K16. pose proof (CellBridge.rw_cells_C4_cell psegsS _ _ _ P20) as K20.
        pose proof (CellBridge.rw_cells_C4_cell psegsS _ _ _ N24) as K24. pose proof (CellBridge.rw_cells_C4_cell psegsS _ _ _ N28) as K28.
        pose proof (CellBridge.rw_cells_C4_cell psegsS _ _ _ N32) as K32.
        pose proof (CellBridge.rw_cells_C8_cell psegsS _ _ _ N48) as K48. pose proof (CellBridge.rw_cells_C8_cell psegsS _ _ _ N56) as K56.
        pose proof (CellBridge.rw_cells_C4_cell psegsS _ _ _ P64) as K64. pose proof (CellBridge.rw_cells_C4_cell psegsS _ _ _ P68) as K68.
        pose proof (CellBridge.rw_cells_C4_cell psegsS _ _ _ N72) as K72. pose proof (CellBridge.rw_cells_C4_cell psegsS _ _ _ N76) as K76.
        pose proof (CellBridge.rw_cells_C4_cell psegsS _ _ _ N80) as K80.
        pose proof (CellBridge.rw_cells_C8_cell psegsS _ _ _ N96) as K96. pose proof (CellBridge.rw_cells_C4_cell psegsS _ _ _ N104) as K104.
        pose proof (CellBridge.rw_cells_C8_cell psegsS _ _ _ N120) as K120. pose proof (CellBridge.rw_cells_C8_cell psegsS _ _ _ N128) as K128.
        pose proof (CellBridge.rw_cells_C8_cell psegsS _ _ _ N160) as K160.
        pose proof (CellBridge.rw_cells_C4_cell psegsS _ _ _ N7160) as K7160. pose proof (CellBridge.rw_cells_C4_cell psegsS _ _ _ N7164) as K7164.
        rewrite !unsigned_lit in K8, K12, K16, K20, K24, K28, K32, K48, K56, K64, K68, K72, K76, K80, K96, K104, K120, K128, K160,
          K7160, K7164 by (first [solve [clear - S0 SH; lia]| dlia| (vm_compute; split; first [discriminate| reflexivity])]).
        eapply (is6_set_ir2P m m' S pv W s' h wr w (SP - 48) SP);
          [exact SC| first [solve [clear - S0; lia] | dlia]| unfold IS_SIZE, ISLayout.isl_SIZE; first [solve [clear - SH; lia] | dlia]| first [solve [clear - SAT ATL LOSP; lia] | dlia]| exact PVS| exact AG
          | exact K8| exact K12| exact K16| exact K20
          | eapply cell_eqm32P; [exact K24| reflexivity]| eapply cell_eqm32P; [exact K28| reflexivity]| exact K32
          | exact K48| exact K56| exact K64| exact K68| exact K72| exact K76| exact K80| exact K96| exact K104
          | unfold ISLayout.codeptr_addr; replace (S + 1384 + 4 * 0) with (S + 1384) by (first [solve [clear - S0; lia] | dlia]); exact K120
          | unfold ISLayout.codeptr_addr; replace (S + 1384 + 4 * 0) with (S + 1384) by (first [solve [clear - S0; lia] | dlia]); exact K128
          | replace (S + 1384 + 4 * 0) with (S + 1384) by (first [solve [clear - S0; lia] | dlia]); exact K160
          | eapply cell_eqm32P; [exact K7160| reflexivity]| eapply cell_eqm32P; [exact K7164| reflexivity]].
    Qed.

     
    Lemma ir2_case_keep : forall wr w, ir2_wb wb = (false, wr, w) -> (w = 0 \/ 8 <= w <= 15) ->
      match is_window_blk ist with Some _ => ZiReset2U.ir2_mfree ist w = false | None => True end -> ir2_goal.
    Proof.
      intros wr w OK WOK NF. unfold ir2_goal.
      pose proof F_core as (EM & EW & EWB & ESB & EWBI).
      pose proof F_S as (S0 & S8 & SAT & SIMG & SH).
      pose proof F_pv as (PV0 & PV8 & PVH & PVT & PIMG & PVS).
      pose proof F_ipre as IPRE. pose proof F_wdw as WDI.
      pose proof F_cells as (OLD & O16 & O20 & O64 & C56 & C72 & _).
      pose proof (ir2_wb_wrap wb wr w WBR OK WOK) as WRR.
      assert (KWm : forall b, is_window_blk ist = Some b -> is_wbits ist = w).
      { intros b EB. rewrite EB in NF. exact (ZiReset2U.ir2_mfree_keep ist w NF). }
      assert (KW : W <> 0 -> is_wbits s' = w).
      { intros WNZ. destruct (F_W WNZ) as (_ & _ & _ & _ & _ & _ & (b & blk & EB & _)). rewrite EWBI. apply (KWm b).
        rewrite <- EWB. exact EB. }
      assert (NFm : ~ ir2_frees W w (is_wbits s')).
      { intros (WNZ & NE). exact (NE (KW WNZ)). }
      assert (WD' : InflateIeq.WDW (ir2_post ist wr w)).
      { apply ir2_wdw; [exact WDI| dlia|].
        destruct (is_window_blk ist) as [b|] eqn:EB; [exact (KWm b eq_refl)| exact I]. }
      pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & IV).
      pose proof IV as (_ & _ & _ & _ & WP & _).
      assert (WRG : 0 <= W < 2^64).
      { destruct (Z.eq_dec W 0) as [W0|WNZ]; [dlia|]. destruct (F_W WNZ) as (W0 & _ & _ & WAT & _).
        pose proof (@ATOP_lo rc) as AL. open_pre. pose proof (proj1 (WP WNZ)). dlia. }
      assert (WBR' : 0 <= is_wbits s' < 2^31).
      { rewrite EWBI. destruct WDI as (WD1 & _). dlia. }
      open_pre.
      pose proof (@ATOP_lo rc) as AL. unfold ZI_STACK_P in LOSP.
       
      unfold zliftD. apply implM_getD'. cbv beta.
      rewrite (ZiReset2U.ir2_run_keep req G0 ist z wb wr w _ F_chk OK WOK NF).
      rewrite (ir2_reset_model ist z wr w F_chk).
      cbv beta iota. cbn [zg_log rev replayD zg_tick].
      apply implM_prefix'.
       
      rewrite <- (Z_to_bv_bv_unsigned sp). set (SP := bv_unsigned sp) in *.
      unfold P_INFLATERESET2. change AddrPS.f_inflateReset2 with P_IR2.
      eapply (ir2_run_keep FR fc SP lo pv S ltac:(first [solve [clear - LOSP; lia] | dlia]) ltac:(first [solve [clear - SPAB AB; lia] | dlia])
                ltac:(first [solve [clear - PV0 PV8 PVH; lia] | dlia]) ltac:(first [solve [clear - S0 S8 SH; lia] | dlia])
                ltac:(first [solve [clear - PVT ATL; lia] | dlia]) ltac:(first [solve [clear - SAT ATL; lia] | dlia]) ltac:(first [solve [clear - ATL AL; lia] | dlia])
                ltac:(first [exact SIMG | dlia]) ltac:(first [exact PIMG | dlia]) ltac:(first [exact PVS | dlia]));
        [exact IPRE| exact WBR| exact OK| exact WOK| exact C56| exact C72| exact WRG| exact WBR'| exact NFm
        | exact O16| exact O20| exact O64| exact OLD|].
      intros m' z11 z12 z13 z14 z15 MU WM MI' ST' P20 P64 P68 NEW.
      apply implM_ret_then. apply implM_modify_ret'. apply evt_done.
      subst SP. rewrite Z_to_bv_bv_unsigned.
      eapply zi_hook_post_w_mono;
        [| apply (post_keep wr w); [exact WRR| dlia| exact KW| exact WD'| exact MU| exact WM| exact MI'| exact ST'
                                   | exact P20| exact P64| exact P68| exact NEW]].
      intros m1 L1 nb1 fr1 (A1 & A2 & A3 & A4 & _).
      split; [exact A1|]. split; [exact A2|]. split; [exact A3| exact (srepS_srep _ _ _ _ A4)].
    Qed.

    

    Lemma post_free : forall (fs wr w : Z) (bw : N) (pW : bptr) (AW nW : Z) (m1 m2 m' : mem) (pst2 : PState)
        (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      0 <= fs <= 48 ->
      0 <= wr <= 7 -> 0 <= w <= 15 -> InflateIeq.WDW (ir2_post (ir2_free_st ist) wr w) ->
      is_window_blk ist = Some bw -> bmap (d_blocks d) LBL bw = Some (pW, AW, nW) -> W = AW + ZRepP.hk_hdr hk ->    
      munch [(bv_unsigned sp - fs, bv_unsigned sp)] m m1 -> wmono psegsS m m1 ->
      RHEAP pst2 (LB ++ lb_remove pW LBL) m2 -> ps_so pst2 = ps_so st -> rw_cells psegsS m2 RERRNO [C4 errv] -> rauxv_ok m2 ab ->
      rpres (LB ++ lb_remove pW LBL) (bv_unsigned sp - fs) (fun _ => False) m1 m2 ->
      munch ((S + 88, S + 96) :: (bv_unsigned sp - fs, bv_unsigned sp) :: ZiReset2Mem.ir2_set_W pv S) m2 m' -> wmono psegsS m2 m' ->
      mem_inv psegsS m' -> stk psegsS m' lo (bv_unsigned sp) ->
      rw_cells psegsS m' (S + 88) [C8 (Z_to_bv 64 0)] ->
      rw_cells psegsS m' (S + 20) [C4 (Z_to_bv 64 wr)] -> rw_cells psegsS m' (S + 64) [C4 (Z_to_bv 64 w)] ->
      rw_cells psegsS m' (S + 68) [C4 (Z_to_bv 64 w)] -> ir_new pv S m' wr (Z_to_bv 64 (zs_adler z)) ->
      zi_hook_post_w errv (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab Z_OK
        (sd_alloc_n (sd_blocks d (blk_remove bw (d_blocks d))) (d_alloc_n d)) pst2
        (fun m' L' nb fr => nb = []
           /\ fr = match is_window_blk ist, is_window_blk (ir2_post (ir2_free_st ist) wr w) with
                   Some bw, None => [bw] | _, _ => [] end
           /\ Permutation (inf_blks ist) (fr ++ inf_blks (ir2_post (ir2_free_st ist) wr w))
           /\ srepS m' L' (zrk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zi.ZiReset2Rep.ir2_set (ir2_free_st ist) wr w) z) (ir2_post (ir2_free_st ist) wr w)
           /\ cur_keep m')
        (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 Z_OK) a1' a2' a3' a4' a5' a6' a7'
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
            FR (ret_pc ra) fc None m' (seg_rom psegsS)).
    Proof.
      intros fs wr w bw pW AW nW m1 m2 m' pst2 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
        FSR WRR WR WD' WB LBW EWa MU1 WM1 HP2 SO2 ERR2 AUX2 RP2 MU3 WM3 MI3 ST3 C72' P20 P64 P68 NEW.
      pose proof F_core as (EM & EW & EWB & ESB & EWBI).
      pose proof F_S as (S0 & S8 & SAT & SIMG & SH).
      pose proof F_pv as (PV0 & PV8 & PVH & PVT & PIMG & PVS).
      pose proof (F_zrk wr w) as (ZTI' & ZTO' & ZMS' & ZDT' & ZAD'). cbv zeta in ZTI', ZTO', ZMS', ZDT', ZAD'.
      pose proof SAt as (ZS & GZ & SC & ARR & WN & RG & BLK & WRb & APt & IV).
      pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RAD0 & _).
      pose proof BLK as ((blkS & LBS & ES & ENS) & _).
      pose proof (bmap_In _ _ _ _ LBS) as INS. pose proof (bmap_In _ _ _ _ LBW) as INW.
      destruct PVB as (bp & INP & BP1 & BP2).
      open_pre.
      pose proof (@ATOP_lo rc) as ATL'. unfold ZI_STACK_P in LOSP.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkS HP (in_or_app _ _ _ (or_intror INS))) as (RS1 & RS2 & RS3 & RS4 & RS5).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ bp HP (in_or_app _ _ _ (or_introl INP))) as (RP1 & RP2' & RP3 & RP4 & RP5).
      pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as NDH. rewrite map_app in NDH.
      pose proof (HookUProof.nodup_app_split _ _ NDH) as [NDL DJL].
      assert (WNZ : W <> 0).
      { intros W0. pose proof IV as (_ & _ & _ & WE & _). apply WE in W0. rewrite EWB, WB in W0. discriminate. }
      pose proof (F_W WNZ) as (W0' & WB8 & WLEN & WAT & WPV & WSA & _).
      assert (P2 : 0 < 2 ^ is_wbits s') by (apply Z.pow_pos_nonneg; dlia).
      assert (NSW : blk_id blkS <> pW).
      { intros E. assert (EB : blkS = (pW, AW, nW)) by (eapply nodup_map_same; [exact NDL| exact INS| exact INW| exact E]).
        subst blkS. cbn [blk_addr fst snd] in ES. first [solve [clear - EWa ES WSA P2; lia] | dlia]. }
      assert (NSB : is_self_blk ist <> bw).
      { intros E. rewrite ESB, E in LBS. rewrite LBW in LBS. injection LBS as <-. apply NSW. reflexivity. }
      unfold IS_SIZE, ISLayout.isl_SIZE, ZSTRM_SIZE' in *.
      set (SP := bv_unsigned sp) in *.
      hidec RS5. hidec RP5. hidec APt. hidec IV. hidec WPV. hidec WSA.    
       
      assert (AGm2 : forall x, (pv <= x < pv + 112 \/ S <= x < S + 7176) -> m2 (wa x) = m (wa x)).
      { intros x Hx.
        assert (E1 : m1 (wa x) = m (wa x)) by (apply MU1; rewrite wa_unsigned by (first [solve [clear - Hx PV0 PVH S0 SH; lia] | dlia]); cbn [outside];
                 split; [first [solve [clear - Hx PVT SAT ATL LOSP FSR; lia] | dlia]| exact I]).
        rewrite <- E1. destruct (RP2 x ltac:(first [solve [clear - Hx PV0 PVH S0 SH; lia] | dlia])) as [E2 _]; [| intros []|exact E2].
        right; right. destruct Hx as [Hx|Hx].
        - exists bp. split; [apply in_or_app; left; exact INP| dlia].
        - exists blkS. split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]| dlia]. }
      assert (WR2 : wr_at psegsS m2 S 7176).
      { eapply ZRepLawsP.wr_at_agree; [exact (proj1 WRb)| intros x Hx; apply AGm2; dlia]. }
      assert (WZ2 : wr_at psegsS m2 pv 112).    
      { eapply ZRepLawsP.wr_at_agree; [exact (proj2 (proj2 WRb))| intros x Hx; apply AGm2; dlia]. }
      assert (AG3 : forall x, 0 <= x < 2^64 -> outside ((S + 88, S + 96) :: (SP - fs, SP) :: ZiReset2Mem.ir2_set_W pv S) x -> m' (wa x) = m2 (wa x))
        by (intros x Hx Ho; apply MU3; rewrite wa_unsigned by dlia; exact Ho).
      assert (XS : forall a, S <= a < S + 7176 -> fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a).
      { intros a Ha. exists (is_self_blk ist), blkS. split; [left; reflexivity|]. split; [rewrite <- ESB; exact LBS| dlia]. }
      assert (XP : forall a, pv <= a < pv + 112 -> fp_strm pv a).
      { intros a Ha. unfold fp_strm, DslZlib.SIZEOF_z_stream. cbn. dlia. }
      assert (LRW : lrem bw (d_blocks d) LBL = lb_remove pW LBL)
        by (exact (A_closeL.lrem_lb_remove bw (d_blocks d) LBL (pW, AW, nW) LBR LBW NDL)).
      destruct IDS as (_ & NDB).
      destruct AEF as (AR & NC & EL & (rest & RL & EXT)).
      unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR, ERR2.
      unfold ZiReset2Mem.ir2_set_W, ir_body_W in MU3.
      unfold zi_hook_post_w.
      do 17 eexists. exists (@nil (N * (bptr * Z))), (@nil block), [bw], (lb_remove pW LBL).
      split; [reflexivity|]. split; [exact FRM|]. split; [unfold Z_OK; dlia|].
      split; [cbn [fold_right app]; rewrite d_alloc_n_sd; reflexivity|].
      split; [rewrite d_alloc_n_sd; unfold ZI2_TICKS; dlia|].
      split; [intros b []|]. split; [constructor|]. split; [exact I|].
      split; [cbn [fold_right]; rewrite <- LRW; apply lbl_rel_rem; exact LBR|].
      split; [exists (pW, AW, nW); split; [exact LBW| reflexivity]|].
      split.
      { cbn [app]. eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP2| exact MU3| exact WM3|].
         
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP FSR; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP FSR; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP FSR; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP FSR; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP FSR; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP FSR; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP FSR; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP FSR; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP FSR; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP FSR; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP FSR; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP FSR; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP FSR; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP FSR; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP FSR; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP FSR; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [apply in_or_app; left; exact INP| cbn [fst snd]; dlia]]|].
        apply Forall_nil. }
      split; [exact SO2|].
       
      

      assert (TRS : forall A cs n, Z.of_nat (cells_size cs) = n -> rw_cells psegsS m A cs ->
                rclient_range (LB ++ lb_remove pW LBL) (SP - fs) A n ->
                disjoint_from [(SP - fs, SP)] A n ->
                disjoint_from ((S + 88, S + 96) :: (SP - fs, SP) :: (S + 16, S + 24) :: (S + 64, S + 72)
                   :: [(S + 8, S + 20); (S + 24, S + 36); (S + 48, S + 64); (S + 72, S + 84); (S + 96, S + 108);
                       (S + 120, S + 136); (S + 160, S + 168); (S + 7160, S + 7168);
                       (pv + 16, pv + 24); (pv + 40, pv + 56); (pv + 88, pv + 92); (pv + 96, pv + 104)])
                  A n ->
                rw_cells psegsS m' A cs).
      { intros A cs n En C RR D1 D3. subst n. eapply rw_cells_transport; [| exact MU3| exact WM3| exact D3].
        eapply rpres_rw_cells; [exact RP2| | exact RR| intros a Ha []].
        eapply rw_cells_transport; [exact C| exact MU1| exact WM1| exact D1]. }
      split.
      { unfold aef_cells, PAEF_BLOCK, PAEF_EXT. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n sd_blocks].
        split; [apply (TRS _ _ _ eq_refl); [exact AR| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; dlia
                           | cbn [disjoint_from cells_size csize Nat.add]; dlia| cbn [disjoint_from cells_size csize Nat.add]; dlia]|].
        split; [apply (TRS _ _ _ eq_refl); [exact NC| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; dlia
                           | cbn [disjoint_from cells_size csize Nat.add]; dlia| cbn [disjoint_from cells_size csize Nat.add]; dlia]|].
        split; [apply (TRS _ _ _ eq_refl); [exact EL| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; dlia
                           | cbn [disjoint_from cells_size csize Nat.add]; dlia| cbn [disjoint_from cells_size csize Nat.add]; dlia]|].
        exists rest. split; [exact RL|].
        apply (TRS _ _ 4096); [first [vm_compute; reflexivity | reflexivity]| exact EXT
                   | right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; dlia
                   | cbn [disjoint_from]; dlia| cbn [disjoint_from]; dlia]. }
      split; [exact MI3|]. split; [exact ST3|].
      split; [unfold RERRNO; eapply rw_cells_transport; [exact ERR2| exact MU3| exact WM3| cbn [disjoint_from cells_size csize Nat.add]; dlia]|].
      split; [eapply rauxv_ok_frame; [exact AUX2| exact MU3| exact WM3| unfold RAUXV_CELL;
                repeat (apply Forall_cons; [cbn [fst snd]; first [solve [clear - SIMG PIMG SAT PVT ATL ATL' LOSP SPAB FSR; lia] | dlia]|]);
                apply Forall_nil]|].    
      split.
      { eapply rpres_trans.
        { eapply rpres_weaken; [eapply (PSpPres.rpres_of_munch st (LB ++ LBL) SP lo);
                                 [exact HP| exact MU1| exact WM1| constructor; [right; cbn [fst snd]; split; dlia| constructor]| exact ATL| dlia]
                               | dlia| | intros a Xa; exact Xa].
          intros b Hb. apply in_app_or in Hb. destruct Hb as [Hb|Hb]; apply in_or_app; [left; exact Hb| right].
          eapply A_closeL.lb_remove_subC. exact Hb. }
        eapply rpres_trans.
        { eapply rpres_weaken; [exact RP2| dlia| intros b Hb; exact Hb| intros a []]. }
         
        eapply (PSpPres.rpres_of_munch pst2 (LB ++ lb_remove pW LBL) SP lo); [exact HP2| exact MU3| exact WM3| | exact ATL| dlia].
        apply Forall_cons; [left; cbn [fst snd]; intros a Ha; right; apply XS; dlia|].
        apply Forall_cons; [right; cbn [fst snd]; split; dlia|].
        repeat (apply Forall_cons; [left; cbn [fst snd]; intros a Ha; first [right; apply XS; solve [clear - Ha; lia]| left; apply XP; solve [clear - Ha; lia]| right; apply XS; dlia| left; apply XP; dlia]|]).
        apply Forall_nil. }
      split; [reflexivity|].
      split; [rewrite WB; ir2p; reflexivity|].
      split; [unfold inf_blks; rewrite WB; ir2p; cbn [oblk app]; apply perm_swap|].
       
      split; [| apply cur_keep_agree; intros x Hx; transitivity (m2 (wa x));
                [apply AG3; [first [solve [clear - Hx PV0 PVH; lia] | dlia1 Hx]
                            | unfold ZiReset2Mem.ir2_set_W, ir_body_W; cbn [outside];
                              first [solve [clear - Hx PVS PVT ATL LOSP FSR; lia] | dlia2 Hx PVS]]
                | apply AGm2; left; first [solve [clear - Hx; lia] | dlia1 Hx]]].    
      exists (ir2_post (ir2_free_st s') wr w), 0, 0. split; [split; [apply ir2_seq_f; [exact SQ| exact WD']| reflexivity]|].
      split; [| reflexivity]. cbn [d_blocks sd_alloc_n sd_blocks app].
      ir2_kcells NEW.
      assert (ZS2 : ZRepP.zsrep_h hk m2 pv S z) by (exact ((@zsrep_agreeH hk) m m2 pv S z ZS (fun x Hx => AGm2 x (or_introl Hx)))).
      assert (SC2 : IS6P.is6_scalars m2 S (ISLayout.ISP pv W) (iset_head s' h)).
      { unfold IS6P.is6_scalars in *.
        eapply ZRepLawsP.fields_agree_in; [exact SC| exact IS6P.is6_layout_within| | |];
          [intros x Hx; apply AGm2; right; unfold IS6P.is6_SIZE in Hx; cbn in Hx; dlia| dlia| unfold IS6P.is6_SIZE; cbn; dlia]. }
      unfold ZiRepP.srep_inf_at_h, srep_inf_at_hz. repeat match goal with |- _ /\ _ => split end.
      - change (zrk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zi.ZiReset2Rep.ir2_set (ir2_free_st ist) wr w) z) with (zrk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zi.ZiReset2Rep.ir2_set ist wr w) z).
        eapply ((@zsrep_updH hk) m2 m' pv S z _ ((S + 88, S + 96) :: (SP - fs, SP) :: ZiReset2Mem.ir2_set_W pv S));
          [exact ZS2| exact AG3| intros x Hx; unfold ZiReset2Mem.ir2_set_W, ir_body_W; cbn [outside];
                                  first [solve [clear - Hx PVS PVT ATL LOSP FSR; lia] | dlia2 Hx PVS]    
          | rewrite ZTI'; exact Q16| rewrite ZTO'; exact Q40| exists 0; split; [rewrite ZMS'; reflexivity| exact Q48]
          | rewrite ZDT'; exact Q88
          | rewrite ZAD'; destruct (wr =? 0); exact Q96| first [solve [clear - ZTI'; lia] | dlia]| first [solve [clear - ZTO'; lia] | dlia]
          | rewrite ZAD'; destruct (wr =? 0); [exact RAD0| change (Z.land wr 1) with (Z.land wr (Z.ones 1));
              rewrite (Z.land_ones wr 1) by (first [solve [clear - WRR; lia] | dlia]); pose proof (Z.mod_pos_bound wr (2^1) ltac:(first [solve [clear - WRR; lia] | dlia])) as ZMB_;
              change (2^1) with 2 in ZMB_ |- *; first [solve [clear - ZMB_; lia] | dlia]]
          | rewrite ZDT'; dlia].
      - ir2p. unfold ZRepP.gzh_addr. reflexivity.
      - pose proof (CellBridge.rw_cells_C4_cell psegsS _ _ _ N8) as K8. pose proof (CellBridge.rw_cells_C4_cell psegsS _ _ _ N12) as K12.
        pose proof (CellBridge.rw_cells_C4_cell psegsS _ _ _ N16) as K16. pose proof (CellBridge.rw_cells_C4_cell psegsS _ _ _ P20) as K20.
        pose proof (CellBridge.rw_cells_C4_cell psegsS _ _ _ N24) as K24. pose proof (CellBridge.rw_cells_C4_cell psegsS _ _ _ N28) as K28.
        pose proof (CellBridge.rw_cells_C4_cell psegsS _ _ _ N32) as K32.
        pose proof (CellBridge.rw_cells_C8_cell psegsS _ _ _ N48) as K48. pose proof (CellBridge.rw_cells_C8_cell psegsS _ _ _ N56) as K56.
        pose proof (CellBridge.rw_cells_C4_cell psegsS _ _ _ P64) as K64. pose proof (CellBridge.rw_cells_C4_cell psegsS _ _ _ P68) as K68.
        pose proof (CellBridge.rw_cells_C4_cell psegsS _ _ _ N72) as K72. pose proof (CellBridge.rw_cells_C4_cell psegsS _ _ _ N76) as K76.
        pose proof (CellBridge.rw_cells_C4_cell psegsS _ _ _ N80) as K80.
        pose proof (CellBridge.rw_cells_C8_cell psegsS _ _ _ C72') as K88.
        pose proof (CellBridge.rw_cells_C8_cell psegsS _ _ _ N96) as K96. pose proof (CellBridge.rw_cells_C4_cell psegsS _ _ _ N104) as K104.
        pose proof (CellBridge.rw_cells_C8_cell psegsS _ _ _ N120) as K120. pose proof (CellBridge.rw_cells_C8_cell psegsS _ _ _ N128) as K128.
        pose proof (CellBridge.rw_cells_C8_cell psegsS _ _ _ N160) as K160.
        pose proof (CellBridge.rw_cells_C4_cell psegsS _ _ _ N7160) as K7160. pose proof (CellBridge.rw_cells_C4_cell psegsS _ _ _ N7164) as K7164.
        rewrite !unsigned_lit in K8, K12, K16, K20, K24, K28, K32, K48, K56, K64, K68, K72, K76, K80, K88, K96, K104, K120, K128,
          K160, K7160, K7164 by (first [solve [clear - S0 SH; lia]| dlia| (vm_compute; split; first [discriminate| reflexivity])]).
        eapply (is6_set_ir2_fP m2 m' S pv W s' h wr w (SP - fs) SP);
          [exact SC2| first [solve [clear - S0; lia] | dlia]| unfold IS_SIZE, ISLayout.isl_SIZE; first [solve [clear - SH; lia] | dlia]| first [solve [clear - SAT ATL LOSP FSR; lia] | dlia]| exact PVS| exact AG3
          | exact K8| exact K12| exact K16| exact K20
          | eapply cell_eqm32P; [exact K24| reflexivity]| eapply cell_eqm32P; [exact K28| reflexivity]| exact K32
          | exact K48| exact K56| exact K64| exact K68| exact K72| exact K76| exact K80| exact K88| exact K96| exact K104
          | unfold ISLayout.codeptr_addr; replace (S + 1384 + 4 * 0) with (S + 1384) by (first [solve [clear - S0; lia] | dlia]); exact K120
          | unfold ISLayout.codeptr_addr; replace (S + 1384 + 4 * 0) with (S + 1384) by (first [solve [clear - S0; lia] | dlia]); exact K128
          | replace (S + 1384 + 4 * 0) with (S + 1384) by (first [solve [clear - S0; lia] | dlia]); exact K160
          | eapply cell_eqm32P; [exact K7160| reflexivity]| eapply cell_eqm32P; [exact K7164| reflexivity]].
      - exact (is6_arrays_agreeP m m' S s' ARR
                 (fun x Hx => eq_trans (AG3 x ltac:(first [solve [clear - Hx S0 SH; lia] | dlia])
                    ltac:(unfold ZiReset2Mem.ir2_set_W, ir_body_W; cbn [outside]; first [solve [clear - Hx PVS SAT PVT ATL LOSP FSR; lia] | dlia]))
                    (AGm2 x ltac:(first [solve [clear - Hx; lia] | dlia])))
                 ltac:(first [solve [clear - S0; lia] | dlia]) ltac:(first [solve [clear - SH; lia] | dlia])).    
      - intros H. exfalso. apply H. reflexivity.
      - apply ir2_rangesP; [apply ir2_ranges_fP; exact RG| dlia| dlia].
      - unfold isk_blocks_hz. split; [| reflexivity].    
        exists blkS. ir2p. rewrite ESB, <- LRW, (bmap_rem bw (d_blocks d) LBL (is_self_blk ist) NDB NSB LBR), <- ESB.
        unfold IS_SIZE, ISLayout.isl_SIZE. split; [exact LBS| dlia].
      - split; [eapply wr_at_transport; [exact WR2| exact WM3]|].
        split; [intros H; exfalso; apply H; reflexivity| eapply wr_at_transport; [exact WZ2| exact WM3]].
      - exact (ir2_apart_fP s' wr w pv S W APt).
      - exact (ir2_inv_fP s' wr w S W IV).
    Qed.

     
    Lemma ir2_case_free : forall wr w bw, ir2_wb wb = (false, wr, w) -> (w = 0 \/ 8 <= w <= 15) ->
      is_window_blk ist = Some bw -> ZiReset2U.ir2_mfree ist w = true -> ir2_goal.
    Proof.
      intros wr w bw OK WOK WB MF. unfold ir2_goal.
      pose proof F_core as (EM & EW & EWB & ESB & EWBI).
      pose proof F_S as (S0 & S8 & SAT & SIMG & SH).
      pose proof F_pv as (PV0 & PV8 & PVH & PVT & PIMG & PVS).
      pose proof F_ipre as IPRE. pose proof F_wdw as WDI.
      pose proof F_cells as (OLD & (v16 & O16) & (v20 & O20) & (v64 & O64) & C56 & C72 & COP).
      pose proof (ir2_wb_wrap wb wr w WBR OK WOK) as WRR.
      pose proof SAt as (ZS & GZ & SC & ARR & WN & RG & BLK & WRb & APt & IV).
      assert (WNZ : W <> 0).
      { intros W0. pose proof IV as (_ & _ & _ & WE & _). apply WE in W0. rewrite EWB, WB in W0. discriminate. }
      destruct (F_W WNZ) as (W0' & WB8 & WLEN & WAT & WPV & WSA & (bw' & blkW & EBW & LBW & EWa & BW2)).
      rewrite EWB, WB in EBW. injection EBW as <-.
      assert (FRE : ir2_frees W w (is_wbits s')).
      { split; [exact WNZ|].
        rewrite EWBI. exact (ZiReset2U.ir2_mfree_free ist w MF). }
      assert (WD' : InflateIeq.WDW (ir2_post (ir2_free_st ist) wr w)) by (apply ir2_wdw_f; dlia).
      assert (WBR' : 0 <= is_wbits s' < 2^31) by dlia.
      open_pre.
      pose proof (@ATOP_lo rc) as AL. unfold ZI_STACK_P in LOSP.
      pose proof BLK as ((blkS & LBS & ES & ENS) & _).
      destruct (HookUProof.bmap_facts _ _ _ _ LBR LBW) as [LKW INW].
      destruct (HookUProof.bmap_facts _ _ _ _ LBR LBS) as [LKS INS].
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkW HP (in_or_app _ _ _ (or_intror INW))) as (RW1 & RW2 & RW3 & RW4 & RW5).
      destruct blkW as [[pW AW] nW]. cbn [blk_id blk_size blk_addr fst snd] in LKW, EWa, BW2, RW1, RW2, RW3, RW4, RW5.
      
       
      unfold zliftD. apply implM_getD'. cbv beta.
      rewrite (ZiReset2U.ir2_run_free req G0 ist z wb wr w bw _ F_chk OK WOK WB MF).
      pose proof (ir2_reset_model (ir2_free_st ist) z wr w F_chk) as RM. unfold ir2_free_st in RM. rewrite RM. clear RM.
      cbv beta iota. cbn [zg_log rev app replayD zg_tick].
      apply implM_prefix'.
       
      rewrite <- (Z_to_bv_bv_unsigned sp). set (SP := bv_unsigned sp) in *.
      unfold P_INFLATERESET2. change AddrPS.f_inflateReset2 with P_IR2.
      eapply (ir2_run_to_free_hk FR fc SP lo pv S ltac:(first [solve [clear - LOSP; lia] | dlia]) ltac:(first [solve [clear - SPAB AB; lia] | dlia])
                ltac:(first [solve [clear - PV0 PV8 PVH; lia] | dlia]) ltac:(first [solve [clear - S0 S8 SH; lia] | dlia])
                ltac:(first [solve [clear - PVT ATL; lia] | dlia]) ltac:(first [solve [clear - SAT ATL; lia] | dlia]) ltac:(first [solve [clear - ATL AL; lia] | dlia])
                ltac:(first [exact SIMG | dlia]) ltac:(first [exact PIMG | dlia]) ltac:(first [exact PVS | dlia])) with (W := W) (wbits := is_wbits s') (opq := 0);
        [exact IPRE| exact HZF2| exact WBR| exact OK| exact WOK| exact C56| exact C72| first [solve [clear - W0' WAT ATL LOSP SPAB AB; generalize (Z.pow_nonneg 2 (is_wbits s')); lia] | dlia]| exact WBR'| exact FRE| exact COP|].
      intros m1 j0 MU1 WM1 MI1 ST1 FR1.
      apply evt_done.
       
      apply implMD_bind_cps. apply implM_getD'. cbv beta. rewrite LKW. cbn beta iota.
      apply implMD_bind_cps.
      assert (USP : bv_unsigned (Z_to_bv 64 (SP + -48)) = SP - 48) by (rewrite unsigned_lit by (first [solve [clear - LOSP SPAB AB; lia] | dlia]); first [solve [clear - LOSP; lia] | dlia]).
      rewrite EWa.
      eapply implMD_liftP.
      { eapply ZFR with (st := st) (LB := LB ++ LBL) (p := pW) (A := AW) (n := nW) (lo := lo) (ab := ab) (errv := errv).
        - eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU1| exact WM1| constructor; [left; cbn [fst]; dlia| constructor]].
        - apply in_or_app. right. exact INW.
        - unfold RERRNO in *. eapply rw_cells_transport; [exact ERR| exact MU1| exact WM1| cbn [disjoint_from cells_size csize Nat.add]; dlia].
        - eapply rauxv_ok_frame; [exact AUX| exact MU1| exact WM1| unfold RAUXV_CELL; constructor; [cbn [fst snd]; dlia| constructor]].
        - exact MI1.
        - rewrite USP. replace (SP - 48) with (SP + -48) by (first [solve [clear - LOSP; lia] | dlia]). exact ST1.
        - exact ATL.
        - rewrite USP. unfold HookP.HOOK_STACK_P. dlia.
        - rewrite USP. dlia.
        - exact AB.
        - exact TP. }
      cbv beta. intros [] pst2 ms2
        (t0a & t1a & t2a & a0a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a & m2
         & E2 & HP2 & SO2 & MI2 & ST2 & ERR2 & AUX2 & RP2).
      subst ms2. rewrite USP in RP2, ST2.
      apply evt_done. apply implM_modify_seq. apply implMD_ret.
       
      pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as NDH. rewrite map_app in NDH.
      pose proof (HookUProof.nodup_app_split _ _ NDH) as [NDL DJL].
      assert (NIW : ~ In pW (map blk_id LB)).
      { intros H0. apply (DJL pW H0). apply in_map_iff. exists (pW, AW, nW). split; [reflexivity| exact INW]. }
      rewrite HookUProof.lb_remove_app, (HookUProof.lb_remove_notin' pW LB NIW) in HP2, RP2.
      assert (P2 : 0 < 2 ^ is_wbits s') by (apply Z.pow_pos_nonneg; dlia).
      assert (NSW : blk_id blkS <> pW).
      { intros E. assert (EB : blkS = (pW, AW, nW)) by (eapply nodup_map_same; [exact NDL| exact INS| exact INW| exact E]).
        subst blkS. cbn [blk_addr fst snd] in ES. first [solve [clear - EWa ES WSA P2; lia] | dlia]. }
      pose proof PVB as (bp & INP & BP1 & BP2).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkS HP (in_or_app _ _ _ (or_intror INS))) as (RS1 & RS2 & RS3 & RS4 & RS5).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ bp HP (in_or_app _ _ _ (or_introl INP))) as (RP1 & RP2' & RP3 & RP4 & RP5).
      unfold ZSTRM_SIZE' in *. unfold IS_SIZE, ISLayout.isl_SIZE in ENS.
      hidec RW5. hidec RS5. hidec RP5. hidec APt. hidec IV.    
      assert (TR2 : forall A cs, rw_cells psegsS m A cs ->
         (S <= A /\ A + Z.of_nat (cells_size cs) <= S + 7176) \/ (pv <= A /\ A + Z.of_nat (cells_size cs) <= pv + 112) ->
         rw_cells psegsS m2 A cs).
      { intros A cs C HR.
        assert (C1 : rw_cells psegsS m1 A cs)
          by (eapply rw_cells_transport; [exact C| exact MU1| exact WM1| cbn [disjoint_from];
                first [solve [clear - HR SAT PVT ATL LOSP; lia] | dlia1 HR]]).    
        eapply rpres_rw_cells; [exact RP2| exact C1| | intros a Ha []].
        destruct HR as [HR|HR]; right; right.
        - exists blkS. split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]| dlia].
        - exists bp. split; [apply in_or_app; left; exact INP| dlia]. }
      pose proof IPRE as (_ & _ & ZS0 & ZA0 & ZF0 & HC0 & ZAR & ZFR' & MR).
      eapply (ir2_run_from_free FR fc SP lo pv S ltac:(first [solve [clear - LOSP; lia] | dlia]) ltac:(first [solve [clear - SPAB AB; lia] | dlia])
                ltac:(first [solve [clear - PV0 PV8 PVH; lia] | dlia]) ltac:(first [solve [clear - S0 S8 SH; lia] | dlia])
                ltac:(first [solve [clear - PVT ATL; lia] | dlia]) ltac:(first [solve [clear - SAT ATL; lia] | dlia]) ltac:(first [solve [clear - ATL AL; lia] | dlia])
                ltac:(first [exact SIMG | dlia]) ltac:(first [exact PIMG | dlia]) ltac:(first [exact PVS | dlia]));
        [replace (SP + -48) with (SP - 48) by (first [solve [clear - LOSP; lia] | dlia]); exact ST2| exact MI2
        | unfold ir2_frame in FR1 |- *; eapply rpres_rw_cells; [exact RP2| exact FR1| left; first [solve [clear - LOSP; lia] | dlia]| intros a Ha []]
        | apply TR2; [exact ZS0| cbn; right; first [solve [clear - PV0; lia] | dlia]]| apply TR2; [exact ZA0| cbn; right; first [solve [clear - PV0; lia] | dlia]]| apply TR2; [exact ZF0| cbn; right; first [solve [clear - PV0; lia] | dlia]]
        | apply TR2; [exact HC0| cbn; left; first [solve [clear - S0; lia] | dlia]]| apply TR2; [exact C72| cbn; left; first [solve [clear - S0; lia] | dlia]]
        | exists v16; apply TR2; [exact O16| cbn; left; first [solve [clear - S0; lia] | dlia]]| exists v20; apply TR2; [exact O20| cbn; left; first [solve [clear - S0; lia] | dlia]]
        | exists v64; apply TR2; [exact O64| cbn; left; first [solve [clear - S0; lia] | dlia]]| eexists; apply TR2; [exact C56| cbn; left; first [solve [clear - S0; lia] | dlia]]
        | eapply ir_old_transport; [intros A cs C HR; apply TR2; [exact C| first [solve [clear - HR; lia] | dlia]]| exact OLD]
        | exact ZAR| exact ZFR'| exact MR| first [solve [clear - WOK WRR; lia] | dlia]| first [solve [clear - WOK WRR; lia] | dlia]|].
      intros m' z11 z12 z13 z14' z15 MU3 WM3 MI3 ST3 C72' P20 P64 P68 NEW.
      apply implM_modify_ret'. apply evt_done.
      subst SP. rewrite Z_to_bv_bv_unsigned. cbn [fst snd].
      eapply zi_hook_post_w_mono;
        [| eapply (post_free 48 wr w bw pW AW nW m1 m2 m' pst2);
           [first [solve [clear - WRR; lia] | dlia]| exact WRR| first [solve [clear - WOK; lia] | dlia]| exact WD'| exact WB| exact LBW| exact EWa| exact MU1| exact WM1| exact HP2| exact SO2
           | exact ERR2| exact AUX2| exact RP2| exact MU3| exact WM3| exact MI3| exact ST3| exact C72'
           | exact P20| exact P64| exact P68| exact NEW]].
      intros m3 L3 nb3 fr3 (A1 & A2 & A3 & A4 & _).
      split; [exact A1|]. split; [exact A2|]. split; [exact A3| exact (srepS_srep _ _ _ _ A4)].
    Qed.

     
    

     
    Variable a1 : word.
    Hypothesis CQ : InflateCarReq.CARq ist.
    Hypothesis CW : InflateCarReq.CARw ist.

    Definition irh_goal : Prop :=
      implM psegsS (zliftD raw_malloc raw_free req G0 (fun hk => InflateSync.inflateResetH_m hk ist z) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist_z, rcv) := res in let '(ist', z') := ist_z in
           zi_hook_post_w errv (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st'
             (fun m' L' nb fr => nb = []
                /\ fr = match is_window_blk ist, is_window_blk ist' with Some bw, None => [bw] | _, _ => [] end
                /\ Permutation (inf_blks ist) (fr ++ inf_blks ist')
                /\ srepS m' L' z' ist'
                /\ InflateCarReq.CARq ist'
                /\ cur_keep m')    
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATERESET) fc None m (seg_rom psegsS)).

     
    Lemma F_rq : is_reqwrap s' = is_reqwrap ist /\ is_reqbits s' = is_reqbits ist
                 /\ 0 <= is_reqwrap ist <= 7 /\ (is_reqbits ist = 0 \/ 8 <= is_reqbits ist <= 15).
    Proof.
      pose proof (ZiSeqR.rqp_inv _ _ RQ) as (E1 & E2).
      pose proof CQ as (QB & _ & Q15 & _). pose proof CW as (W8 & _).
      unfold InflateInvW.WBH in QB.
      split; [exact E1|]. split; [exact E2|]. split; dlia.
    Qed.

     
    Lemma F_rqcells : rw_cells psegsS m (S + 20) [C4 (Z_to_bv 64 (is_reqwrap ist))]
                      /\ rw_cells psegsS m (S + 64) [C4 (Z_to_bv 64 (is_reqbits ist))].
    Proof.
      pose proof SAt as (_ & _ & SC & _ & _ & _ & _ & WRb & _ & _).
      destruct WRb as (WS & _). unfold IS_SIZE, ISLayout.isl_SIZE in WS.
      pose proof F_S as (S0 & S8 & SAT & SIMG & SH).
      pose proof F_rq as (E1 & E2 & _).
      pose proof (is6_reqwrap_cellP _ _ _ _ SC) as C20. pose proof (is6_reqbits_cellP _ _ _ _ SC) as C64.
      cbn [is_reqwrap is_reqbits iset_head] in C20, C64. rewrite E1 in C20. rewrite E2 in C64.
      split; [eapply cell_rw_C4P; [exact C20| exact WS| dlia| dlia]| eapply cell_rw_C4P; [exact C64| exact WS| dlia| dlia]].
    Qed.

     
    Lemma F_carq_post : forall s0', InflateCarReq.CARq (ir2_post s0' (is_reqwrap ist) (is_reqbits ist)).
    Proof. intros s0'. exact CQ. Qed.

     
    Lemma irh_case_keep : (is_wbits ist = is_reqbits ist \/ is_window_blk ist = None) -> irh_goal.
    Proof.
      intros KEEP. unfold irh_goal.
      pose proof F_core as (EM & EW & EWB & ESB & EWBI).
      pose proof F_S as (S0 & S8 & SAT & SIMG & SH).
      pose proof F_pv as (PV0 & PV8 & PVH & PVT & PIMG & PVS).
      pose proof F_ipre as IPRE. pose proof F_wdw as WDI.
      pose proof F_cells as (OLD & O16 & _ & _ & C56 & C72 & _).
      pose proof F_rq as (ERW & ERB & WRR & WOK).
      pose proof F_rqcells as (C20 & C64).
      assert (KWm : forall b, is_window_blk ist = Some b -> is_wbits ist = is_reqbits ist).
      { intros b EB. destruct KEEP as [E|E]; [exact E| rewrite E in EB; discriminate EB]. }
      assert (KW : W <> 0 -> is_wbits s' = is_reqbits ist).
      { intros WNZ. destruct (F_W WNZ) as (_ & _ & _ & _ & _ & _ & (b & blk & EB & _)). rewrite EWBI. apply (KWm b).
        rewrite <- EWB. exact EB. }
      assert (NFm : ~ ir_frees W (is_reqbits ist) (is_wbits s')).
      { intros (NE & WNZ). exact (NE (KW WNZ)). }
      assert (WD' : InflateIeq.WDW (ir2_post ist (is_reqwrap ist) (is_reqbits ist))).
      { apply ir2_wdw; [exact WDI| dlia|].
        destruct (is_window_blk ist) as [b|] eqn:EB; [exact (KWm b eq_refl)| exact I]. }
      pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & IV).
      pose proof IV as (_ & _ & _ & _ & WP & _).
      assert (WRG : 0 <= W < 2^64).
      { destruct (Z.eq_dec W 0) as [W0|WNZ]; [dlia|]. destruct (F_W WNZ) as (W0 & _ & _ & WAT & _).
        pose proof (@ATOP_lo rc) as AL. open_pre. pose proof (proj1 (WP WNZ)). dlia. }
      assert (WBR' : 0 <= is_wbits s' < 2^31).
      { rewrite EWBI. destruct WDI as (WD1 & _). dlia. }
      open_pre.
      pose proof (@ATOP_lo rc) as AL. unfold ZI_STACK_P in LOSP.
       
      unfold zliftD. apply implM_getD'. cbv beta.
      rewrite (ZiReset2U.irh_run_keep req G0 ist z _ F_chk KEEP).
      rewrite (ir2_reset_model ist z (is_reqwrap ist) (is_reqbits ist) F_chk).
      cbv beta iota. cbn [zg_log rev replayD zg_tick].
      apply implM_prefix'.
       
      rewrite <- (Z_to_bv_bv_unsigned sp). set (SP := bv_unsigned sp) in *.
      unfold P_INFLATERESET. change AddrPS.f_inflateReset with P_IR.
      eapply (ir_run_keep FR fc SP lo pv S ltac:(first [solve [clear - LOSP; lia] | dlia]) ltac:(first [solve [clear - SPAB AB; lia] | dlia])
                ltac:(first [solve [clear - PV0 PV8 PVH; lia] | dlia]) ltac:(first [solve [clear - S0 S8 SH; lia] | dlia])
                ltac:(first [solve [clear - PVT ATL; lia] | dlia]) ltac:(first [solve [clear - SAT ATL; lia] | dlia]) ltac:(first [solve [clear - ATL AL; lia] | dlia])
                ltac:(first [exact SIMG | dlia]) ltac:(first [exact PIMG | dlia]) ltac:(first [exact PVS | dlia])) with (W := W) (rb := is_reqbits ist) (wbits := is_wbits s')
                (rqw := is_reqwrap ist);
        [exact IPRE| exact C20| exact C64| exact C56| exact C72| exact WRG| exact WBR'| dlia| dlia| exact NFm| exact O16
        | exact OLD|].
      intros m' z11 z12 z13 z14 z15 MU WM MI' ST' P68 NEW.
      apply implM_ret_then. apply implM_modify_ret'. apply evt_done.
      assert (P20 : rw_cells psegsS m' (S + 20) [C4 (Z_to_bv 64 (is_reqwrap ist))]).
      { eapply rw_cells_transport; [exact C20| exact MU| exact WM|].
        unfold ir_body_W. cbn [disjoint_from cells_size csize Nat.add]. first [solve [clear - PVS SAT ATL LOSP; lia] | dlia]. }
      assert (P64 : rw_cells psegsS m' (S + 64) [C4 (Z_to_bv 64 (is_reqbits ist))]).
      { eapply rw_cells_transport; [exact C64| exact MU| exact WM|].
        unfold ir_body_W. cbn [disjoint_from cells_size csize Nat.add]. first [solve [clear - PVS SAT ATL LOSP; lia] | dlia]. }
      assert (MU' : munch ((SP - 48, SP) :: ZiReset2Mem.ir2_set_W pv S) m m').
      { eapply munch_sub; [| exact MU]. intros x Hx. unfold ZiReset2Mem.ir2_set_W, ir_body_W in Hx |- *. cbn [outside] in Hx |- *. first [solve [clear - Hx; lia] | dlia]. }
      subst SP. rewrite Z_to_bv_bv_unsigned.
      eapply zi_hook_post_w_mono;
        [| apply (post_keep (is_reqwrap ist) (is_reqbits ist));
           [exact WRR| dlia| exact KW| exact WD'| exact MU'| exact WM| exact MI'| exact ST'| exact P20| exact P64| exact P68
           | exact NEW]].
      intros m1 L1 nb fr (A1 & A2 & A3 & A4 & A5).
      split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [apply F_carq_post| exact A5].
    Qed.

     
    Lemma irh_case_free : forall bw, is_wbits ist <> is_reqbits ist -> is_window_blk ist = Some bw -> irh_goal.
    Proof.
      intros bw NEB WB. unfold irh_goal.
      pose proof F_core as (EM & EW & EWB & ESB & EWBI).
      pose proof F_S as (S0 & S8 & SAT & SIMG & SH).
      pose proof F_pv as (PV0 & PV8 & PVH & PVT & PIMG & PVS).
      pose proof F_ipre as IPRE. pose proof F_wdw as WDI.
      pose proof F_cells as (OLD & (v16 & O16) & _ & _ & C56 & C72 & COP).
      pose proof F_rq as (ERW & ERB & WRR & WOK).
      pose proof F_rqcells as (C20 & C64).
      pose proof SAt as (ZS & GZ & SC & ARR & WN & RG & BLK & WRb & APt & IV).
      assert (WNZ : W <> 0).
      { intros W0. pose proof IV as (_ & _ & _ & WE & _). apply WE in W0. rewrite EWB, WB in W0. discriminate. }
      destruct (F_W WNZ) as (W0' & WB8 & WLEN & WAT & WPV & WSA & (bw' & blkW & EBW & LBW & EWa & BW2)).
      rewrite EWB, WB in EBW. injection EBW as <-.
      assert (FRE : ir_frees W (is_reqbits ist) (is_wbits s')).
      { split; [rewrite EWBI; exact NEB| exact WNZ]. }
      assert (WD' : InflateIeq.WDW (ir2_post (ir2_free_st ist) (is_reqwrap ist) (is_reqbits ist))) by (apply ir2_wdw_f; dlia).
      assert (WBR' : 0 <= is_wbits s' < 2^31) by dlia.
      open_pre.
      pose proof (@ATOP_lo rc) as AL. unfold ZI_STACK_P in LOSP.
      pose proof BLK as ((blkS & LBS & ES & ENS) & _).
      destruct (HookUProof.bmap_facts _ _ _ _ LBR LBW) as [LKW INW].
      destruct (HookUProof.bmap_facts _ _ _ _ LBR LBS) as [LKS INS].
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkW HP (in_or_app _ _ _ (or_intror INW))) as (RW1 & RW2 & RW3 & RW4 & RW5).
      destruct blkW as [[pW AW] nW]. cbn [blk_id blk_size blk_addr fst snd] in LKW, EWa, BW2, RW1, RW2, RW3, RW4, RW5.
      
       
      unfold zliftD. apply implM_getD'. cbv beta.
      rewrite (ZiReset2U.irh_run_free req G0 ist z bw _ F_chk NEB WB).
      pose proof (ir2_reset_model (ir2_free_st ist) z (is_reqwrap ist) (is_reqbits ist) F_chk) as RM.
      unfold ir2_free_st in RM. rewrite RM. clear RM.
      cbv beta iota. cbn [zg_log rev app replayD zg_tick].
      apply implM_prefix'.
       
      rewrite <- (Z_to_bv_bv_unsigned sp). set (SP := bv_unsigned sp) in *.
      unfold P_INFLATERESET. change AddrPS.f_inflateReset with P_IR.
      eapply (ir_run_to_free_hk FR fc SP lo pv S ltac:(first [solve [clear - LOSP; lia] | dlia]) ltac:(first [solve [clear - SPAB AB; lia] | dlia])
                ltac:(first [solve [clear - PV0 PV8 PVH; lia] | dlia]) ltac:(first [solve [clear - S0 S8 SH; lia] | dlia])
                ltac:(first [solve [clear - PVT ATL; lia] | dlia]) ltac:(first [solve [clear - SAT ATL; lia] | dlia]) ltac:(first [solve [clear - ATL AL; lia] | dlia])
                ltac:(first [exact SIMG | dlia]) ltac:(first [exact PIMG | dlia]) ltac:(first [exact PVS | dlia])) with (W := W) (rb := is_reqbits ist) (wbits := is_wbits s') (opq := 0);
        [exact IPRE| exact HZF2| exact C64| exact C56| exact C72| first [solve [clear - W0' WAT ATL LOSP SPAB AB; generalize (Z.pow_nonneg 2 (is_wbits s')); lia] | dlia]| exact WBR'| first [solve [clear - WOK; lia] | dlia]| exact FRE| exact COP|].
      intros m1 z13 MU1 WM1 MI1 ST1 FR1.
      apply evt_done.
       
      apply implMD_bind_cps. apply implM_getD'. cbv beta. rewrite LKW. cbn beta iota.
      apply implMD_bind_cps.
      assert (USP : bv_unsigned (Z_to_bv 64 (SP + -32)) = SP - 32) by (rewrite unsigned_lit by (first [solve [clear - LOSP SPAB AB; lia] | dlia]); first [solve [clear - LOSP; lia] | dlia]).
      rewrite EWa.
      eapply implMD_liftP.
      { eapply ZFR with (st := st) (LB := LB ++ LBL) (p := pW) (A := AW) (n := nW) (lo := lo) (ab := ab) (errv := errv).
        - eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU1| exact WM1| constructor; [left; cbn [fst]; dlia| constructor]].
        - apply in_or_app. right. exact INW.
        - unfold RERRNO in *. eapply rw_cells_transport; [exact ERR| exact MU1| exact WM1| cbn [disjoint_from cells_size csize Nat.add]; dlia].
        - eapply rauxv_ok_frame; [exact AUX| exact MU1| exact WM1| unfold RAUXV_CELL; constructor; [cbn [fst snd]; dlia| constructor]].
        - exact MI1.
        - rewrite USP. replace (SP - 32) with (SP + -32) by (first [solve [clear - LOSP; lia] | dlia]). exact ST1.
        - exact ATL.
        - rewrite USP. unfold HookP.HOOK_STACK_P. dlia.
        - rewrite USP. dlia.
        - exact AB.
        - exact TP. }
      cbv beta. intros [] pst2 ms2
        (t0a & t1a & t2a & a0a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a & m2
         & E2 & HP2 & SO2 & MI2 & ST2 & ERR2 & AUX2 & RP2).
      subst ms2. rewrite USP in RP2, ST2.
      apply evt_done. apply implM_modify_seq. apply implMD_ret.
       
      pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as NDH. rewrite map_app in NDH.
      pose proof (HookUProof.nodup_app_split _ _ NDH) as [NDL DJL].
      assert (NIW : ~ In pW (map blk_id LB)).
      { intros H0. apply (DJL pW H0). apply in_map_iff. exists (pW, AW, nW). split; [reflexivity| exact INW]. }
      rewrite HookUProof.lb_remove_app, (HookUProof.lb_remove_notin' pW LB NIW) in HP2, RP2.
      assert (P2 : 0 < 2 ^ is_wbits s') by (apply Z.pow_pos_nonneg; dlia).
      assert (NSW : blk_id blkS <> pW).
      { intros E. assert (EB : blkS = (pW, AW, nW)) by (eapply nodup_map_same; [exact NDL| exact INS| exact INW| exact E]).
        subst blkS. cbn [blk_addr fst snd] in ES. first [solve [clear - EWa ES WSA P2; lia] | dlia]. }
      pose proof PVB as (bp & INP & BP1 & BP2).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkS HP (in_or_app _ _ _ (or_intror INS))) as (RS1 & RS2 & RS3 & RS4 & RS5).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ bp HP (in_or_app _ _ _ (or_introl INP))) as (RP1 & RP2' & RP3 & RP4 & RP5).
      unfold ZSTRM_SIZE' in *. unfold IS_SIZE, ISLayout.isl_SIZE in ENS.
      hidec RW5. hidec RS5. hidec RP5. hidec APt. hidec IV.    
      assert (TR2 : forall A cs, rw_cells psegsS m A cs ->
         (S <= A /\ A + Z.of_nat (cells_size cs) <= S + 7176) \/ (pv <= A /\ A + Z.of_nat (cells_size cs) <= pv + 112) ->
         rw_cells psegsS m2 A cs).
      { intros A cs C HR.
        assert (C1 : rw_cells psegsS m1 A cs)
          by (eapply rw_cells_transport; [exact C| exact MU1| exact WM1| cbn [disjoint_from];
                first [solve [clear - HR SAT PVT ATL LOSP; lia] | dlia1 HR]]).    
        eapply rpres_rw_cells; [exact RP2| exact C1| | intros a Ha []].
        destruct HR as [HR|HR]; right; right.
        - exists blkS. split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]| dlia].
        - exists bp. split; [apply in_or_app; left; exact INP| dlia]. }
      pose proof IPRE as (_ & _ & ZS0 & ZA0 & ZF0 & HC0 & ZAR & ZFR' & MR).
      eapply (ir_run_from_free FR fc SP lo pv S ltac:(first [solve [clear - LOSP; lia] | dlia]) ltac:(first [solve [clear - SPAB AB; lia] | dlia])
                ltac:(first [solve [clear - PV0 PV8 PVH; lia] | dlia]) ltac:(first [solve [clear - S0 S8 SH; lia] | dlia])
                ltac:(first [solve [clear - PVT ATL; lia] | dlia]) ltac:(first [solve [clear - SAT ATL; lia] | dlia]) ltac:(first [solve [clear - ATL AL; lia] | dlia])
                ltac:(first [exact SIMG | dlia]) ltac:(first [exact PIMG | dlia]) ltac:(first [exact PVS | dlia])) with (rb := is_reqbits ist) (rqw := is_reqwrap ist);
        [replace (SP + -32) with (SP - 32) by (first [solve [clear - LOSP; lia] | dlia]); exact ST2| exact MI2
        | unfold ir_frame in FR1 |- *; eapply rpres_rw_cells; [exact RP2| exact FR1| left; first [solve [clear - LOSP; lia] | dlia]| intros a Ha []]
        | apply TR2; [exact ZS0| cbn; right; first [solve [clear - PV0; lia] | dlia]]| apply TR2; [exact ZA0| cbn; right; first [solve [clear - PV0; lia] | dlia]]| apply TR2; [exact ZF0| cbn; right; first [solve [clear - PV0; lia] | dlia]]
        | apply TR2; [exact HC0| cbn; left; first [solve [clear - S0; lia] | dlia]]
        | apply TR2; [exact C20| cbn; left; first [solve [clear - S0; lia] | dlia]]| apply TR2; [exact C64| cbn; left; first [solve [clear - S0; lia] | dlia]]
        | apply TR2; [exact C56| cbn; left; first [solve [clear - S0; lia] | dlia]]| apply TR2; [exact C72| cbn; left; first [solve [clear - S0; lia] | dlia]]
        | exists v16; apply TR2; [exact O16| cbn; left; first [solve [clear - S0; lia] | dlia]]
        | eapply ir_old_transport; [intros A cs C HR; apply TR2; [exact C| first [solve [clear - HR; lia] | dlia]]| exact OLD]
        | exact ZAR| exact ZFR'| exact MR| first [solve [clear - WOK WRR; lia] | dlia]| first [solve [clear - WOK WRR; lia] | dlia]|].
      intros m' z11 z12 z13' z14 z15 MU3 WM3 MI3 ST3 P68 C72' NEW.
      apply implM_modify_ret'. apply evt_done.
      assert (P20 : rw_cells psegsS m' (S + 20) [C4 (Z_to_bv 64 (is_reqwrap ist))]).
      { eapply rw_cells_transport; [apply TR2; [exact C20| cbn; left; first [solve [clear - S0; lia] | dlia]]| exact MU3| exact WM3|].
        unfold ir_body_W. cbn [disjoint_from cells_size csize Nat.add]. first [solve [clear - PVS SAT ATL LOSP; lia] | dlia]. }
      assert (P64 : rw_cells psegsS m' (S + 64) [C4 (Z_to_bv 64 (is_reqbits ist))]).
      { eapply rw_cells_transport; [apply TR2; [exact C64| cbn; left; first [solve [clear - S0; lia] | dlia]]| exact MU3| exact WM3|].
        unfold ir_body_W. cbn [disjoint_from cells_size csize Nat.add]. first [solve [clear - PVS SAT ATL LOSP; lia] | dlia]. }
      assert (MU3' : munch ((S + 88, S + 96) :: (SP - 32, SP) :: ZiReset2Mem.ir2_set_W pv S) m2 m').
      { eapply munch_sub; [| exact MU3]. intros x Hx. unfold ZiReset2Mem.ir2_set_W, ir_body_W in Hx |- *. cbn [outside] in Hx |- *. first [solve [clear - Hx; lia] | dlia]. }
      subst SP. rewrite Z_to_bv_bv_unsigned. cbn [fst snd].
      eapply zi_hook_post_w_mono;
        [| eapply (post_free 32 (is_reqwrap ist) (is_reqbits ist) bw pW AW nW m1 m2 m' pst2);
           [first [solve [clear - WRR; lia] | dlia]| exact WRR| first [solve [clear - WOK; lia] | dlia]| exact WD'| exact WB| exact LBW| exact EWa| exact MU1| exact WM1| exact HP2| exact SO2
           | exact ERR2| exact AUX2| exact RP2| exact MU3'| exact WM3| exact MI3| exact ST3| exact C72'
           | exact P20| exact P64| exact P68| exact NEW]].
      intros m3 L3 nb fr (A1 & A2 & A3 & A4 & A5).
      split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [apply F_carq_post| exact A5].
    Qed.
  End Case.

   
  Definition inflateReset2_stmtP10 : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv wb : Z) (errv : word) (z : zstrm) (ist : inflate_state),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      (ZiRepP.srep_inf_h hk) m (bmap (d_blocks d) LBL) HA pv z ist ->
      pv + ZSTRM_SIZE' <= ab ->
      (exists b, In b LB /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b) ->
      -2^31 <= wb < 2^31 ->
      implM psegsS (zliftD raw_malloc raw_free req G0 (fun hk => InflateApi2.inflateReset2_m hk ist z wb) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist_z, rcv) := res in let '(ist', z') := ist_z in
           zi_hook_post_w errv (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st'
             (fun m' L' nb fr => nb = []
                /\ fr = match is_window_blk ist, is_window_blk ist' with Some bw, None => [bw] | _, _ => [] end
                /\ Permutation (inf_blks ist) (fr ++ inf_blks ist')
                /\ (ZiRepP.srep_inf_h hk) m' L' HA pv z' ist')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 wb) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATERESET2) fc None m (seg_rom psegsS)).

   
  Theorem zi_reset2_P10 : inflateReset2_stmtP10.
  Proof.
    unfold inflateReset2_stmtP10.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb
      errv z ist PRE SREP PAB PVB WBR.
    apply zi_hook_pre_c_of in PRE.
    destruct SREP as (s' & (SQ & RQ) & S & W & h & SAt).
    destruct (ir2_wb wb) as [[bad wr] w] eqn:OK.
    destruct bad.
    { eapply ir2_case_bad; try eassumption. unfold ir2_ok. rewrite OK. intros (E & _). discriminate. }
    destruct (Z.eq_dec w 0) as [W0|WN0]; [| destruct (Z_le_gt_dec 8 w) as [W8|W8]; [destruct (Z_le_gt_dec w 15) as [W15|W15]|]].
    all: try (eapply ir2_case_bad; try eassumption; unfold ir2_ok; rewrite OK; intros (_ & [E|E]); dlia).
    all: assert (WOK : w = 0 \/ 8 <= w <= 15) by dlia.
    all: assert (WBx : is_window_blk ist = None \/ exists bw, is_window_blk ist = Some bw) by (destruct (is_window_blk ist); eauto).
    all: destruct WBx as [WB|(bw & WB)].
    all: try (eapply ir2_case_keep; try eassumption; rewrite WB; exact I).
    all: destruct (ZiReset2U.ir2_mfree ist w) eqn:MF.
    all: first [eapply ir2_case_free; eassumption | eapply ir2_case_keep; try eassumption; rewrite WB; exact MF].
  Qed.

  

  

  Definition inflateReset_stmtP_cur : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv : Z) (errv : word) (z : zstrm) (ist : inflate_state)
           (s' : inflate_state) (S W h : Z),
      zi_hook_pre_c d st LB LBL m errv ra sp tp fc lo ab ->
      InflateIeq.SEQ ist s' -> ZiSeqR.rqp s' = ZiSeqR.rqp ist ->
      (ZiRepP.srep_inf_at_h hk) m (bmap (d_blocks d) LBL) HA pv z s' S W h ->
      InflateCarReq.CARq ist -> InflateCarReq.CARw ist ->
      pv + ZSTRM_SIZE' <= ab ->
      (exists b, In b LB /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b) ->
      implM psegsS (zliftD raw_malloc raw_free req G0 (fun hk => InflateSync.inflateResetH_m hk ist z) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist_z, rcv) := res in let '(ist', z') := ist_z in
           zi_hook_post_w errv (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st'
             (fun m' L' nb fr => nb = []
                /\ fr = match is_window_blk ist, is_window_blk ist' with Some bw, None => [bw] | _, _ => [] end
                /\ Permutation (inf_blks ist) (fr ++ inf_blks ist')
                /\ (exists st3 W3 h3, ZiSeqR.SEQr ist' st3 /\ (ZiRepP.srep_inf_at_h hk) m' L' HA pv z' st3 S W3 h3
                                      /\ is_check st3 = is_check s')
                /\ InflateCarReq.CARq ist'
                /\ cur_keep m pv m')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATERESET) fc None m (seg_rom psegsS)).

  Theorem zi_resetH_cur : inflateReset_stmtP_cur.
  Proof.
    unfold inflateReset_stmtP_cur.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv
      errv z ist s' S W h PRE SQ RQ SAt CQ CW PAB PVB.
    destruct (Z.eq_dec (is_wbits ist) (is_reqbits ist)) as [EB|NEB].
    { eapply irh_case_keep; try eassumption. left. exact EB. }
    assert (WBx : is_window_blk ist = None \/ exists bw, is_window_blk ist = Some bw) by (destruct (is_window_blk ist); eauto).
    destruct WBx as [WB|(bw & WB)].
    - eapply irh_case_keep; try eassumption. right. exact WB.
    - eapply irh_case_free; eassumption.
  Qed.

   
   
  Definition inflateReset_stmtP_hk0 : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv : Z) (errv : word) (z : zstrm) (ist : inflate_state),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      (ZiRepP.srep_inf_h hk) m (bmap (d_blocks d) LBL) HA pv z ist ->
      InflateCarReq.CARq ist ->    
      InflateCarReq.CARw ist ->   

      pv + ZSTRM_SIZE' <= ab ->
      (exists b, In b LB /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b) ->
      implM psegsS (zliftD raw_malloc raw_free req G0 (fun hk => InflateSync.inflateResetH_m hk ist z) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist_z, rcv) := res in let '(ist', z') := ist_z in
           zi_hook_post_w errv (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st'
             (fun m' L' nb fr => nb = []
                /\ fr = match is_window_blk ist, is_window_blk ist' with Some bw, None => [bw] | _, _ => [] end
                /\ Permutation (inf_blks ist) (fr ++ inf_blks ist')
                /\ (ZiRepP.srep_inf_h hk) m' L' HA pv z' ist'
                /\ InflateCarReq.CARq ist')    
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 ZiStmtDP.P_INFLATERESET) fc None m (seg_rom psegsS)).

  Theorem zi_resetH : inflateReset_stmtP_hk0.
  Proof.
    unfold ZiStmt2DP.inflateReset_stmtP.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv
      errv z ist PRE SREP CQ CW PAB PVB.
    destruct SREP as (s' & (SQ & RQ) & S & W & h & SAt).
    eapply implM_mono;
      [exact (zi_resetH_cur d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 FR fc lo ab pv errv z ist s' S W h (zi_hook_pre_c_of _ _ _ _ _ _ _ _ _ _ _ _ PRE) SQ RQ SAt CQ CW PAB PVB)|].
    intros [[[ist' z'] rcv] d'] st' ms' H. cbv beta iota zeta in H |- *.
    eapply zi_hook_post_w_mono; [| exact H].
    intros m' L' nb fr (A1 & A2 & A3 & (st3 & W3 & h3 & SQR & SA & _) & A5 & _).
    split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
    split; [exists st3; split; [exact SQR|]; exists S, W3, h3; exact SA| exact A5].
  Qed.
   
  

   
  Lemma zi_hook_post_e_of_w : forall (ew : word) (X : Z -> Prop) (d : DS) (st : PState) (LB LBL : list block) (m : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo ab rcv : Z) (d' : DS) (st' : PState)
      (P : mem -> (N -> option block) -> list (N * (bptr * Z)) -> list N -> Prop) (ms' : machine_state),
    zi_hook_post_w ew X d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P ms' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st'))
      <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried ->
    ZiStmt2DPE.zi_hook_post_e X d st LB LBL m ew ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P ms'.
  Proof.
    intros ew X d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P ms' H T.
    unfold zi_hook_post_w in H. unfold ZiStmt2DPE.zi_hook_post_e.
    destruct H as (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3' & t4' & t5' & t6' & FR' & fc' & m'
                   & nb & NL & fr & LBL' & EMS & H).
    exists t0', t1', t2', a1, a2, a3, a4, a5, a6, a7, t3', t4', t5', t6', FR', fc', m', nb, NL, fr, LBL'.
    split; [exact EMS|]. split; [exact T|]. exact H.
  Qed.

  Definition inflateReset2_stmtP_e_h : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv wb : Z) (errv : word) (z : zstrm) (ist : inflate_state),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st))
        <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried ->
      (ZiRepP.srep_inf_h hk) m (bmap (d_blocks d) LBL) HA pv z ist ->
      pv + ZSTRM_SIZE' <= ab ->
      (exists b, In b LB /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b) ->    
      -2^31 <= wb < 2^31 ->
      implM psegsS (zliftD raw_malloc raw_free req G0 (fun hk => InflateApi2.inflateReset2_m hk ist z wb) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist_z, rcv) := res in let '(ist', z') := ist_z in
           ZiStmt2DPE.zi_hook_post_e (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m errv
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st'
             (fun m' L' nb fr => nb = []
                /\ fr = match is_window_blk ist, is_window_blk ist' with Some bw, None => [bw] | _, _ => [] end
                /\ Permutation (inf_blks ist) (fr ++ inf_blks ist')
                /\ (ZiRepP.srep_inf_h hk) m' L' HA pv z' ist')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 wb) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATERESET2) fc None m (seg_rom psegsS)).

  Definition inflateReset_stmtP_e_h : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv : Z) (errv : word) (z : zstrm) (ist : inflate_state),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st))
        <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried ->
      (ZiRepP.srep_inf_h hk) m (bmap (d_blocks d) LBL) HA pv z ist ->
      InflateCarReq.CARq ist ->    
      InflateCarReq.CARw ist ->   

      pv + ZSTRM_SIZE' <= ab ->
      (exists b, In b LB /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b) ->
      implM psegsS (zliftD raw_malloc raw_free req G0 (fun hk => InflateSync.inflateResetH_m hk ist z) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist_z, rcv) := res in let '(ist', z') := ist_z in
           ZiStmt2DPE.zi_hook_post_e (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m errv
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st'
             (fun m' L' nb fr => nb = []
                /\ fr = match is_window_blk ist, is_window_blk ist' with Some bw, None => [bw] | _, _ => [] end
                /\ Permutation (inf_blks ist) (fr ++ inf_blks ist')
                /\ (ZiRepP.srep_inf_h hk) m' L' HA pv z' ist'
                /\ InflateCarReq.CARq ist')    
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATERESET) fc None m (seg_rom psegsS)).

  Definition inflateReset_stmtP_cur_e_h : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv : Z) (errv : word) (z : zstrm) (ist : inflate_state)
           (s' : inflate_state) (S W h : Z),
      zi_hook_pre_c d st LB LBL m errv ra sp tp fc lo ab ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st))
        <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried ->
      InflateIeq.SEQ ist s' -> ZiSeqR.rqp s' = ZiSeqR.rqp ist ->
      (ZiRepP.srep_inf_at_h hk) m (bmap (d_blocks d) LBL) HA pv z s' S W h ->
      InflateCarReq.CARq ist -> InflateCarReq.CARw ist ->
      pv + ZSTRM_SIZE' <= ab ->
      (exists b, In b LB /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b) ->
      implM psegsS (zliftD raw_malloc raw_free req G0 (fun hk => InflateSync.inflateResetH_m hk ist z) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist_z, rcv) := res in let '(ist', z') := ist_z in
           ZiStmt2DPE.zi_hook_post_e (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m
             errv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st'
             (fun m' L' nb fr => nb = []
                /\ fr = match is_window_blk ist, is_window_blk ist' with Some bw, None => [bw] | _, _ => [] end
                /\ Permutation (inf_blks ist) (fr ++ inf_blks ist')
                /\ (exists st3 W3 h3, ZiSeqR.SEQr ist' st3 /\ (ZiRepP.srep_inf_at_h hk) m' L' HA pv z' st3 S W3 h3
                                      /\ is_check st3 = is_check s')
                /\ InflateCarReq.CARq ist'
                /\ cur_keep m pv m')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATERESET) fc None m (seg_rom psegsS)).

  Theorem zi_reset2_e_h : inflateReset2_stmtP_e_h.
  Proof.
    unfold inflateReset2_stmtP_e_h.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb
      errv z ist PRE CB SREP PAB PVB WBR.
    eapply implM_mono;
      [exact (BrkKeepD.c_brk_keep_zliftD raw_malloc raw_free BrkKeepMalloc.brk_keeps_raw_malloc BrkKeepMalloc.brk_keeps_raw_free
                _ _ _ _ _ _ _ _
                (zi_reset2_P10 d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                   FR fc lo ab pv wb errv z ist PRE SREP PAB PVB WBR) CB)|].
    intros [[[ist' z'] rcv] d'] st' ms' (H & T). cbv beta iota zeta in H |- *.
    exact (zi_hook_post_e_of_w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H T).
  Qed.

  Theorem zi_resetH_e_h : inflateReset_stmtP_e_h.
  Proof.
    unfold inflateReset_stmtP_e_h.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv
      errv z ist PRE CB SREP CQ CW PAB PVB.
    eapply implM_mono;
      [exact (BrkKeepD.c_brk_keep_zliftD raw_malloc raw_free BrkKeepMalloc.brk_keeps_raw_malloc BrkKeepMalloc.brk_keeps_raw_free
                _ _ _ _ _ _ _ _
                (zi_resetH d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                   FR fc lo ab pv errv z ist PRE SREP CQ CW PAB PVB) CB)|].
    intros [[[ist' z'] rcv] d'] st' ms' (H & T). cbv beta iota zeta in H |- *.
    exact (zi_hook_post_e_of_w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H T).
  Qed.

  Theorem zi_resetH_cur_e_h : inflateReset_stmtP_cur_e_h.
  Proof.
    unfold inflateReset_stmtP_cur_e_h.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv
      errv z ist s' S W h PRE CB SQ RQ SAt CQ CW PAB PVB.
    eapply implM_mono;
      [exact (BrkKeepD.c_brk_keep_zliftD raw_malloc raw_free BrkKeepMalloc.brk_keeps_raw_malloc BrkKeepMalloc.brk_keeps_raw_free
                _ _ _ _ _ _ _ _
                (zi_resetH_cur d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                   FR fc lo ab pv errv z ist s' S W h PRE SQ RQ SAt CQ CW PAB PVB) CB)|].
    intros [[[ist' z'] rcv] d'] st' ms' (H & T). cbv beta iota zeta in H |- *.
    exact (zi_hook_post_e_of_w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H T).
  Qed.

End ZiR2.

 


 
Section DischargeE.
  Context {rc : runConstT}.
  Hypothesis FREE : rfree_stmt.

   
  Lemma HZA_fa : 0 < ZRepP.hk_za ZRepP.HK_FA < 2^64.
  Proof. cbv [ZRepP.HK_FA ZRepP.hk_za]. lia. Qed.
  Lemma HZF_fa : 0 < ZRepP.hk_zf ZRepP.HK_FA < 2^64.
  Proof. cbv [ZRepP.HK_FA ZRepP.hk_zf]. lia. Qed.
  Lemma HHDR_fa : 0 <= ZRepP.hk_hdr ZRepP.HK_FA <= 32.
  Proof. cbv [ZRepP.HK_FA ZRepP.hk_hdr ZRepP.HOOK_HDR]. lia. Qed.
  Lemma HZF2_fa : ZRepP.hk_zf ZRepP.HK_FA mod 2 = 0.
  Proof. cbv [ZRepP.HK_FA ZRepP.hk_zf]. reflexivity. Qed.

  Ltac feed T := repeat first [ specialize (T HZA_fa) | specialize (T HZF_fa) | specialize (T HHDR_fa)
                              | specialize (T HZF2_fa) | specialize (T (HookRawPProof.zfree_hook_raw_ok FREE)) ].

  Theorem zi_reset2P_e_ok : ZiStmt2DPE.inflateReset2_stmtP_e ZiRepP.srep_inf.
  Proof. pose proof (@zi_reset2_e_h rc ZRepP.HK_FA req_fa) as T. feed T. exact T. Qed.

  Theorem zi_resetH_e_ok : ZiStmt2DPE.inflateReset_stmtP_e ZiRepP.srep_inf.
  Proof. pose proof (@zi_resetH_e_h rc ZRepP.HK_FA req_fa) as T. feed T. exact T. Qed.

  Definition inflateReset_stmtP_cur_e : Prop := @inflateReset_stmtP_cur_e_h rc ZRepP.HK_FA req_fa.

  Theorem zi_resetH_cur_e_ok : inflateReset_stmtP_cur_e.
  Proof. pose proof (@zi_resetH_cur_e_h rc ZRepP.HK_FA req_fa) as T. feed T. exact T. Qed.
End DischargeE.
