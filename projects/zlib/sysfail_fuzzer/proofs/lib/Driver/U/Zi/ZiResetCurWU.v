(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate ZiResetCurWU to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/AInstanceM.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq Prog.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateSync InflateInvW InflateCarReq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU HookU HookHdrU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep ZHooksD DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require IS6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZiStmtDU ZiStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmt2DUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import HookRawU ZiRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiCopyWalkULem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require HookRawUProof HookUProof ZiUpdU ZiEndWalkUProof ZiSetdictRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiResetU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require A_closeL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import H_reset2U H_ir2RunU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiReset2Rep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiReset2Mem ZiReset2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiSeqR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiResetHkKitU H_ir2RunHkU.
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

#[local] Definition hideU (P : Prop) : Prop := P.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation MDZ := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PState bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Lemma nodup_map_same : forall {A B} (f : A -> B) (l : list A) x y, List.NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
Proof.
  intros A B f l. induction l as [|a l IH]; intros x y ND Hx Hy E; [destruct Hx|].
  cbn in ND. inversion ND as [|? ? NI ND']; subst.
  destruct Hx as [<-|Hx]; destruct Hy as [<-|Hy]; [reflexivity| | |].
  - exfalso. apply NI. rewrite E. apply in_map. exact Hy.
  - exfalso. apply NI. rewrite <- E. apply in_map. exact Hx.
  - exact (IH x y ND' Hx Hy E).
Qed.

Section ZiR2W.
  Context {rc : runConstT}.

  Variable hk : ZRepU.hook_kind.
  Variable req : Z -> Z -> Z.
  Hypothesis HZA : 0 < ZRepU.hk_za hk < 2^64.
  Hypothesis HZF : 0 < ZRepU.hk_zf hk < 2^64.
  Hypothesis HHDR : 0 <= ZRepU.hk_hdr hk <= 32.
  Hypothesis HZF2 : ZRepU.hk_zf hk mod 2 = 0.

  Hypothesis ZFR : forall (st : PState) (LB : list block) (m : mem)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (FR : bvmap 5 word) (fc : bv 32) (lo ab : Z) (errv : word) (p : bptr) (A n : Z),
    RHEAP st LB m -> In (p, A, n) LB ->
    rw_cells psegsUS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsUS m ->
    stk psegsUS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + HookU.HOOK_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab ->
    ab <= 2^47 -> tp = Z_to_bv 64 RATP ->
    implM psegsUS (raw_free p) st
      (fun _ st' ms' => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
         ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7'
                     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                  FR (ret_pc ra) fc None m' (seg_rom psegsUS)
         /\ RHEAP st' (lb_remove p LB) m' /\ ps_so st' = ps_so st
         /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp) /\ rw_cells psegsUS m' RERRNO [C4 errv] /\ rauxv_ok m' ab
         /\ rpres (lb_remove p LB) (bv_unsigned sp) (fun _ => False) m m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 (A + ZRepU.hk_hdr hk)) a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 (ZRepU.hk_zf hk)) fc None m (seg_rom psegsUS)).

  Definition zi_hook_post_w (ew : word) (X : Z -> Prop) (d : DS) (st : PState) (LB LBL : list block) (m : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo ab rcv : Z) (d' : DS) (st' : PState)
      (P : mem -> (N -> option block) -> list (N * (bptr * Z)) -> list N -> Prop) (ms' : machine_state) : Prop :=
    exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
           (nb : list (N * (bptr * Z))) (NL : list block) (fr : list N) (LBL' : list block),
      ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               FR' (ret_pc ra) fc' None m' (seg_rom psegsUS)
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
      /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d'
      /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp) /\ rw_cells psegsUS m' RERRNO [C4 ew] /\ rauxv_ok m' ab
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

  Lemma zi_hook_post_e_of_w : forall (ew : word) (X : Z -> Prop) (d : DS) (st : PState) (LB LBL : list block) (m : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo ab rcv : Z) (d' : DS) (st' : PState)
      (P : mem -> (N -> option block) -> list (N * (bptr * Z)) -> list N -> Prop) (ms' : machine_state),
    zi_hook_post_w ew X d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P ms' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st'))
      <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried ->
    ZiStmt2DUE.zi_hook_post_e X d st LB LBL m ew ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P ms'.
  Proof.
    intros ew X d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P ms' H T.
    unfold zi_hook_post_w in H. unfold ZiStmt2DUE.zi_hook_post_e.
    destruct H as (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3' & t4' & t5' & t6' & FR' & fc' & m'
                   & nb & NL & fr & LBL' & EMS & H).
    exists t0', t1', t2', a1, a2, a3, a4, a5, a6, a7, t3', t4', t5', t6', FR', fc', m', nb, NL, fr, LBL'.
    split; [exact EMS|]. split; [exact T|]. exact H.
  Qed.

  Definition zi_hook_pre_cW (d : DS) (st : PState) (LB LBL : list block) (m : mem) (errv ra sp tp : word) (fc : bv 32)
      (lo ab : Z) : Prop :=
    RHEAP st (LB ++ LBL) m /\ lbl_rel (d_blocks d) LBL /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d
    /\ rw_cells psegsUS m RERRNO [C4 errv] /\ rauxv_ok m ab /\ mem_inv psegsUS m
    /\ stk psegsUS m lo (bv_unsigned sp) /\ ATOP <= lo /\ lo + (ZiStmtDU.ZI_STACK_U - 128) <= bv_unsigned sp /\ bv_unsigned sp <= ab
    /\ ab <= 2^47 /\ bv_unsigned sp mod 16 = 0 /\ tp = Z_to_bv 64 RATP /\ bv_unsigned ra mod 2 = 0 /\ frm0 fc
    /\ 0 <= d_sched32 d < 2^32 /\ 0 <= d_alloc_n d /\ d_alloc_n d < 2^31 /\ Forall (fun b => 0 <= b < 256) (d_cfg d)
    /\ ids_ok (d_blocks d) (d_alloc_n d).

  Definition cur_keep (m : mem) (pv : Z) (m' : mem) : Prop :=
    forall x, pv <= x < pv + 16 \/ pv + 24 <= x < pv + 40 \/ pv + 56 <= x < pv + 64 -> m' (wa x) = m (wa x).

  Section CaseW.
    Variables (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
              (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
              (FR : bvmap 5 word) (fc : bv 32) (lo ab pv wb : Z) (errv : word) (z : zstrm) (ist : inflate_state)
              (s' : inflate_state) (S W h : Z).
    Hypothesis PRE : zi_hook_pre_cW d st LB LBL m errv ra sp tp fc lo ab.
    Hypothesis SQ : InflateIeq.SEQ ist s'.
    Hypothesis RQ : ZiSeqR.rqp s' = ZiSeqR.rqp ist.
    Hypothesis SAt : (ZiRepU.srep_inf_at_h hk) m (bmap (d_blocks d) LBL) HA pv z s' S W h.
    Hypothesis PAB : pv + ZSTRM_SIZE' <= ab.
    Hypothesis WBR : -2^31 <= wb < 2^31.
    Hypothesis PVB : (exists b, (In b LB \/ (In b LBL /\ forall i, In i (inf_blks ist) -> bmap (d_blocks d) LBL i <> Some b)) /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b).
    Lemma pvb_inW : forall b, (In b LB \/ (In b LBL /\ forall i, In i (inf_blks ist) -> bmap (d_blocks d) LBL i <> Some b)) ->
      In b (LB ++ LBL).
    Proof. intros b [H|(H & _)]; apply in_or_app; [left|right]; exact H. Qed.
    Lemma win_in_infW : forall b, is_window_blk ist = Some b -> In b (inf_blks ist).
    Proof. intros b E. unfold inf_blks. rewrite E. cbn. right. left. reflexivity. Qed.

    Let LW := bmap (d_blocks d) LBL.

    Let cur_keep : mem -> Prop := cur_keep m pv.

    Lemma cur_keep_agreeW : forall (m' : mem),
      (forall x, pv <= x < pv + 16 \/ pv + 24 <= x < pv + 40 \/ pv + 56 <= x < pv + 64 -> m' (wa x) = m (wa x)) -> cur_keep m'.
    Proof. intros m' AG. exact AG. Qed.

    Lemma cur_keep_cursorsW : forall (m' : mem), cur_keep m' ->
      forall inp n no ao, ZiStmt2DU.zi_cursors m pv inp n no ao -> ZiStmt2DU.zi_cursors m' pv inp n no ao.
    Proof.
      intros m' AG inp n no ao (C0 & C8 & C24 & C32). unfold ZiStmt2DU.zi_cursors.
      split; [eapply ZdLawsU.rw_cells_agree; [exact C0|]; intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply AG; dlia|].
      split; [eapply ZdLawsU.rw_cells_agree; [exact C8|]; intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply AG; dlia|].
      split; [eapply ZdLawsU.rw_cells_agree; [exact C24|]; intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply AG; dlia|].
      eapply ZdLawsU.rw_cells_agree; [exact C32|]; intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply AG; dlia.
    Qed.

    Definition srepSW (m' : mem) (L' : N -> option block) (z' : zstrm) (ist' : inflate_state) : Prop :=
      exists st3 W3 h3, ZiSeqR.SEQr ist' st3 /\ (ZiRepU.srep_inf_at_h hk) m' L' HA pv z' st3 S W3 h3 /\ is_check st3 = is_check s'.

    Lemma srepS_srepW : forall m' L' z' ist', srepSW m' L' z' ist' -> (ZiRepU.srep_inf_h hk) m' L' HA pv z' ist'.
    Proof.
      intros m' L' z' ist' (st3 & W3 & h3 & SQR & SA & _). exists st3. split; [exact SQR|]. exists S, W3, h3. exact SA.
    Qed.

    Definition ir2_goalW : Prop :=
      implM psegsUS (zliftD raw_malloc raw_free req G0 (fun hk => InflateApi2.inflateReset2_m hk ist z wb) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist_z, rcv) := res in let '(ist', z') := ist_z in
           zi_hook_post_w errv (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st'
             (fun m' L' nb fr => nb = []
                /\ fr = match is_window_blk ist, is_window_blk ist' with Some bw, None => [bw] | _, _ => [] end
                /\ Permutation (inf_blks ist) (fr ++ inf_blks ist')
                /\ (ZiRepU.srep_inf_h hk) m' L' HA pv z' ist')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 wb) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 U_INFLATERESET2) fc None m (seg_rom psegsUS)).

    Lemma F_coreW : is_mode s' = is_mode ist /\ is_wrap s' = is_wrap ist /\ is_window_blk s' = is_window_blk ist
                   /\ is_self_blk s' = is_self_blk ist /\ is_wbits s' = is_wbits ist.
    Proof. destruct SQ as (E & _). unfold InflateIeq.icoreq in E. injection E. intros. repeat split; assumption. Qed.

    Lemma F_wdwW : InflateIeq.WDW ist.
    Proof. destruct SQ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & WD & _). exact WD. Qed.

    Ltac open_pre := pose proof PRE as (HP & LBR & AEF & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM
                                        & SCH & AN0 & AN1 & CFG & IDS).

    Lemma F_SW : 0 < S /\ S mod 8 = 0 /\ S + 7176 <= ATOP /\ (S + 7176 <= AddrUS.img_lo \/ AddrUS.img_hi <= S) /\ S + 7176 <= 2^47.
    Proof.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & IV).
      destruct BLK as ((blk & LB0 & ES & EN) & _).
      pose proof (bmap_In _ _ _ _ LB0) as IN.
      open_pre.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP (in_or_app _ _ _ (or_intror IN))) as (R1 & R2 & R3 & R4 & R5).
      destruct IV as (S8 & SLO & SHI & _).
      unfold IS_SIZE, ISLayout.isl_SIZE in *. repeat split; dlia.
    Qed.

    Lemma F_pvW : 0 < pv /\ pv mod 8 = 0 /\ pv + 256 <= 2^64 /\ pv + 112 <= ATOP
                 /\ (pv + 112 <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) /\ (pv + 112 <= S \/ S + 7176 <= pv).
    Proof.
      pose proof SAt as (ZS & _ & _ & _ & _ & _ & _ & _ & APt & _).
      pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
      destruct PVB as (b & INb & B1 & B2). open_pre.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP (pvb_inW _ INb)) as (R1 & R2 & R3 & R4 & R5).
      destruct APt as (AP1 & _). unfold IS_SIZE, ISLayout.isl_SIZE in AP1. unfold ZSTRM_SIZE' in B2.
      repeat split; dlia.
    Qed.

    Lemma F_WW : W <> 0 ->
      0 < W /\ 0 <= is_wbits s' <= 23 /\ arr_len (is_window s') = 2 ^ is_wbits s' /\ W + 2 ^ is_wbits s' <= ATOP
      /\ (pv + 112 <= W \/ W + 2 ^ is_wbits s' <= pv) /\ (S + 7176 <= W \/ W + 2 ^ is_wbits s' <= S)
      /\ (exists b blk, is_window_blk s' = Some b /\ LW b = Some blk /\ W = blk_addr blk + (ZRepU.hk_hdr hk)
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
      pose proof F_wdwW as (WD1 & _).
      pose proof F_coreW as (_ & _ & _ & _ & EWB).
      rewrite WLEN in *. unfold IS_SIZE, ISLayout.isl_SIZE in *.
      split; [dlia|]. split; [rewrite EWB; exact WD1|]. split; [reflexivity|]. split; [dlia|]. split; [dlia|]. split; [dlia|].
      exists b, blk. split; [reflexivity|]. split; [exact LBb|]. split; dlia.
    Qed.

    Lemma F_chkW : Inflate.inflateStateCheck ist = false.
    Proof.
      pose proof SAt as (_ & _ & _ & _ & _ & RG & _). pose proof F_coreW as (EM & _).
      unfold Inflate.inflateStateCheck. destruct RG as (MR & _). rewrite <- EM.
      apply orb_false_iff. split; apply Z.ltb_ge; dlia.
    Qed.

    Lemma F_ipreW : ir2_pre (bv_unsigned sp) lo pv S m (ZRepU.hk_za hk) (ZRepU.hk_zf hk) (is_mode s').
    Proof.
      pose proof SAt as (ZS & _ & SC & _ & _ & RG & _ & WRb & _ & _).
      pose proof ZS as (C56 & C64 & C72 & _).
      pose proof F_SW as (S0 & S8 & SAT & SIMG & SH).
      destruct WRb as (WS & _).
      pose proof (IS6.is6_strm _ _ _ _ SC) as CSTRM. pose proof (IS6.is6_mode _ _ _ _ SC) as CMODE.
      cbn [ISLayout.q_strm is_mode iset_head] in CSTRM, CMODE.
      unfold IS_SIZE, ISLayout.isl_SIZE in WS.
      unfold isk_ranges, HEAD, SYNC in RG. destruct RG as (MR & _).
      open_pre.
      unfold ir2_pre. split; [exact ST|]. split; [exact MI|].
      split; [exact C56|]. split; [exact C64|]. split; [exact C72|].
      split; [apply ZiEndWalkUProof.strm_mode_split; split;
              [eapply ZiUpdU.cell_rw_C8; [rewrite Z.add_0_r in CSTRM; exact CSTRM| exact WS| dlia| dlia]
              | eapply ZiUpdU.cell_rw_C4; [exact CMODE| exact WS| dlia| dlia]]|].
      dlia.
    Qed.

    Lemma post_badW : forall (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
      stk psegsUS m' lo (bv_unsigned sp) ->
      zi_hook_post_w errv (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab Z_STREAM_ERROR (sd_alloc_n d (d_alloc_n d)) st
        (fun m' L' nb fr => nb = []
           /\ fr = match is_window_blk ist, is_window_blk ist with Some bw, None => [bw] | _, _ => [] end
           /\ Permutation (inf_blks ist) (fr ++ inf_blks ist) /\ (ZiRepU.srep_inf_h hk) m' L' HA pv z ist)
        (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 Z_STREAM_ERROR) a1' a2' a3' a4' a5' a6' a7'
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
            FR (ret_pc ra) fc None m' (seg_rom psegsUS)).
    Proof.
      intros m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' MU WM MI' ST'.
      pose proof F_SW as (S0 & S8 & SAT & SIMG & SH).
      pose proof F_pvW as (PV0 & PV8 & PVH & PVT & PIMG & PVS).
      open_pre.
      pose proof (@ATOP_lo rc) as AL. unfold ZI_STACK_U in LOSP.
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
      split; [eapply (USpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo);
                [exact HP| exact MU| exact WM| constructor; [right; cbn [fst snd]; split; dlia| constructor]| exact ATL| dlia]|].
      split; [reflexivity|]. split; [destruct (is_window_blk ist); reflexivity|]. split; [apply Permutation_refl|].
      exists s'. split; [exact (conj SQ RQ)|]. exists S, W, h.
      cbn [d_blocks sd_alloc_n app].
      eapply (@srep_inf_at_agreeH hk); [exact SAt| | |].
      - intros x Hx. apply AGx; dlia.
      - intros x Hx. apply AGx; unfold IS_SIZE, ISLayout.isl_SIZE in Hx; dlia.
      - intros WNZ x Hx. destruct (F_WW WNZ) as (W0 & _ & WLEN & WAT & _). rewrite WLEN in Hx. apply AGx; dlia.
    Qed.

    Lemma ir2_case_badW : ~ ir2_ok wb -> ir2_goalW.
    Proof.
      intros NOK. unfold ir2_goalW.
      pose proof F_SW as (S0 & S8 & SAT & SIMG & SH).
      pose proof F_pvW as (PV0 & PV8 & PVH & PVT & PIMG & PVS).
      pose proof F_ipreW as IPRE.
      open_pre.
      pose proof (@ATOP_lo rc) as AL. unfold ZI_STACK_U in LOSP.
      unfold zliftD. apply implM_getD'. cbv beta.
      rewrite (ZiReset2U.ir2_run_bad req G0 ist z wb _ F_chkW NOK).
      cbv beta iota. cbn [zg_log rev replayD zg_tick].
      apply implM_prefix'.
      rewrite <- (Z_to_bv_bv_unsigned sp). set (SP := bv_unsigned sp) in *.
      unfold U_INFLATERESET2. change AddrUS.f_inflateReset2 with U_IR2.
      eapply (ir2_run_bad FR fc SP lo pv S ltac:(first [solve [clear - LOSP; lia] | dlia]) ltac:(first [solve [clear - SPAB AB; lia] | dlia])
                ltac:(first [solve [clear - PV0 PV8 PVH; lia] | dlia]) ltac:(first [solve [clear - S0 S8 SH; lia] | dlia])
                ltac:(first [solve [clear - PVT ATL; lia] | dlia]) ltac:(first [solve [clear - SAT ATL; lia] | dlia]) ltac:(first [solve [clear - ATL AL; lia] | dlia])
                ltac:(first [exact SIMG | dlia]) ltac:(first [exact PIMG | dlia]) ltac:(first [exact PVS | dlia])); [exact IPRE| exact WBR| exact NOK|].
      intros m' z11 z12 z13 z14 MU WM MI' ST'.
      apply implM_ret_then. apply implM_modify_ret'. apply evt_done.
      subst SP. rewrite Z_to_bv_bv_unsigned.
      apply post_badW; [exact MU| exact WM| exact MI'| exact ST'].
    Qed.

    Lemma F_cellsW : ir_old pv S m (Z_to_bv 64 (zs_adler z))
      /\ (exists v, rw_cells psegsUS m (S + 16) [C4 v]) /\ (exists v, rw_cells psegsUS m (S + 20) [C4 v])
      /\ (exists v, rw_cells psegsUS m (S + 64) [C4 v])
      /\ rw_cells psegsUS m (S + 68) [C4 (Z_to_bv 64 (is_wbits s'))] /\ rw_cells psegsUS m (S + 88) [C8 (Z_to_bv 64 W)]
      /\ rw_cells psegsUS m (pv + 80) [C8 (Z_to_bv 64 0)].
    Proof.
      pose proof SAt as (ZS & _ & SC & _ & _ & _ & _ & WRb & _ & _).
      pose proof F_SW as (S0 & S8 & SAT & SIMG & SH).
      destruct WRb as (WS & _). unfold IS_SIZE, ISLayout.isl_SIZE in WS.
      pose proof ZS as (_ & _ & _ & COP & ZTI & ZTO & ZDT & ZAD & (ma & EMA & ZMS) & _).
      assert (C4of : forall A v, MemRel.cell psegsUS m A 4 v -> S <= A -> A + 4 <= S + 7176 -> exists x, rw_cells psegsUS m A [C4 x])
        by (intros A v C A1 A2; eexists; eapply ZiUpdU.cell_rw_C4; [exact C| exact WS| dlia| dlia]).
      assert (C8of : forall A v, MemRel.cell psegsUS m A 8 v -> S <= A -> A + 8 <= S + 7176 -> exists x, rw_cells psegsUS m A [C8 x])
        by (intros A v C A1 A2; eexists; eapply ZiUpdU.cell_rw_C8; [exact C| exact WS| dlia| dlia]).
      assert (C44of : forall A A' v1 v2, MemRel.cell psegsUS m A 4 v1 -> MemRel.cell psegsUS m A' 4 v2 -> A' = A + 4 ->
                        S <= A -> A + 8 <= S + 7176 -> exists x, rw_cells psegsUS m A [C8 x]).
      { intros A A' v1 v2 C1 C2 EA A1 A2. subst A'. eexists. apply ZiResetU.rw_cells_join44.
        apply (proj2 (ZiCopyWalkULem.rw_cells_cons2 _ _ _ _ _)). split; [eapply ZiUpdU.cell_rw_C4; [exact C1| exact WS| dlia| dlia]|].
        cbn [csize]. replace (A + Z.of_nat 4) with (A + 4) by dlia. eapply ZiUpdU.cell_rw_C4; [exact C2| exact WS| dlia| dlia]. }
      pose proof (IS6.is6_wbits _ _ _ _ SC) as CWB. pose proof (IS6.is6_window _ _ _ _ SC) as CWN.
      cbn [is_wbits iset_head ISLayout.q_window] in CWB, CWN.
      split.
      { unfold ir_old.
        split; [eapply C44of; [exact (IS6.is6_mode _ _ _ _ SC)| exact (IS6.is6_last _ _ _ _ SC)| dlia| dlia| dlia]|].
        split; [eapply C44of; [exact (IS6.is6_havedict _ _ _ _ SC)| exact (IS6.is6_flags _ _ _ _ SC)| dlia| dlia| dlia]|].
        split; [eapply C4of; [exact (ZiResetU.is6_dmax _ _ _ _ SC)| dlia| dlia]|].
        split; [eapply C8of; [exact (IS6.is6_total _ _ _ _ SC)| dlia| dlia]|].
        split; [eapply C8of; [exact (IS6.is6_head _ _ _ _ SC)| dlia| dlia]|].
        split; [eapply C44of; [exact (IS6.is6_wsize _ _ _ _ SC)| exact (IS6.is6_whave _ _ _ _ SC)| dlia| dlia| dlia]|].
        split; [eapply C4of; [exact (IS6.is6_wnext _ _ _ _ SC)| dlia| dlia]|].
        split; [eapply C8of; [exact (IS6.is6_hold _ _ _ _ SC)| dlia| dlia]|].
        split; [eapply C4of; [exact (IS6.is6_bits _ _ _ _ SC)| dlia| dlia]|].
        split; [eapply C8of; [exact (IS6.is6_lencode _ _ _ _ SC)| dlia| dlia]|].
        split; [eapply C8of; [exact (IS6.is6_distcode _ _ _ _ SC)| dlia| dlia]|].
        split; [eapply C8of; [exact (IS6.is6_next _ _ _ _ SC)| dlia| dlia]|].
        split; [eapply C44of; [exact (IS6.is6_sane _ _ _ _ SC)| exact (IS6.is6_back _ _ _ _ SC)| dlia| dlia| dlia]|].
        split; [eexists; exact ZTI|]. split; [eexists; exact ZTO|]. split; [eexists; exact ZMS|].
        split; [eexists; exact ZDT| exact ZAD]. }
      split; [eapply C4of; [exact (IS6.is6_wrap _ _ _ _ SC)| dlia| dlia]|].
      split; [eapply C4of; [exact (ZiUpdU.is6_reqwrap_cell _ _ _ _ SC)| dlia| dlia]|].
      split; [eapply C4of; [exact (ZiReset2Mem.is6_reqbits_cell _ _ _ _ SC)| dlia| dlia]|].
      split; [eapply ZiUpdU.cell_rw_C4; [exact CWB| exact WS| dlia| dlia]|].
      split; [eapply ZiUpdU.cell_rw_C8; [exact CWN| exact WS| dlia| dlia]|].
      exact COP.
    Qed.

    Local Ltac hidec H := let T := type of H in change (hideU T) in H.

    Lemma F_zrkW : forall wr w, let z' := zrk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_set ist wr w) z in
      zs_total_in z' = 0 /\ zs_total_out z' = 0 /\ zs_msg z' = MSG_NULL /\ zs_data_type z' = 0
      /\ zs_adler z' = (if wr =? 0 then zs_adler z else Z.land wr 1).
    Proof.
      intros wr w z'. subst z'. unfold zrk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_set. cbn [is_wrap iset_wbits iset_wrap iset_reqwrap iset_reqbits].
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
      apply ZiResetU.rw_cells_split8 in N8, N24, N72, N7160;
      apply (proj1 (ZiCopyWalkULem.rw_cells_cons2 _ _ _ _ _)) in N8; destruct N8 as (N8 & N12); cbn [csize] in N12;
      apply (proj1 (ZiCopyWalkULem.rw_cells_cons2 _ _ _ _ _)) in N24; destruct N24 as (N24 & N28); cbn [csize] in N28;
      apply (proj1 (ZiCopyWalkULem.rw_cells_cons2 _ _ _ _ _)) in N72; destruct N72 as (N72 & N76); cbn [csize] in N76;
      apply (proj1 (ZiCopyWalkULem.rw_cells_cons2 _ _ _ _ _)) in N7160; destruct N7160 as (N7160 & N7164); cbn [csize] in N7164;
      replace (S + 8 + Z.of_nat 4) with (S + 12) in N12 by dlia; replace (S + 24 + Z.of_nat 4) with (S + 28) in N28 by dlia;
      replace (S + 72 + Z.of_nat 4) with (S + 76) in N76 by dlia; replace (S + 7160 + Z.of_nat 4) with (S + 7164) in N7164 by dlia.

    Lemma post_keepW : forall (wr w : Z) (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      0 <= wr <= 7 -> 0 <= w <= 15 -> (W <> 0 -> is_wbits s' = w) -> InflateIeq.WDW (ir2_post ist wr w) ->
      munch ((bv_unsigned sp - 48, bv_unsigned sp) :: ZiReset2Mem.ir2_set_W pv S) m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
      stk psegsUS m' lo (bv_unsigned sp) ->
      rw_cells psegsUS m' (S + 20) [C4 (Z_to_bv 64 wr)] -> rw_cells psegsUS m' (S + 64) [C4 (Z_to_bv 64 w)] ->
      rw_cells psegsUS m' (S + 68) [C4 (Z_to_bv 64 w)] -> ir_new pv S m' wr (Z_to_bv 64 (zs_adler z)) ->
      zi_hook_post_w errv (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab Z_OK (sd_alloc_n d (d_alloc_n d)) st
        (fun m' L' nb fr => nb = []
           /\ fr = match is_window_blk ist, is_window_blk (ir2_post ist wr w) with Some bw, None => [bw] | _, _ => [] end
           /\ Permutation (inf_blks ist) (fr ++ inf_blks (ir2_post ist wr w))
           /\ srepSW m' L' (zrk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_set ist wr w) z) (ir2_post ist wr w)
           /\ cur_keep m')
        (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 Z_OK) a1' a2' a3' a4' a5' a6' a7'
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
            FR (ret_pc ra) fc None m' (seg_rom psegsUS)).
    Proof.
      intros wr w m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' WRR WR KW WD' MU WM MI' ST' P20 P64 P68 NEW.
      pose proof F_coreW as (EM & EW & EWB & ESB & EWBI).
      pose proof F_SW as (S0 & S8 & SAT & SIMG & SH).
      pose proof F_pvW as (PV0 & PV8 & PVH & PVT & PIMG & PVS).
      pose proof (F_zrkW wr w) as (ZTI' & ZTO' & ZMS' & ZDT' & ZAD'). cbv zeta in ZTI', ZTO', ZMS', ZDT', ZAD'.
      pose proof SAt as (ZS & GZ & SC & ARR & WN & RG & BLK & WRb & APt & IV).
      pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RAD0 & _).
      pose proof BLK as ((blkS & LBS & ES & ENS) & _).
      pose proof (bmap_In _ _ _ _ LBS) as INS.
      destruct PVB as (bp & INP & BP1 & BP2).
      open_pre.
      pose proof (@ATOP_lo rc) as ATL'. unfold ZI_STACK_U in LOSP.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkS HP (in_or_app _ _ _ (or_intror INS))) as (RS1 & RS2 & RS3 & RS4 & RS5).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ bp HP (pvb_inW _ INP)) as (RP1 & RP2 & RP3 & RP4 & RP5).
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
                         | right; right; exists bp; split; [exact (pvb_inW _ INP)| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [exact (pvb_inW _ INP)| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [exact (pvb_inW _ INP)| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [exact (pvb_inW _ INP)| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [exact (pvb_inW _ INP)| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [exact (pvb_inW _ INP)| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [exact (pvb_inW _ INP)| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [exact (pvb_inW _ INP)| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [exact (pvb_inW _ INP)| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [exact (pvb_inW _ INP)| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [exact (pvb_inW _ INP)| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [exact (pvb_inW _ INP)| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [exact (pvb_inW _ INP)| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [exact (pvb_inW _ INP)| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [exact (pvb_inW _ INP)| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [exact (pvb_inW _ INP)| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [exact (pvb_inW _ INP)| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [exact (pvb_inW _ INP)| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [exact (pvb_inW _ INP)| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [exact (pvb_inW _ INP)| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [exact (pvb_inW _ INP)| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [exact (pvb_inW _ INP)| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [exact (pvb_inW _ INP)| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [exact (pvb_inW _ INP)| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [exact (pvb_inW _ INP)| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [exact (pvb_inW _ INP)| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [exact (pvb_inW _ INP)| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [exact (pvb_inW _ INP)| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [exact (pvb_inW _ INP)| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [exact (pvb_inW _ INP)| cbn [fst snd]; dlia]]|].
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
      { eapply (USpPres.rpres_of_munch st (LB ++ LBL) SP lo); [exact HP| exact MU| exact WM| | exact ATL| dlia].
        unfold ZiReset2Mem.ir2_set_W, ir_body_W.
        apply Forall_cons; [right; cbn [fst snd]; split; dlia|].
        repeat (apply Forall_cons; [left; cbn [fst snd]; intros a Ha; first [right; apply XS; solve [clear - Ha; lia]| left; apply XP; solve [clear - Ha; lia]| right; apply XS; dlia| left; apply XP; dlia]|]).
        apply Forall_nil. }
      split; [reflexivity|].
      split; [ir2p; destruct (is_window_blk ist); reflexivity|].
      split; [cbn [app]; unfold inf_blks; ir2p; apply Permutation_refl|].

      split; [| apply cur_keep_agreeW; intros x Hx;
                apply AG; [first [solve [clear - Hx PV0 PVH; lia] | dlia1 Hx]
                          | unfold ZiReset2Mem.ir2_set_W, ir_body_W; cbn [outside];
                            first [solve [clear - Hx PVS PVT ATL LOSP; lia] | dlia2 Hx PVS]]].
      exists (ir2_post s' wr w), W, 0. split; [split; [apply ir2_seq; [exact SQ| exact WD']| reflexivity]|].
      split; [| reflexivity]. cbn [d_blocks sd_alloc_n app].
      ir2_kcells NEW.
      eapply ((@srep_inf_at_updWH hk) m m' (bmap (d_blocks d) LBL) HA pv z _ s' (ir2_post s' wr w) S W h 0
                ((SP - 48, SP) :: ZiReset2Mem.ir2_set_W pv S));
        [exact SAt| exact AG| exact WM| | | | | | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
        | apply ZiReset2Rep.ir2_ranges; [exact RG| dlia| dlia]| apply ZiReset2Rep.ir2_inv; [unfold hideU in IV; exact IV| dlia| exact KW]].
      - intros x Hx. unfold ZiReset2Mem.ir2_set_W, ir_body_W. cbn [outside]. dlia2 Hx PVS.
      - intros WNZ x Hx. destruct (F_WW WNZ) as (W0 & _ & WLEN & WAT & WPV & WSA & _). rewrite WLEN in Hx.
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
      - ir2p. unfold ZRepU.gzh_addr. reflexivity.
      - pose proof (CellBridge.rw_cells_C4_cell psegsUS _ _ _ N8) as K8. pose proof (CellBridge.rw_cells_C4_cell psegsUS _ _ _ N12) as K12.
        pose proof (CellBridge.rw_cells_C4_cell psegsUS _ _ _ N16) as K16. pose proof (CellBridge.rw_cells_C4_cell psegsUS _ _ _ P20) as K20.
        pose proof (CellBridge.rw_cells_C4_cell psegsUS _ _ _ N24) as K24. pose proof (CellBridge.rw_cells_C4_cell psegsUS _ _ _ N28) as K28.
        pose proof (CellBridge.rw_cells_C4_cell psegsUS _ _ _ N32) as K32.
        pose proof (CellBridge.rw_cells_C8_cell psegsUS _ _ _ N48) as K48. pose proof (CellBridge.rw_cells_C8_cell psegsUS _ _ _ N56) as K56.
        pose proof (CellBridge.rw_cells_C4_cell psegsUS _ _ _ P64) as K64. pose proof (CellBridge.rw_cells_C4_cell psegsUS _ _ _ P68) as K68.
        pose proof (CellBridge.rw_cells_C4_cell psegsUS _ _ _ N72) as K72. pose proof (CellBridge.rw_cells_C4_cell psegsUS _ _ _ N76) as K76.
        pose proof (CellBridge.rw_cells_C4_cell psegsUS _ _ _ N80) as K80.
        pose proof (CellBridge.rw_cells_C8_cell psegsUS _ _ _ N96) as K96. pose proof (CellBridge.rw_cells_C4_cell psegsUS _ _ _ N104) as K104.
        pose proof (CellBridge.rw_cells_C8_cell psegsUS _ _ _ N120) as K120. pose proof (CellBridge.rw_cells_C8_cell psegsUS _ _ _ N128) as K128.
        pose proof (CellBridge.rw_cells_C8_cell psegsUS _ _ _ N160) as K160.
        pose proof (CellBridge.rw_cells_C4_cell psegsUS _ _ _ N7160) as K7160. pose proof (CellBridge.rw_cells_C4_cell psegsUS _ _ _ N7164) as K7164.
        rewrite !unsigned_lit in K8, K12, K16, K20, K24, K28, K32, K48, K56, K64, K68, K72, K76, K80, K96, K104, K120, K128, K160,
          K7160, K7164 by (first [solve [clear - S0 SH; lia]| dlia| (vm_compute; split; first [discriminate| reflexivity])]).
        eapply (ZiReset2Mem.is6_set_ir2 m m' S pv W s' h wr w (SP - 48) SP);
          [exact SC| first [solve [clear - S0; lia] | dlia]| unfold IS_SIZE, ISLayout.isl_SIZE; first [solve [clear - SH; lia] | dlia]| first [solve [clear - SAT ATL LOSP; lia] | dlia]| exact PVS| exact AG
          | exact K8| exact K12| exact K16| exact K20
          | eapply ZiUpdU.cell_eqm32; [exact K24| reflexivity]| eapply ZiUpdU.cell_eqm32; [exact K28| reflexivity]| exact K32
          | exact K48| exact K56| exact K64| exact K68| exact K72| exact K76| exact K80| exact K96| exact K104
          | unfold ISLayout.codeptr_addr; replace (S + 1384 + 4 * 0) with (S + 1384) by (first [solve [clear - S0; lia] | dlia]); exact K120
          | unfold ISLayout.codeptr_addr; replace (S + 1384 + 4 * 0) with (S + 1384) by (first [solve [clear - S0; lia] | dlia]); exact K128
          | replace (S + 1384 + 4 * 0) with (S + 1384) by (first [solve [clear - S0; lia] | dlia]); exact K160
          | eapply ZiUpdU.cell_eqm32; [exact K7160| reflexivity]| eapply ZiUpdU.cell_eqm32; [exact K7164| reflexivity]].
    Qed.

    Lemma ir2_case_keepW : forall wr w, ir2_wb wb = (false, wr, w) -> (w = 0 \/ 8 <= w <= 15) ->
      match is_window_blk ist with Some _ => ZiReset2U.ir2_mfree ist w = false | None => True end -> ir2_goalW.
    Proof.
      intros wr w OK WOK NF. unfold ir2_goalW.
      pose proof F_coreW as (EM & EW & EWB & ESB & EWBI).
      pose proof F_SW as (S0 & S8 & SAT & SIMG & SH).
      pose proof F_pvW as (PV0 & PV8 & PVH & PVT & PIMG & PVS).
      pose proof F_ipreW as IPRE. pose proof F_wdwW as WDI.
      pose proof F_cellsW as (OLD & O16 & O20 & O64 & C56 & C72 & _).
      pose proof (ir2_wb_wrap wb wr w WBR OK WOK) as WRR.
      assert (KWm : forall b, is_window_blk ist = Some b -> is_wbits ist = w).
      { intros b EB. rewrite EB in NF. exact (ZiReset2U.ir2_mfree_keep ist w NF). }
      assert (KW : W <> 0 -> is_wbits s' = w).
      { intros WNZ. destruct (F_WW WNZ) as (_ & _ & _ & _ & _ & _ & (b & blk & EB & _)). rewrite EWBI. apply (KWm b).
        rewrite <- EWB. exact EB. }
      assert (NFm : ~ ir2_frees W w (is_wbits s')).
      { intros (WNZ & NE). exact (NE (KW WNZ)). }
      assert (WD' : InflateIeq.WDW (ir2_post ist wr w)).
      { apply ir2_wdw; [exact WDI| dlia|].
        destruct (is_window_blk ist) as [b|] eqn:EB; [exact (KWm b eq_refl)| exact I]. }
      pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & IV).
      pose proof IV as (_ & _ & _ & _ & WP & _).
      assert (WRG : 0 <= W < 2^64).
      { destruct (Z.eq_dec W 0) as [W0|WNZ]; [dlia|]. destruct (F_WW WNZ) as (W0 & _ & _ & WAT & _).
        pose proof (@ATOP_lo rc) as AL. open_pre. pose proof (proj1 (WP WNZ)). dlia. }
      assert (WBR' : 0 <= is_wbits s' < 2^31).
      { rewrite EWBI. destruct WDI as (WD1 & _). dlia. }
      open_pre.
      pose proof (@ATOP_lo rc) as AL. unfold ZI_STACK_U in LOSP.

      unfold zliftD. apply implM_getD'. cbv beta.
      rewrite (ZiReset2U.ir2_run_keep req G0 ist z wb wr w _ F_chkW OK WOK NF).
      rewrite (ir2_reset_model ist z wr w F_chkW).
      cbv beta iota. cbn [zg_log rev replayD zg_tick].
      apply implM_prefix'.

      rewrite <- (Z_to_bv_bv_unsigned sp). set (SP := bv_unsigned sp) in *.
      unfold U_INFLATERESET2. change AddrUS.f_inflateReset2 with U_IR2.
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
        [| apply (post_keepW wr w); [exact WRR| dlia| exact KW| exact WD'| exact MU| exact WM| exact MI'| exact ST'
                                   | exact P20| exact P64| exact P68| exact NEW]].
      intros m1 L1 nb1 fr1 (A1 & A2 & A3 & A4 & _).
      split; [exact A1|]. split; [exact A2|]. split; [exact A3| exact (srepS_srepW _ _ _ _ A4)].
    Qed.

    Lemma post_freeW : forall (fs wr w : Z) (bw : N) (pW : bptr) (AW nW : Z) (m1 m2 m' : mem) (pst2 : PState)
        (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      0 <= fs <= 48 ->
      0 <= wr <= 7 -> 0 <= w <= 15 -> InflateIeq.WDW (ir2_post (ir2_free_st ist) wr w) ->
      is_window_blk ist = Some bw -> bmap (d_blocks d) LBL bw = Some (pW, AW, nW) -> W = AW + ZRepU.hk_hdr hk ->
      munch [(bv_unsigned sp - fs, bv_unsigned sp)] m m1 -> wmono psegsUS m m1 ->
      RHEAP pst2 (LB ++ lb_remove pW LBL) m2 -> ps_so pst2 = ps_so st -> rw_cells psegsUS m2 RERRNO [C4 errv] -> rauxv_ok m2 ab ->
      rpres (LB ++ lb_remove pW LBL) (bv_unsigned sp - fs) (fun _ => False) m1 m2 ->
      munch ((S + 88, S + 96) :: (bv_unsigned sp - fs, bv_unsigned sp) :: ZiReset2Mem.ir2_set_W pv S) m2 m' -> wmono psegsUS m2 m' ->
      mem_inv psegsUS m' -> stk psegsUS m' lo (bv_unsigned sp) ->
      rw_cells psegsUS m' (S + 88) [C8 (Z_to_bv 64 0)] ->
      rw_cells psegsUS m' (S + 20) [C4 (Z_to_bv 64 wr)] -> rw_cells psegsUS m' (S + 64) [C4 (Z_to_bv 64 w)] ->
      rw_cells psegsUS m' (S + 68) [C4 (Z_to_bv 64 w)] -> ir_new pv S m' wr (Z_to_bv 64 (zs_adler z)) ->
      zi_hook_post_w errv (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab Z_OK
        (sd_alloc_n (sd_blocks d (blk_remove bw (d_blocks d))) (d_alloc_n d)) pst2
        (fun m' L' nb fr => nb = []
           /\ fr = match is_window_blk ist, is_window_blk (ir2_post (ir2_free_st ist) wr w) with
                   Some bw, None => [bw] | _, _ => [] end
           /\ Permutation (inf_blks ist) (fr ++ inf_blks (ir2_post (ir2_free_st ist) wr w))
           /\ srepSW m' L' (zrk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_set (ir2_free_st ist) wr w) z) (ir2_post (ir2_free_st ist) wr w)
           /\ cur_keep m')
        (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 Z_OK) a1' a2' a3' a4' a5' a6' a7'
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
            FR (ret_pc ra) fc None m' (seg_rom psegsUS)).
    Proof.
      intros fs wr w bw pW AW nW m1 m2 m' pst2 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
        FSR WRR WR WD' WB LBW EWa MU1 WM1 HP2 SO2 ERR2 AUX2 RP2 MU3 WM3 MI3 ST3 C72' P20 P64 P68 NEW.
      pose proof F_coreW as (EM & EW & EWB & ESB & EWBI).
      pose proof F_SW as (S0 & S8 & SAT & SIMG & SH).
      pose proof F_pvW as (PV0 & PV8 & PVH & PVT & PIMG & PVS).
      pose proof (F_zrkW wr w) as (ZTI' & ZTO' & ZMS' & ZDT' & ZAD'). cbv zeta in ZTI', ZTO', ZMS', ZDT', ZAD'.
      pose proof SAt as (ZS & GZ & SC & ARR & WN & RG & BLK & WRb & APt & IV).
      pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RAD0 & _).
      pose proof BLK as ((blkS & LBS & ES & ENS) & _).
      pose proof (bmap_In _ _ _ _ LBS) as INS. pose proof (bmap_In _ _ _ _ LBW) as INW.
      destruct PVB as (bp & INP & BP1 & BP2).
      open_pre.
      pose proof (@ATOP_lo rc) as ATL'. unfold ZI_STACK_U in LOSP.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkS HP (in_or_app _ _ _ (or_intror INS))) as (RS1 & RS2 & RS3 & RS4 & RS5).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ bp HP (pvb_inW _ INP)) as (RP1 & RP2' & RP3 & RP4 & RP5).
      pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as NDH. rewrite map_app in NDH.
      pose proof (HookUProof.nodup_app_split _ _ NDH) as [NDL DJL].
      assert (WNZ : W <> 0).
      { intros W0. pose proof IV as (_ & _ & _ & WE & _). apply WE in W0. rewrite EWB, WB in W0. discriminate. }
      pose proof (F_WW WNZ) as (W0' & WB8 & WLEN & WAT & WPV & WSA & _).
      assert (P2 : 0 < 2 ^ is_wbits s') by (apply Z.pow_pos_nonneg; dlia).
      assert (NSW : blk_id blkS <> pW).
      { intros E. assert (EB : blkS = (pW, AW, nW)) by (eapply nodup_map_same; [exact NDL| exact INS| exact INW| exact E]).
        subst blkS. cbn [blk_addr fst snd] in ES. first [solve [clear - EWa ES WSA P2; lia] | dlia]. }
      assert (INPF : In bp (LB ++ lb_remove pW LBL)).
      { destruct INP as [INP0 | (INP0 & NOTW)]; [apply in_or_app; left; exact INP0|].
        apply in_or_app; right. apply A_closeL.lb_remove_inC; [exact INP0|].
        intros E. assert (EB : bp = (pW, AW, nW)) by (eapply nodup_map_same; [exact NDL| exact INP0| exact INW| exact E]).
        apply (NOTW bw (win_in_infW bw WB)). rewrite EB. exact LBW. }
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
        - exists bp. split; [exact INPF| dlia].
        - exists blkS. split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]| dlia]. }
      assert (WR2 : wr_at psegsUS m2 S 7176).
      { eapply ZdLawsU.wr_at_agree; [exact (proj1 WRb)| intros x Hx; apply AGm2; dlia]. }
      assert (WZ2 : wr_at psegsUS m2 pv 112).
      { eapply ZdLawsU.wr_at_agree; [exact (proj2 (proj2 WRb))| intros x Hx; apply AGm2; dlia]. }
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
                         | right; right; exists bp; split; [exact INPF| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [exact INPF| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP FSR; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [exact INPF| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [exact INPF| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP FSR; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [exact INPF| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [exact INPF| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP FSR; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [exact INPF| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [exact INPF| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP FSR; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [exact INPF| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [exact INPF| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP FSR; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [exact INPF| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [exact INPF| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP FSR; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [exact INPF| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [exact INPF| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP FSR; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [exact INPF| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [exact INPF| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP FSR; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [exact INPF| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [exact INPF| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP FSR; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [exact INPF| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [exact INPF| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP FSR; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [exact INPF| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [exact INPF| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP FSR; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [exact INPF| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [exact INPF| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP FSR; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [exact INPF| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [exact INPF| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP FSR; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [exact INPF| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [exact INPF| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP FSR; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [exact INPF| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [exact INPF| cbn [fst snd]; dlia]]|].
        apply Forall_cons;
                  [first [left; cbn [fst]; solve [clear - ATL LOSP FSR; lia]
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; solve [clear - ES ENS; lia]]
                         | right; right; exists bp; split; [exact INPF| cbn [fst snd]; solve [clear - BP1 BP2; lia]]
                         | left; cbn [fst]; dlia
                         | right; right; exists blkS; split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]
                                                             | cbn [fst snd]; dlia]
                         | right; right; exists bp; split; [exact INPF| cbn [fst snd]; dlia]]|].
        apply Forall_nil. }
      split; [exact SO2|].

      assert (TRS : forall A cs n, Z.of_nat (cells_size cs) = n -> rw_cells psegsUS m A cs ->
                rclient_range (LB ++ lb_remove pW LBL) (SP - fs) A n ->
                disjoint_from [(SP - fs, SP)] A n ->
                disjoint_from ((S + 88, S + 96) :: (SP - fs, SP) :: (S + 16, S + 24) :: (S + 64, S + 72)
                   :: [(S + 8, S + 20); (S + 24, S + 36); (S + 48, S + 64); (S + 72, S + 84); (S + 96, S + 108);
                       (S + 120, S + 136); (S + 160, S + 168); (S + 7160, S + 7168);
                       (pv + 16, pv + 24); (pv + 40, pv + 56); (pv + 88, pv + 92); (pv + 96, pv + 104)])
                  A n ->
                rw_cells psegsUS m' A cs).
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
        { eapply rpres_weaken; [eapply (USpPres.rpres_of_munch st (LB ++ LBL) SP lo);
                                 [exact HP| exact MU1| exact WM1| constructor; [right; cbn [fst snd]; split; dlia| constructor]| exact ATL| dlia]
                               | dlia| | intros a Xa; exact Xa].
          intros b Hb. apply in_app_or in Hb. destruct Hb as [Hb|Hb]; apply in_or_app; [left; exact Hb| right].
          eapply A_closeL.lb_remove_subC. exact Hb. }
        eapply rpres_trans.
        { eapply rpres_weaken; [exact RP2| dlia| intros b Hb; exact Hb| intros a []]. }

        eapply (USpPres.rpres_of_munch pst2 (LB ++ lb_remove pW LBL) SP lo); [exact HP2| exact MU3| exact WM3| | exact ATL| dlia].
        apply Forall_cons; [left; cbn [fst snd]; intros a Ha; right; apply XS; dlia|].
        apply Forall_cons; [right; cbn [fst snd]; split; dlia|].
        repeat (apply Forall_cons; [left; cbn [fst snd]; intros a Ha; first [right; apply XS; solve [clear - Ha; lia]| left; apply XP; solve [clear - Ha; lia]| right; apply XS; dlia| left; apply XP; dlia]|]).
        apply Forall_nil. }
      split; [reflexivity|].
      split; [rewrite WB; ir2p; reflexivity|].
      split; [unfold inf_blks; rewrite WB; ir2p; cbn [oblk app]; apply perm_swap|].

      split; [| apply cur_keep_agreeW; intros x Hx; transitivity (m2 (wa x));
                [apply AG3; [first [solve [clear - Hx PV0 PVH; lia] | dlia1 Hx]
                            | unfold ZiReset2Mem.ir2_set_W, ir_body_W; cbn [outside];
                              first [solve [clear - Hx PVS PVT ATL LOSP FSR; lia] | dlia2 Hx PVS]]
                | apply AGm2; left; first [solve [clear - Hx; lia] | dlia1 Hx]]].
      exists (ir2_post (ir2_free_st s') wr w), 0, 0. split; [split; [apply ir2_seq_f; [exact SQ| exact WD']| reflexivity]|].
      split; [| reflexivity]. cbn [d_blocks sd_alloc_n sd_blocks app].
      ir2_kcells NEW.
      assert (ZS2 : ZRepU.zsrep_h hk m2 pv S z) by (exact ((@zsrep_agreeH hk) m m2 pv S z ZS (fun x Hx => AGm2 x (or_introl Hx)))).
      assert (SC2 : IS6.is6_scalars m2 S (ISLayout.ISP pv W) (iset_head s' h)).
      { unfold IS6.is6_scalars in *.
        eapply ZdLawsU.fields_agree_in; [exact SC| exact IS6.is6_layout_within| | |];
          [intros x Hx; apply AGm2; right; unfold IS6.is6_SIZE in Hx; cbn in Hx; dlia| dlia| unfold IS6.is6_SIZE; cbn; dlia]. }
      unfold ZiRepU.srep_inf_at_h, srep_inf_at_hz. repeat match goal with |- _ /\ _ => split end.
      - change (zrk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_set (ir2_free_st ist) wr w) z) with (zrk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_set ist wr w) z).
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
      - ir2p. unfold ZRepU.gzh_addr. reflexivity.
      - pose proof (CellBridge.rw_cells_C4_cell psegsUS _ _ _ N8) as K8. pose proof (CellBridge.rw_cells_C4_cell psegsUS _ _ _ N12) as K12.
        pose proof (CellBridge.rw_cells_C4_cell psegsUS _ _ _ N16) as K16. pose proof (CellBridge.rw_cells_C4_cell psegsUS _ _ _ P20) as K20.
        pose proof (CellBridge.rw_cells_C4_cell psegsUS _ _ _ N24) as K24. pose proof (CellBridge.rw_cells_C4_cell psegsUS _ _ _ N28) as K28.
        pose proof (CellBridge.rw_cells_C4_cell psegsUS _ _ _ N32) as K32.
        pose proof (CellBridge.rw_cells_C8_cell psegsUS _ _ _ N48) as K48. pose proof (CellBridge.rw_cells_C8_cell psegsUS _ _ _ N56) as K56.
        pose proof (CellBridge.rw_cells_C4_cell psegsUS _ _ _ P64) as K64. pose proof (CellBridge.rw_cells_C4_cell psegsUS _ _ _ P68) as K68.
        pose proof (CellBridge.rw_cells_C4_cell psegsUS _ _ _ N72) as K72. pose proof (CellBridge.rw_cells_C4_cell psegsUS _ _ _ N76) as K76.
        pose proof (CellBridge.rw_cells_C4_cell psegsUS _ _ _ N80) as K80.
        pose proof (CellBridge.rw_cells_C8_cell psegsUS _ _ _ C72') as K88.
        pose proof (CellBridge.rw_cells_C8_cell psegsUS _ _ _ N96) as K96. pose proof (CellBridge.rw_cells_C4_cell psegsUS _ _ _ N104) as K104.
        pose proof (CellBridge.rw_cells_C8_cell psegsUS _ _ _ N120) as K120. pose proof (CellBridge.rw_cells_C8_cell psegsUS _ _ _ N128) as K128.
        pose proof (CellBridge.rw_cells_C8_cell psegsUS _ _ _ N160) as K160.
        pose proof (CellBridge.rw_cells_C4_cell psegsUS _ _ _ N7160) as K7160. pose proof (CellBridge.rw_cells_C4_cell psegsUS _ _ _ N7164) as K7164.
        rewrite !unsigned_lit in K8, K12, K16, K20, K24, K28, K32, K48, K56, K64, K68, K72, K76, K80, K88, K96, K104, K120, K128,
          K160, K7160, K7164 by (first [solve [clear - S0 SH; lia]| dlia| (vm_compute; split; first [discriminate| reflexivity])]).
        eapply (ZiReset2Mem.is6_set_ir2_f m2 m' S pv W s' h wr w (SP - fs) SP);
          [exact SC2| first [solve [clear - S0; lia] | dlia]| unfold IS_SIZE, ISLayout.isl_SIZE; first [solve [clear - SH; lia] | dlia]| first [solve [clear - SAT ATL LOSP FSR; lia] | dlia]| exact PVS| exact AG3
          | exact K8| exact K12| exact K16| exact K20
          | eapply ZiUpdU.cell_eqm32; [exact K24| reflexivity]| eapply ZiUpdU.cell_eqm32; [exact K28| reflexivity]| exact K32
          | exact K48| exact K56| exact K64| exact K68| exact K72| exact K76| exact K80| exact K88| exact K96| exact K104
          | unfold ISLayout.codeptr_addr; replace (S + 1384 + 4 * 0) with (S + 1384) by (first [solve [clear - S0; lia] | dlia]); exact K120
          | unfold ISLayout.codeptr_addr; replace (S + 1384 + 4 * 0) with (S + 1384) by (first [solve [clear - S0; lia] | dlia]); exact K128
          | replace (S + 1384 + 4 * 0) with (S + 1384) by (first [solve [clear - S0; lia] | dlia]); exact K160
          | eapply ZiUpdU.cell_eqm32; [exact K7160| reflexivity]| eapply ZiUpdU.cell_eqm32; [exact K7164| reflexivity]].
      - exact (ZiSetdictRep.is6_arrays_agree m m' S s' ARR
                 (fun x Hx => eq_trans (AG3 x ltac:(first [solve [clear - Hx S0 SH; lia] | dlia])
                    ltac:(unfold ZiReset2Mem.ir2_set_W, ir_body_W; cbn [outside]; first [solve [clear - Hx PVS SAT PVT ATL LOSP FSR; lia] | dlia]))
                    (AGm2 x ltac:(first [solve [clear - Hx; lia] | dlia])))
                 ltac:(first [solve [clear - S0; lia] | dlia]) ltac:(first [solve [clear - SH; lia] | dlia])).
      - intros H. exfalso. apply H. reflexivity.
      - apply ZiReset2Rep.ir2_ranges; [apply ZiReset2Rep.ir2_ranges_f; exact RG| dlia| dlia].
      - unfold isk_blocks_hz. split; [| reflexivity].
        exists blkS. ir2p. rewrite ESB, <- LRW, (bmap_rem bw (d_blocks d) LBL (is_self_blk ist) NDB NSB LBR), <- ESB.
        unfold IS_SIZE, ISLayout.isl_SIZE. split; [exact LBS| dlia].
      - split; [eapply wr_at_transport; [exact WR2| exact WM3]|].
        split; [intros H; exfalso; apply H; reflexivity| eapply wr_at_transport; [exact WZ2| exact WM3]].
      - exact (ZiReset2Rep.ir2_apart_f s' wr w pv S W APt).
      - exact (ZiReset2Rep.ir2_inv_f s' wr w S W IV).
    Qed.

    Lemma ir2_case_freeW : forall wr w bw, ir2_wb wb = (false, wr, w) -> (w = 0 \/ 8 <= w <= 15) ->
      is_window_blk ist = Some bw -> ZiReset2U.ir2_mfree ist w = true -> ir2_goalW.
    Proof.
      intros wr w bw OK WOK WB MF. unfold ir2_goalW.
      pose proof F_coreW as (EM & EW & EWB & ESB & EWBI).
      pose proof F_SW as (S0 & S8 & SAT & SIMG & SH).
      pose proof F_pvW as (PV0 & PV8 & PVH & PVT & PIMG & PVS).
      pose proof F_ipreW as IPRE. pose proof F_wdwW as WDI.
      pose proof F_cellsW as (OLD & (v16 & O16) & (v20 & O20) & (v64 & O64) & C56 & C72 & COP).
      pose proof (ir2_wb_wrap wb wr w WBR OK WOK) as WRR.
      pose proof SAt as (ZS & GZ & SC & ARR & WN & RG & BLK & WRb & APt & IV).
      assert (WNZ : W <> 0).
      { intros W0. pose proof IV as (_ & _ & _ & WE & _). apply WE in W0. rewrite EWB, WB in W0. discriminate. }
      destruct (F_WW WNZ) as (W0' & WB8 & WLEN & WAT & WPV & WSA & (bw' & blkW & EBW & LBW & EWa & BW2)).
      rewrite EWB, WB in EBW. injection EBW as <-.
      assert (FRE : ir2_frees W w (is_wbits s')).
      { split; [exact WNZ|].
        rewrite EWBI. exact (ZiReset2U.ir2_mfree_free ist w MF). }
      assert (WD' : InflateIeq.WDW (ir2_post (ir2_free_st ist) wr w)) by (apply ir2_wdw_f; dlia).
      assert (WBR' : 0 <= is_wbits s' < 2^31) by dlia.
      open_pre.
      pose proof (@ATOP_lo rc) as AL. unfold ZI_STACK_U in LOSP.
      pose proof BLK as ((blkS & LBS & ES & ENS) & _).
      destruct (HookUProof.bmap_facts _ _ _ _ LBR LBW) as [LKW INW].
      destruct (HookUProof.bmap_facts _ _ _ _ LBR LBS) as [LKS INS].
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkW HP (in_or_app _ _ _ (or_intror INW))) as (RW1 & RW2 & RW3 & RW4 & RW5).
      destruct blkW as [[pW AW] nW]. cbn [blk_id blk_size blk_addr fst snd] in LKW, EWa, BW2, RW1, RW2, RW3, RW4, RW5.

      unfold zliftD. apply implM_getD'. cbv beta.
      rewrite (ZiReset2U.ir2_run_free req G0 ist z wb wr w bw _ F_chkW OK WOK WB MF).
      pose proof (ir2_reset_model (ir2_free_st ist) z wr w F_chkW) as RM. unfold ir2_free_st in RM. rewrite RM. clear RM.
      cbv beta iota. cbn [zg_log rev app replayD zg_tick].
      apply implM_prefix'.

      rewrite <- (Z_to_bv_bv_unsigned sp). set (SP := bv_unsigned sp) in *.
      unfold U_INFLATERESET2. change AddrUS.f_inflateReset2 with U_IR2.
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
        - rewrite USP. unfold HookU.HOOK_STACK_U. dlia.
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
      assert (INPF : In bp (LB ++ lb_remove pW LBL)).
      { destruct INP as [INP0 | (INP0 & NOTW)]; [apply in_or_app; left; exact INP0|].
        apply in_or_app; right. apply A_closeL.lb_remove_inC; [exact INP0|].
        intros E. assert (EB : bp = (pW, AW, nW)) by (eapply nodup_map_same; [exact NDL| exact INP0| exact INW| exact E]).
        apply (NOTW bw (win_in_infW bw WB)). rewrite EB. exact LBW. }
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkS HP (in_or_app _ _ _ (or_intror INS))) as (RS1 & RS2 & RS3 & RS4 & RS5).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ bp HP (pvb_inW _ INP)) as (RP1 & RP2' & RP3 & RP4 & RP5).
      unfold ZSTRM_SIZE' in *. unfold IS_SIZE, ISLayout.isl_SIZE in ENS.
      hidec RW5. hidec RS5. hidec RP5. hidec APt. hidec IV.
      assert (TR2 : forall A cs, rw_cells psegsUS m A cs ->
         (S <= A /\ A + Z.of_nat (cells_size cs) <= S + 7176) \/ (pv <= A /\ A + Z.of_nat (cells_size cs) <= pv + 112) ->
         rw_cells psegsUS m2 A cs).
      { intros A cs C HR.
        assert (C1 : rw_cells psegsUS m1 A cs)
          by (eapply rw_cells_transport; [exact C| exact MU1| exact WM1| cbn [disjoint_from];
                first [solve [clear - HR SAT PVT ATL LOSP; lia] | dlia1 HR]]).
        eapply rpres_rw_cells; [exact RP2| exact C1| | intros a Ha []].
        destruct HR as [HR|HR]; right; right.
        - exists blkS. split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]| dlia].
        - exists bp. split; [exact INPF| dlia]. }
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
        [| eapply (post_freeW 48 wr w bw pW AW nW m1 m2 m' pst2);
           [first [solve [clear - WRR; lia] | dlia]| exact WRR| first [solve [clear - WOK; lia] | dlia]| exact WD'| exact WB| exact LBW| exact EWa| exact MU1| exact WM1| exact HP2| exact SO2
           | exact ERR2| exact AUX2| exact RP2| exact MU3| exact WM3| exact MI3| exact ST3| exact C72'
           | exact P20| exact P64| exact P68| exact NEW]].
      intros m3 L3 nb3 fr3 (A1 & A2 & A3 & A4 & _).
      split; [exact A1|]. split; [exact A2|]. split; [exact A3| exact (srepS_srepW _ _ _ _ A4)].
    Qed.

    Variable a1 : word.
    Hypothesis CQ : InflateCarReq.CARq ist.
    Hypothesis CW : InflateCarReq.CARw ist.

    Definition irh_goalW : Prop :=
      implM psegsUS (zliftD raw_malloc raw_free req G0 (fun hk => InflateSync.inflateResetH_m hk ist z) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist_z, rcv) := res in let '(ist', z') := ist_z in
           zi_hook_post_w errv (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st'
             (fun m' L' nb fr => nb = []
                /\ fr = match is_window_blk ist, is_window_blk ist' with Some bw, None => [bw] | _, _ => [] end
                /\ Permutation (inf_blks ist) (fr ++ inf_blks ist')
                /\ srepSW m' L' z' ist'
                /\ InflateCarReq.CARq ist'
                /\ cur_keep m')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 U_INFLATERESET) fc None m (seg_rom psegsUS)).

    Lemma F_rqW : is_reqwrap s' = is_reqwrap ist /\ is_reqbits s' = is_reqbits ist
                 /\ 0 <= is_reqwrap ist <= 7 /\ (is_reqbits ist = 0 \/ 8 <= is_reqbits ist <= 15).
    Proof.
      pose proof (ZiSeqR.rqp_inv _ _ RQ) as (E1 & E2).
      pose proof CQ as (QB & _ & Q15 & _). pose proof CW as (W8 & _).
      unfold InflateInvW.WBH in QB.
      split; [exact E1|]. split; [exact E2|]. split; dlia.
    Qed.

    Lemma F_rqcellsW : rw_cells psegsUS m (S + 20) [C4 (Z_to_bv 64 (is_reqwrap ist))]
                      /\ rw_cells psegsUS m (S + 64) [C4 (Z_to_bv 64 (is_reqbits ist))].
    Proof.
      pose proof SAt as (_ & _ & SC & _ & _ & _ & _ & WRb & _ & _).
      destruct WRb as (WS & _). unfold IS_SIZE, ISLayout.isl_SIZE in WS.
      pose proof F_SW as (S0 & S8 & SAT & SIMG & SH).
      pose proof F_rqW as (E1 & E2 & _).
      pose proof (ZiUpdU.is6_reqwrap_cell _ _ _ _ SC) as C20. pose proof (ZiReset2Mem.is6_reqbits_cell _ _ _ _ SC) as C64.
      cbn [is_reqwrap is_reqbits iset_head] in C20, C64. rewrite E1 in C20. rewrite E2 in C64.
      split; [eapply ZiUpdU.cell_rw_C4; [exact C20| exact WS| dlia| dlia]| eapply ZiUpdU.cell_rw_C4; [exact C64| exact WS| dlia| dlia]].
    Qed.

    Lemma F_carq_postW : forall s0', InflateCarReq.CARq (ir2_post s0' (is_reqwrap ist) (is_reqbits ist)).
    Proof. intros s0'. exact CQ. Qed.

    Lemma irh_case_keepW : (is_wbits ist = is_reqbits ist \/ is_window_blk ist = None) -> irh_goalW.
    Proof.
      intros KEEP. unfold irh_goalW.
      pose proof F_coreW as (EM & EW & EWB & ESB & EWBI).
      pose proof F_SW as (S0 & S8 & SAT & SIMG & SH).
      pose proof F_pvW as (PV0 & PV8 & PVH & PVT & PIMG & PVS).
      pose proof F_ipreW as IPRE. pose proof F_wdwW as WDI.
      pose proof F_cellsW as (OLD & O16 & _ & _ & C56 & C72 & _).
      pose proof F_rqW as (ERW & ERB & WRR & WOK).
      pose proof F_rqcellsW as (C20 & C64).
      assert (KWm : forall b, is_window_blk ist = Some b -> is_wbits ist = is_reqbits ist).
      { intros b EB. destruct KEEP as [E|E]; [exact E| rewrite E in EB; discriminate EB]. }
      assert (KW : W <> 0 -> is_wbits s' = is_reqbits ist).
      { intros WNZ. destruct (F_WW WNZ) as (_ & _ & _ & _ & _ & _ & (b & blk & EB & _)). rewrite EWBI. apply (KWm b).
        rewrite <- EWB. exact EB. }
      assert (NFm : ~ ir_frees W (is_reqbits ist) (is_wbits s')).
      { intros (NE & WNZ). exact (NE (KW WNZ)). }
      assert (WD' : InflateIeq.WDW (ir2_post ist (is_reqwrap ist) (is_reqbits ist))).
      { apply ir2_wdw; [exact WDI| dlia|].
        destruct (is_window_blk ist) as [b|] eqn:EB; [exact (KWm b eq_refl)| exact I]. }
      pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & IV).
      pose proof IV as (_ & _ & _ & _ & WP & _).
      assert (WRG : 0 <= W < 2^64).
      { destruct (Z.eq_dec W 0) as [W0|WNZ]; [dlia|]. destruct (F_WW WNZ) as (W0 & _ & _ & WAT & _).
        pose proof (@ATOP_lo rc) as AL. open_pre. pose proof (proj1 (WP WNZ)). dlia. }
      assert (WBR' : 0 <= is_wbits s' < 2^31).
      { rewrite EWBI. destruct WDI as (WD1 & _). dlia. }
      open_pre.
      pose proof (@ATOP_lo rc) as AL. unfold ZI_STACK_U in LOSP.

      unfold zliftD. apply implM_getD'. cbv beta.
      rewrite (ZiReset2U.irh_run_keep req G0 ist z _ F_chkW KEEP).
      rewrite (ir2_reset_model ist z (is_reqwrap ist) (is_reqbits ist) F_chkW).
      cbv beta iota. cbn [zg_log rev replayD zg_tick].
      apply implM_prefix'.

      rewrite <- (Z_to_bv_bv_unsigned sp). set (SP := bv_unsigned sp) in *.
      unfold U_INFLATERESET. change AddrUS.f_inflateReset with U_IR.
      eapply (ir_run_keep FR fc SP lo pv S ltac:(first [solve [clear - LOSP; lia] | dlia]) ltac:(first [solve [clear - SPAB AB; lia] | dlia])
                ltac:(first [solve [clear - PV0 PV8 PVH; lia] | dlia]) ltac:(first [solve [clear - S0 S8 SH; lia] | dlia])
                ltac:(first [solve [clear - PVT ATL; lia] | dlia]) ltac:(first [solve [clear - SAT ATL; lia] | dlia]) ltac:(first [solve [clear - ATL AL; lia] | dlia])
                ltac:(first [exact SIMG | dlia]) ltac:(first [exact PIMG | dlia]) ltac:(first [exact PVS | dlia])) with (W := W) (rb := is_reqbits ist) (wbits := is_wbits s')
                (rqw := is_reqwrap ist);
        [exact IPRE| exact C20| exact C64| exact C56| exact C72| exact WRG| exact WBR'| dlia| dlia| exact NFm| exact O16
        | exact OLD|].
      intros m' z11 z12 z13 z14 z15 MU WM MI' ST' P68 NEW.
      apply implM_ret_then. apply implM_modify_ret'. apply evt_done.
      assert (P20 : rw_cells psegsUS m' (S + 20) [C4 (Z_to_bv 64 (is_reqwrap ist))]).
      { eapply rw_cells_transport; [exact C20| exact MU| exact WM|].
        unfold ir_body_W. cbn [disjoint_from cells_size csize Nat.add]. first [solve [clear - PVS SAT ATL LOSP; lia] | dlia]. }
      assert (P64 : rw_cells psegsUS m' (S + 64) [C4 (Z_to_bv 64 (is_reqbits ist))]).
      { eapply rw_cells_transport; [exact C64| exact MU| exact WM|].
        unfold ir_body_W. cbn [disjoint_from cells_size csize Nat.add]. first [solve [clear - PVS SAT ATL LOSP; lia] | dlia]. }
      assert (MU' : munch ((SP - 48, SP) :: ZiReset2Mem.ir2_set_W pv S) m m').
      { eapply munch_sub; [| exact MU]. intros x Hx. unfold ZiReset2Mem.ir2_set_W, ir_body_W in Hx |- *. cbn [outside] in Hx |- *. first [solve [clear - Hx; lia] | dlia]. }
      subst SP. rewrite Z_to_bv_bv_unsigned.
      eapply zi_hook_post_w_mono;
        [| apply (post_keepW (is_reqwrap ist) (is_reqbits ist));
           [exact WRR| dlia| exact KW| exact WD'| exact MU'| exact WM| exact MI'| exact ST'| exact P20| exact P64| exact P68
           | exact NEW]].
      intros m1 L1 nb fr (A1 & A2 & A3 & A4 & A5).
      split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [apply F_carq_postW| exact A5].
    Qed.

    Lemma irh_case_freeW : forall bw, is_wbits ist <> is_reqbits ist -> is_window_blk ist = Some bw -> irh_goalW.
    Proof.
      intros bw NEB WB. unfold irh_goalW.
      pose proof F_coreW as (EM & EW & EWB & ESB & EWBI).
      pose proof F_SW as (S0 & S8 & SAT & SIMG & SH).
      pose proof F_pvW as (PV0 & PV8 & PVH & PVT & PIMG & PVS).
      pose proof F_ipreW as IPRE. pose proof F_wdwW as WDI.
      pose proof F_cellsW as (OLD & (v16 & O16) & _ & _ & C56 & C72 & COP).
      pose proof F_rqW as (ERW & ERB & WRR & WOK).
      pose proof F_rqcellsW as (C20 & C64).
      pose proof SAt as (ZS & GZ & SC & ARR & WN & RG & BLK & WRb & APt & IV).
      assert (WNZ : W <> 0).
      { intros W0. pose proof IV as (_ & _ & _ & WE & _). apply WE in W0. rewrite EWB, WB in W0. discriminate. }
      destruct (F_WW WNZ) as (W0' & WB8 & WLEN & WAT & WPV & WSA & (bw' & blkW & EBW & LBW & EWa & BW2)).
      rewrite EWB, WB in EBW. injection EBW as <-.
      assert (FRE : ir_frees W (is_reqbits ist) (is_wbits s')).
      { split; [rewrite EWBI; exact NEB| exact WNZ]. }
      assert (WD' : InflateIeq.WDW (ir2_post (ir2_free_st ist) (is_reqwrap ist) (is_reqbits ist))) by (apply ir2_wdw_f; dlia).
      assert (WBR' : 0 <= is_wbits s' < 2^31) by dlia.
      open_pre.
      pose proof (@ATOP_lo rc) as AL. unfold ZI_STACK_U in LOSP.
      pose proof BLK as ((blkS & LBS & ES & ENS) & _).
      destruct (HookUProof.bmap_facts _ _ _ _ LBR LBW) as [LKW INW].
      destruct (HookUProof.bmap_facts _ _ _ _ LBR LBS) as [LKS INS].
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkW HP (in_or_app _ _ _ (or_intror INW))) as (RW1 & RW2 & RW3 & RW4 & RW5).
      destruct blkW as [[pW AW] nW]. cbn [blk_id blk_size blk_addr fst snd] in LKW, EWa, BW2, RW1, RW2, RW3, RW4, RW5.

      unfold zliftD. apply implM_getD'. cbv beta.
      rewrite (ZiReset2U.irh_run_free req G0 ist z bw _ F_chkW NEB WB).
      pose proof (ir2_reset_model (ir2_free_st ist) z (is_reqwrap ist) (is_reqbits ist) F_chkW) as RM.
      unfold ir2_free_st in RM. rewrite RM. clear RM.
      cbv beta iota. cbn [zg_log rev app replayD zg_tick].
      apply implM_prefix'.

      rewrite <- (Z_to_bv_bv_unsigned sp). set (SP := bv_unsigned sp) in *.
      unfold U_INFLATERESET. change AddrUS.f_inflateReset with U_IR.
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
        - rewrite USP. unfold HookU.HOOK_STACK_U. dlia.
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
      assert (INPF : In bp (LB ++ lb_remove pW LBL)).
      { destruct INP as [INP0 | (INP0 & NOTW)]; [apply in_or_app; left; exact INP0|].
        apply in_or_app; right. apply A_closeL.lb_remove_inC; [exact INP0|].
        intros E. assert (EB : bp = (pW, AW, nW)) by (eapply nodup_map_same; [exact NDL| exact INP0| exact INW| exact E]).
        apply (NOTW bw (win_in_infW bw WB)). rewrite EB. exact LBW. }
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkS HP (in_or_app _ _ _ (or_intror INS))) as (RS1 & RS2 & RS3 & RS4 & RS5).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ bp HP (pvb_inW _ INP)) as (RP1 & RP2' & RP3 & RP4 & RP5).
      unfold ZSTRM_SIZE' in *. unfold IS_SIZE, ISLayout.isl_SIZE in ENS.
      hidec RW5. hidec RS5. hidec RP5. hidec APt. hidec IV.
      assert (TR2 : forall A cs, rw_cells psegsUS m A cs ->
         (S <= A /\ A + Z.of_nat (cells_size cs) <= S + 7176) \/ (pv <= A /\ A + Z.of_nat (cells_size cs) <= pv + 112) ->
         rw_cells psegsUS m2 A cs).
      { intros A cs C HR.
        assert (C1 : rw_cells psegsUS m1 A cs)
          by (eapply rw_cells_transport; [exact C| exact MU1| exact WM1| cbn [disjoint_from];
                first [solve [clear - HR SAT PVT ATL LOSP; lia] | dlia1 HR]]).
        eapply rpres_rw_cells; [exact RP2| exact C1| | intros a Ha []].
        destruct HR as [HR|HR]; right; right.
        - exists blkS. split; [apply in_or_app; right; apply A_closeL.lb_remove_inC; [exact INS| exact NSW]| dlia].
        - exists bp. split; [exact INPF| dlia]. }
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
      assert (P20 : rw_cells psegsUS m' (S + 20) [C4 (Z_to_bv 64 (is_reqwrap ist))]).
      { eapply rw_cells_transport; [apply TR2; [exact C20| cbn; left; first [solve [clear - S0; lia] | dlia]]| exact MU3| exact WM3|].
        unfold ir_body_W. cbn [disjoint_from cells_size csize Nat.add]. first [solve [clear - PVS SAT ATL LOSP; lia] | dlia]. }
      assert (P64 : rw_cells psegsUS m' (S + 64) [C4 (Z_to_bv 64 (is_reqbits ist))]).
      { eapply rw_cells_transport; [apply TR2; [exact C64| cbn; left; first [solve [clear - S0; lia] | dlia]]| exact MU3| exact WM3|].
        unfold ir_body_W. cbn [disjoint_from cells_size csize Nat.add]. first [solve [clear - PVS SAT ATL LOSP; lia] | dlia]. }
      assert (MU3' : munch ((S + 88, S + 96) :: (SP - 32, SP) :: ZiReset2Mem.ir2_set_W pv S) m2 m').
      { eapply munch_sub; [| exact MU3]. intros x Hx. unfold ZiReset2Mem.ir2_set_W, ir_body_W in Hx |- *. cbn [outside] in Hx |- *. first [solve [clear - Hx; lia] | dlia]. }
      subst SP. rewrite Z_to_bv_bv_unsigned. cbn [fst snd].
      eapply zi_hook_post_w_mono;
        [| eapply (post_freeW 32 (is_reqwrap ist) (is_reqbits ist) bw pW AW nW m1 m2 m' pst2);
           [first [solve [clear - WRR; lia] | dlia]| exact WRR| first [solve [clear - WOK; lia] | dlia]| exact WD'| exact WB| exact LBW| exact EWa| exact MU1| exact WM1| exact HP2| exact SO2
           | exact ERR2| exact AUX2| exact RP2| exact MU3'| exact WM3| exact MI3| exact ST3| exact C72'
           | exact P20| exact P64| exact P68| exact NEW]].
      intros m3 L3 nb fr (A1 & A2 & A3 & A4 & A5).
      split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [apply F_carq_postW| exact A5].
    Qed.
  End CaseW.

  Definition inflateReset_stmtU_curW : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv : Z) (errv : word) (z : zstrm) (ist : inflate_state)
           (s' : inflate_state) (S W h : Z),
      zi_hook_pre_cW d st LB LBL m errv ra sp tp fc lo ab ->
      InflateIeq.SEQ ist s' -> ZiSeqR.rqp s' = ZiSeqR.rqp ist ->
      (ZiRepU.srep_inf_at_h hk) m (bmap (d_blocks d) LBL) HA pv z s' S W h ->
      InflateCarReq.CARq ist -> InflateCarReq.CARw ist ->
      pv + ZSTRM_SIZE' <= ab ->
      (exists b, (In b LB \/ (In b LBL /\ forall i, In i (inf_blks ist) -> bmap (d_blocks d) LBL i <> Some b)) /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b) ->
      implM psegsUS (zliftD raw_malloc raw_free req G0 (fun hk => InflateSync.inflateResetH_m hk ist z) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist_z, rcv) := res in let '(ist', z') := ist_z in
           zi_hook_post_w errv (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st'
             (fun m' L' nb fr => nb = []
                /\ fr = match is_window_blk ist, is_window_blk ist' with Some bw, None => [bw] | _, _ => [] end
                /\ Permutation (inf_blks ist) (fr ++ inf_blks ist')
                /\ (exists st3 W3 h3, ZiSeqR.SEQr ist' st3 /\ (ZiRepU.srep_inf_at_h hk) m' L' HA pv z' st3 S W3 h3
                                      /\ is_check st3 = is_check s')
                /\ InflateCarReq.CARq ist'
                /\ cur_keep m pv m')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 U_INFLATERESET) fc None m (seg_rom psegsUS)).

  Theorem zi_resetH_curW : inflateReset_stmtU_curW.
  Proof.
    unfold inflateReset_stmtU_curW.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv
      errv z ist s' S W h PRE SQ RQ SAt CQ CW PAB PVB.
    destruct (Z.eq_dec (is_wbits ist) (is_reqbits ist)) as [EB|NEB].
    { eapply irh_case_keepW; try eassumption. left. exact EB. }
    assert (WBx : is_window_blk ist = None \/ exists bw, is_window_blk ist = Some bw) by (destruct (is_window_blk ist); eauto).
    destruct WBx as [WB|(bw & WB)].
    - eapply irh_case_keepW; try eassumption. right. exact WB.
    - eapply irh_case_freeW; eassumption.
  Qed.

  Definition inflateReset_stmtU_cur_e_hW : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv : Z) (errv : word) (z : zstrm) (ist : inflate_state)
           (s' : inflate_state) (S W h : Z),
      zi_hook_pre_cW d st LB LBL m errv ra sp tp fc lo ab ->
      Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried ->
      InflateIeq.SEQ ist s' -> ZiSeqR.rqp s' = ZiSeqR.rqp ist ->
      (ZiRepU.srep_inf_at_h hk) m (bmap (d_blocks d) LBL) HA pv z s' S W h ->
      InflateCarReq.CARq ist -> InflateCarReq.CARw ist ->
      pv + ZiStmtDU.ZSTRM_SIZE' <= ab ->
      (exists b, (In b LB \/ (In b LBL /\ forall i, In i (inf_blks ist) -> bmap (d_blocks d) LBL i <> Some b)) /\ blk_addr b <= pv /\ pv + ZiStmtDU.ZSTRM_SIZE' <= blk_addr b + blk_size b) ->
      implM psegsUS (zliftD raw_malloc raw_free req G0 (fun hk => InflateSync.inflateResetH_m hk ist z) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist_z, rcv) := res in let '(ist', z') := ist_z in
           ZiStmt2DUE.zi_hook_post_e (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m
             errv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st'
             (fun m' L' nb fr => nb = []
                /\ fr = match is_window_blk ist, is_window_blk ist' with Some bw, None => [bw] | _, _ => [] end
                /\ Permutation (inf_blks ist) (fr ++ inf_blks ist')
                /\ (exists st3 W3 h3, ZiSeqR.SEQr ist' st3 /\ (ZiRepU.srep_inf_at_h hk) m' L' HA pv z' st3 S W3 h3
                                      /\ is_check st3 = is_check s')
                /\ InflateCarReq.CARq ist'
                /\ cur_keep m pv m')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 ZiStmtDU.U_INFLATERESET) fc None m (seg_rom psegsUS)).

  Theorem zi_resetH_cur_e_hW : inflateReset_stmtU_cur_e_hW.
  Proof.
    unfold inflateReset_stmtU_cur_e_hW.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv
      errv z ist s' S W h PRE CB SQ RQ SAt CQ CW PAB PVB.
    eapply implM_mono;
      [exact (BrkKeepD.c_brk_keep_zliftD raw_malloc raw_free BrkKeepMalloc.brk_keeps_raw_malloc BrkKeepMalloc.brk_keeps_raw_free
                _ _ _ _ _ _ _ _
                (zi_resetH_curW d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                   FR fc lo ab pv errv z ist s' S W h PRE SQ RQ SAt CQ CW PAB PVB) CB)|].
    intros [[[ist' z'] rcv] d'] st' ms' (H & T). cbv beta iota zeta in H |- *.
    exact (zi_hook_post_e_of_w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H T).
  Qed.
End ZiR2W.
