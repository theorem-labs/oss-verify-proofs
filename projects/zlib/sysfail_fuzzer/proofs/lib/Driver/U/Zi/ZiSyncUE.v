(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateReset Require CursorUbsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq InflateSync InflateInvW.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZSeqSync.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require IS6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZiStmtDU ZiStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiEndWalkU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiEndWalkUProof. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiLawsU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiUpdU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiResetU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiReset2Rep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiSeqR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiCopyWalkULem ZiApiU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog InflateCarReq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require HookRawUProof ZiResetCurWU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmt2DUE HookHdrU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import ZiSyncLemP ZiSyncFinP ZiSync14P.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiSyncLemU ZiSyncFinU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiSyncTailU ZiSyncPostU ZiSyncPostUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require A_closeL.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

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

Local Ltac hidec H := let T := type of H in change (hide T) in H.
Local Ltac tclear H := try clear H.

Section SyncU.
  Context {rc : runConstT}.

  Definition inflateSync_stmtU_eW : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv inp no ao : Z) (errv : word) (inb : list Z) (z : zstrm)
           (ist : inflate_state),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st))
        <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried ->
      ZiRepU.srep_inf m (bmap (d_blocks d) LBL) HA pv z ist ->
      InflateCarReq.CARq ist ->
      InflateCarReq.CARw ist ->
      InflateInvW.WCL ist -> is_bits ist < 40 ->
      pv + ZSTRM_SIZE' <= ab ->
      (exists b, (In b LB \/ (In b LBL /\ forall i, In i (inf_blks ist) -> bmap (d_blocks d) LBL i <> Some b)) /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b) ->
      zi_cursors m pv inp (zlength inb) no ao ->
      bytes_at psegsUS m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^32 ->
      (forall a, inp <= a < inp + zlength inb ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) inp (zlength inb) ->
      inp + zlength inb <= ab ->
      implM psegsUS (zliftD raw_malloc raw_free req_fa G0
                     (fun hk => InflateSync.V14.inflateSync_m ivar_16 hk ist (mkZCall inb 0 z)) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist', zr) := res in
           ZiStmt2DUE.zi_hook_post_e (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m errv
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'
             (fun m' L' nb fr => nb = []
                /\ fr = match is_window_blk ist, is_window_blk ist' with Some bw, None => [bw] | _, _ => [] end
                /\ Permutation (inf_blks ist) (fr ++ inf_blks ist')
                /\ ZiRepU.srep_inf m' L' HA pv (zr_strm zr) ist'
                /\ 0 <= zr_consumed zr <= zlength inb
                /\ zi_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr) no ao
                /\ InflateCarReq.CARq ist')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 U_INFLATESYNC) fc None m (seg_rom psegsUS)).

  Definition inflateSync_stmtU_ck_eW : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv inp no ao : Z) (errv : word) (inb : list Z) (z : zstrm)
           (ist : inflate_state),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st))
        <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried ->
      ZiRepU.srep_inf m (bmap (d_blocks d) LBL) HA pv z ist ->
      InflateCarReq.CARq ist ->
      InflateCarReq.CARw ist ->
      InflateInvW.WCL ist -> is_bits ist < 40 ->
      pv + ZSTRM_SIZE' <= ab ->
      (exists b, (In b LB \/ (In b LBL /\ forall i, In i (inf_blks ist) -> bmap (d_blocks d) LBL i <> Some b)) /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b) ->
      zi_cursors m pv inp (zlength inb) no ao ->
      bytes_at psegsUS m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^32 ->
      (forall a, inp <= a < inp + zlength inb ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) inp (zlength inb) ->
      inp + zlength inb <= ab ->
      (is_wrap ist = 0 -> is_flags ist = -1) ->
      implM psegsUS (zliftD raw_malloc raw_free req_fa G0
                     (fun hk => InflateSync.V14.inflateSync_m ivar_16 hk ist (mkZCall inb 0 z)) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist', zr) := res in
           ZiStmt2DUE.zi_hook_post_e (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m errv
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'
             (fun m' L' nb fr => nb = []
                /\ fr = match is_window_blk ist, is_window_blk ist' with Some bw, None => [bw] | _, _ => [] end
                /\ Permutation (inf_blks ist) (fr ++ inf_blks ist')
                /\ ZiRepU.srep_inf m' L' HA pv (zr_strm zr) ist'
                /\ 0 <= zr_consumed zr <= zlength inb
                /\ zi_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr) no ao
                /\ InflateCarReq.CARq ist')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 U_INFLATESYNC) fc None m (seg_rom psegsUS)).

   
  Local Lemma nodup_map_same : forall {A B} (f : A -> B) (l : list A) x y,
    List.NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
  Proof.
    intros A B f l. induction l as [|a l IH]; intros x y ND Hx Hy E; [destruct Hx|].
    cbn in ND. inversion ND as [|? ? NI ND']; subst.
    destruct Hx as [<-|Hx]; destruct Hy as [<-|Hy]; [reflexivity| | |].
    - exfalso. apply NI. rewrite E. apply in_map. exact Hy.
    - exfalso. apply NI. rewrite <- E. apply in_map. exact Hx.
    - exact (IH x y ND' Hx Hy E).
  Qed.

   
  Local Lemma pb_after_reset : forall (d : DS) (LB LBL LBL' NL : list block) (ist ist' : inflate_state) (fr : list N)
      (pb : block),
    List.NoDup (map blk_id (LB ++ LBL)) ->
    (In pb LB \/ (In pb LBL /\ forall i, In i (inf_blks ist) -> bmap (d_blocks d) LBL i <> Some pb)) ->
    fr = match is_window_blk ist, is_window_blk ist' with Some bw, None => [bw] | _, _ => [] end ->
    match fr with
    | [] => LBL' = LBL
    | [b] => exists blk, bmap (d_blocks d) LBL b = Some blk /\ LBL' = lb_remove (blk_id blk) LBL
    | _ => False
    end ->
    In pb (LB ++ NL ++ LBL').
  Proof.
    intros d LB LBL LBL' NL ist ist' fr pb ND [PL|(PL & EX)] EFR FRL.
    - apply in_or_app. left. exact PL.
    - apply in_or_app. right. apply in_or_app. right.
      destruct fr as [|b [|b2 fr']]; [rewrite FRL; exact PL| | destruct FRL].
      destruct FRL as (blk & Eb & ELB). rewrite ELB.
      assert (BI : In b (inf_blks ist)).
      { destruct (is_window_blk ist) as [bw|] eqn:EW; destruct (is_window_blk ist') as [bw'|]; try discriminate EFR.
        injection EFR as <-. unfold inf_blks. rewrite EW. cbn. right. left. reflexivity. }
      apply A_closeL.lb_remove_inC; [exact PL|].
      intros EID. apply (EX b BI). rewrite Eb. f_equal.
      apply (nodup_map_same blk_id (LB ++ LBL) blk pb ND).
      + apply in_or_app. right. exact (bmap_In _ _ _ _ Eb).
      + apply in_or_app. right. exact PL.
      + symmetry. exact EID.
  Qed.

   
  Local Lemma cur_keep_cursorsU : forall (m : mem) (pv : Z) (m' : mem), ZiResetCurWU.cur_keep m pv m' ->
    forall inp n no ao, zi_cursors m pv inp n no ao -> zi_cursors m' pv inp n no ao.
  Proof.
    intros m pv m' AG inp n no ao (C0 & C8 & C24 & C32). unfold zi_cursors.
    split; [eapply ZdLawsU.rw_cells_agree; [exact C0|]; intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply AG; dlia|].
    split; [eapply ZdLawsU.rw_cells_agree; [exact C8|]; intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply AG; dlia|].
    split; [eapply ZdLawsU.rw_cells_agree; [exact C24|]; intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply AG; dlia|].
    eapply ZdLawsU.rw_cells_agree; [exact C32|]; intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply AG; dlia.
  Qed.

  Lemma zliftD_ret_l : forall {A} (a : A) (d : DS) s Q ms,
    evt psegsUS (Q (a, d) s) ms -> implM psegsUS (zliftD raw_malloc raw_free req_fa G0 (fun _ => ZIface.sret a) d) s Q ms.
  Proof.
    intros A a d s Q ms H.
    apply (proj2 (ZcLift.zliftD_unfold psegsUS raw_malloc raw_free req_fa G0 (fun _ => ZIface.sret a) d a
                    (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) s Q ms eq_refl)).
    change (implM psegsUS (retD a (sd_alloc_n d (d_alloc_n d))) s Q ms).
    replace (sd_alloc_n d (d_alloc_n d)) with d by (destruct d; reflexivity).
    apply implM_ret. exact H.
  Qed.

  Lemma sync_munch_pre : forall (m mX mS : mem) SPz S pv,
    munch [(SPz + -64, SPz); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mX ->
    munch [(S + 156, S + 160); (pv, pv + 24)] mX mS ->
    munch [(SPz + -64, SPz); (S, S + 7176); (pv, pv + 112)] m mS.
  Proof.
    intros m mX mS SPz S pv M1 M2. apply (munch_trans _ m mX mS).
    - eapply munch_weaken; [| exact M1]. subfp.
    - eapply munch_weaken; [| exact M2]. subfp.
  Qed.

   
  Lemma zsync_after_searchU :
    forall (d : DS),
    forall (st : PState),
    forall (LB LBL : list block),
    forall (HA : Z → option Z),
    forall (m : mem),
    forall (ra sp gp tp t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    forall (FRf : bvmap 5 word),
    forall (fc : bv 32),
    forall (lo ab pv inp no ao : Z),
    forall (errv : word),
    forall (inb : list Z),
    forall (z : zstrm),
    forall (ist : inflate_state),
    let L : N → option block := LibBlkMap.bmap (@d_blocks bptr zt zobj d) LBL in
    forall (SR : ZiRepU.srep_inf m L HA pv z ist),
    forall (CQ : InflateCarReq.CARq ist),
    forall (CW : InflateCarReq.CARw ist),
    forall (WC : InflateInvW.WCL ist),
    forall (BITS : is_bits ist < 40),
    forall (PVAB : pv + 112 <= ab),
    forall (pb : block),
    forall (PB0 : blk_addr pb <= pv),
    forall (PB1 : pv + 112 <= blk_addr pb + blk_size pb),
    forall (m1 : mem),
    forall (CNI : rw_cells psegsUS m1 (pv + 0) [C8 (Z_to_bv 64 inp)]),
    forall (CAI : rw_cells psegsUS m1 (pv + 8) [C4 (Z_to_bv 64 (@ZIface.zlength Z inb))]),
    forall (CNO : rw_cells psegsUS m1 (pv + 24) [C8 (Z_to_bv 64 no)]),
    forall (CAO : rw_cells psegsUS m1 (pv + 32) [C4 (Z_to_bv 64 ao)]),
    forall (INR : @Forall Z (λ b : Z, 0 <= b < 256) inb),
    forall (INL : @ZIface.zlength Z inb < 2 ^ 32),
    forall (INAP : ∀ a : Z, inp <= a < inp + @ZIface.zlength Z inb → ¬ DslSpec.LibRepP.fp_strm pv a ∧ ¬ DslSpec.LibRepP.fp_blks L (inf_blks ist) a),
    forall (INRR : rclient_range (LB ++ LBL) (@bv_unsigned 64 sp) inp (@ZIface.zlength Z inb)),
    forall (INAB : inp + @ZIface.zlength Z inb <= ab),
    forall (CKTIE : hide (is_wrap ist = 0 → is_flags ist = -1)),
    forall (RC : - 2 ^ 31 <= Z_OK < 2 ^ 31 ∧ - 2 ^ 31 <= Z_DATA_ERROR < 2 ^ 31),
    forall (HP : @RHEAP rc st (LB ++ LBL) m),
    forall (AUX : @rauxv_ok rc m ab),
    forall (MI : mem_inv psegsUS m1),
    forall (ATL : @ATOP rc <= lo),
    forall (LOSP : lo + 16384 <= @bv_unsigned 64 sp),
    forall (SPAB : @bv_unsigned 64 sp <= ab),
    forall (AB : ab <= 2 ^ 47),
    forall (SP16 : @bv_unsigned 64 sp mod 16 = 0),
    forall (TP : tp = Z_to_bv 64 RATP),
    forall (RAE : @bv_unsigned 64 ra mod 2 = 0),
    forall (FRM : frm0 fc),
    forall (st' : inflate_state),
    forall (S W h0 : Z),
    forall (SQ : InflateIeq.SEQ ist st'),
    forall (RQ : ZiSeqR.rqp st' = ZiSeqR.rqp ist),
    forall (SAt : ZiRepU.srep_inf_at m L HA pv z st' S W h0),
    forall (ZST : rw_cells psegsUS m1 (pv + 56) [C8 (Z_to_bv 64 S)]),
    forall (ZOP : rw_cells psegsUS m1 (pv + 80) [C8 (Z_to_bv 64 0)]),
    forall (ISTRM : rw_cells psegsUS m1 S [C8 (Z_to_bv 64 pv)]),
    forall (IMODE : rw_cells psegsUS m1 (S + 8) [C4 (Z_to_bv 64 (is_mode ist))]),
    forall (WRS : wr_at psegsUS m1 S 7176),
    forall (S8 : S mod 8 = 0),
    forall (SHI : S + 7176 <= 2 ^ 47),
    forall (PV0 : 0 < pv),
    forall (PV8 : pv mod 8 = 0),
    forall (PVH : pv + 2 ^ 8 <= 2 ^ 64),
    forall (MR : 16180 <= is_mode ist <= 16211),
    forall (EMD : is_mode st' = is_mode ist),
    forall (ESB : is_self_blk st' = is_self_blk ist),
    forall (EWB : is_window_blk st' = is_window_blk ist),
    forall (NLT : 0 <= @ZIface.zlength Z inb),
    forall (SC : IS6.is6_scalars m S {| ISLayout.q_strm := pv; ISLayout.q_window := W |} (iset_head st' h0)),
    forall (SA : IS6.is6_arrays m S st'),
    forall (RG : ZiRepU.isk_ranges st'),
    forall (BLK : ZiRepU.isk_blocks_hz HookHdrU.HOOK_HDR L st' S W),
    forall (APt : ZiRepU.isk_apart pv S W st'),
    forall (IV : ZiRepU.isk_inv st' S W),
    forall (IBL : ∀ (b : N) (blk : block), @In N b (inf_blks ist) → L b = @Some block blk → @In block blk LBL),
    forall (sb : block),
    forall (SBL : @In block sb LBL),
    forall (SB0 : blk_addr sb <= S),
    forall (SB1 : S + 7176 <= blk_addr sb + blk_size sb),
    forall (BR0 : 0 < blk_addr sb),
    forall (BR1 : blk_addr sb mod 16 = 0),
    forall (BR2 : 0 <= blk_size sb),
    forall (BR3 : blk_addr sb + blk_size sb <= @ATOP rc),
    forall (PBin : @In block pb (LB ++ LBL)),
    forall (PR4 : blk_addr pb + blk_size pb <= @ATOP rc),
    forall (PVF : pv + 112 <= @bv_unsigned 64 sp + -64 ∨ @bv_unsigned 64 sp <= pv),
    forall (INF : inp + @ZIface.zlength Z inb <= @bv_unsigned 64 sp + -64 ∨ @bv_unsigned 64 sp <= inp),
    forall (INP0 : 0 < inp),
    forall (INTOP : inp + @ZIface.zlength Z inb < 2 ^ 64),
    forall (SF : S + 7176 <= @bv_unsigned 64 sp + -64),
    forall (PVSa : pv + 112 <= S ∨ S + 7176 <= pv),
    forall (XS : ∀ a : Z, S <= a < S + 7176 → DslSpec.LibRepP.fp_blks L (inf_blks ist) a),
    forall (IBLE : inf_blks st' = inf_blks ist),
    forall (FPB : ∀ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks L (inf_blks st') a → 0 <= a < 2 ^ 64 ∧ ¬ @bv_unsigned 64 sp + -64 <= a < @bv_unsigned 64 sp),
    forall (Emode : is_mode st' = is_mode ist),
    forall (Elast : is_last st' = is_last ist),
    forall (Ewrap : is_wrap st' = is_wrap ist),
    forall (Ehd : is_havedict st' = is_havedict ist),
    forall (Eflags : is_flags st' = is_flags ist),
    forall (Edmax : is_dmax st' = is_dmax ist),
    forall (Etotal : is_total st' = is_total ist),
    forall (Ehead : is_head st' = is_head ist),
    forall (Ewbits : is_wbits st' = is_wbits ist),
    forall (Ewsize : is_wsize st' = is_wsize ist),
    forall (Ewhave : is_whave st' = is_whave ist),
    forall (Ewnext : is_wnext st' = is_wnext ist),
    forall (Ewblk : is_window_blk st' = is_window_blk ist),
    forall (Ehold : is_hold st' = is_hold ist),
    forall (Ebits : is_bits st' = is_bits ist),
    forall (Elc : is_lencode st' = is_lencode ist),
    forall (Edc : is_distcode st' = is_distcode ist),
    forall (Enext : is_next st' = is_next ist),
    forall (Esane : is_sane st' = is_sane ist),
    forall (Eback : is_back st' = is_back ist),
    forall (Eself : is_self_blk st' = is_self_blk ist),
    forall (BRG : 0 <= is_bits ist < 2 ^ 32),
    forall (CKF : Inflate.inflateStateCheck ist = false),
    forall (CBITS : MemRel.cell Segs6u.s6u_segs m (S + 104) 4 (is_bits ist)),
    forall (BTC : rw_cells psegsUS m1 (S + 104) [C4 (Z_to_bv 64 (is_bits ist))]),
    forall (CHAVE : MemRel.cell Segs6u.s6u_segs m (S + 156) 4 (is_have st')),
    forall (HVC : rw_cells psegsUS m1 (S + 156) [C4 (Z_to_bv 64 (is_have st'))]),
    forall (HVR : 0 <= is_have st' < 2 ^ 32),
    forall (SAT_FR : ∀ (m' : mem) (s : inflate_state), munch [(@bv_unsigned 64 sp + -64, @bv_unsigned 64 sp)] m m' → inf_blks s = inf_blks st' → ZiRepU.srep_inf_at m L HA pv z s S W h0 → ZiRepU.srep_inf_at m' L HA pv z s S W h0),
    forall (PREh : hide (@zi_hook_pre rc d st LB LBL m errv ra sp tp fc lo ab)),
    forall (CBh : hide (Malloc.c_brk (Malloc.s_ctx (ps_m st)) ≠ Malloc.BrkUntried)),
    forall (RESETh : hide (@ZiResetCurWU.inflateReset_stmtU_cur_e_hW rc ZRepU.HK_FA req_fa)),
    forall (NDBh : hide (@List.NoDup bptr (@map block bptr blk_id (LB ++ LBL)))),
    forall (PBnwh : hide (@In block pb LB ∨ @In block pb LBL ∧ ∀ i : N, @In N i (inf_blks ist) → LibBlkMap.bmap (@d_blocks bptr zt zobj d) LBL i ≠ @Some block pb)),
    forall (INBB : 0 <= inp ∧ inp + Z.of_nat (@length Z inb) <= 2 ^ 64),
    forall (INBh : hide (bytes_at psegsUS m inp (to_bytes inb))),
    forall (MU : munch [(@bv_unsigned 64 sp + -64, @bv_unsigned 64 sp)] m m1),
    forall (WM : wmono psegsUS m m1),
    forall (ST : stk psegsUS m1 lo (@bv_unsigned 64 sp + -64)),
    forall (junk : list byte),
    forall (FR : rw_cells psegsUS m1 (@bv_unsigned 64 sp + -64) [CB 16 (@firstn byte 16 (@firstn byte 24 (@firstn byte 32 (@firstn byte 40 (@firstn byte 48 (@firstn byte 56 junk)))))); C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (B0 : 16180 <= is_mode ist),
    forall (B1 : is_mode ist <= 16211),
    forall (NBUF : (@ZIface.zlength Z inb =? 0) && (is_bits ist <? 8) = false),
    forall (mX : mem),
    forall (g : Z),
    forall (w3 w4 w6 w7 wt0 : word),
    forall (junkX : list byte),
    forall (MUX : munch [(@bv_unsigned 64 sp + -64, @bv_unsigned 64 sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mX),
    forall (WMX : wmono psegsUS m mX),
    forall (MIX : mem_inv psegsUS mX),
    forall (STX : stk psegsUS mX lo (@bv_unsigned 64 sp + -64)),
    forall (FRX : rw_cells psegsUS mX (@bv_unsigned 64 sp + -64) [CB 16 junkX; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (SAX : ZiRepU.srep_inf_at mX L HA pv z (pre_sync st') S W h0),
    forall (EGX : is_have (pre_sync st') = g),
    forall (RGX : 0 <= g < 2 ^ 32),
    forall (CNIX : rw_cells psegsUS mX (pv + 0) [C8 (Z_to_bv 64 inp)]),
    forall (CAIX : rw_cells psegsUS mX (pv + 8) [C4 (Z_to_bv 64 (@ZIface.zlength Z inb))]),
    forall (CNOX : rw_cells psegsUS mX (pv + 24) [C8 (Z_to_bv 64 no)]),
    forall (CAOX : rw_cells psegsUS mX (pv + 32) [C4 (Z_to_bv 64 ao)]),
    forall (INBX : bytes_at psegsUS mX inp (to_bytes inb)),
    forall (HVX0 : rw_cells psegsUS mX (S + 156) [C4 (Z_to_bv 64 g)]),
    forall (NL0 : 0 <= @ZIface.zlength Z inb),
    ∀ (G N : Z) (u4 u5 u6 u7 ut0 ut1 : word), InflateSync.syncsearch_loop inb g 0 = (G, N) → 0 <= G < 2 ^ 32 → 0 <= N <= @ZIface.zlength Z inb → evt psegsUS (λ ms' : machine_state, @implM PState psegsUS (inflate_state * ZRet * DS) (@zliftD PState bptr zt zobj raw_malloc raw_free (inflate_state * ZRet) req_fa G0 (λ hk : zhooks zghost, @InflateSync.V14.inflateSync_m ivar_16 zghost hk ist {| zc_input := inb; zc_avail_out := 0; zc_strm := z |}) d) st (λ (r : inflate_state * ZRet * DS) (st'0 : PState) (ms'0 : machine_state), let '(ist', zr, d') := r in @ZiStmt2DUE.zi_hook_post_e rc (λ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks L (inf_blks ist) a) d st LB LBL m errv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'0 (λ (m' : mem) (L' : BinNums.N → option block) (nb : list (BinNums.N * (bptr * Z))) (fr : list BinNums.N), nb = [] ∧ fr = match is_window_blk ist with | @Some _ bw => match is_window_blk ist' with | @Some _ _ => [] | @None _ => [bw] end | @None _ => [] end ∧ @Permutation BinNums.N (inf_blks ist) (fr ++ inf_blks ist') ∧ ZiRepU.srep_inf m' L' HA pv (zr_strm zr) ist' ∧ 0 <= zr_consumed zr <= @ZIface.zlength Z inb ∧ zi_cursors m' pv (inp + zr_consumed zr) (@ZIface.zlength Z inb - zr_consumed zr) no ao ∧ InflateCarReq.CARq ist') ms'0) ms') (MS (@bvmap_set 5 word 6 ut1 (@bvmap_set 5 word 5 ut0 (@bvmap_set 5 word 17 u7 (@bvmap_set 5 word 16 u6 (@bvmap_set 5 word 15 u5 (@bvmap_set 5 word 14 u4 (@bvmap_set 5 word 13 (Z_to_bv 64 N) (@bvmap_set 5 word 11 (sx32 (Z_to_bv 64 G)) (@TNode word (@TNode word (@TNode word (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word t6) (@TEmpty word)) (@Some word (sx32 (Z_to_bv 64 (@ZIface.zlength Z inb)))) (@TEmpty word)) (@Some word t2) (@TNode word (@TEmpty word) (@Some word s7) (@TEmpty word))) (@Some word gp) (@TNode word (@TNode word (@TEmpty word) (@Some word s3) (@TEmpty word)) (@Some word (sx32 (Z_to_bv 64 g))) (@TNode word (@TEmpty word) (@Some word s11) (@TEmpty word)))) (@Some word ra) (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word w7) (@TEmpty word)) (@Some word (Z_to_bv 64 S)) (@TNode word (@TEmpty word) (@Some word s9) (@TEmpty word))) (@Some word wt0) (@TNode word (@TNode word (@TEmpty word) (@Some word s5) (@TEmpty word)) (@Some word w3) (@TNode word (@TEmpty word) (@Some word t4) (@TEmpty word))))) (@None word) (@TNode word (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word w6) (@TEmpty word)) (@Some word s0) (@TNode word (@TEmpty word) (@Some word s8) (@TEmpty word))) (@Some word tp) (@TNode word (@TNode word (@TEmpty word) (@Some word s4) (@TEmpty word)) (@Some word (Z_to_bv 64 inp)) (@TNode word (@TEmpty word) (@Some word t3) (@TEmpty word)))) (@Some word (Z_to_bv 64 (@bv_unsigned 64 sp + -64))) (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word s2) (@TEmpty word)) (@Some word (Z_to_bv 64 pv)) (@TNode word (@TEmpty word) (@Some word s10) (@TEmpty word))) (@Some word t1) (@TNode word (@TNode word (@TEmpty word) (@Some word s6) (@TEmpty word)) (@Some word w4) (@TNode word (@TEmpty word) (@Some word t5) (@TEmpty word)))))))))))))) FRf (Z_to_bv 64 (addr! (AddrUS.f_inflateSync + 0x230))) fc (@None word) mX (seg_rom psegsUS)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FRf fc lo ab pv inp no ao errv inb z ist L SR CQ CW WC BITS PVAB pb PB0 PB1 m1 CNI CAI CNO CAO INR INL INAP INRR INAB CKTIE RC HP AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM st' S W h0 SQ RQ SAt ZST ZOP ISTRM IMODE WRS S8 SHI PV0 PV8 PVH MR EMD ESB EWB NLT SC SA RG BLK APt IV IBL sb SBL SB0 SB1 BR0 BR1 BR2 BR3 PBin PR4 PVF INF INP0 INTOP SF PVSa XS IBLE FPB Emode Elast Ewrap Ehd Eflags Edmax Etotal Ehead Ewbits Ewsize Ewhave Ewnext Ewblk Ehold Ebits Elc Edc Enext Esane Eback Eself BRG CKF CBITS BTC CHAVE HVC HVR SAT_FR PREh CBh RESETh NDBh PBnwh INBB INBh MU WM ST junk FR B0 B1 NBUF mX g w3 w4 w6 w7 wt0 junkX MUX WMX MIX STX FRX SAX EGX RGX CNIX CAIX CNOX CAOX INBX HVX0 NL0.
    pose proof (@ATOP_lo rc) as AL.
    pose proof (@ATOP_hi rc) as AH.
          intros G N u4 u5 u6 u7 ut0 ut1 ESS RGG RNN.
          clear HVX0.
          assert (NR32 : 0 <= N < 2^32) by (clear - RNN INL; dlia).

          tclear SR; tclear INAP; tclear INRR; tclear INR; tclear ZST; tclear ZZA; tclear ZZF; tclear ZOP; tclear ISTRM; tclear IMODE;
          tclear SLO; tclear MR; tclear EMD; tclear ESB; tclear EWB; tclear SC; tclear SA; tclear RG; tclear BLK; tclear APt; tclear IV;
          tclear BR0; tclear BR1; tclear BR2; tclear BR3; tclear INF; tclear IBLE; tclear FPB;
          tclear Elast; tclear Ehd; tclear Edmax; tclear Etotal; tclear Ehead; tclear Ewsize; tclear Ewhave; tclear Ewnext;
          tclear Elc; tclear Edc; tclear Enext; tclear Esane; tclear Eback; tclear Eself; tclear CBITS; tclear CHAVE; tclear HVR;
          tclear SAT_FR; tclear INBB; tclear INBh; tclear SAt; tclear CNI; tclear CAI; tclear CNO; tclear CAO; tclear BTC; tclear HVC;
          tclear MU; tclear WM; tclear MI; tclear ST; tclear FR; tclear PV8; tclear S8; tclear HP; tclear IBL; tclear AUX.

          pose proof SAX as (ZSX & _ & SCX & _ & _ & RGX2 & _ & WRX & _ & _).
          destruct WRX as (WRSX & _). unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in WRSX.
          pose proof (IS6.is6_have _ _ _ _ SCX) as CHX. cbn [is_have iset_head] in CHX. rewrite EGX in CHX.
          assert (HVX : rw_cells psegsUS mX (S + 156) [C4 (Z_to_bv 64 g)]) by (eapply ZiUpdU.cell_rw_C4; [exact CHX| exact WRSX| dlia| dlia]).
          pose proof ZSX as (_ & _ & _ & _ & TINX & TOUTX & _).
          assert (TOR : 0 <= zs_total_out z < 2^64).
          { pose proof ZSX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RTO & _). exact RTO. }
          clear CHX SCX RGX2 WRSX ZSX.
          assert (MUXh : hide (munch [(bv_unsigned sp + -64, bv_unsigned sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mX)) by exact MUX.
          assert (WMXh : hide (wmono psegsUS m mX)) by exact WMX. clear MUX WMX.
          assert (SAXh : hide (ZiRepU.srep_inf_at mX L HA pv z (pre_sync st') S W h0)) by exact SAX. clear SAX.
          pose proof (munch_refl [(S + 156, S + 160); (pv, pv + 24)] mX) as MUB1. pose proof (wmono_refl psegsUS mX) as WMB1.

          zstep. zstep. zstep. zstep. zstep. zstep. zstep.

          zstep. br_f_by B11 ltac:(rewrite ?land32_small in B11 by dlia; rewrite ?land64_id in B11 by dlia; dlia).

          zstep. zstep. zstep. zstep.
          rewrite (proj2 (Z.ltb_lt 0 inp)) by dlia. rewrite (land32_small N NR32).
          rewrite (land64_id (inp + N)) by dlia. rewrite (proj2 (Z.ltb_ge (inp + N) 1)) by dlia.
          if_cases B12; [exfalso; vm_compute in B12; discriminate B12|].

          zstep. zstep. zstep. zstep. zstep. zstep.

          pattern N at 1 in TINX.
          match type of TINX with ?P _ => apply (fun H : P N => @eq_rect_r Z N P H _ (land32_small N NR32)) in TINX end.
          cbv beta in TINX.

          zstep. if_cases KG4; zify_cond KG4.
          -
            zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
            release_frame FRX STX (bv_unsigned sp). zstep. zstep.
            apply evt_done.
            assert (G4 : G <> 4) by (intros E; apply KG4; rewrite E; reflexivity).
            assert (ESm : InflateSync.syncsearch (is_have (pre_sync ist)) inb = (G, N))
              by (unfold InflateSync.syncsearch; rewrite <- (pre_sync_have ist st' SQ), EGX; exact ESS).
            unfold zliftD. apply ZiCopyWalkULem.implM_getD'. cbv beta.
            rewrite (sync14_miss _ (hooksD req_fa G0) ist inb z _ G N CKF NBUF ESm G4).
            cbv beta iota. cbn [zg_log rev replayD zg_tick].
            apply ZiCopyWalkULem.implM_ret_then. apply ZiCopyWalkULem.implM_modify_ret'. apply evt_done.
            cbv beta iota. cbn [zr_rc zr_consumed zr_strm].
            unfold hide in MUXh, WMXh, PREh, SAXh.
            pose proof (sync_munch_pre m mX _ (bv_unsigned sp) S pv MUXh MUB1) as MUT.
            pose proof (wmono_trans psegsUS m mX _ WMXh WMB1) as WMT.
            destruct (pre_sync_keep ist) as (_ & _ & _ & _ & _ & _ & ESk & EWk).
            eapply ZiSyncPostUE.sync_post_nohook_e with (S := S) (sb := sb) (pb := pb) (errv := errv);
              [exact PREh| exact CBh| exact SBL| exact SB0| exact SB1| exact XS| exact PBin| exact PB0| exact PB1| exact MUT| exact WMT
              | exact MIX| exact STX| exact (proj2 RC)|].
            unfold sync14_s, sync14_z.
            split; [reflexivity|].
            split; [cbn [is_window_blk iset_have]; rewrite EWk; destruct (is_window_blk ist); reflexivity|].
            split; [unfold inf_blks; cbn [is_window_blk is_self_blk iset_have]; rewrite EWk, ESk; apply Permutation_refl|].
            split.
            { exists (iset_have (pre_sync st') G). split; [split; [apply pre_sync_seq; exact SQ| rewrite !pre_sync_rq; exact RQ]|].
              exists S, W, h0.
              eapply srep_at_have_tinU; [exact SAXh| exact MUB1| exact WMB1| exact RGG| exact NR32| exact HVX| exact CNIX| exact CAIX| exact TINX]. }
            split; [exact RNN|].
            split; [| apply pre_sync_carq; exact CQ].
            unfold zi_cursors. split; [|split; [|split]].
            + exact CNIX.
            + eapply rw_C4_recastU; [exact CAIX| exact (avail_sub_mod _ _ RNN INL)| clear - PV0; dlia| clear - PVH; dlia].
            + exact CNOX.
            + exact CAOX.
          -
            assert (EG4 : G = 4) by exact (got_eq4 G RGG KG4). subst G.
            unfold hide in SAXh.
            pose proof (srep_at_have_tinU mX _ L HA pv z (pre_sync st') S W h0 4 N _ _ SAXh MUB1 WMB1
                          ltac:(vm_compute; split; [discriminate| reflexivity]) NR32 HVX CNIX CAIX TINX) as SA2.
            match type of MUB1 with munch _ _ ?mm => first [rename mm into mS | set (mS := mm) in *] end.
            remember (iset_have (pre_sync st') 4) as ss4 eqn:Ess4.
            pose proof SA2 as (_ & _ & SC2 & _ & _ & RG2 & _ & WR2 & _ & _).
            destruct WR2 as (WRS2 & _). unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in WRS2.
            pose proof (IS6.is6_flags _ _ _ _ SC2) as CFL. cbn [is_flags iset_head] in CFL.
            match type of CFL with MemRel.cell _ ?mm _ _ _ =>
              assert (FLC : rw_cells psegsUS mm (S + 28) [C4 (Z_to_bv 64 (is_flags ss4))]) by (eapply ZiUpdU.cell_rw_C4; [exact CFL| exact WRS2| dlia| dlia])
            end.
            assert (RFL : -2^31 <= is_flags ss4 < 2^31) by (pose proof RG2 as (_ & _ & _ & _ & X & _); exact X).
            assert (EFL : is_flags ss4 = is_flags (pre_sync ist)).
            { rewrite Ess4. cbn [is_flags iset_have].
              destruct (pre_sync_keep ist) as (_ & F1 & _). destruct (pre_sync_keep st') as (_ & F2 & _).
              rewrite F1, F2. exact Eflags. }
            clear CFL SC2 RG2 WRS2.
            assert (SA2h : hide (ZiRepU.srep_inf_at mS L HA pv (ZIface.zs_set_total_in (ZIface.wrap64 (zs_total_in z + N)) z) ss4 S W h0))
              by exact SA2. clear SA2.
            assert (MUB1h : hide (munch [(S + 156, S + 160); (pv, pv + 24)] mX mS)) by exact MUB1.
            assert (WMB1h : hide (wmono psegsUS mX mS)) by exact WMB1. clear MUB1 WMB1.

            zstep. rewrite (Stdio_pure.sx32_small (is_flags ss4)) by dlia. zstep. zstep. zstep.
            apply evt_done.

            unfold hide in RESETh, PREh, MUXh, WMXh, MUB1h, WMB1h, SA2h, CKTIE.
            assert (ESm : InflateSync.syncsearch (is_have (pre_sync ist)) inb = (4, N))
              by (unfold InflateSync.syncsearch; rewrite <- (pre_sync_have ist st' SQ), EGX; exact ESS).
            destruct (pre_sync_keep ist) as (_ & EFk & EWRk & ECk & _ & EWbk & ESk & EWk).
            assert (CK2 : Inflate.inflateStateCheck (sync14_s ist 4) = false) by exact (pre_sync_ck ist).
            assert (WN2 : is_wbits (sync14_s ist 4) = 0 -> is_window_blk (sync14_s ist 4) = None).
            { unfold sync14_s. cbn [is_wbits is_window_blk iset_have]. rewrite EWbk, EWk. intros W0. exact (proj2 (proj2 (WC W0))). }
            destruct (sync14_reset_run (sync14_s ist 4) (sync14_z z N) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) CK2 WN2)
              as (s3m & z3 & g3 & ER & EGS & EGC & WN3).
            assert (EG3 : g3 = mkG (zg_tick g3) (d_sched32 d) (d_cfg d) (zg_log g3)).
            { revert EGS EGC. destruct g3 as [tk sc cf lg]. cbn. intros EGS EGC. rewrite EGS, EGC. reflexivity. }
            pose proof (sync14_hit ist inb z N _ s3m z3 Z_OK g3 CKF NBUF ESm ER WN3) as EH.

            pose proof (sync_munch_pre m mX mS (bv_unsigned sp) S pv MUXh MUB1h) as MUT.
            pose proof (wmono_trans psegsUS m mX mS WMXh WMB1h) as WMT.
            assert (SQ2 : InflateIeq.SEQ (sync14_s ist 4) ss4) by (rewrite Ess4; apply pre_sync_seq; exact SQ).
            assert (RQ2 : ZiSeqR.rqp ss4 = ZiSeqR.rqp (sync14_s ist 4))
              by (rewrite Ess4; unfold sync14_s; rewrite !pre_sync_rq; exact RQ).
            assert (ECH2 : is_check ss4 = is_check st').
            { rewrite Ess4. cbn [is_check iset_have]. destruct (pre_sync_keep st') as (_ & _ & _ & EC & _). exact EC. }
            assert (USPc : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp + -64).
            { pose proof (bv_unsigned_in_range _ sp) as R. change (bv_modulus 64) with (2^64) in R.
              rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64). apply Z.mod_small.
              clear - R ATL LOSP AL. dlia. }

            eapply (ZcLift.zliftD_seq psegsUS raw_malloc raw_free req_fa G0
                      (fun hk => InflateSync.inflateResetH_m hk (sync14_s ist 4) (sync14_z z N))
                      (fun _ _ => ZIface.sret (sync14_fin (is_flags (pre_sync ist)) s3m,
                                               ZIface.mkZRet N [] (sync14_zfin (sync14_z z N) z3) Z_OK))
                      (fun hk => InflateSync.V14.inflateSync_m ivar_16 hk ist (mkZCall inb 0 z)) d
                      (s3m, z3, Z_OK) g3 _ (zg_tick g3) []).
            + exact ER.
            + cbn [app]. rewrite <- EG3. exact EH.
            + reflexivity.
            +
              eapply RESETh with (s' := ss4) (S := S) (W := W) (h := h0).
              * eapply (ZiSyncPostU.sync_pre_call d st LB LBL m mS errv ra sp tp _ fc lo ab pv S sb pb PREh SBL SB0 SB1 PBin PB0 PB1
                          MUT WMT MIX STX).
                vm_compute. reflexivity.
              * exact CBh.
              * exact SQ2.
              * exact RQ2.
              * exact SA2h.
              * unfold sync14_s. apply pre_sync_carq. exact CQ.
              * unfold sync14_s. apply pre_sync_carw. exact CW.
              * unfold ZSTRM_SIZE'. exact PVAB.
              * exists pb. unfold ZSTRM_SIZE'. split; [|exact (conj PB0 PB1)].
                unfold hide in PBnwh. unfold sync14_s, inf_blks. cbn [is_window_blk is_self_blk iset_have].
                rewrite EWk, ESk. exact PBnwh.
            +
              intros d1 st1 ms1 POST1. cbv beta iota zeta in POST1.
              destruct POST1 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m3
                                 & nb & NL & fr & LBL' & -> & CB3 & FRM' & RCr & ED1 & TK1 & NBR & ND1 & LBRn & LBR' & FRL & HP3 & SO3 & AEF3
                                 & MI3 & ST3 & ERR3 & AUX3 & PR3 & ENB & EFR & PERM3
                                 & (st3 & W3 & h3 & (SQ3 & RQ3) & SAt3 & ECH3) & CQ3 & CK3).
              rewrite USPc in ST3, PR3.
              apply zliftD_ret_l.
              rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even (symaddr ((AddrUS.f_inflateSync + 0x28c)%Z)) ltac:(dlia) eq_refl).

              destruct (sync14_reset_facts (sync14_s ist 4) (sync14_z z N) _ s3m z3 Z_OK g3 CK2 ER) as (NX3 & ECK3s).
              assert (ECK3 : is_check s3m = is_check ist)
                by (rewrite ECK3s; unfold sync14_s; cbn [is_check iset_have]; exact ECk).
              pose proof SAt3 as (ZSr3 & _ & _ & _ & _ & RG3 & BLK3 & _ & APt3 & IV3).
              pose proof BLK3 as (GS3 & _).
              assert (IBL3 : forall b blk, In b (inf_blks st3) -> bmap (d_blocks d1) (NL ++ LBL') b = Some blk -> In blk (NL ++ LBL'))
                by (intros b blk _ Lb; exact (bmap_In _ _ _ _ Lb)).
              destruct (ZiUpdU.struct_blk _ (NL ++ LBL') st3 S GS3 IBL3) as (sb3 & SBL3 & SB30 & SB31). unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in SB31.
              assert (WZ3 : is_wbits st3 = 0 -> W3 = 0).
              { intros W0. destruct IV3 as (_ & _ & _ & WE & _). apply WE.
                destruct (ZiUpdU.seq_core3 s3m st3 SQ3) as (_ & _ & EWB3). rewrite EWB3.
                apply WN3. pose proof SQ3 as (CORE3 & _). unfold InflateIeq.icoreq in CORE3.
                injection CORE3 as _ _ _ _ _ _ _ _ Ewb3 _ _ _ _ _ _ _ _ _ _ _ _. rewrite <- Ewb3. exact W0. }

              assert (FR3 : rw_cells psegsUS m3 (bv_unsigned sp + -64) [CB 16 junkX; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
              { eapply rpres_rw_cells; [exact PR3| exact FRX| left; cbn [cells_size csize]; dlia|].
                cbn [cells_size csize]. intros a Ha [Xa|Xa].
                - unfold fp_strm, DslZlib.SIZEOF_z_stream in Xa. cbn in Xa. clear - Ha Xa PVF. dlia.
                - destruct Xa as (b & blk & Hb & Lb & Hab).
                  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk
                                (proj1 PREh) (in_or_app _ _ _ (or_intror (bmap_In _ _ _ _ Lb)))) as (R0 & _ & _ & R4 & _).
                  clear - Ha Hab R0 R4 ATL LOSP AL. dlia. }

              pose proof (cur_keep_cursorsU mS pv m3 CK3) as CURK.
              assert (CUR2 : zi_cursors mS pv (inp + N) (ZIface.zlength inb - N) no ao).
              { unfold zi_cursors. split; [|split; [|split]].
                - exact CNIX.
                - eapply rw_C4_recastU; [exact CAIX| exact (avail_sub_mod _ _ RNN INL)| clear - PV0; dlia| clear - PVH; dlia].
                - exact CNOX.
                - exact CAOX. }
              pose proof (CURK _ _ _ _ CUR2) as (CNI3 & CAI3 & CNO3 & CAO3).

              eapply (ZiSyncTailU.sync_tail14U _ m3 _ HA pv S W3 h3 lo (is_flags ss4) z3 st3 FR' fc' ra sp gp tp
                        t0' t1' t2' s0 s1 _ a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' _ _ junkX
                        SAt3 MI3 ST3 FR3 ATL ltac:(clear - LOSP; dlia) ltac:(clear - SF; dlia) ltac:(clear - PVF; dlia) WZ3 RFL).
              intros mF msF -> MUF WMF MIF STF SAF.

              assert (ETI : bv_unsigned (Z_to_bv 64 (zs_total_in z + N)) = zs_total_in (sync14_z z N))
                by (pose proof (tin_wrap (zs_total_in z) N NR32) as T; rewrite (land32_small N NR32) in T; rewrite T; reflexivity).
              assert (ETO : bv_unsigned (Z_to_bv 64 (zs_total_out z)) = zs_total_out (sync14_z z N)).
              { rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
                rewrite Z.mod_small by exact TOR. reflexivity. }
              rewrite ETI, ETO in SAF.

              assert (CKT : sync14_w (is_flags ss4) s3m <> 0 -> is_check st3 = is_check s3m).
              { intros WNZ. rewrite ECK3.
                assert (FLN : is_flags ist <> -1).
                { intros E. apply WNZ. unfold sync14_w. rewrite EFL, EFk, E. reflexivity. }
                assert (WRN : is_wrap ist <> 0) by (intros E; exact (FLN (CKTIE E))).
                assert (LCi : InflateIeq.live_check ist = true) by (apply ZSeqSync.live_check_wrap_flags; assumption).

                pose proof SQ as (_ & CKi & _). specialize (CKi LCi).

                rewrite ECH3, ECH2. exact CKi. }
              assert (SQF : InflateIeq.SEQ (sync14_fin (is_flags ss4) s3m) (sync14_fin (is_flags ss4) st3))
                by (apply sync14_fin_seq; [exact SQ3| exact WN3| exact NX3| exact CKT]).
              rewrite EFL in SQF, SAF.
              assert (SRF : ZiRepU.srep_inf mF (bmap (d_blocks d1) (NL ++ LBL')) HA pv (sync14_zfin (sync14_z z N) z3)
                              (sync14_fin (is_flags (pre_sync ist)) s3m)).
              { exists (sync14_fin (is_flags (pre_sync ist)) st3).
                split; [split; [exact SQF| rewrite !sync14_fin_rq; exact RQ3]|].
                exists S, W3, h3. exact SAF. }

              assert (CURF : zi_cursors mF pv (inp + N) (ZIface.zlength inb - N) no ao).
              { unfold zi_cursors. split; [|split; [|split]];
                  (eapply rw_cells_transport; [eassumption| exact MUF| exact WMF| cbn [disjoint_from]; simpl_sizes; dlia]). }
              cbv beta iota. cbn [zr_rc zr_consumed zr_strm].
              assert (PBin3 : In pb (LB ++ NL ++ LBL')).
              { unfold hide in NDBh, PBnwh.
                refine (pb_after_reset d LB LBL LBL' NL (sync14_s ist 4) _ fr pb NDBh _ EFR FRL).
                unfold sync14_s, inf_blks. cbn [is_window_blk is_self_blk iset_have]. rewrite EWk, ESk. exact PBnwh. }
              eapply (ZiSyncPostUE.sync_post_hit_e d d1 st st1 LB LBL LBL' NL m mS m3 mF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                        FR' fc fc' lo ab pv S (bv_unsigned sp + -64) errv ist (sync14_s ist 4) nb fr sb3 pb _
                        t0' t1' t2' (Z_to_bv 64 0) a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
                        PREh PBin3 PB0 PB1 XS MUT WMT);
                [ unfold sync14_s, inf_blks; cbn [is_window_blk is_self_blk iset_have]; rewrite EWk, ESk; reflexivity
                | clear; dlia | exact CB3 | exact FRM' | exact ED1 | exact TK1 | exact NBR | exact ND1 | exact LBRn | exact LBR' | exact FRL
                | exact HP3 | exact SO3 | exact AEF3 | exact ERR3 | exact AUX3 | exact PR3
                | exact SBL3 | exact SB30 | exact SB31 | exact MUF | exact WMF | exact MIF | exact STF | ].
              split; [exact ENB|].
              split.
              { rewrite EFR. unfold sync14_s, sync14_fin. cbn [is_window_blk iset_have iset_mode iset_wbits iset_wrap iset_flags].
                rewrite EWk. reflexivity. }
              split.
              { unfold sync14_s, sync14_fin, inf_blks in PERM3 |- *.
                cbn [is_window_blk is_self_blk iset_have iset_mode iset_wbits iset_wrap iset_flags] in PERM3 |- *.
                rewrite EWk, ESk in PERM3. exact PERM3. }
              split; [exact SRF|].
              split; [exact RNN|].
              split; [exact CURF|].
              apply sync14_fin_carq. exact CQ3. 
  Qed.

   
  Lemma zsync_body2U :
    forall (d : DS),
    forall (st : PState),
    forall (LB LBL : list block),
    forall (HA : Z → option Z),
    forall (m : mem),
    forall (ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    forall (FRf : bvmap 5 word),
    forall (fc : bv 32),
    forall (lo ab pv inp no ao : Z),
    forall (errv : word),
    forall (inb : list Z),
    forall (z : zstrm),
    forall (ist : inflate_state),
    let L : N → option block := LibBlkMap.bmap (@d_blocks bptr zt zobj d) LBL in
    forall (SR : ZiRepU.srep_inf m L HA pv z ist),
    forall (CQ : InflateCarReq.CARq ist),
    forall (CW : InflateCarReq.CARw ist),
    forall (WC : InflateInvW.WCL ist),
    forall (BITS : is_bits ist < 40),
    forall (PVAB : pv + 112 <= ab),
    forall (pb : block),
    forall (PB0 : blk_addr pb <= pv),
    forall (PB1 : pv + 112 <= blk_addr pb + blk_size pb),
    forall (m1 : mem),
    forall (CNI : rw_cells psegsUS m1 (pv + 0) [C8 (Z_to_bv 64 inp)]),
    forall (CAI : rw_cells psegsUS m1 (pv + 8) [C4 (Z_to_bv 64 (@ZIface.zlength Z inb))]),
    forall (CNO : rw_cells psegsUS m1 (pv + 24) [C8 (Z_to_bv 64 no)]),
    forall (CAO : rw_cells psegsUS m1 (pv + 32) [C4 (Z_to_bv 64 ao)]),
    forall (INR : @Forall Z (λ b : Z, 0 <= b < 256) inb),
    forall (INL : @ZIface.zlength Z inb < 2 ^ 32),
    forall (INAP : ∀ a : Z, inp <= a < inp + @ZIface.zlength Z inb → ¬ DslSpec.LibRepP.fp_strm pv a ∧ ¬ DslSpec.LibRepP.fp_blks L (inf_blks ist) a),
    forall (INRR : rclient_range (LB ++ LBL) (@bv_unsigned 64 sp) inp (@ZIface.zlength Z inb)),
    forall (INAB : inp + @ZIface.zlength Z inb <= ab),
    forall (CKTIE : hide (is_wrap ist = 0 → is_flags ist = -1)),
    forall (RC : - 2 ^ 31 <= Z_OK < 2 ^ 31 ∧ - 2 ^ 31 <= Z_DATA_ERROR < 2 ^ 31),
    forall (HP : @RHEAP rc st (LB ++ LBL) m),
    forall (AUX : @rauxv_ok rc m ab),
    forall (MI : mem_inv psegsUS m1),
    forall (ATL : @ATOP rc <= lo),
    forall (LOSP : lo + 16384 <= @bv_unsigned 64 sp),
    forall (SPAB : @bv_unsigned 64 sp <= ab),
    forall (AB : ab <= 2 ^ 47),
    forall (SP16 : @bv_unsigned 64 sp mod 16 = 0),
    forall (TP : tp = Z_to_bv 64 RATP),
    forall (RAE : @bv_unsigned 64 ra mod 2 = 0),
    forall (FRM : frm0 fc),
    forall (st' : inflate_state),
    forall (S W h0 : Z),
    forall (SQ : InflateIeq.SEQ ist st'),
    forall (RQ : ZiSeqR.rqp st' = ZiSeqR.rqp ist),
    forall (SAt : ZiRepU.srep_inf_at m L HA pv z st' S W h0),
    forall (ZST : rw_cells psegsUS m1 (pv + 56) [C8 (Z_to_bv 64 S)]),
    forall (ZOP : rw_cells psegsUS m1 (pv + 80) [C8 (Z_to_bv 64 0)]),
    forall (ISTRM : rw_cells psegsUS m1 S [C8 (Z_to_bv 64 pv)]),
    forall (IMODE : rw_cells psegsUS m1 (S + 8) [C4 (Z_to_bv 64 (is_mode ist))]),
    forall (WRS : wr_at psegsUS m1 S 7176),
    forall (S8 : S mod 8 = 0),
    forall (SHI : S + 7176 <= 2 ^ 47),
    forall (PV0 : 0 < pv),
    forall (PV8 : pv mod 8 = 0),
    forall (PVH : pv + 2 ^ 8 <= 2 ^ 64),
    forall (MR : 16180 <= is_mode ist <= 16211),
    forall (EMD : is_mode st' = is_mode ist),
    forall (ESB : is_self_blk st' = is_self_blk ist),
    forall (EWB : is_window_blk st' = is_window_blk ist),
    forall (NLT : 0 <= @ZIface.zlength Z inb),
    forall (SC : IS6.is6_scalars m S {| ISLayout.q_strm := pv; ISLayout.q_window := W |} (iset_head st' h0)),
    forall (SA : IS6.is6_arrays m S st'),
    forall (RG : ZiRepU.isk_ranges st'),
    forall (BLK : ZiRepU.isk_blocks_hz HookHdrU.HOOK_HDR L st' S W),
    forall (APt : ZiRepU.isk_apart pv S W st'),
    forall (IV : ZiRepU.isk_inv st' S W),
    forall (IBL : ∀ (b : N) (blk : block), @In N b (inf_blks ist) → L b = @Some block blk → @In block blk LBL),
    forall (sb : block),
    forall (SBL : @In block sb LBL),
    forall (SB0 : blk_addr sb <= S),
    forall (SB1 : S + 7176 <= blk_addr sb + blk_size sb),
    forall (BR0 : 0 < blk_addr sb),
    forall (BR1 : blk_addr sb mod 16 = 0),
    forall (BR2 : 0 <= blk_size sb),
    forall (BR3 : blk_addr sb + blk_size sb <= @ATOP rc),
    forall (PBin : @In block pb (LB ++ LBL)),
    forall (PR4 : blk_addr pb + blk_size pb <= @ATOP rc),
    forall (PVF : pv + 112 <= @bv_unsigned 64 sp + -64 ∨ @bv_unsigned 64 sp <= pv),
    forall (INF : inp + @ZIface.zlength Z inb <= @bv_unsigned 64 sp + -64 ∨ @bv_unsigned 64 sp <= inp),
    forall (INP0 : 0 < inp),
    forall (INTOP : inp + @ZIface.zlength Z inb < 2 ^ 64),
    forall (SF : S + 7176 <= @bv_unsigned 64 sp + -64),
    forall (PVSa : pv + 112 <= S ∨ S + 7176 <= pv),
    forall (XS : ∀ a : Z, S <= a < S + 7176 → DslSpec.LibRepP.fp_blks L (inf_blks ist) a),
    forall (IBLE : inf_blks st' = inf_blks ist),
    forall (FPB : ∀ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks L (inf_blks st') a → 0 <= a < 2 ^ 64 ∧ ¬ @bv_unsigned 64 sp + -64 <= a < @bv_unsigned 64 sp),
    forall (Emode : is_mode st' = is_mode ist),
    forall (Elast : is_last st' = is_last ist),
    forall (Ewrap : is_wrap st' = is_wrap ist),
    forall (Ehd : is_havedict st' = is_havedict ist),
    forall (Eflags : is_flags st' = is_flags ist),
    forall (Edmax : is_dmax st' = is_dmax ist),
    forall (Etotal : is_total st' = is_total ist),
    forall (Ehead : is_head st' = is_head ist),
    forall (Ewbits : is_wbits st' = is_wbits ist),
    forall (Ewsize : is_wsize st' = is_wsize ist),
    forall (Ewhave : is_whave st' = is_whave ist),
    forall (Ewnext : is_wnext st' = is_wnext ist),
    forall (Ewblk : is_window_blk st' = is_window_blk ist),
    forall (Ehold : is_hold st' = is_hold ist),
    forall (Ebits : is_bits st' = is_bits ist),
    forall (Elc : is_lencode st' = is_lencode ist),
    forall (Edc : is_distcode st' = is_distcode ist),
    forall (Enext : is_next st' = is_next ist),
    forall (Esane : is_sane st' = is_sane ist),
    forall (Eback : is_back st' = is_back ist),
    forall (Eself : is_self_blk st' = is_self_blk ist),
    forall (BRG : 0 <= is_bits ist < 2 ^ 32),
    forall (CKF : Inflate.inflateStateCheck ist = false),
    forall (CBITS : MemRel.cell Segs6u.s6u_segs m (S + 104) 4 (is_bits ist)),
    forall (BTC : rw_cells psegsUS m1 (S + 104) [C4 (Z_to_bv 64 (is_bits ist))]),
    forall (CHAVE : MemRel.cell Segs6u.s6u_segs m (S + 156) 4 (is_have st')),
    forall (HVC : rw_cells psegsUS m1 (S + 156) [C4 (Z_to_bv 64 (is_have st'))]),
    forall (HVR : 0 <= is_have st' < 2 ^ 32),
    forall (SAT_FR : ∀ (m' : mem) (s : inflate_state), munch [(@bv_unsigned 64 sp + -64, @bv_unsigned 64 sp)] m m' → inf_blks s = inf_blks st' → ZiRepU.srep_inf_at m L HA pv z s S W h0 → ZiRepU.srep_inf_at m' L HA pv z s S W h0),
    forall (PREh : hide (@zi_hook_pre rc d st LB LBL m errv ra sp tp fc lo ab)),
    forall (CBh : hide (Malloc.c_brk (Malloc.s_ctx (ps_m st)) ≠ Malloc.BrkUntried)),
    forall (RESETh : hide (@ZiResetCurWU.inflateReset_stmtU_cur_e_hW rc ZRepU.HK_FA req_fa)),
    forall (NDBh : hide (@List.NoDup bptr (@map block bptr blk_id (LB ++ LBL)))),
    forall (PBnwh : hide (@In block pb LB ∨ @In block pb LBL ∧ ∀ i : N, @In N i (inf_blks ist) → LibBlkMap.bmap (@d_blocks bptr zt zobj d) LBL i ≠ @Some block pb)),
    forall (INBB : 0 <= inp ∧ inp + Z.of_nat (@length Z inb) <= 2 ^ 64),
    forall (INBh : hide (bytes_at psegsUS m inp (to_bytes inb))),
    forall (MU : munch [(@bv_unsigned 64 sp + -64, @bv_unsigned 64 sp)] m m1),
    forall (WM : wmono psegsUS m m1),
    forall (ST : stk psegsUS m1 lo (@bv_unsigned 64 sp + -64)),
    forall (junk : list byte),
    forall (FR : rw_cells psegsUS m1 (@bv_unsigned 64 sp + -64) [CB 16 (@firstn byte 16 (@firstn byte 24 (@firstn byte 32 (@firstn byte 40 (@firstn byte 48 (@firstn byte 56 junk)))))); C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (B0 : 16180 <= is_mode ist),
    forall (B1 : is_mode ist <= 16211),
    forall (NBUF : (@ZIface.zlength Z inb =? 0) && (is_bits ist <? 8) = false),
    ∀ (mX : mem) (g : Z) (y1 y2 y3 y4 y6 y7 yt0 : word) (junkX : list byte), munch [(@bv_unsigned 64 sp + -64, @bv_unsigned 64 sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mX → wmono psegsUS m mX → mem_inv psegsUS mX → stk psegsUS mX lo (@bv_unsigned 64 sp + -64) → rw_cells psegsUS mX (@bv_unsigned 64 sp + -64) [CB 16 junkX; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] → ZiRepU.srep_inf_at mX L HA pv z (pre_sync st') S W h0 → is_have (pre_sync st') = g → 0 <= g < 2 ^ 32 → rw_cells psegsUS mX (pv + 0) [C8 (Z_to_bv 64 inp)] → rw_cells psegsUS mX (pv + 8) [C4 (Z_to_bv 64 (@ZIface.zlength Z inb))] → rw_cells psegsUS mX (pv + 24) [C8 (Z_to_bv 64 no)] → rw_cells psegsUS mX (pv + 32) [C4 (Z_to_bv 64 ao)] → bytes_at psegsUS mX inp (to_bytes inb) → evt psegsUS (λ ms' : machine_state, @implM PState psegsUS (inflate_state * ZRet * DS) (@zliftD PState bptr zt zobj raw_malloc raw_free (inflate_state * ZRet) req_fa G0 (λ hk : zhooks zghost, @InflateSync.V14.inflateSync_m ivar_16 zghost hk ist {| zc_input := inb; zc_avail_out := 0; zc_strm := z |}) d) st (λ (r : inflate_state * ZRet * DS) (st'0 : PState) (ms'0 : machine_state), let '(ist', zr, d') := r in @ZiStmt2DUE.zi_hook_post_e rc (λ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks L (inf_blks ist) a) d st LB LBL m errv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'0 (λ (m' : mem) (L' : N → option block) (nb : list (N * (bptr * Z))) (fr : list N), nb = [] ∧ fr = match is_window_blk ist with | @Some _ bw => match is_window_blk ist' with | @Some _ _ => [] | @None _ => [bw] end | @None _ => [] end ∧ @Permutation N (inf_blks ist) (fr ++ inf_blks ist') ∧ ZiRepU.srep_inf m' L' HA pv (zr_strm zr) ist' ∧ 0 <= zr_consumed zr <= @ZIface.zlength Z inb ∧ zi_cursors m' pv (inp + zr_consumed zr) (@ZIface.zlength Z inb - zr_consumed zr) no ao ∧ InflateCarReq.CARq ist') ms'0) ms') (MS (@bvmap_set 5 word 5 yt0 (@bvmap_set 5 word 17 y7 (@bvmap_set 5 word 16 y6 (@bvmap_set 5 word 14 y4 (@bvmap_set 5 word 13 y3 (@bvmap_set 5 word 12 y2 (@bvmap_set 5 word 11 y1 (@TNode word (@TNode word (@TNode word (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word t6) (@TEmpty word)) (@Some word (sx32 (Z_to_bv 64 (@ZIface.zlength Z inb)))) (@TEmpty word)) (@Some word t2) (@TNode word (@TEmpty word) (@Some word s7) (@TEmpty word))) (@Some word gp) (@TNode word (@TNode word (@TEmpty word) (@Some word s3) (@TEmpty word)) (@Some word (Z_to_bv 64 16384)) (@TNode word (@TEmpty word) (@Some word s11) (@TEmpty word)))) (@Some word ra) (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word a7) (@TEmpty word)) (@Some word (Z_to_bv 64 S)) (@TNode word (@TEmpty word) (@Some word s9) (@TEmpty word))) (@Some word t0) (@TNode word (@TNode word (@TEmpty word) (@Some word s5) (@TEmpty word)) (@Some word (Z_to_bv 64 16211)) (@TNode word (@TEmpty word) (@Some word t4) (@TEmpty word))))) (@None word) (@TNode word (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word a6) (@TEmpty word)) (@Some word s0) (@TNode word (@TEmpty word) (@Some word s8) (@TEmpty word))) (@Some word tp) (@TNode word (@TNode word (@TEmpty word) (@Some word s4) (@TEmpty word)) (@Some word (Z_to_bv 64 (is_mode ist))) (@TNode word (@TEmpty word) (@Some word t3) (@TEmpty word)))) (@Some word (Z_to_bv 64 (@bv_unsigned 64 sp + -64))) (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word s2) (@TEmpty word)) (@Some word (Z_to_bv 64 pv)) (@TNode word (@TEmpty word) (@Some word s10) (@TEmpty word))) (@Some word t1) (@TNode word (@TNode word (@TEmpty word) (@Some word s6) (@TEmpty word)) (@Some word (Z_to_bv 64 31)) (@TNode word (@TEmpty word) (@Some word t5) (@TEmpty word))))))))))))) FRf (Z_to_bv 64 (addr! (AddrUS.f_inflateSync + 0x1b0))) fc (@None word) mX (seg_rom psegsUS)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FRf fc lo ab pv inp no ao errv inb z ist L SR CQ CW WC BITS PVAB pb PB0 PB1 m1 CNI CAI CNO CAO INR INL INAP INRR INAB CKTIE RC HP AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM st' S W h0 SQ RQ SAt ZST ZOP ISTRM IMODE WRS S8 SHI PV0 PV8 PVH MR EMD ESB EWB NLT SC SA RG BLK APt IV IBL sb SBL SB0 SB1 BR0 BR1 BR2 BR3 PBin PR4 PVF INF INP0 INTOP SF PVSa XS IBLE FPB Emode Elast Ewrap Ehd Eflags Edmax Etotal Ehead Ewbits Ewsize Ewhave Ewnext Ewblk Ehold Ebits Elc Edc Enext Esane Eback Eself BRG CKF CBITS BTC CHAVE HVC HVR SAT_FR PREh CBh RESETh NDBh PBnwh INBB INBh MU WM ST junk FR B0 B1 NBUF.
    pose proof (@ATOP_lo rc) as AL.
    pose proof (@ATOP_hi rc) as AH.
        intros mX g w1 w2 w3 w4 w6 w7 wt0 junkX MUX WMX MIX STX FRX SAX EGX RGX CNIX CAIX CNOX CAOX INBX.

        pose proof SAX as (_ & _ & SCX0 & _ & _ & _ & _ & (WRSX0 & _) & _ & _).
        unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in WRSX0.
        pose proof (IS6.is6_have _ _ _ _ SCX0) as CHX0. cbn [is_have iset_head] in CHX0. rewrite EGX in CHX0.
        assert (HVX0 : rw_cells psegsUS mX (S + 156) [C4 (Z_to_bv 64 g)]) by (eapply ZiUpdU.cell_rw_C4; [exact CHX0| exact WRSX0| dlia| dlia]).
        clear CHX0 SCX0 WRSX0.

        zstep. zstep.
        assert (NL0 : 0 <= ZIface.zlength inb) by (unfold ZIface.zlength; dlia).

        match goal with |- evt ?sg ?Q (MS ?R2 ?FF _ ?fcc ?rv _ ?ro) =>
          assert (BODY3 : forall G N (u4 u5 u6 u7 ut0 ut1 : word), InflateSync.syncsearch_loop inb g 0 = (G, N) ->
                    0 <= G < 2^32 -> 0 <= N <= ZIface.zlength inb ->
                    evt sg Q (MS (bvmap_set (6%bv : reg) ut1 (bvmap_set (5%bv : reg) ut0 (bvmap_set (17%bv : reg) u7 (bvmap_set (16%bv : reg) u6
                                 (bvmap_set (15%bv : reg) u5 (bvmap_set (14%bv : reg) u4 (bvmap_set (13%bv : reg) (Z_to_bv 64 N)
                                 (bvmap_set (11%bv : reg) (sx32 (Z_to_bv 64 G)) R2))))))))
                               FF (Z_to_bv 64 (addr! (AddrUS.f_inflateSync + 0x230))) fcc rv mX ro))
        end.
        { exact (zsync_after_searchU d st LB LBL HA m ra sp gp tp t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FRf fc lo ab pv inp no ao errv inb z ist SR CQ CW WC BITS PVAB pb PB0 PB1 m1 CNI CAI CNO CAO INR INL INAP INRR INAB CKTIE RC HP AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM st' S W h0 SQ RQ SAt ZST ZOP ISTRM IMODE WRS S8 SHI PV0 PV8 PVH MR EMD ESB EWB NLT SC SA RG BLK APt IV IBL sb SBL SB0 SB1 BR0 BR1 BR2 BR3 PBin PR4 PVF INF INP0 INTOP SF PVSa XS IBLE FPB Emode Elast Ewrap Ehd Eflags Edmax Etotal Ehead Ewbits Ewsize Ewhave Ewnext Ewblk Ehold Ebits Elc Edc Enext Esane Eback Eself BRG CKF CBITS BTC CHAVE HVC HVR SAT_FR PREh CBh RESETh NDBh PBnwh INBB INBh MU WM ST junk FR B0 B1 NBUF mX g w3 w4 w6 w7 wt0 junkX MUX WMX MIX STX FRX SAX EGX RGX CNIX CAIX CNOX CAOX INBX HVX0 NL0). }

        zstep. if_cases KA2; zify_cond KA2.
        -
          apply (proj1 (sx32_u0 (ZIface.zlength inb) ltac:(dlia))) in KA2.
          assert (IN0 : inb = []) by (apply length_zero_iff_nil; unfold ZIface.zlength in KA2; dlia).
          zstep.
          eapply (BODY3 g 0); [rewrite IN0; reflexivity| exact RGX| dlia].
        -
          assert (NZ : ZIface.zlength inb <> 0)
            by (intros E; apply KA2; apply (proj2 (sx32_u0 (ZIface.zlength inb) ltac:(dlia))); exact E).
          zstep. zstep. if_cases KG3; zify_cond KG3.
          +
            apply (proj1 (sx32_ge4 g RGX)) in KG3.
            destruct inb as [|b0 rest0] eqn:EIN; [exfalso; apply NZ; reflexivity|].
            zstep.
            eapply (BODY3 g 0); [cbn [InflateSync.syncsearch_loop]; rewrite (proj2 (Z.ltb_ge g 4)) by dlia; reflexivity| exact RGX| dlia].
          +

            assert (G3 : g <= 3) by (destruct (Z_lt_le_dec g 4) as [Hl|Hl]; [dlia| exfalso; apply (proj2 (sx32_ge4 g RGX)) in Hl; dlia]).
            zstep. br_f_by B10 ltac:(rewrite ?land64_id in B10 by dlia; dlia).
            zstep. zstep. zstep. zstep. rewrite (ZBridge.zb_lxor_ones inp) by dlia. zstep. zstep.
            rewrite (zext_sx32 (ZIface.zlength inb)) by dlia. rewrite (Stdio_pure.sx32_small g) by dlia.
            eapply isearch_loopU with (m := mX) (input := inb) (j := 0) (g := g);
              try first [exact INBX| exact INR| exact INL| reflexivity| dlia].
            intros G N y6 y7 ESS. destruct (ss_loop_range _ _ _ _ _ ESS ltac:(dlia)) as (RG4 & RN4).
            rewrite <- (Stdio_pure.sx32_small G) by dlia.
            eapply (BODY3 G N); [exact ESS| dlia| unfold ZIface.zlength in *; rewrite length_skipn in RN4; cbn in RN4; dlia]. 
  Qed.

   
  Lemma zsync_drain_bodyU :
    forall (d : DS),
    forall (st : PState),
    forall (LB LBL : list block),
    forall (HA : Z → option Z),
    forall (m : mem),
    forall (ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    forall (FRf : bvmap 5 word),
    forall (fc : bv 32),
    forall (lo ab pv inp no ao : Z),
    forall (errv : word),
    forall (inb : list Z),
    forall (z : zstrm),
    forall (ist : inflate_state),
    let L : N → option block := LibBlkMap.bmap (@d_blocks bptr zt zobj d) LBL in
    forall (BITS : is_bits ist < 40),
    forall (PVAB : pv + 112 <= ab),
    forall (pb : block),
    forall (PB0 : blk_addr pb <= pv),
    forall (PB1 : pv + 112 <= blk_addr pb + blk_size pb),
    forall (S : Z),
    forall (m0 : mem),
    forall (CNI : rw_cells psegsUS m0 (pv + 0) [C8 (Z_to_bv 64 inp)]),
    forall (CAI : rw_cells psegsUS m0 (pv + 8) [C4 (Z_to_bv 64 (@ZIface.zlength Z inb))]),
    forall (CNO : rw_cells psegsUS m0 (pv + 24) [C8 (Z_to_bv 64 no)]),
    forall (CAO : rw_cells psegsUS m0 (pv + 32) [C4 (Z_to_bv 64 ao)]),
    forall (INL : @ZIface.zlength Z inb < 2 ^ 32),
    forall (INAB : inp + @ZIface.zlength Z inb <= ab),
    forall (RC : - 2 ^ 31 <= Z_OK < 2 ^ 31 ∧ - 2 ^ 31 <= Z_DATA_ERROR < 2 ^ 31),
    forall (MI : mem_inv psegsUS m0),
    forall (ATL : @ATOP rc <= lo),
    forall (LOSP : lo + 16384 <= @bv_unsigned 64 sp),
    forall (SPAB : @bv_unsigned 64 sp <= ab),
    forall (AB : ab <= 2 ^ 47),
    forall (SP16 : @bv_unsigned 64 sp mod 16 = 0),
    forall (TP : tp = Z_to_bv 64 RATP),
    forall (RAE : @bv_unsigned 64 ra mod 2 = 0),
    forall (FRM : frm0 fc),
    forall (st' : inflate_state),
    forall (W h0 : Z),
    forall (RQ : ZiSeqR.rqp st' = ZiSeqR.rqp ist),
    forall (SAt : ZiRepU.srep_inf_at m L HA pv z st' S W h0),
    forall (WRS : wr_at psegsUS m0 S 7176),
    forall (SHI : S + 7176 <= 2 ^ 47),
    forall (PV0 : 0 < pv),
    forall (PVH : pv + 2 ^ 8 <= 2 ^ 64),
    forall (NLT : 0 <= @ZIface.zlength Z inb),
    forall (sb : block),
    forall (SB0 : blk_addr sb <= S),
    forall (SB1 : S + 7176 <= blk_addr sb + blk_size sb),
    forall (PR4 : blk_addr pb + blk_size pb <= @ATOP rc),
    forall (PVF : pv + 112 <= @bv_unsigned 64 sp + -64 ∨ @bv_unsigned 64 sp <= pv),
    forall (INP0 : 0 < inp),
    forall (INTOP : inp + @ZIface.zlength Z inb < 2 ^ 64),
    forall (SF : S + 7176 <= @bv_unsigned 64 sp + -64),
    forall (PVSa : pv + 112 <= S ∨ S + 7176 <= pv),
    forall (Emode : is_mode st' = is_mode ist),
    forall (Ewrap : is_wrap st' = is_wrap ist),
    forall (Eflags : is_flags st' = is_flags ist),
    forall (Ewbits : is_wbits st' = is_wbits ist),
    forall (Ewblk : is_window_blk st' = is_window_blk ist),
    forall (Ehold : is_hold st' = is_hold ist),
    forall (Ebits : is_bits st' = is_bits ist),
    forall (BRG : 0 <= is_bits ist < 2 ^ 32),
    forall (CKF : Inflate.inflateStateCheck ist = false),
    forall (HVC : rw_cells psegsUS m0 (S + 156) [C4 (Z_to_bv 64 (is_have st'))]),
    forall (MU : munch [(@bv_unsigned 64 sp + -64, @bv_unsigned 64 sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m m0),
    forall (WM : wmono psegsUS m m0),
    forall (ST : stk psegsUS m0 lo (@bv_unsigned 64 sp + -64)),
    forall (B0 : 16180 <= is_mode ist),
    forall (B1 : is_mode ist <= 16211),
    forall (NBUF : (@ZIface.zlength Z inb =? 0) && (is_bits ist <? 8) = false),
    forall (BODY2 : ∀ (mX : mem) (g : Z) (y1 y2 y3 y4 y6 y7 yt0 : word) (junkX : list byte), munch [(@bv_unsigned 64 sp + -64, @bv_unsigned 64 sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mX → wmono psegsUS m mX → mem_inv psegsUS mX → stk psegsUS mX lo (@bv_unsigned 64 sp + -64) → rw_cells psegsUS mX (@bv_unsigned 64 sp + -64) [CB 16 junkX; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] → ZiRepU.srep_inf_at mX L HA pv z (pre_sync st') S W h0 → is_have (pre_sync st') = g → 0 <= g < 2 ^ 32 → rw_cells psegsUS mX (pv + 0) [C8 (Z_to_bv 64 inp)] → rw_cells psegsUS mX (pv + 8) [C4 (Z_to_bv 64 (@ZIface.zlength Z inb))] → rw_cells psegsUS mX (pv + 24) [C8 (Z_to_bv 64 no)] → rw_cells psegsUS mX (pv + 32) [C4 (Z_to_bv 64 ao)] → bytes_at psegsUS mX inp (to_bytes inb) → evt psegsUS (λ ms' : machine_state, @implM PState psegsUS (inflate_state * ZRet * DS) (@zliftD PState bptr zt zobj raw_malloc raw_free (inflate_state * ZRet) req_fa G0 (λ hk : zhooks zghost, @InflateSync.V14.inflateSync_m ivar_16 zghost hk ist {| zc_input := inb; zc_avail_out := 0; zc_strm := z |}) d) st (λ (r : inflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state), let '(ist', zr, d') := r in @ZiStmt2DUE.zi_hook_post_e rc (λ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks L (inf_blks ist) a) d st LB LBL m errv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st' (λ (m' : mem) (L' : N → option block) (nb : list (N * (bptr * Z))) (fr : list N), nb = [] ∧ fr = match is_window_blk ist with | @Some _ bw => match is_window_blk ist' with | @Some _ _ => [] | @None _ => [bw] end | @None _ => [] end ∧ @Permutation N (inf_blks ist) (fr ++ inf_blks ist') ∧ ZiRepU.srep_inf m' L' HA pv (zr_strm zr) ist' ∧ 0 <= zr_consumed zr <= @ZIface.zlength Z inb ∧ zi_cursors m' pv (inp + zr_consumed zr) (@ZIface.zlength Z inb - zr_consumed zr) no ao ∧ InflateCarReq.CARq ist') ms'0) ms') (MS (@bvmap_set 5 word (5%bv : reg) yt0 (@bvmap_set 5 word (17%bv : reg) y7 (@bvmap_set 5 word (16%bv : reg) y6 (@bvmap_set 5 word (14%bv : reg) y4 (@bvmap_set 5 word (13%bv : reg) y3 (@bvmap_set 5 word (12%bv : reg) y2 (@bvmap_set 5 word (11%bv : reg) y1 (@TNode word (@TNode word (@TNode word (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word t6) (@TEmpty word)) (@Some word (sx32 (Z_to_bv 64 (@ZIface.zlength Z inb)))) (@TEmpty word)) (@Some word t2) (@TNode word (@TEmpty word) (@Some word s7) (@TEmpty word))) (@Some word gp) (@TNode word (@TNode word (@TEmpty word) (@Some word s3) (@TEmpty word)) (@Some word (Z_to_bv 64 16384)) (@TNode word (@TEmpty word) (@Some word s11) (@TEmpty word)))) (@Some word ra) (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word a7) (@TEmpty word)) (@Some word (Z_to_bv 64 S)) (@TNode word (@TEmpty word) (@Some word s9) (@TEmpty word))) (@Some word t0) (@TNode word (@TNode word (@TEmpty word) (@Some word s5) (@TEmpty word)) (@Some word (Z_to_bv 64 16211)) (@TNode word (@TEmpty word) (@Some word t4) (@TEmpty word))))) (@None word) (@TNode word (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word a6) (@TEmpty word)) (@Some word s0) (@TNode word (@TEmpty word) (@Some word s8) (@TEmpty word))) (@Some word tp) (@TNode word (@TNode word (@TEmpty word) (@Some word s4) (@TEmpty word)) (@Some word (Z_to_bv 64 (is_mode ist))) (@TNode word (@TEmpty word) (@Some word t3) (@TEmpty word)))) (@Some word (Z_to_bv 64 (@bv_unsigned 64 sp + -64))) (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word s2) (@TEmpty word)) (@Some word (Z_to_bv 64 pv)) (@TNode word (@TEmpty word) (@Some word s10) (@TEmpty word))) (@Some word t1) (@TNode word (@TNode word (@TEmpty word) (@Some word s6) (@TEmpty word)) (@Some word (Z_to_bv 64 31)) (@TNode word (@TEmpty word) (@Some word t5) (@TEmpty word))))))))))))) FRf (Z_to_bv 64 (addr! (AddrUS.f_inflateSync + 0x1b0))) fc (@None word) mX (seg_rom psegsUS))),
    forall (p : list byte),
    forall (b4 b5 b6 b7 : byte),
    forall (LP : @length byte p = 12%nat),
    forall (FR4 : rw_cells psegsUS m0 (@bv_unsigned 64 sp + -64) [CB 12 p; C1 b4; C1 b5; C1 b6; C1 b7; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (IMODE : rw_cells psegsUS m0 (S + 8) [C4 (Z_to_bv 64 16211)]),
    forall (hk : Z),
    forall (Ehk : hk = is_hold ist ≫ (is_bits ist mod 8)),
    forall (HLC : rw_cells psegsUS m0 (S + 96) [C8 (Z_to_bv 64 hk)]),
    forall (BTC : rw_cells psegsUS m0 (S + 104) [C4 (Z_to_bv 64 (8 * (is_bits ist / 8)))]),
    forall (NC : is_bits ist / 8 = 0 ∨ is_bits ist / 8 = 1 ∨ is_bits ist / 8 = 2 ∨ is_bits ist / 8 = 3 ∨ is_bits ist / 8 = 4),
    forall (RH : 0 <= is_hold ist < 2 ^ 64),
    forall (RHB : is_hold ist < 2 ^ is_bits ist),
    forall (HK0 : hk ≫ (8 * (is_bits ist / 8)) = 0),
    forall (HKR : 0 <= hk < 2 ^ 64),
    forall (EPS : ∀ G : Z, (InflateSync.syncsearch 0 (drain_bytes hk (Z.to_nat (is_bits ist / 8)))).1 = G → pre_sync st' = iset_have (iset_bits (iset_hold (iset_mode st' SYNC) 0) 0) G),
    forall (INBm : ∀ mD : mem, munch [(@bv_unsigned 64 sp + -64, @bv_unsigned 64 sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mD → bytes_at psegsUS mD inp (to_bytes inb)),
    forall (WAP : W ≠ 0 → ∀ x : Z, W <= x < W + @arr_len Z (is_window st') → ¬ @bv_unsigned 64 sp + -64 <= x < @bv_unsigned 64 sp),
    ∀ (mD : mem) (nn : Z) (c4 c5 c6 c7 : byte) (a1v a2v a4v : word), 1 <= nn <= 4 → nn = is_bits ist / 8 → munch [(@bv_unsigned 64 sp + -64, @bv_unsigned 64 sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mD → wmono psegsUS m mD → mem_inv psegsUS mD → stk psegsUS mD lo (@bv_unsigned 64 sp + -64) → rw_cells psegsUS mD (@bv_unsigned 64 sp + -64) [CB 12 p; C1 c4; C1 c5; C1 c6; C1 c7; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] → bytes_at psegsUS mD (@bv_unsigned 64 sp + -52) (to_bytes (drain_bytes hk (Z.to_nat nn))) → rw_cells psegsUS mD (S + 8) [C4 (Z_to_bv 64 16211)] → rw_cells psegsUS mD (S + 96) [C8 (Z_to_bv 64 0)] → rw_cells psegsUS mD (S + 104) [C4 (Z_to_bv 64 0)] → rw_cells psegsUS mD (S + 156) [C4 (Z_to_bv 64 (is_have st'))] → rw_cells psegsUS mD (pv + 0) [C8 (Z_to_bv 64 inp)] → rw_cells psegsUS mD (pv + 8) [C4 (Z_to_bv 64 (@ZIface.zlength Z inb))] → rw_cells psegsUS mD (pv + 24) [C8 (Z_to_bv 64 no)] → rw_cells psegsUS mD (pv + 32) [C4 (Z_to_bv 64 ao)] → evt psegsUS (λ ms' : machine_state, @implM PState psegsUS (inflate_state * ZRet * DS) (@zliftD PState bptr zt zobj raw_malloc raw_free (inflate_state * ZRet) req_fa G0 (λ hk0 : zhooks zghost, @InflateSync.V14.inflateSync_m ivar_16 zghost hk0 ist {| zc_input := inb; zc_avail_out := 0; zc_strm := z |}) d) st (λ (r : inflate_state * ZRet * DS) (st'0 : PState) (ms'0 : machine_state), let '(ist', zr, d') := r in @ZiStmt2DUE.zi_hook_post_e rc (λ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks L (inf_blks ist) a) d st LB LBL m errv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'0 (λ (m' : mem) (L' : N → option block) (nb : list (N * (bptr * Z))) (fr : list N), nb = [] ∧ fr = match is_window_blk ist with | @Some _ bw => match is_window_blk ist' with | @Some _ _ => [] | @None _ => [bw] end | @None _ => [] end ∧ @Permutation N (inf_blks ist) (fr ++ inf_blks ist') ∧ ZiRepU.srep_inf m' L' HA pv (zr_strm zr) ist' ∧ 0 <= zr_consumed zr <= @ZIface.zlength Z inb ∧ zi_cursors m' pv (inp + zr_consumed zr) (@ZIface.zlength Z inb - zr_consumed zr) no ao ∧ InflateCarReq.CARq ist') ms'0) ms') (MS (@bvmap_set 5 word 14 a4v (@bvmap_set 5 word 13 (Z_to_bv 64 nn) (@bvmap_set 5 word 12 a2v (@bvmap_set 5 word 11 a1v (@TNode word (@TNode word (@TNode word (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word t6) (@TEmpty word)) (@Some word (sx32 (Z_to_bv 64 (@ZIface.zlength Z inb)))) (@TEmpty word)) (@Some word t2) (@TNode word (@TEmpty word) (@Some word s7) (@TEmpty word))) (@Some word gp) (@TNode word (@TNode word (@TEmpty word) (@Some word s3) (@TEmpty word)) (@Some word (Z_to_bv 64 (8 * (is_bits ist / 8)))) (@TNode word (@TEmpty word) (@Some word s11) (@TEmpty word)))) (@Some word ra) (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word a7) (@TEmpty word)) (@Some word (Z_to_bv 64 S)) (@TNode word (@TEmpty word) (@Some word s9) (@TEmpty word))) (@Some word t0) (@TNode word (@TNode word (@TEmpty word) (@Some word s5) (@TEmpty word)) (@Some word (zx32 (Z_to_bv 64 (is_bits ist)))) (@TNode word (@TEmpty word) (@Some word t4) (@TEmpty word))))) (@None word) (@TNode word (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word a6) (@TEmpty word)) (@Some word s0) (@TNode word (@TEmpty word) (@Some word s8) (@TEmpty word))) (@Some word tp) (@TNode word (@TNode word (@TEmpty word) (@Some word s4) (@TEmpty word)) (@Some word (Z_to_bv 64 hk)) (@TNode word (@TEmpty word) (@Some word t3) (@TEmpty word)))) (@Some word (Z_to_bv 64 (@bv_unsigned 64 sp + -64))) (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word s2) (@TEmpty word)) (@Some word (Z_to_bv 64 pv)) (@TNode word (@TEmpty word) (@Some word s10) (@TEmpty word))) (@Some word t1) (@TNode word (@TNode word (@TEmpty word) (@Some word s6) (@TEmpty word)) (@Some word (Z_to_bv 64 7)) (@TNode word (@TEmpty word) (@Some word t5) (@TEmpty word)))))))))) FRf (Z_to_bv 64 (addr! (AddrUS.f_inflateSync + 0x150))) fc (@None word) mD (seg_rom psegsUS)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FRf fc lo ab pv inp no ao errv inb z ist L BITS PVAB pb PB0 PB1 S m0 CNI CAI CNO CAO INL INAB RC MI ATL LOSP SPAB AB SP16 TP RAE FRM st' W h0 RQ SAt WRS SHI PV0 PVH NLT sb SB0 SB1 PR4 PVF INP0 INTOP SF PVSa Emode Ewrap Eflags Ewbits Ewblk Ehold Ebits BRG CKF HVC MU WM ST B0 B1 NBUF BODY2 p b4 b5 b6 b7 LP FR4 IMODE hk Ehk HLC BTC NC RH RHB HK0 HKR EPS INBm WAP.
    pose proof (@ATOP_lo rc) as AL.
    pose proof (@ATOP_hi rc) as AH.
          intros mD nn c4 c5 c6 c7 a1v a2v a4v NN NNb MUD WMD MID STD FRD BUFD IMD HLD BTD HVD CNID CAID CNOD CAOD.
          tclear MU; tclear WM; tclear MI; tclear ST; tclear FR4; tclear IMODE; tclear HLC; tclear BTC; tclear HVC;
          tclear CNI; tclear CAI; tclear CNO; tclear CAO.

          zstep. zstep. zstep. zstep. zstep. zstep.

          set (bl := drain_bytes hk (Z.to_nat nn)) in *.
          assert (BLL : ZIface.zlength bl = nn) by (unfold bl; rewrite drain_bytes_len; apply Z2Nat.id; dlia).
          rewrite <- BLL.
          eapply bsearch_loopU with (B := bv_unsigned sp + -52) (bl := bl) (j := 0) (g := 0);
            try first [exact MID| exact BUFD| (unfold bl; apply drain_bytes_range)| reflexivity| dlia].
          intros G N y5 y6 ESS. change (skipn (Z.to_nat 0) bl) with bl in ESS.
          destruct (ss_loop_range _ _ _ _ _ ESS ltac:(dlia)) as (RG4 & _).

          zstep. zstep.
          assert (EG : fst (InflateSync.syncsearch 0 (drain_bytes hk (Z.to_nat (is_bits ist / 8)))) = G)
            by (rewrite <- NNb; fold bl; unfold InflateSync.syncsearch; rewrite ESS; reflexivity).
          eapply (BODY2 _ G).
          + exact MUD.
          + exact WMD.
          + exact MID.
          + exact STD.
          + exact (frame_join12U _ _ _ _ _ _ _ _ LP FRD).
          + rewrite (EPS G EG). eapply (srep_at_drainU m _ L HA pv z st' S W h0 (bv_unsigned sp) G SAt MUD WMD SF PVF WAP); first [dlia| eassumption].
          + rewrite (EPS G EG). reflexivity.
          + dlia.
          + exact CNID.
          + exact CAID.
          + exact CNOD.
          + exact CAOD.
          + exact (INBm _ MUD). 
  Qed.

   
  Lemma zsync_drain3U :
    forall (d : DS),
    forall (st : PState),
    forall (LB LBL : list block),
    forall (HA : Z → option Z),
    forall (m : mem),
    forall (ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    forall (FRf : bvmap 5 word),
    forall (fc : bv 32),
    forall (lo ab pv inp no ao : Z),
    forall (errv : word),
    forall (inb : list Z),
    forall (z : zstrm),
    forall (ist : inflate_state),
    let L : N → option block := LibBlkMap.bmap (@d_blocks bptr zt zobj d) LBL in
    forall (BITS : is_bits ist < 40),
    forall (PVAB : pv + 112 <= ab),
    forall (pb : block),
    forall (PB0 : blk_addr pb <= pv),
    forall (PB1 : pv + 112 <= blk_addr pb + blk_size pb),
    forall (S : Z),
    forall (m0 : mem),
    forall (CNI : rw_cells psegsUS m0 (pv + 0) [C8 (Z_to_bv 64 inp)]),
    forall (CAI : rw_cells psegsUS m0 (pv + 8) [C4 (Z_to_bv 64 (@ZIface.zlength Z inb))]),
    forall (CNO : rw_cells psegsUS m0 (pv + 24) [C8 (Z_to_bv 64 no)]),
    forall (CAO : rw_cells psegsUS m0 (pv + 32) [C4 (Z_to_bv 64 ao)]),
    forall (INL : @ZIface.zlength Z inb < 2 ^ 32),
    forall (INAB : inp + @ZIface.zlength Z inb <= ab),
    forall (RC : - 2 ^ 31 <= Z_OK < 2 ^ 31 ∧ - 2 ^ 31 <= Z_DATA_ERROR < 2 ^ 31),
    forall (MI : mem_inv psegsUS m0),
    forall (ATL : @ATOP rc <= lo),
    forall (LOSP : lo + 16384 <= @bv_unsigned 64 sp),
    forall (SPAB : @bv_unsigned 64 sp <= ab),
    forall (AB : ab <= 2 ^ 47),
    forall (SP16 : @bv_unsigned 64 sp mod 16 = 0),
    forall (TP : tp = Z_to_bv 64 RATP),
    forall (RAE : @bv_unsigned 64 ra mod 2 = 0),
    forall (FRM : frm0 fc),
    forall (st' : inflate_state),
    forall (RQ : ZiSeqR.rqp st' = ZiSeqR.rqp ist),
    forall (WRS : wr_at psegsUS m0 S 7176),
    forall (SHI : S + 7176 <= 2 ^ 47),
    forall (PV0 : 0 < pv),
    forall (PVH : pv + 2 ^ 8 <= 2 ^ 64),
    forall (NLT : 0 <= @ZIface.zlength Z inb),
    forall (sb : block),
    forall (SB0 : blk_addr sb <= S),
    forall (SB1 : S + 7176 <= blk_addr sb + blk_size sb),
    forall (PR4 : blk_addr pb + blk_size pb <= @ATOP rc),
    forall (PVF : pv + 112 <= @bv_unsigned 64 sp + -64 ∨ @bv_unsigned 64 sp <= pv),
    forall (INP0 : 0 < inp),
    forall (INTOP : inp + @ZIface.zlength Z inb < 2 ^ 64),
    forall (SF : S + 7176 <= @bv_unsigned 64 sp + -64),
    forall (PVSa : pv + 112 <= S ∨ S + 7176 <= pv),
    forall (Emode : is_mode st' = is_mode ist),
    forall (Ewrap : is_wrap st' = is_wrap ist),
    forall (Eflags : is_flags st' = is_flags ist),
    forall (Ewbits : is_wbits st' = is_wbits ist),
    forall (Ewblk : is_window_blk st' = is_window_blk ist),
    forall (Ehold : is_hold st' = is_hold ist),
    forall (Ebits : is_bits st' = is_bits ist),
    forall (BRG : 0 <= is_bits ist < 2 ^ 32),
    forall (CKF : Inflate.inflateStateCheck ist = false),
    forall (HVC : rw_cells psegsUS m0 (S + 156) [C4 (Z_to_bv 64 (is_have st'))]),
    forall (MU : munch [(@bv_unsigned 64 sp + -64, @bv_unsigned 64 sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m m0),
    forall (WM : wmono psegsUS m m0),
    forall (ST : stk psegsUS m0 lo (@bv_unsigned 64 sp + -64)),
    forall (B0 : 16180 <= is_mode ist),
    forall (B1 : is_mode ist <= 16211),
    forall (NBUF : (@ZIface.zlength Z inb =? 0) && (is_bits ist <? 8) = false),
    forall (p : list byte),
    forall (b4 b5 b6 b7 : byte),
    forall (LP : @length byte p = 12%nat),
    forall (FR4 : rw_cells psegsUS m0 (@bv_unsigned 64 sp + -64) [CB 12 p; C1 b4; C1 b5; C1 b6; C1 b7; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (IMODE : rw_cells psegsUS m0 (S + 8) [C4 (Z_to_bv 64 16211)]),
    forall (hk : Z),
    forall (Ehk : hk = is_hold ist ≫ (is_bits ist mod 8)),
    forall (HLC : rw_cells psegsUS m0 (S + 96) [C8 (Z_to_bv 64 hk)]),
    forall (BTC : rw_cells psegsUS m0 (S + 104) [C4 (Z_to_bv 64 (8 * (is_bits ist / 8)))]),
    forall (N3 : is_bits ist / 8 = 3),
    forall (RH : 0 <= is_hold ist < 2 ^ 64),
    forall (RHB : is_hold ist < 2 ^ is_bits ist),
    forall (HK0 : hk ≫ (8 * (is_bits ist / 8)) = 0),
    forall (HKR : 0 <= hk < 2 ^ 64),
    forall (BODYD : ∀ (mD : mem) (nn : Z) (c4 c5 c6 c7 : byte) (a1v a2v a4v : word), 1 <= nn <= 4 → nn = is_bits ist / 8 → munch [(@bv_unsigned 64 sp + -64, @bv_unsigned 64 sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mD → wmono psegsUS m mD → mem_inv psegsUS mD → stk psegsUS mD lo (@bv_unsigned 64 sp + -64) → rw_cells psegsUS mD (@bv_unsigned 64 sp + -64) [CB 12 p; C1 c4; C1 c5; C1 c6; C1 c7; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] → bytes_at psegsUS mD (@bv_unsigned 64 sp + -52) (to_bytes (drain_bytes hk (Z.to_nat nn))) → rw_cells psegsUS mD (S + 8) [C4 (Z_to_bv 64 16211)] → rw_cells psegsUS mD (S + 96) [C8 (Z_to_bv 64 0)] → rw_cells psegsUS mD (S + 104) [C4 (Z_to_bv 64 0)] → rw_cells psegsUS mD (S + 156) [C4 (Z_to_bv 64 (is_have st'))] → rw_cells psegsUS mD (pv + 0) [C8 (Z_to_bv 64 inp)] → rw_cells psegsUS mD (pv + 8) [C4 (Z_to_bv 64 (@ZIface.zlength Z inb))] → rw_cells psegsUS mD (pv + 24) [C8 (Z_to_bv 64 no)] → rw_cells psegsUS mD (pv + 32) [C4 (Z_to_bv 64 ao)] → evt psegsUS (λ ms' : machine_state, @implM PState psegsUS (inflate_state * ZRet * DS) (@zliftD PState bptr zt zobj raw_malloc raw_free (inflate_state * ZRet) req_fa G0 (λ hk : zhooks zghost, @InflateSync.V14.inflateSync_m ivar_16 zghost hk ist {| zc_input := inb; zc_avail_out := 0; zc_strm := z |}) d) st (λ (r : inflate_state * ZRet * DS) (st'0 : PState) (ms'0 : machine_state), let '(ist', zr, d') := r in @ZiStmt2DUE.zi_hook_post_e rc (λ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks L (inf_blks ist) a) d st LB LBL m errv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'0 (λ (m' : mem) (L' : N → option block) (nb : list (N * (bptr * Z))) (fr : list N), nb = [] ∧ fr = match is_window_blk ist with | @Some _ bw => match is_window_blk ist' with | @Some _ _ => [] | @None _ => [bw] end | @None _ => [] end ∧ @Permutation N (inf_blks ist) (fr ++ inf_blks ist') ∧ ZiRepU.srep_inf m' L' HA pv (zr_strm zr) ist' ∧ 0 <= zr_consumed zr <= @ZIface.zlength Z inb ∧ zi_cursors m' pv (inp + zr_consumed zr) (@ZIface.zlength Z inb - zr_consumed zr) no ao ∧ InflateCarReq.CARq ist') ms'0) ms') (MS (@bvmap_set 5 word (14%bv : reg) a4v (@bvmap_set 5 word (13%bv : reg) (Z_to_bv 64 nn) (@bvmap_set 5 word (12%bv : reg) a2v (@bvmap_set 5 word (11%bv : reg) a1v (@TNode word (@TNode word (@TNode word (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word t6) (@TEmpty word)) (@Some word (sx32 (Z_to_bv 64 (@ZIface.zlength Z inb)))) (@TEmpty word)) (@Some word t2) (@TNode word (@TEmpty word) (@Some word s7) (@TEmpty word))) (@Some word gp) (@TNode word (@TNode word (@TEmpty word) (@Some word s3) (@TEmpty word)) (@Some word (Z_to_bv 64 (8 * (is_bits ist / 8)))) (@TNode word (@TEmpty word) (@Some word s11) (@TEmpty word)))) (@Some word ra) (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word a7) (@TEmpty word)) (@Some word (Z_to_bv 64 S)) (@TNode word (@TEmpty word) (@Some word s9) (@TEmpty word))) (@Some word t0) (@TNode word (@TNode word (@TEmpty word) (@Some word s5) (@TEmpty word)) (@Some word (zx32 (Z_to_bv 64 (is_bits ist)))) (@TNode word (@TEmpty word) (@Some word t4) (@TEmpty word))))) (@None word) (@TNode word (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word a6) (@TEmpty word)) (@Some word s0) (@TNode word (@TEmpty word) (@Some word s8) (@TEmpty word))) (@Some word tp) (@TNode word (@TNode word (@TEmpty word) (@Some word s4) (@TEmpty word)) (@Some word (Z_to_bv 64 hk)) (@TNode word (@TEmpty word) (@Some word t3) (@TEmpty word)))) (@Some word (Z_to_bv 64 (@bv_unsigned 64 sp + -64))) (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word s2) (@TEmpty word)) (@Some word (Z_to_bv 64 pv)) (@TNode word (@TEmpty word) (@Some word s10) (@TEmpty word))) (@Some word t1) (@TNode word (@TNode word (@TEmpty word) (@Some word s6) (@TEmpty word)) (@Some word (Z_to_bv 64 7)) (@TNode word (@TEmpty word) (@Some word t5) (@TEmpty word)))))))))) FRf (Z_to_bv 64 (addr! (AddrUS.f_inflateSync + 0x150))) fc (@None word) mD (seg_rom psegsUS))),
    evt psegsUS (λ ms' : machine_state, @implM PState psegsUS (inflate_state * ZRet * DS) (@zliftD PState bptr zt zobj raw_malloc raw_free (inflate_state * ZRet) req_fa G0 (λ hk0 : zhooks zghost, @InflateSync.V14.inflateSync_m ivar_16 zghost hk0 ist {| zc_input := inb; zc_avail_out := 0; zc_strm := z |}) d) st (λ (r : inflate_state * ZRet * DS) (st'0 : PState) (ms'0 : machine_state), let '(ist', zr, d') := r in @ZiStmt2DUE.zi_hook_post_e rc (λ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks L (inf_blks ist) a) d st LB LBL m errv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'0 (λ (m' : mem) (L' : N → option block) (nb : list (N * (bptr * Z))) (fr : list N), nb = [] ∧ fr = match is_window_blk ist with | @Some _ bw => match is_window_blk ist' with | @Some _ _ => [] | @None _ => [bw] end | @None _ => [] end ∧ @Permutation N (inf_blks ist) (fr ++ inf_blks ist') ∧ ZiRepU.srep_inf m' L' HA pv (zr_strm zr) ist' ∧ 0 <= zr_consumed zr <= @ZIface.zlength Z inb ∧ zi_cursors m' pv (inp + zr_consumed zr) (@ZIface.zlength Z inb - zr_consumed zr) no ao ∧ InflateCarReq.CARq ist') ms'0) ms') (MS (@TNode word (@TNode word (@TNode word (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word t6) (@TEmpty word)) (@Some word (sx32 (Z_to_bv 64 (@ZIface.zlength Z inb)))) (@TEmpty word)) (@Some word t2) (@TNode word (@TEmpty word) (@Some word s7) (@TEmpty word))) (@Some word gp) (@TNode word (@TNode word (@TEmpty word) (@Some word s3) (@TEmpty word)) (@Some word (Z_to_bv 64 (8 * (is_bits ist / 8)))) (@TNode word (@TEmpty word) (@Some word s11) (@TEmpty word)))) (@Some word ra) (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word a7) (@TEmpty word)) (@Some word (Z_to_bv 64 S)) (@TNode word (@TEmpty word) (@Some word s9) (@TEmpty word))) (@Some word t0) (@TNode word (@TNode word (@TEmpty word) (@Some word s5) (@TEmpty word)) (@Some word (zx32 (Z_to_bv 64 (is_bits ist)))) (@TNode word (@TEmpty word) (@Some word t4) (@TEmpty word))))) (@None word) (@TNode word (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word a6) (@TEmpty word)) (@Some word s0) (@TNode word (@TEmpty word) (@Some word s8) (@TEmpty word))) (@Some word tp) (@TNode word (@TNode word (@TEmpty word) (@Some word s4) (@TEmpty word)) (@Some word (Z_to_bv 64 hk)) (@TNode word (@TEmpty word) (@Some word t3) (@TEmpty word)))) (@Some word (Z_to_bv 64 (@bv_unsigned 64 sp + -64))) (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word s2) (@TEmpty word)) (@Some word (Z_to_bv 64 pv)) (@TNode word (@TEmpty word) (@Some word s10) (@TEmpty word))) (@Some word t1) (@TNode word (@TNode word (@TEmpty word) (@Some word s6) (@TEmpty word)) (@Some word (Z_to_bv 64 7)) (@TNode word (@TEmpty word) (@Some word t5) (@TEmpty word)))))) FRf (if negb (@bv_ltu 64 (Z_to_bv 64 7) (zx32 (Z_to_bv 64 (is_bits ist)))) then Z_to_bv 64 (addr! (AddrUS.f_inflateSync + 0x12c)) else Z_to_bv 64 (addr! (AddrUS.f_inflateSync + 0xc4))) fc (@None word) m0 (seg_rom psegsUS)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FRf fc lo ab pv inp no ao errv inb z ist L BITS PVAB pb PB0 PB1 S m0 CNI CAI CNO CAO INL INAB RC MI ATL LOSP SPAB AB SP16 TP RAE FRM st' RQ WRS SHI PV0 PVH NLT sb SB0 SB1 PR4 PVF INP0 INTOP SF PVSa Emode Ewrap Eflags Ewbits Ewblk Ehold Ebits BRG CKF HVC MU WM ST B0 B1 NBUF p b4 b5 b6 b7 LP FR4 IMODE hk Ehk HLC BTC N3 RH RHB HK0 HKR BODYD.
    pose proof (@ATOP_lo rc) as AL.
    pose proof (@ATOP_hi rc) as AH.
            rewrite N3 in *.
          if_cases KD; zify_cond KD; rewrite ?bits_u in KD by dlia; [exfalso; clear - KD N3 BRG; Z.div_mod_to_equations; dlia|].
          zstep. match goal with |- context [le1 ?X] => change (le1 X) with [Z_to_bv 8 (bv_unsigned X)] end. mem_after_store.
          zstep. zstep. zstep. zstep. zstep. if_cases KL; [exfalso; vm_compute in KL; discriminate KL|].
          zstep. match goal with |- context [le1 ?X] => change (le1 X) with [Z_to_bv 8 (bv_unsigned X)] end. mem_after_store.
          zstep. zstep. zstep. zstep. zstep. if_cases KL2; [exfalso; vm_compute in KL2; discriminate KL2|].

          zstep. match goal with |- context [le1 ?X] => change (le1 X) with [Z_to_bv 8 (bv_unsigned X)] end. mem_after_store.
          zstep. zstep. zstep. zstep. zstep. if_cases KL3; [| exfalso; vm_compute in KL3; discriminate KL3].

          zstep.
          change (8 * 3) with 24 in HK0. rewrite HK0 in HLC.
          pose proof (bytes_at_firstnU _ _ _ 3 (frame_buf12U _ _ _ _ _ _ _ _ LP FR4)) as BUF. cbn [firstn] in BUF.
          replace (bv_unsigned sp + -64 + 12) with (bv_unsigned sp + -52) in BUF by dlia.
          eapply (BODYD _ 3); [dlia| dlia| eassumption| eassumption| eassumption| eassumption| eassumption| | eassumption ..].
          unfold to_bytes. change (Z.to_nat 3) with 3%nat. cbn [drain_bytes map].
          rewrite <- !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiSyncLemP.byte_of by (repeat (apply shr_range; [|dlia]); dlia). rewrite ?Z.shiftr_shiftr by dlia. exact BUF. 
  Qed.

   
  Lemma zsync_drain4U :
    forall (d : DS),
    forall (st : PState),
    forall (LB LBL : list block),
    forall (HA : Z → option Z),
    forall (m : mem),
    forall (ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    forall (FRf : bvmap 5 word),
    forall (fc : bv 32),
    forall (lo ab pv inp no ao : Z),
    forall (errv : word),
    forall (inb : list Z),
    forall (z : zstrm),
    forall (ist : inflate_state),
    let L : N → option block := LibBlkMap.bmap (@d_blocks bptr zt zobj d) LBL in
    forall (BITS : is_bits ist < 40),
    forall (PVAB : pv + 112 <= ab),
    forall (pb : block),
    forall (PB0 : blk_addr pb <= pv),
    forall (PB1 : pv + 112 <= blk_addr pb + blk_size pb),
    forall (S : Z),
    forall (m0 : mem),
    forall (CNI : rw_cells psegsUS m0 (pv + 0) [C8 (Z_to_bv 64 inp)]),
    forall (CAI : rw_cells psegsUS m0 (pv + 8) [C4 (Z_to_bv 64 (@ZIface.zlength Z inb))]),
    forall (CNO : rw_cells psegsUS m0 (pv + 24) [C8 (Z_to_bv 64 no)]),
    forall (CAO : rw_cells psegsUS m0 (pv + 32) [C4 (Z_to_bv 64 ao)]),
    forall (INL : @ZIface.zlength Z inb < 2 ^ 32),
    forall (INAB : inp + @ZIface.zlength Z inb <= ab),
    forall (RC : - 2 ^ 31 <= Z_OK < 2 ^ 31 ∧ - 2 ^ 31 <= Z_DATA_ERROR < 2 ^ 31),
    forall (MI : mem_inv psegsUS m0),
    forall (ATL : @ATOP rc <= lo),
    forall (LOSP : lo + 16384 <= @bv_unsigned 64 sp),
    forall (SPAB : @bv_unsigned 64 sp <= ab),
    forall (AB : ab <= 2 ^ 47),
    forall (SP16 : @bv_unsigned 64 sp mod 16 = 0),
    forall (TP : tp = Z_to_bv 64 RATP),
    forall (RAE : @bv_unsigned 64 ra mod 2 = 0),
    forall (FRM : frm0 fc),
    forall (st' : inflate_state),
    forall (RQ : ZiSeqR.rqp st' = ZiSeqR.rqp ist),
    forall (WRS : wr_at psegsUS m0 S 7176),
    forall (SHI : S + 7176 <= 2 ^ 47),
    forall (PV0 : 0 < pv),
    forall (PVH : pv + 2 ^ 8 <= 2 ^ 64),
    forall (NLT : 0 <= @ZIface.zlength Z inb),
    forall (sb : block),
    forall (SB0 : blk_addr sb <= S),
    forall (SB1 : S + 7176 <= blk_addr sb + blk_size sb),
    forall (PR4 : blk_addr pb + blk_size pb <= @ATOP rc),
    forall (PVF : pv + 112 <= @bv_unsigned 64 sp + -64 ∨ @bv_unsigned 64 sp <= pv),
    forall (INP0 : 0 < inp),
    forall (INTOP : inp + @ZIface.zlength Z inb < 2 ^ 64),
    forall (SF : S + 7176 <= @bv_unsigned 64 sp + -64),
    forall (PVSa : pv + 112 <= S ∨ S + 7176 <= pv),
    forall (Emode : is_mode st' = is_mode ist),
    forall (Ewrap : is_wrap st' = is_wrap ist),
    forall (Eflags : is_flags st' = is_flags ist),
    forall (Ewbits : is_wbits st' = is_wbits ist),
    forall (Ewblk : is_window_blk st' = is_window_blk ist),
    forall (Ehold : is_hold st' = is_hold ist),
    forall (Ebits : is_bits st' = is_bits ist),
    forall (BRG : 0 <= is_bits ist < 2 ^ 32),
    forall (CKF : Inflate.inflateStateCheck ist = false),
    forall (HVC : rw_cells psegsUS m0 (S + 156) [C4 (Z_to_bv 64 (is_have st'))]),
    forall (MU : munch [(@bv_unsigned 64 sp + -64, @bv_unsigned 64 sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m m0),
    forall (WM : wmono psegsUS m m0),
    forall (ST : stk psegsUS m0 lo (@bv_unsigned 64 sp + -64)),
    forall (B0 : 16180 <= is_mode ist),
    forall (B1 : is_mode ist <= 16211),
    forall (NBUF : (@ZIface.zlength Z inb =? 0) && (is_bits ist <? 8) = false),
    forall (p : list byte),
    forall (b4 b5 b6 b7 : byte),
    forall (LP : @length byte p = 12%nat),
    forall (FR4 : rw_cells psegsUS m0 (@bv_unsigned 64 sp + -64) [CB 12 p; C1 b4; C1 b5; C1 b6; C1 b7; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (IMODE : rw_cells psegsUS m0 (S + 8) [C4 (Z_to_bv 64 16211)]),
    forall (hk : Z),
    forall (Ehk : hk = is_hold ist ≫ (is_bits ist mod 8)),
    forall (HLC : rw_cells psegsUS m0 (S + 96) [C8 (Z_to_bv 64 hk)]),
    forall (BTC : rw_cells psegsUS m0 (S + 104) [C4 (Z_to_bv 64 (8 * (is_bits ist / 8)))]),
    forall (N4 : is_bits ist / 8 = 4),
    forall (RH : 0 <= is_hold ist < 2 ^ 64),
    forall (RHB : is_hold ist < 2 ^ is_bits ist),
    forall (HK0 : hk ≫ (8 * (is_bits ist / 8)) = 0),
    forall (HKR : 0 <= hk < 2 ^ 64),
    forall (BODYD : ∀ (mD : mem) (nn : Z) (c4 c5 c6 c7 : byte) (a1v a2v a4v : word), 1 <= nn <= 4 → nn = is_bits ist / 8 → munch [(@bv_unsigned 64 sp + -64, @bv_unsigned 64 sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mD → wmono psegsUS m mD → mem_inv psegsUS mD → stk psegsUS mD lo (@bv_unsigned 64 sp + -64) → rw_cells psegsUS mD (@bv_unsigned 64 sp + -64) [CB 12 p; C1 c4; C1 c5; C1 c6; C1 c7; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] → bytes_at psegsUS mD (@bv_unsigned 64 sp + -52) (to_bytes (drain_bytes hk (Z.to_nat nn))) → rw_cells psegsUS mD (S + 8) [C4 (Z_to_bv 64 16211)] → rw_cells psegsUS mD (S + 96) [C8 (Z_to_bv 64 0)] → rw_cells psegsUS mD (S + 104) [C4 (Z_to_bv 64 0)] → rw_cells psegsUS mD (S + 156) [C4 (Z_to_bv 64 (is_have st'))] → rw_cells psegsUS mD (pv + 0) [C8 (Z_to_bv 64 inp)] → rw_cells psegsUS mD (pv + 8) [C4 (Z_to_bv 64 (@ZIface.zlength Z inb))] → rw_cells psegsUS mD (pv + 24) [C8 (Z_to_bv 64 no)] → rw_cells psegsUS mD (pv + 32) [C4 (Z_to_bv 64 ao)] → evt psegsUS (λ ms' : machine_state, @implM PState psegsUS (inflate_state * ZRet * DS) (@zliftD PState bptr zt zobj raw_malloc raw_free (inflate_state * ZRet) req_fa G0 (λ hk : zhooks zghost, @InflateSync.V14.inflateSync_m ivar_16 zghost hk ist {| zc_input := inb; zc_avail_out := 0; zc_strm := z |}) d) st (λ (r : inflate_state * ZRet * DS) (st'0 : PState) (ms'0 : machine_state), let '(ist', zr, d') := r in @ZiStmt2DUE.zi_hook_post_e rc (λ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks L (inf_blks ist) a) d st LB LBL m errv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'0 (λ (m' : mem) (L' : N → option block) (nb : list (N * (bptr * Z))) (fr : list N), nb = [] ∧ fr = match is_window_blk ist with | @Some _ bw => match is_window_blk ist' with | @Some _ _ => [] | @None _ => [bw] end | @None _ => [] end ∧ @Permutation N (inf_blks ist) (fr ++ inf_blks ist') ∧ ZiRepU.srep_inf m' L' HA pv (zr_strm zr) ist' ∧ 0 <= zr_consumed zr <= @ZIface.zlength Z inb ∧ zi_cursors m' pv (inp + zr_consumed zr) (@ZIface.zlength Z inb - zr_consumed zr) no ao ∧ InflateCarReq.CARq ist') ms'0) ms') (MS (@bvmap_set 5 word (14%bv : reg) a4v (@bvmap_set 5 word (13%bv : reg) (Z_to_bv 64 nn) (@bvmap_set 5 word (12%bv : reg) a2v (@bvmap_set 5 word (11%bv : reg) a1v (@TNode word (@TNode word (@TNode word (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word t6) (@TEmpty word)) (@Some word (sx32 (Z_to_bv 64 (@ZIface.zlength Z inb)))) (@TEmpty word)) (@Some word t2) (@TNode word (@TEmpty word) (@Some word s7) (@TEmpty word))) (@Some word gp) (@TNode word (@TNode word (@TEmpty word) (@Some word s3) (@TEmpty word)) (@Some word (Z_to_bv 64 (8 * (is_bits ist / 8)))) (@TNode word (@TEmpty word) (@Some word s11) (@TEmpty word)))) (@Some word ra) (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word a7) (@TEmpty word)) (@Some word (Z_to_bv 64 S)) (@TNode word (@TEmpty word) (@Some word s9) (@TEmpty word))) (@Some word t0) (@TNode word (@TNode word (@TEmpty word) (@Some word s5) (@TEmpty word)) (@Some word (zx32 (Z_to_bv 64 (is_bits ist)))) (@TNode word (@TEmpty word) (@Some word t4) (@TEmpty word))))) (@None word) (@TNode word (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word a6) (@TEmpty word)) (@Some word s0) (@TNode word (@TEmpty word) (@Some word s8) (@TEmpty word))) (@Some word tp) (@TNode word (@TNode word (@TEmpty word) (@Some word s4) (@TEmpty word)) (@Some word (Z_to_bv 64 hk)) (@TNode word (@TEmpty word) (@Some word t3) (@TEmpty word)))) (@Some word (Z_to_bv 64 (@bv_unsigned 64 sp + -64))) (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word s2) (@TEmpty word)) (@Some word (Z_to_bv 64 pv)) (@TNode word (@TEmpty word) (@Some word s10) (@TEmpty word))) (@Some word t1) (@TNode word (@TNode word (@TEmpty word) (@Some word s6) (@TEmpty word)) (@Some word (Z_to_bv 64 7)) (@TNode word (@TEmpty word) (@Some word t5) (@TEmpty word)))))))))) FRf (Z_to_bv 64 (addr! (AddrUS.f_inflateSync + 0x150))) fc (@None word) mD (seg_rom psegsUS))),
    evt psegsUS (λ ms' : machine_state, @implM PState psegsUS (inflate_state * ZRet * DS) (@zliftD PState bptr zt zobj raw_malloc raw_free (inflate_state * ZRet) req_fa G0 (λ hk0 : zhooks zghost, @InflateSync.V14.inflateSync_m ivar_16 zghost hk0 ist {| zc_input := inb; zc_avail_out := 0; zc_strm := z |}) d) st (λ (r : inflate_state * ZRet * DS) (st'0 : PState) (ms'0 : machine_state), let '(ist', zr, d') := r in @ZiStmt2DUE.zi_hook_post_e rc (λ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks L (inf_blks ist) a) d st LB LBL m errv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'0 (λ (m' : mem) (L' : N → option block) (nb : list (N * (bptr * Z))) (fr : list N), nb = [] ∧ fr = match is_window_blk ist with | @Some _ bw => match is_window_blk ist' with | @Some _ _ => [] | @None _ => [bw] end | @None _ => [] end ∧ @Permutation N (inf_blks ist) (fr ++ inf_blks ist') ∧ ZiRepU.srep_inf m' L' HA pv (zr_strm zr) ist' ∧ 0 <= zr_consumed zr <= @ZIface.zlength Z inb ∧ zi_cursors m' pv (inp + zr_consumed zr) (@ZIface.zlength Z inb - zr_consumed zr) no ao ∧ InflateCarReq.CARq ist') ms'0) ms') (MS (@TNode word (@TNode word (@TNode word (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word t6) (@TEmpty word)) (@Some word (sx32 (Z_to_bv 64 (@ZIface.zlength Z inb)))) (@TEmpty word)) (@Some word t2) (@TNode word (@TEmpty word) (@Some word s7) (@TEmpty word))) (@Some word gp) (@TNode word (@TNode word (@TEmpty word) (@Some word s3) (@TEmpty word)) (@Some word (Z_to_bv 64 (8 * (is_bits ist / 8)))) (@TNode word (@TEmpty word) (@Some word s11) (@TEmpty word)))) (@Some word ra) (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word a7) (@TEmpty word)) (@Some word (Z_to_bv 64 S)) (@TNode word (@TEmpty word) (@Some word s9) (@TEmpty word))) (@Some word t0) (@TNode word (@TNode word (@TEmpty word) (@Some word s5) (@TEmpty word)) (@Some word (zx32 (Z_to_bv 64 (is_bits ist)))) (@TNode word (@TEmpty word) (@Some word t4) (@TEmpty word))))) (@None word) (@TNode word (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word a6) (@TEmpty word)) (@Some word s0) (@TNode word (@TEmpty word) (@Some word s8) (@TEmpty word))) (@Some word tp) (@TNode word (@TNode word (@TEmpty word) (@Some word s4) (@TEmpty word)) (@Some word (Z_to_bv 64 hk)) (@TNode word (@TEmpty word) (@Some word t3) (@TEmpty word)))) (@Some word (Z_to_bv 64 (@bv_unsigned 64 sp + -64))) (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word s2) (@TEmpty word)) (@Some word (Z_to_bv 64 pv)) (@TNode word (@TEmpty word) (@Some word s10) (@TEmpty word))) (@Some word t1) (@TNode word (@TNode word (@TEmpty word) (@Some word s6) (@TEmpty word)) (@Some word (Z_to_bv 64 7)) (@TNode word (@TEmpty word) (@Some word t5) (@TEmpty word)))))) FRf (if negb (@bv_ltu 64 (Z_to_bv 64 7) (zx32 (Z_to_bv 64 (is_bits ist)))) then Z_to_bv 64 (addr! (AddrUS.f_inflateSync + 0x12c)) else Z_to_bv 64 (addr! (AddrUS.f_inflateSync + 0xc4))) fc (@None word) m0 (seg_rom psegsUS)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FRf fc lo ab pv inp no ao errv inb z ist L BITS PVAB pb PB0 PB1 S m0 CNI CAI CNO CAO INL INAB RC MI ATL LOSP SPAB AB SP16 TP RAE FRM st' RQ WRS SHI PV0 PVH NLT sb SB0 SB1 PR4 PVF INP0 INTOP SF PVSa Emode Ewrap Eflags Ewbits Ewblk Ehold Ebits BRG CKF HVC MU WM ST B0 B1 NBUF p b4 b5 b6 b7 LP FR4 IMODE hk Ehk HLC BTC N4 RH RHB HK0 HKR BODYD.
    pose proof (@ATOP_lo rc) as AL.
    pose proof (@ATOP_hi rc) as AH.
            rewrite N4 in *.
          if_cases KD; zify_cond KD; rewrite ?bits_u in KD by dlia; [exfalso; clear - KD N4 BRG; Z.div_mod_to_equations; dlia|].
          zstep. match goal with |- context [le1 ?X] => change (le1 X) with [Z_to_bv 8 (bv_unsigned X)] end. mem_after_store.
          zstep. zstep. zstep. zstep. zstep. if_cases KL; [exfalso; vm_compute in KL; discriminate KL|].
          zstep. match goal with |- context [le1 ?X] => change (le1 X) with [Z_to_bv 8 (bv_unsigned X)] end. mem_after_store.
          zstep. zstep. zstep. zstep. zstep. if_cases KL2; [exfalso; vm_compute in KL2; discriminate KL2|].
          zstep. match goal with |- context [le1 ?X] => change (le1 X) with [Z_to_bv 8 (bv_unsigned X)] end. mem_after_store.
          zstep. zstep. zstep. zstep. zstep. if_cases KL3; [exfalso; vm_compute in KL3; discriminate KL3|].

          zstep. match goal with |- context [le1 ?X] => change (le1 X) with [Z_to_bv 8 (bv_unsigned X)] end. mem_after_store.
          zstep. zstep. zstep. zstep. zstep. if_cases KL4; [exfalso; vm_compute in KL4; discriminate KL4|].

          zstep. zstep.
          change (8 * 4) with 32 in HK0. rewrite HK0 in HLC.
          pose proof (bytes_at_firstnU _ _ _ 4 (frame_buf12U _ _ _ _ _ _ _ _ LP FR4)) as BUF. cbn [firstn] in BUF.
          replace (bv_unsigned sp + -64 + 12) with (bv_unsigned sp + -52) in BUF by dlia.
          eapply (BODYD _ 4); [dlia| dlia| eassumption| eassumption| eassumption| eassumption| eassumption| | eassumption ..].
          unfold to_bytes. change (Z.to_nat 4) with 4%nat. cbn [drain_bytes map].
          rewrite <- !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiSyncLemP.byte_of by (repeat (apply shr_range; [|dlia]); dlia). rewrite ?Z.shiftr_shiftr by dlia. exact BUF. 
  Qed.

   
  Lemma zsync_drainsU :
    forall (d : DS),
    forall (st : PState),
    forall (LB LBL : list block),
    forall (HA : Z → option Z),
    forall (m : mem),
    forall (ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    forall (FRf : bvmap 5 word),
    forall (fc : bv 32),
    forall (lo ab pv inp no ao : Z),
    forall (errv : word),
    forall (inb : list Z),
    forall (z : zstrm),
    forall (ist : inflate_state),
    let L : N → option block := LibBlkMap.bmap (@d_blocks bptr zt zobj d) LBL in
    forall (SR : ZiRepU.srep_inf m L HA pv z ist),
    forall (BITS : is_bits ist < 40),
    forall (PVAB : pv + 112 <= ab),
    forall (pb : block),
    forall (PB0 : blk_addr pb <= pv),
    forall (PB1 : pv + 112 <= blk_addr pb + blk_size pb),
    forall (m1 : mem),
    forall (CNI : rw_cells psegsUS m1 (pv + 0) [C8 (Z_to_bv 64 inp)]),
    forall (CAI : rw_cells psegsUS m1 (pv + 8) [C4 (Z_to_bv 64 (@ZIface.zlength Z inb))]),
    forall (CNO : rw_cells psegsUS m1 (pv + 24) [C8 (Z_to_bv 64 no)]),
    forall (CAO : rw_cells psegsUS m1 (pv + 32) [C4 (Z_to_bv 64 ao)]),
    forall (INL : @ZIface.zlength Z inb < 2 ^ 32),
    forall (INAP : ∀ a : Z, inp <= a < inp + @ZIface.zlength Z inb → ¬ DslSpec.LibRepP.fp_strm pv a ∧ ¬ DslSpec.LibRepP.fp_blks L (inf_blks ist) a),
    forall (INRR : rclient_range (LB ++ LBL) (@bv_unsigned 64 sp) inp (@ZIface.zlength Z inb)),
    forall (INAB : inp + @ZIface.zlength Z inb <= ab),
    forall (RC : - 2 ^ 31 <= Z_OK < 2 ^ 31 ∧ - 2 ^ 31 <= Z_DATA_ERROR < 2 ^ 31),
    forall (HP : @RHEAP rc st (LB ++ LBL) m),
    forall (AUX : @rauxv_ok rc m ab),
    forall (MI : mem_inv psegsUS m1),
    forall (ATL : @ATOP rc <= lo),
    forall (LOSP : lo + 16384 <= @bv_unsigned 64 sp),
    forall (SPAB : @bv_unsigned 64 sp <= ab),
    forall (AB : ab <= 2 ^ 47),
    forall (SP16 : @bv_unsigned 64 sp mod 16 = 0),
    forall (TP : tp = Z_to_bv 64 RATP),
    forall (RAE : @bv_unsigned 64 ra mod 2 = 0),
    forall (FRM : frm0 fc),
    forall (st' : inflate_state),
    forall (S W h0 : Z),
    forall (RQ : ZiSeqR.rqp st' = ZiSeqR.rqp ist),
    forall (SAt : ZiRepU.srep_inf_at m L HA pv z st' S W h0),
    forall (ZST : rw_cells psegsUS m1 (pv + 56) [C8 (Z_to_bv 64 S)]),
    forall (ZOP : rw_cells psegsUS m1 (pv + 80) [C8 (Z_to_bv 64 0)]),
    forall (ISTRM : rw_cells psegsUS m1 S [C8 (Z_to_bv 64 pv)]),
    forall (IMODE : rw_cells psegsUS m1 (S + 8) [C4 (Z_to_bv 64 (is_mode ist))]),
    forall (WRS : wr_at psegsUS m1 S 7176),
    forall (S8 : S mod 8 = 0),
    forall (SHI : S + 7176 <= 2 ^ 47),
    forall (PV0 : 0 < pv),
    forall (PV8 : pv mod 8 = 0),
    forall (PVH : pv + 2 ^ 8 <= 2 ^ 64),
    forall (MR : 16180 <= is_mode ist <= 16211),
    forall (EMD : is_mode st' = is_mode ist),
    forall (ESB : is_self_blk st' = is_self_blk ist),
    forall (EWB : is_window_blk st' = is_window_blk ist),
    forall (NLT : 0 <= @ZIface.zlength Z inb),
    forall (SC : IS6.is6_scalars m S {| ISLayout.q_strm := pv; ISLayout.q_window := W |} (iset_head st' h0)),
    forall (SA : IS6.is6_arrays m S st'),
    forall (RG : ZiRepU.isk_ranges st'),
    forall (BLK : ZiRepU.isk_blocks_hz HookHdrU.HOOK_HDR L st' S W),
    forall (APt : ZiRepU.isk_apart pv S W st'),
    forall (IV : ZiRepU.isk_inv st' S W),
    forall (IBL : ∀ (b : N) (blk : block), @In N b (inf_blks ist) → L b = @Some block blk → @In block blk LBL),
    forall (sb : block),
    forall (SB0 : blk_addr sb <= S),
    forall (SB1 : S + 7176 <= blk_addr sb + blk_size sb),
    forall (BR0 : 0 < blk_addr sb),
    forall (BR1 : blk_addr sb mod 16 = 0),
    forall (BR2 : 0 <= blk_size sb),
    forall (BR3 : blk_addr sb + blk_size sb <= @ATOP rc),
    forall (PR4 : blk_addr pb + blk_size pb <= @ATOP rc),
    forall (PVF : pv + 112 <= @bv_unsigned 64 sp + -64 ∨ @bv_unsigned 64 sp <= pv),
    forall (INF : inp + @ZIface.zlength Z inb <= @bv_unsigned 64 sp + -64 ∨ @bv_unsigned 64 sp <= inp),
    forall (INP0 : 0 < inp),
    forall (INTOP : inp + @ZIface.zlength Z inb < 2 ^ 64),
    forall (SF : S + 7176 <= @bv_unsigned 64 sp + -64),
    forall (PVSa : pv + 112 <= S ∨ S + 7176 <= pv),
    forall (XS : ∀ a : Z, S <= a < S + 7176 → DslSpec.LibRepP.fp_blks L (inf_blks ist) a),
    forall (IBLE : inf_blks st' = inf_blks ist),
    forall (FPB : ∀ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks L (inf_blks st') a → 0 <= a < 2 ^ 64 ∧ ¬ @bv_unsigned 64 sp + -64 <= a < @bv_unsigned 64 sp),
    forall (Emode : is_mode st' = is_mode ist),
    forall (Elast : is_last st' = is_last ist),
    forall (Ewrap : is_wrap st' = is_wrap ist),
    forall (Ehd : is_havedict st' = is_havedict ist),
    forall (Eflags : is_flags st' = is_flags ist),
    forall (Edmax : is_dmax st' = is_dmax ist),
    forall (Etotal : is_total st' = is_total ist),
    forall (Ehead : is_head st' = is_head ist),
    forall (Ewbits : is_wbits st' = is_wbits ist),
    forall (Ewsize : is_wsize st' = is_wsize ist),
    forall (Ewhave : is_whave st' = is_whave ist),
    forall (Ewnext : is_wnext st' = is_wnext ist),
    forall (Ewblk : is_window_blk st' = is_window_blk ist),
    forall (Ehold : is_hold st' = is_hold ist),
    forall (Ebits : is_bits st' = is_bits ist),
    forall (Elc : is_lencode st' = is_lencode ist),
    forall (Edc : is_distcode st' = is_distcode ist),
    forall (Enext : is_next st' = is_next ist),
    forall (Esane : is_sane st' = is_sane ist),
    forall (Eback : is_back st' = is_back ist),
    forall (Eself : is_self_blk st' = is_self_blk ist),
    forall (BRG : 0 <= is_bits ist < 2 ^ 32),
    forall (CKF : Inflate.inflateStateCheck ist = false),
    forall (CBITS : MemRel.cell Segs6u.s6u_segs m (S + 104) 4 (is_bits ist)),
    forall (BTC : rw_cells psegsUS m1 (S + 104) [C4 (Z_to_bv 64 (is_bits ist))]),
    forall (CHAVE : MemRel.cell Segs6u.s6u_segs m (S + 156) 4 (is_have st')),
    forall (HVC : rw_cells psegsUS m1 (S + 156) [C4 (Z_to_bv 64 (is_have st'))]),
    forall (HVR : 0 <= is_have st' < 2 ^ 32),
    forall (SAT_FR : ∀ (m' : mem) (s : inflate_state), munch [(@bv_unsigned 64 sp + -64, @bv_unsigned 64 sp)] m m' → inf_blks s = inf_blks st' → ZiRepU.srep_inf_at m L HA pv z s S W h0 → ZiRepU.srep_inf_at m' L HA pv z s S W h0),
    forall (INBB : 0 <= inp ∧ inp + Z.of_nat (@length Z inb) <= 2 ^ 64),
    forall (INBh : hide (bytes_at psegsUS m inp (to_bytes inb))),
    forall (MU : munch [(@bv_unsigned 64 sp + -64, @bv_unsigned 64 sp)] m m1),
    forall (WM : wmono psegsUS m m1),
    forall (ST : stk psegsUS m1 lo (@bv_unsigned 64 sp + -64)),
    forall (junk : list byte),
    forall (FR : rw_cells psegsUS m1 (@bv_unsigned 64 sp + -64) [CB 16 (@firstn byte 16 (@firstn byte 24 (@firstn byte 32 (@firstn byte 40 (@firstn byte 48 (@firstn byte 56 junk)))))); C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (B0 : 16180 <= is_mode ist),
    forall (B1 : is_mode ist <= 16211),
    forall (NBUF : (@ZIface.zlength Z inb =? 0) && (is_bits ist <? 8) = false),
    forall (BODY2 : ∀ (mX : mem) (g : Z) (y1 y2 y3 y4 y6 y7 yt0 : word) (junkX : list byte), munch [(@bv_unsigned 64 sp + -64, @bv_unsigned 64 sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mX → wmono psegsUS m mX → mem_inv psegsUS mX → stk psegsUS mX lo (@bv_unsigned 64 sp + -64) → rw_cells psegsUS mX (@bv_unsigned 64 sp + -64) [CB 16 junkX; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] → ZiRepU.srep_inf_at mX L HA pv z (pre_sync st') S W h0 → is_have (pre_sync st') = g → 0 <= g < 2 ^ 32 → rw_cells psegsUS mX (pv + 0) [C8 (Z_to_bv 64 inp)] → rw_cells psegsUS mX (pv + 8) [C4 (Z_to_bv 64 (@ZIface.zlength Z inb))] → rw_cells psegsUS mX (pv + 24) [C8 (Z_to_bv 64 no)] → rw_cells psegsUS mX (pv + 32) [C4 (Z_to_bv 64 ao)] → bytes_at psegsUS mX inp (to_bytes inb) → evt psegsUS (λ ms' : machine_state, @implM PState psegsUS (inflate_state * ZRet * DS) (@zliftD PState bptr zt zobj raw_malloc raw_free (inflate_state * ZRet) req_fa G0 (λ hk : zhooks zghost, @InflateSync.V14.inflateSync_m ivar_16 zghost hk ist {| zc_input := inb; zc_avail_out := 0; zc_strm := z |}) d) st (λ (r : inflate_state * ZRet * DS) (st'0 : PState) (ms'0 : machine_state), let '(ist', zr, d') := r in @ZiStmt2DUE.zi_hook_post_e rc (λ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks L (inf_blks ist) a) d st LB LBL m errv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'0 (λ (m' : mem) (L' : N → option block) (nb : list (N * (bptr * Z))) (fr : list N), nb = [] ∧ fr = match is_window_blk ist with | @Some _ bw => match is_window_blk ist' with | @Some _ _ => [] | @None _ => [bw] end | @None _ => [] end ∧ @Permutation N (inf_blks ist) (fr ++ inf_blks ist') ∧ ZiRepU.srep_inf m' L' HA pv (zr_strm zr) ist' ∧ 0 <= zr_consumed zr <= @ZIface.zlength Z inb ∧ zi_cursors m' pv (inp + zr_consumed zr) (@ZIface.zlength Z inb - zr_consumed zr) no ao ∧ InflateCarReq.CARq ist') ms'0) ms') (MS (@bvmap_set 5 word (5%bv : reg) yt0 (@bvmap_set 5 word (17%bv : reg) y7 (@bvmap_set 5 word (16%bv : reg) y6 (@bvmap_set 5 word (14%bv : reg) y4 (@bvmap_set 5 word (13%bv : reg) y3 (@bvmap_set 5 word (12%bv : reg) y2 (@bvmap_set 5 word (11%bv : reg) y1 (@TNode word (@TNode word (@TNode word (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word t6) (@TEmpty word)) (@Some word (sx32 (Z_to_bv 64 (@ZIface.zlength Z inb)))) (@TEmpty word)) (@Some word t2) (@TNode word (@TEmpty word) (@Some word s7) (@TEmpty word))) (@Some word gp) (@TNode word (@TNode word (@TEmpty word) (@Some word s3) (@TEmpty word)) (@Some word (Z_to_bv 64 16384)) (@TNode word (@TEmpty word) (@Some word s11) (@TEmpty word)))) (@Some word ra) (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word a7) (@TEmpty word)) (@Some word (Z_to_bv 64 S)) (@TNode word (@TEmpty word) (@Some word s9) (@TEmpty word))) (@Some word t0) (@TNode word (@TNode word (@TEmpty word) (@Some word s5) (@TEmpty word)) (@Some word (Z_to_bv 64 16211)) (@TNode word (@TEmpty word) (@Some word t4) (@TEmpty word))))) (@None word) (@TNode word (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word a6) (@TEmpty word)) (@Some word s0) (@TNode word (@TEmpty word) (@Some word s8) (@TEmpty word))) (@Some word tp) (@TNode word (@TNode word (@TEmpty word) (@Some word s4) (@TEmpty word)) (@Some word (Z_to_bv 64 (is_mode ist))) (@TNode word (@TEmpty word) (@Some word t3) (@TEmpty word)))) (@Some word (Z_to_bv 64 (@bv_unsigned 64 sp + -64))) (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word s2) (@TEmpty word)) (@Some word (Z_to_bv 64 pv)) (@TNode word (@TEmpty word) (@Some word s10) (@TEmpty word))) (@Some word t1) (@TNode word (@TNode word (@TEmpty word) (@Some word s6) (@TEmpty word)) (@Some word (Z_to_bv 64 31)) (@TNode word (@TEmpty word) (@Some word t5) (@TEmpty word))))))))))))) FRf (Z_to_bv 64 (addr! (AddrUS.f_inflateSync + 0x1b0))) fc (@None word) mX (seg_rom psegsUS))),
    forall (MNS : is_mode ist ≠ 16211),
    evt psegsUS (λ ms' : machine_state, @implM PState psegsUS (inflate_state * ZRet * DS) (@zliftD PState bptr zt zobj raw_malloc raw_free (inflate_state * ZRet) req_fa G0 (λ hk : zhooks zghost, @InflateSync.V14.inflateSync_m ivar_16 zghost hk ist {| zc_input := inb; zc_avail_out := 0; zc_strm := z |}) d) st (λ (r : inflate_state * ZRet * DS) (st'0 : PState) (ms'0 : machine_state), let '(ist', zr, d') := r in @ZiStmt2DUE.zi_hook_post_e rc (λ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks L (inf_blks ist) a) d st LB LBL m errv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'0 (λ (m' : mem) (L' : N → option block) (nb : list (N * (bptr * Z))) (fr : list N), nb = [] ∧ fr = match is_window_blk ist with | @Some _ bw => match is_window_blk ist' with | @Some _ _ => [] | @None _ => [bw] end | @None _ => [] end ∧ @Permutation N (inf_blks ist) (fr ++ inf_blks ist') ∧ ZiRepU.srep_inf m' L' HA pv (zr_strm zr) ist' ∧ 0 <= zr_consumed zr <= @ZIface.zlength Z inb ∧ zi_cursors m' pv (inp + zr_consumed zr) (@ZIface.zlength Z inb - zr_consumed zr) no ao ∧ InflateCarReq.CARq ist') ms'0) ms') (MS (@TNode word (@TNode word (@TNode word (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word t6) (@TEmpty word)) (@Some word (sx32 (Z_to_bv 64 (@ZIface.zlength Z inb)))) (@TEmpty word)) (@Some word t2) (@TNode word (@TEmpty word) (@Some word s7) (@TEmpty word))) (@Some word gp) (@TNode word (@TNode word (@TEmpty word) (@Some word s3) (@TEmpty word)) (@Some word (Z_to_bv 64 16384)) (@TNode word (@TEmpty word) (@Some word s11) (@TEmpty word)))) (@Some word ra) (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word a7) (@TEmpty word)) (@Some word (Z_to_bv 64 S)) (@TNode word (@TEmpty word) (@Some word s9) (@TEmpty word))) (@Some word t0) (@TNode word (@TNode word (@TEmpty word) (@Some word s5) (@TEmpty word)) (@Some word (Z_to_bv 64 16211)) (@TNode word (@TEmpty word) (@Some word t4) (@TEmpty word))))) (@None word) (@TNode word (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word a6) (@TEmpty word)) (@Some word s0) (@TNode word (@TEmpty word) (@Some word s8) (@TEmpty word))) (@Some word tp) (@TNode word (@TNode word (@TEmpty word) (@Some word s4) (@TEmpty word)) (@Some word (Z_to_bv 64 (is_mode ist))) (@TNode word (@TEmpty word) (@Some word t3) (@TEmpty word)))) (@Some word (Z_to_bv 64 (@bv_unsigned 64 sp + -64))) (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word s2) (@TEmpty word)) (@Some word (Z_to_bv 64 pv)) (@TNode word (@TEmpty word) (@Some word s10) (@TEmpty word))) (@Some word t1) (@TNode word (@TNode word (@TEmpty word) (@Some word s6) (@TEmpty word)) (@Some word (Z_to_bv 64 31)) (@TNode word (@TEmpty word) (@Some word t5) (@TEmpty word)))))) FRf (if @bv_eqb 64 (Z_to_bv 64 (is_mode ist)) (Z_to_bv 64 16211) then Z_to_bv 64 (addr! (AddrUS.f_inflateSync + 0x1b0)) else Z_to_bv 64 (addr! (AddrUS.f_inflateSync + 0x94))) fc (@None word) m1 (seg_rom psegsUS)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FRf fc lo ab pv inp no ao errv inb z ist L SR BITS PVAB pb PB0 PB1 m1 CNI CAI CNO CAO INL INAP INRR INAB RC HP AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM st' S W h0 RQ SAt ZST ZOP ISTRM IMODE WRS S8 SHI PV0 PV8 PVH MR EMD ESB EWB NLT SC SA RG BLK APt IV IBL sb SB0 SB1 BR0 BR1 BR2 BR3 PR4 PVF INF INP0 INTOP SF PVSa XS IBLE FPB Emode Elast Ewrap Ehd Eflags Edmax Etotal Ehead Ewbits Ewsize Ewhave Ewnext Ewblk Ehold Ebits Elc Edc Enext Esane Eback Eself BRG CKF CBITS BTC CHAVE HVC HVR SAT_FR INBB INBh MU WM ST junk FR B0 B1 NBUF BODY2 MNS.
    pose proof (@ATOP_lo rc) as AL.
    pose proof (@ATOP_hi rc) as AH.
          bf B8.

        pose proof (SAT_FR _ st' MU eq_refl SAt) as SAt0. pose proof SAt0 as (_ & _ & SC0 & _).
        pose proof (IS6.is6_hold _ _ _ _ SC0) as CHOLD. cbn [is_hold iset_head] in CHOLD. rewrite Ehold in CHOLD.
        match type of CHOLD with MemRel.cell _ ?mm _ _ _ =>
          assert (HLC : rw_cells psegsUS mm (S + 96) [C8 (Z_to_bv 64 (is_hold ist))])
        end.
        { pose proof SAt0 as (_ & _ & _ & _ & _ & _ & _ & (WRS0 & _) & _ & _). unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in WRS0.
          eapply ZiUpdU.cell_rw_C8; [exact CHOLD| exact WRS0| dlia| dlia]. }
        clear CHOLD SC0.
        apply (munch_add_syncU m _ _ _ S) in MU.
        destruct (frame_split12U _ _ _ _ FR) as (p & b4 & b5 & b6 & b7 & LP & FR4). clear FR.

        do 6 zstep. do 5 zstep.

        rewrite (bits_u (is_bits ist)) in * by dlia. rewrite (land_m8 (is_bits ist)) in * by dlia.
        assert (NC : is_bits ist / 8 = 0 \/ is_bits ist / 8 = 1 \/ is_bits ist / 8 = 2 \/ is_bits ist / 8 = 3 \/ is_bits ist / 8 = 4)
          by (Z.div_mod_to_equations; dlia).
        pose proof RG as RG'. unfold ZiRepU.isk_ranges in RG'.
        destruct RG' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RH & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                         & _ & _ & _ & _ & _ & _ & RHB). rewrite Ehold in RH. rewrite Ehold, Ebits in RHB.
        assert (HKE : Z.land (is_hold ist) 18446744073709551615 ≫ Z.land (Z.land (is_bits ist) 7) 63
                      = Z.shiftr (is_hold ist) (is_bits ist mod 8)).
        { rewrite land64_id by dlia. f_equal. change 7 with (Z.ones 3). rewrite Z.land_ones by dlia.
          change 63 with (Z.ones 6). rewrite Z.land_ones by dlia. apply Z.mod_small.
          pose proof (Z.mod_pos_bound (is_bits ist) (2^3) ltac:(dlia)). change (2^6) with 64. change (2^3) with 8 in *. dlia. }
        rewrite HKE in *.
        pose proof (hold_drain0 (is_hold ist) (is_bits ist) (conj (proj1 RH) RHB) (proj1 BRG)) as HK0.
        pose proof (shr_range (is_hold ist) (is_bits ist mod 8) ltac:(dlia) ltac:(pose proof (Z.mod_pos_bound (is_bits ist) 8 ltac:(dlia)); dlia)) as HKR.
        remember (Z.shiftr (is_hold ist) (is_bits ist mod 8)) as hk eqn:Ehk.

        assert (EPS : forall G, fst (InflateSync.syncsearch 0 (drain_bytes hk (Z.to_nat (is_bits ist / 8)))) = G ->
                       pre_sync st' = iset_have (iset_bits (iset_hold (iset_mode st' SYNC) 0) 0) G).
        { intros G EG. rewrite (pre_sync_drain st') by (unfold SYNC; rewrite ?Emode, ?Ebits, ?Ehold; dlia).
          replace (Z.shiftr (is_hold st') (is_bits st')) with 0
            by (rewrite Ehold, Ebits, Z.shiftr_div_pow2 by dlia; symmetry; apply Z.div_small; dlia).
          rewrite Ehold, Ebits, <- Ehk, EG. reflexivity. }
        assert (INBm : forall mD : mem, munch [(bv_unsigned sp + -64, bv_unsigned sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mD ->
                         bytes_at psegsUS mD inp (to_bytes inb)).
        { intros mD MUD. unfold hide in INBh. apply (bytes_at_agree psegsUS m mD inp (to_bytes inb) INBh). intros x Hx.
          unfold to_bytes in Hx. rewrite length_map in Hx.
          assert (NS : ~ (S <= x < S + 7176)).
          { intros Hs. apply (proj2 (INAP x ltac:(clear - Hx; unfold ZIface.zlength; dlia))). apply XS. exact Hs. }
          apply MUD. rewrite wa_unsigned by (clear - Hx INBB; dlia). cbn [outside].
          unfold ZIface.zlength in INF. repeat split; try exact I; clear - Hx INF NS; dlia. }
        assert (WAP : W <> 0 -> forall x, W <= x < W + arr_len (is_window st') -> ~ (bv_unsigned sp + -64 <= x < bv_unsigned sp)).
        { intros WNZ x Hx. pose proof BLK as (_ & GW). unfold ZRepU.ogrant_at, ZRepU.ogrant_at_hz in GW.
          destruct (is_window_blk st') as [wb|] eqn:EWB'; [|exfalso; exact (WNZ GW)].
          apply (proj2 (FPB x (or_intror (ZdLawsU.grant_in L wb W (arr_len (is_window st')) x (inf_blks st') GW
                                            (ZiLawsU.in_inf_win _ _ EWB') Hx)))). }

        tclear SR; tclear HP; tclear AUX; tclear IBL; tclear INAP; tclear INRR; tclear ZST; tclear ZZA; tclear ZZF; tclear ZOP;
        tclear ISTRM; tclear SLO; tclear MR; tclear EMD; tclear ESB; tclear EWB; tclear SC; tclear SA; tclear RG; tclear BLK; tclear APt;
        tclear IV; tclear BR0; tclear BR1; tclear BR2; tclear BR3; tclear INF; tclear IBLE; tclear FPB;
        tclear Elast; tclear Ehd; tclear Edmax; tclear Etotal; tclear Ehead; tclear Ewsize; tclear Ewhave; tclear Ewnext;
        tclear Elc; tclear Edc; tclear Enext; tclear Esane; tclear Eback; tclear Eself; tclear CBITS; tclear CHAVE; tclear HVR;
        tclear SAT_FR; tclear INBB; tclear INBh; tclear SAt0; tclear HKE; tclear MNS; tclear PV8; tclear S8.

        match goal with |- evt ?sg ?Q (MS ?R ?FF _ ?fcc ?rv _ ?ro) =>
          assert (BODYD : forall (mD : mem) (nn : Z) (c4 c5 c6 c7 : byte) (a1v a2v a4v : word),
            1 <= nn <= 4 -> nn = is_bits ist / 8 ->
            munch [(bv_unsigned sp + -64, bv_unsigned sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mD ->
            wmono psegsUS m mD -> mem_inv psegsUS mD -> stk psegsUS mD lo (bv_unsigned sp + -64) ->
            rw_cells psegsUS mD (bv_unsigned sp + -64) [CB 12 p; C1 c4; C1 c5; C1 c6; C1 c7; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
            bytes_at psegsUS mD (bv_unsigned sp + -52) (to_bytes (drain_bytes hk (Z.to_nat nn))) ->
            rw_cells psegsUS mD (S + 8) [C4 (Z_to_bv 64 16211)] -> rw_cells psegsUS mD (S + 96) [C8 (Z_to_bv 64 0)] ->
            rw_cells psegsUS mD (S + 104) [C4 (Z_to_bv 64 0)] -> rw_cells psegsUS mD (S + 156) [C4 (Z_to_bv 64 (is_have st'))] ->
            rw_cells psegsUS mD (pv + 0) [C8 (Z_to_bv 64 inp)] -> rw_cells psegsUS mD (pv + 8) [C4 (Z_to_bv 64 (ZIface.zlength inb))] ->
            rw_cells psegsUS mD (pv + 24) [C8 (Z_to_bv 64 no)] -> rw_cells psegsUS mD (pv + 32) [C4 (Z_to_bv 64 ao)] ->
            evt sg Q (MS (bvmap_set (14%bv : reg) a4v (bvmap_set (13%bv : reg) (Z_to_bv 64 nn) (bvmap_set (12%bv : reg) a2v
                           (bvmap_set (11%bv : reg) a1v R)))) FF (Z_to_bv 64 (addr! (AddrUS.f_inflateSync + 0x150))) fcc rv mD ro))
        end.
        { exact (zsync_drain_bodyU d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FRf fc lo ab pv inp no ao errv inb z ist BITS PVAB pb PB0 PB1 S m0 CNI CAI CNO CAO INL INAB RC MI ATL LOSP SPAB AB SP16 TP RAE FRM st' W h0 RQ SAt WRS SHI PV0 PVH NLT sb SB0 SB1 PR4 PVF INP0 INTOP SF PVSa Emode Ewrap Eflags Ewbits Ewblk Ehold Ebits BRG CKF HVC MU WM ST B0 B1 NBUF BODY2 p b4 b5 b6 b7 LP FR4 IMODE hk Ehk HLC BTC NC RH RHB HK0 HKR EPS INBm WAP). }

        zstep.
        destruct NC as [N0|[N1|[N2|[N3|N4]]]].
        +
          rewrite N0 in *.
          if_cases KD; zify_cond KD; rewrite ?bits_u in KD by dlia; [| exfalso; clear - KD N0 BRG; Z.div_mod_to_equations; dlia].
          zstep. zstep. zstep. zstep. zstep. zstep.
          change (8 * 0) with 0 in HK0. rewrite Z.shiftr_0_r in HK0. rewrite HK0 in HLC.
          assert (EG : fst (InflateSync.syncsearch 0 (drain_bytes hk (Z.to_nat 0))) = 0) by reflexivity.
          eapply (BODY2 _ 0).
          * exact MU.
          * exact WM.
          * eassumption.
          * eassumption.
          * exact (frame_join12U _ _ _ _ _ _ _ _ LP FR4).
          * rewrite (EPS 0 EG). eapply (srep_at_drainU m _ L HA pv z st' S W h0 (bv_unsigned sp) 0 SAt MU WM SF PVF WAP); first [dlia| eassumption].
          * rewrite (EPS 0 EG). reflexivity.
          * dlia.
          * eassumption.
          * eassumption.
          * eassumption.
          * eassumption.
          * exact (INBm _ MU).
        +
          rewrite N1 in *.
          if_cases KD; zify_cond KD; rewrite ?bits_u in KD by dlia; [exfalso; clear - KD N1 BRG; Z.div_mod_to_equations; dlia|].

          zstep. match goal with |- context [le1 ?X] => change (le1 X) with [Z_to_bv 8 (bv_unsigned X)] end. mem_after_store.

          zstep. zstep. zstep. zstep. zstep. if_cases KL; [| exfalso; vm_compute in KL; discriminate KL].

          zstep. zstep.
          change (8 * 1) with 8 in HK0. rewrite HK0 in HLC.
          pose proof (bytes_at_firstnU _ _ _ 1 (frame_buf12U _ _ _ _ _ _ _ _ LP FR4)) as BUF. cbn [firstn] in BUF.
          replace (bv_unsigned sp + -64 + 12) with (bv_unsigned sp + -52) in BUF by dlia.
          eapply (BODYD _ 1); [dlia| dlia| eassumption| eassumption| eassumption| eassumption| eassumption| | eassumption ..].
          unfold to_bytes. change (Z.to_nat 1) with 1%nat. cbn [drain_bytes map].
          rewrite <- !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiSyncLemP.byte_of by (repeat (apply shr_range; [|dlia]); dlia). exact BUF.
        +
          rewrite N2 in *.
          if_cases KD; zify_cond KD; rewrite ?bits_u in KD by dlia; [exfalso; clear - KD N2 BRG; Z.div_mod_to_equations; dlia|].

          zstep. match goal with |- context [le1 ?X] => change (le1 X) with [Z_to_bv 8 (bv_unsigned X)] end. mem_after_store.
          zstep. zstep. zstep. zstep. zstep. if_cases KL; [exfalso; vm_compute in KL; discriminate KL|].

          zstep. match goal with |- context [le1 ?X] => change (le1 X) with [Z_to_bv 8 (bv_unsigned X)] end. mem_after_store.
          zstep. zstep. zstep. zstep. zstep. if_cases KL2; [| exfalso; vm_compute in KL2; discriminate KL2].

          zstep. zstep.
          change (8 * 2) with 16 in HK0. rewrite HK0 in HLC.
          pose proof (bytes_at_firstnU _ _ _ 2 (frame_buf12U _ _ _ _ _ _ _ _ LP FR4)) as BUF. cbn [firstn] in BUF.
          replace (bv_unsigned sp + -64 + 12) with (bv_unsigned sp + -52) in BUF by dlia.
          eapply (BODYD _ 2); [dlia| dlia| eassumption| eassumption| eassumption| eassumption| eassumption| | eassumption ..].
          unfold to_bytes. change (Z.to_nat 2) with 2%nat. cbn [drain_bytes map].
          rewrite <- !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiSyncLemP.byte_of by (repeat (apply shr_range; [|dlia]); dlia). rewrite ?Z.shiftr_shiftr by dlia. exact BUF.
        +
          { exact (zsync_drain3U d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FRf fc lo ab pv inp no ao errv inb z ist BITS PVAB pb PB0 PB1 S m0 CNI CAI CNO CAO INL INAB RC MI ATL LOSP SPAB AB SP16 TP RAE FRM st' RQ WRS SHI PV0 PVH NLT sb SB0 SB1 PR4 PVF INP0 INTOP SF PVSa Emode Ewrap Eflags Ewbits Ewblk Ehold Ebits BRG CKF HVC MU WM ST B0 B1 NBUF p b4 b5 b6 b7 LP FR4 IMODE hk Ehk HLC BTC N3 RH RHB HK0 HKR BODYD). }
        +
          { exact (zsync_drain4U d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FRf fc lo ab pv inp no ao errv inb z ist BITS PVAB pb PB0 PB1 S m0 CNI CAI CNO CAO INL INAB RC MI ATL LOSP SPAB AB SP16 TP RAE FRM st' RQ WRS SHI PV0 PVH NLT sb SB0 SB1 PR4 PVF INP0 INTOP SF PVSa Emode Ewrap Eflags Ewbits Ewblk Ehold Ebits BRG CKF HVC MU WM ST B0 B1 NBUF p b4 b5 b6 b7 LP FR4 IMODE hk Ehk HLC BTC N4 RH RHB HK0 HKR BODYD). }
  Qed.

   
  Lemma zsync_bodyU :
    forall (d : DS),
    forall (st : PState),
    forall (LB LBL : list block),
    forall (HA : Z → option Z),
    forall (m : mem),
    forall (ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    forall (FRf : bvmap 5 word),
    forall (fc : bv 32),
    forall (lo ab pv inp no ao : Z),
    forall (errv : word),
    forall (inb : list Z),
    forall (z : zstrm),
    forall (ist : inflate_state),
    let L : N → option block := LibBlkMap.bmap (@d_blocks bptr zt zobj d) LBL in
    forall (SR : ZiRepU.srep_inf m L HA pv z ist),
    forall (CQ : InflateCarReq.CARq ist),
    forall (CW : InflateCarReq.CARw ist),
    forall (WC : InflateInvW.WCL ist),
    forall (BITS : is_bits ist < 40),
    forall (PVAB : pv + 112 <= ab),
    forall (pb : block),
    forall (PB0 : blk_addr pb <= pv),
    forall (PB1 : pv + 112 <= blk_addr pb + blk_size pb),
    forall (m1 : mem),
    forall (CNI : rw_cells psegsUS m1 (pv + 0) [C8 (Z_to_bv 64 inp)]),
    forall (CAI : rw_cells psegsUS m1 (pv + 8) [C4 (Z_to_bv 64 (@ZIface.zlength Z inb))]),
    forall (CNO : rw_cells psegsUS m1 (pv + 24) [C8 (Z_to_bv 64 no)]),
    forall (CAO : rw_cells psegsUS m1 (pv + 32) [C4 (Z_to_bv 64 ao)]),
    forall (INR : @Forall Z (λ b : Z, 0 <= b < 256) inb),
    forall (INL : @ZIface.zlength Z inb < 2 ^ 32),
    forall (INAP : ∀ a : Z, inp <= a < inp + @ZIface.zlength Z inb → ¬ DslSpec.LibRepP.fp_strm pv a ∧ ¬ DslSpec.LibRepP.fp_blks L (inf_blks ist) a),
    forall (INRR : rclient_range (LB ++ LBL) (@bv_unsigned 64 sp) inp (@ZIface.zlength Z inb)),
    forall (INAB : inp + @ZIface.zlength Z inb <= ab),
    forall (CKTIE : hide (is_wrap ist = 0 → is_flags ist = -1)),
    forall (RC : - 2 ^ 31 <= Z_OK < 2 ^ 31 ∧ - 2 ^ 31 <= Z_DATA_ERROR < 2 ^ 31),
    forall (HP : @RHEAP rc st (LB ++ LBL) m),
    forall (AUX : @rauxv_ok rc m ab),
    forall (MI : mem_inv psegsUS m1),
    forall (ATL : @ATOP rc <= lo),
    forall (LOSP : lo + 16384 <= @bv_unsigned 64 sp),
    forall (SPAB : @bv_unsigned 64 sp <= ab),
    forall (AB : ab <= 2 ^ 47),
    forall (SP16 : @bv_unsigned 64 sp mod 16 = 0),
    forall (TP : tp = Z_to_bv 64 RATP),
    forall (RAE : @bv_unsigned 64 ra mod 2 = 0),
    forall (FRM : frm0 fc),
    forall (st' : inflate_state),
    forall (S W h0 : Z),
    forall (SQ : InflateIeq.SEQ ist st'),
    forall (RQ : ZiSeqR.rqp st' = ZiSeqR.rqp ist),
    forall (SAt : ZiRepU.srep_inf_at m L HA pv z st' S W h0),
    forall (ZST : rw_cells psegsUS m1 (pv + 56) [C8 (Z_to_bv 64 S)]),
    forall (ZOP : rw_cells psegsUS m1 (pv + 80) [C8 (Z_to_bv 64 0)]),
    forall (ISTRM : rw_cells psegsUS m1 S [C8 (Z_to_bv 64 pv)]),
    forall (IMODE : rw_cells psegsUS m1 (S + 8) [C4 (Z_to_bv 64 (is_mode ist))]),
    forall (WRS : wr_at psegsUS m1 S 7176),
    forall (S8 : S mod 8 = 0),
    forall (SHI : S + 7176 <= 2 ^ 47),
    forall (PV0 : 0 < pv),
    forall (PV8 : pv mod 8 = 0),
    forall (PVH : pv + 2 ^ 8 <= 2 ^ 64),
    forall (MR : 16180 <= is_mode ist <= 16211),
    forall (EMD : is_mode st' = is_mode ist),
    forall (ESB : is_self_blk st' = is_self_blk ist),
    forall (EWB : is_window_blk st' = is_window_blk ist),
    forall (NLT : 0 <= @ZIface.zlength Z inb),
    forall (SC : IS6.is6_scalars m S {| ISLayout.q_strm := pv; ISLayout.q_window := W |} (iset_head st' h0)),
    forall (SA : IS6.is6_arrays m S st'),
    forall (RG : ZiRepU.isk_ranges st'),
    forall (BLK : ZiRepU.isk_blocks_hz HookHdrU.HOOK_HDR L st' S W),
    forall (APt : ZiRepU.isk_apart pv S W st'),
    forall (IV : ZiRepU.isk_inv st' S W),
    forall (IBL : ∀ (b : N) (blk : block), @In N b (inf_blks ist) → L b = @Some block blk → @In block blk LBL),
    forall (sb : block),
    forall (SBL : @In block sb LBL),
    forall (SB0 : blk_addr sb <= S),
    forall (SB1 : S + 7176 <= blk_addr sb + blk_size sb),
    forall (BR0 : 0 < blk_addr sb),
    forall (BR1 : blk_addr sb mod 16 = 0),
    forall (BR2 : 0 <= blk_size sb),
    forall (BR3 : blk_addr sb + blk_size sb <= @ATOP rc),
    forall (PBin : @In block pb (LB ++ LBL)),
    forall (PR4 : blk_addr pb + blk_size pb <= @ATOP rc),
    forall (PVF : pv + 112 <= @bv_unsigned 64 sp + -64 ∨ @bv_unsigned 64 sp <= pv),
    forall (INF : inp + @ZIface.zlength Z inb <= @bv_unsigned 64 sp + -64 ∨ @bv_unsigned 64 sp <= inp),
    forall (INP0 : 0 < inp),
    forall (INTOP : inp + @ZIface.zlength Z inb < 2 ^ 64),
    forall (SF : S + 7176 <= @bv_unsigned 64 sp + -64),
    forall (PVSa : pv + 112 <= S ∨ S + 7176 <= pv),
    forall (XS : ∀ a : Z, S <= a < S + 7176 → DslSpec.LibRepP.fp_blks L (inf_blks ist) a),
    forall (IBLE : inf_blks st' = inf_blks ist),
    forall (FPB : ∀ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks L (inf_blks st') a → 0 <= a < 2 ^ 64 ∧ ¬ @bv_unsigned 64 sp + -64 <= a < @bv_unsigned 64 sp),
    forall (Emode : is_mode st' = is_mode ist),
    forall (Elast : is_last st' = is_last ist),
    forall (Ewrap : is_wrap st' = is_wrap ist),
    forall (Ehd : is_havedict st' = is_havedict ist),
    forall (Eflags : is_flags st' = is_flags ist),
    forall (Edmax : is_dmax st' = is_dmax ist),
    forall (Etotal : is_total st' = is_total ist),
    forall (Ehead : is_head st' = is_head ist),
    forall (Ewbits : is_wbits st' = is_wbits ist),
    forall (Ewsize : is_wsize st' = is_wsize ist),
    forall (Ewhave : is_whave st' = is_whave ist),
    forall (Ewnext : is_wnext st' = is_wnext ist),
    forall (Ewblk : is_window_blk st' = is_window_blk ist),
    forall (Ehold : is_hold st' = is_hold ist),
    forall (Ebits : is_bits st' = is_bits ist),
    forall (Elc : is_lencode st' = is_lencode ist),
    forall (Edc : is_distcode st' = is_distcode ist),
    forall (Enext : is_next st' = is_next ist),
    forall (Esane : is_sane st' = is_sane ist),
    forall (Eback : is_back st' = is_back ist),
    forall (Eself : is_self_blk st' = is_self_blk ist),
    forall (BRG : 0 <= is_bits ist < 2 ^ 32),
    forall (CKF : Inflate.inflateStateCheck ist = false),
    forall (CBITS : MemRel.cell Segs6u.s6u_segs m (S + 104) 4 (is_bits ist)),
    forall (BTC : rw_cells psegsUS m1 (S + 104) [C4 (Z_to_bv 64 (is_bits ist))]),
    forall (CHAVE : MemRel.cell Segs6u.s6u_segs m (S + 156) 4 (is_have st')),
    forall (HVC : rw_cells psegsUS m1 (S + 156) [C4 (Z_to_bv 64 (is_have st'))]),
    forall (HVR : 0 <= is_have st' < 2 ^ 32),
    forall (SAT_FR : ∀ (m' : mem) (s : inflate_state), munch [(@bv_unsigned 64 sp + -64, @bv_unsigned 64 sp)] m m' → inf_blks s = inf_blks st' → ZiRepU.srep_inf_at m L HA pv z s S W h0 → ZiRepU.srep_inf_at m' L HA pv z s S W h0),
    forall (PREh : hide (@zi_hook_pre rc d st LB LBL m errv ra sp tp fc lo ab)),
    forall (CBh : hide (Malloc.c_brk (Malloc.s_ctx (ps_m st)) ≠ Malloc.BrkUntried)),
    forall (RESETh : hide (@ZiResetCurWU.inflateReset_stmtU_cur_e_hW rc ZRepU.HK_FA req_fa)),
    forall (NDBh : hide (@List.NoDup bptr (@map block bptr blk_id (LB ++ LBL)))),
    forall (PBnwh : hide (@In block pb LB ∨ @In block pb LBL ∧ ∀ i : N, @In N i (inf_blks ist) → LibBlkMap.bmap (@d_blocks bptr zt zobj d) LBL i ≠ @Some block pb)),
    forall (INBB : 0 <= inp ∧ inp + Z.of_nat (@length Z inb) <= 2 ^ 64),
    forall (INBh : hide (bytes_at psegsUS m inp (to_bytes inb))),
    forall (MU : munch [(@bv_unsigned 64 sp + -64, @bv_unsigned 64 sp)] m m1),
    forall (WM : wmono psegsUS m m1),
    forall (ST : stk psegsUS m1 lo (@bv_unsigned 64 sp + -64)),
    forall (junk : list byte),
    forall (FR : rw_cells psegsUS m1 (@bv_unsigned 64 sp + -64) [CB 16 (@firstn byte 16 (@firstn byte 24 (@firstn byte 32 (@firstn byte 40 (@firstn byte 48 (@firstn byte 56 junk)))))); C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (B0 : 16180 <= is_mode ist),
    forall (B1 : is_mode ist <= 16211),
    ∀ x1 x3 : word, (@ZIface.zlength Z inb =? 0) && (is_bits ist <? 8) = false → evt psegsUS (λ ms' : machine_state, @implM PState psegsUS (inflate_state * ZRet * DS) (@zliftD PState bptr zt zobj raw_malloc raw_free (inflate_state * ZRet) req_fa G0 (λ hk : zhooks zghost, @InflateSync.V14.inflateSync_m ivar_16 zghost hk ist {| zc_input := inb; zc_avail_out := 0; zc_strm := z |}) d) st (λ (r : inflate_state * ZRet * DS) (st'0 : PState) (ms'0 : machine_state), let '(ist', zr, d') := r in @ZiStmt2DUE.zi_hook_post_e rc (λ a : Z, DslSpec.LibRepP.fp_strm pv a ∨ DslSpec.LibRepP.fp_blks L (inf_blks ist) a) d st LB LBL m errv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'0 (λ (m' : mem) (L' : N → option block) (nb : list (N * (bptr * Z))) (fr : list N), nb = [] ∧ fr = match is_window_blk ist with | @Some _ bw => match is_window_blk ist' with | @Some _ _ => [] | @None _ => [bw] end | @None _ => [] end ∧ @Permutation N (inf_blks ist) (fr ++ inf_blks ist') ∧ ZiRepU.srep_inf m' L' HA pv (zr_strm zr) ist' ∧ 0 <= zr_consumed zr <= @ZIface.zlength Z inb ∧ zi_cursors m' pv (inp + zr_consumed zr) (@ZIface.zlength Z inb - zr_consumed zr) no ao ∧ InflateCarReq.CARq ist') ms'0) ms') (MS (@bvmap_set 5 word 13 x3 (@bvmap_set 5 word 11 x1 (@TNode word (@TNode word (@TNode word (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word t6) (@TEmpty word)) (@Some word (sx32 (Z_to_bv 64 (@ZIface.zlength Z inb)))) (@TEmpty word)) (@Some word t2) (@TNode word (@TEmpty word) (@Some word s7) (@TEmpty word))) (@Some word gp) (@TNode word (@TNode word (@TEmpty word) (@Some word s3) (@TEmpty word)) (@Some word (Z_to_bv 64 (-2))) (@TNode word (@TEmpty word) (@Some word s11) (@TEmpty word)))) (@Some word ra) (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word a7) (@TEmpty word)) (@Some word (Z_to_bv 64 S)) (@TNode word (@TEmpty word) (@Some word s9) (@TEmpty word))) (@Some word t0) (@TNode word (@TNode word (@TEmpty word) (@Some word s5) (@TEmpty word)) (@Some word (Z_to_bv 64 (is_mode ist - 16180))) (@TNode word (@TEmpty word) (@Some word t4) (@TEmpty word))))) (@None word) (@TNode word (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word a6) (@TEmpty word)) (@Some word s0) (@TNode word (@TEmpty word) (@Some word s8) (@TEmpty word))) (@Some word tp) (@TNode word (@TNode word (@TEmpty word) (@Some word s4) (@TEmpty word)) (@Some word (Z_to_bv 64 (is_mode ist))) (@TNode word (@TEmpty word) (@Some word t3) (@TEmpty word)))) (@Some word (Z_to_bv 64 (@bv_unsigned 64 sp + -64))) (@TNode word (@TNode word (@TNode word (@TEmpty word) (@Some word s2) (@TEmpty word)) (@Some word (Z_to_bv 64 pv)) (@TNode word (@TEmpty word) (@Some word s10) (@TEmpty word))) (@Some word t1) (@TNode word (@TNode word (@TEmpty word) (@Some word s6) (@TEmpty word)) (@Some word (Z_to_bv 64 31)) (@TNode word (@TEmpty word) (@Some word t5) (@TEmpty word)))))))) FRf (Z_to_bv 64 (addr! (AddrUS.f_inflateSync + 0x88))) fc (@None word) m1 (seg_rom psegsUS)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FRf fc lo ab pv inp no ao errv inb z ist L SR CQ CW WC BITS PVAB pb PB0 PB1 m1 CNI CAI CNO CAO INR INL INAP INRR INAB CKTIE RC HP AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM st' S W h0 SQ RQ SAt ZST ZOP ISTRM IMODE WRS S8 SHI PV0 PV8 PVH MR EMD ESB EWB NLT SC SA RG BLK APt IV IBL sb SBL SB0 SB1 BR0 BR1 BR2 BR3 PBin PR4 PVF INF INP0 INTOP SF PVSa XS IBLE FPB Emode Elast Ewrap Ehd Eflags Edmax Etotal Ehead Ewbits Ewsize Ewhave Ewnext Ewblk Ehold Ebits Elc Edc Enext Esane Eback Eself BRG CKF CBITS BTC CHAVE HVC HVR SAT_FR PREh CBh RESETh NDBh PBnwh INBB INBh MU WM ST junk FR B0 B1.
    pose proof (@ATOP_lo rc) as AL.
    pose proof (@ATOP_hi rc) as AH.
      intros x1 x3 NBUF.

      zstep. zstep. zstep.

      match goal with |- evt ?sg ?Q (MS ?R ?FF _ ?fcc ?rv _ ?ro) =>
        assert (BODY2 : forall (mX : mem) (g : Z) (y1 y2 y3 y4 y6 y7 yt0 : word) (junkX : list byte),
          munch [(bv_unsigned sp + -64, bv_unsigned sp); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mX ->
          wmono psegsUS m mX -> mem_inv psegsUS mX -> stk psegsUS mX lo (bv_unsigned sp + -64) ->
          rw_cells psegsUS mX (bv_unsigned sp + -64) [CB 16 junkX; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
          ZiRepU.srep_inf_at mX L HA pv z (pre_sync st') S W h0 -> is_have (pre_sync st') = g -> 0 <= g < 2^32 ->
          rw_cells psegsUS mX (pv + 0) [C8 (Z_to_bv 64 inp)] -> rw_cells psegsUS mX (pv + 8) [C4 (Z_to_bv 64 (ZIface.zlength inb))] ->
          rw_cells psegsUS mX (pv + 24) [C8 (Z_to_bv 64 no)] -> rw_cells psegsUS mX (pv + 32) [C4 (Z_to_bv 64 ao)] ->
          bytes_at psegsUS mX inp (to_bytes inb) ->
          evt sg Q (MS (bvmap_set (5%bv : reg) yt0 (bvmap_set (17%bv : reg) y7 (bvmap_set (16%bv : reg) y6 (bvmap_set (14%bv : reg) y4
                         (bvmap_set (13%bv : reg) y3 (bvmap_set (12%bv : reg) y2 (bvmap_set (11%bv : reg) y1 R)))))))
                       FF (Z_to_bv 64 (addr! (AddrUS.f_inflateSync + 0x1b0))) fcc rv mX ro))
      end.
      { exact (zsync_body2U d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FRf fc lo ab pv inp no ao errv inb z ist SR CQ CW WC BITS PVAB pb PB0 PB1 m1 CNI CAI CNO CAO INR INL INAP INRR INAB CKTIE RC HP AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM st' S W h0 SQ RQ SAt ZST ZOP ISTRM IMODE WRS S8 SHI PV0 PV8 PVH MR EMD ESB EWB NLT SC SA RG BLK APt IV IBL sb SBL SB0 SB1 BR0 BR1 BR2 BR3 PBin PR4 PVF INF INP0 INTOP SF PVSa XS IBLE FPB Emode Elast Ewrap Ehd Eflags Edmax Etotal Ehead Ewbits Ewsize Ewhave Ewnext Ewblk Ehold Ebits Elc Edc Enext Esane Eback Eself BRG CKF CBITS BTC CHAVE HVC HVR SAT_FR PREh CBh RESETh NDBh PBnwh INBB INBh MU WM ST junk FR B0 B1 NBUF). }
      destruct (Z.eq_dec (is_mode ist) 16211) as [MSY|MNS].
      -
        bt B8.
        assert (PSY : pre_sync st' = st') by (unfold pre_sync; rewrite EMD, MSY; reflexivity).
        eapply (BODY2 _ (is_have st')).
        + eapply munch_weaken; [| exact MU]. subfp.
        + exact WM.
        + exact MI.
        + exact ST.
        + exact FR.
        + rewrite PSY. apply (SAT_FR _ st' MU eq_refl SAt).
        + rewrite PSY. reflexivity.
        + clear - HVR. dlia.
        + exact CNI.
        + exact CAI.
        + exact CNO.
        + exact CAO.
        + unfold hide in INBh. apply (bytes_at_agree psegsUS m _ inp (to_bytes inb) INBh). intros x Hx.
          apply MU. rewrite wa_unsigned by (unfold to_bytes in Hx; rewrite length_map in Hx; unfold ZIface.zlength in *; dlia).
          cbn [outside]. split; [unfold to_bytes in Hx; rewrite length_map in Hx; unfold ZIface.zlength in *; dlia| exact I].
      -
        { exact (zsync_drainsU d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FRf fc lo ab pv inp no ao errv inb z ist SR BITS PVAB pb PB0 PB1 m1 CNI CAI CNO CAO INL INAP INRR INAB RC HP AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM st' S W h0 RQ SAt ZST ZOP ISTRM IMODE WRS S8 SHI PV0 PV8 PVH MR EMD ESB EWB NLT SC SA RG BLK APt IV IBL sb SB0 SB1 BR0 BR1 BR2 BR3 PR4 PVF INF INP0 INTOP SF PVSa XS IBLE FPB Emode Elast Ewrap Ehd Eflags Edmax Etotal Ehead Ewbits Ewsize Ewhave Ewnext Ewblk Ehold Ebits Elc Edc Enext Esane Eback Eself BRG CKF CBITS BTC CHAVE HVC HVR SAT_FR INBB INBh MU WM ST junk FR B0 B1 NBUF BODY2 MNS). }
  Qed.

  Theorem zi_sync_U_ck_eW : @ZiResetCurWU.inflateReset_stmtU_cur_e_hW rc ZRepU.HK_FA req_fa -> inflateSync_stmtU_ck_eW.
  Proof.
    intros RESET. unfold inflateSync_stmtU_ck_eW.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FRf fc lo ab pv inp no ao errv inb z ist PRE CB SR CQ CW WC BITS PVAB PVB CUR INB INR INL INAP INRR INAB CKTIE.
     
    change (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength Z inb) with (@ZIface.zlength Z inb) in *.
    set (L := bmap (d_blocks d) LBL) in *.
    assert (RC : -2^31 <= Z_OK < 2^31 /\ -2^31 <= Z_DATA_ERROR < 2^31) by (unfold Z_OK, Z_DATA_ERROR; dlia).
    pose proof PRE as (HP & LBR & AEFU & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM
                       & SCH & AN0 & AN1 & CFG & IDS).
    destruct (ZiApiU.srep_inf_open_r _ _ _ _ _ _ SR)
      as (st' & S & W & h0 & (SQ & RQ) & SAt & ZS4 & SM & WRS & S8 & SLO & SHI & PV0 & PV8 & PVH & MR).
    destruct (ZiUpdU.seq_core3 ist st' SQ) as (EMD & ESB & EWB).
    apply ZiEndWalkUProof.zs4_cells_split in ZS4. destruct ZS4 as (ZST & ZZA & ZZF & ZOP).
    apply ZiEndWalkUProof.strm_mode_split in SM. destruct SM as (ISTRM & IMODE).
    pose proof (@ATOP_lo rc) as AL. unfold HEAD, SYNC in MR. unfold ZI_STACK_U in LOSP. unfold ZSTRM_SIZE' in PVAB.
    destruct CUR as (CNI & CAI & CNO & CAO).
    assert (NLT : 0 <= ZIface.zlength inb) by (unfold ZIface.zlength; dlia).

    pose proof SAt as (_ & _ & SC & SA & _ & RG & BLK & _ & APt & IV).
    pose proof BLK as (GS & _). rewrite ESB in GS.
    assert (IBL : forall b blk, In b (inf_blks ist) -> L b = Some blk -> In blk LBL)
      by (intros b blk _ Lb; exact (bmap_In _ _ _ _ Lb)).
    destruct (ZiUpdU.struct_blk L LBL ist S GS IBL) as (sb & SBL & SB0 & SB1). unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in SB1.
    assert (SBin : In sb (LB ++ LBL)) by (apply in_or_app; right; exact SBL).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ sb HP SBin) as (BR0 & BR1 & BR2 & BR3 & _).
    destruct PVB as (pb & PBnw & PB0 & PB1). unfold ZSTRM_SIZE' in PB1.
    assert (PBin : In pb (LB ++ LBL)) by (destruct PBnw as [H|(H & _)]; apply in_or_app; [left|right]; exact H).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as NDB.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ pb HP PBin) as (_ & _ & _ & PR4 & _).
    assert (PVF : pv + 112 <= bv_unsigned sp - 64 \/ bv_unsigned sp <= pv) by (left; clear - PB1 PR4 ATL LOSP; dlia).
    assert (INF : inp + ZIface.zlength inb <= bv_unsigned sp - 64 \/ bv_unsigned sp <= inp).
    { destruct INRR as [H|[H|(b & Hb & H1 & H2)]]; [right; dlia| left; clear - H ATL LOSP AL; dlia|].
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP Hb) as (_ & _ & _ & R4 & _).
      left; clear - H2 R4 ATL LOSP; dlia. }

    assert (INP0 : 0 < inp).
    { destruct INRR as [H|[H|(b & Hb & H1 & H2)]]; [clear - H ATL LOSP AL; dlia| clear - H; dlia|].
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP Hb) as (R0 & _). clear - H1 R0; dlia. }
    assert (INTOP : inp + ZIface.zlength inb < 2^64) by (clear - INAB AB; dlia).
    assert (SF : S + 7176 <= bv_unsigned sp - 64) by (clear - SB1 BR3 ATL LOSP; dlia).
    assert (PVSa : pv + 112 <= S \/ S + 7176 <= pv) by (destruct APt as (APa & _); unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in APa; exact APa).
    assert (XS : forall a, S <= a < S + 7176 -> fp_blks L (inf_blks ist) a).
    { intros a Ha. apply (ZdLawsU.grant_in L (is_self_blk ist) S ZiRepU.IS_SIZE a);
        [exact GS| apply ZiLawsU.in_inf_self| unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE; dlia]. }

    pose proof (@ATOP_hi rc) as AH.
    assert (IBLE : inf_blks st' = inf_blks ist) by (unfold inf_blks; rewrite ESB, EWB; reflexivity).
    assert (FPB : forall a, fp_strm pv a \/ fp_blks L (inf_blks st') a ->
                  0 <= a < 2^64 /\ ~ (bv_unsigned sp - 64 <= a < bv_unsigned sp)).
    { intros a [Ha|(b & blk & Hb & Lb & Ha)].
      - unfold fp_strm, DslZlib.SIZEOF_z_stream in Ha. cbn in Ha. clear - Ha PVF PV0 PVH. dlia.
      - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP
                      (in_or_app _ _ _ (or_intror (bmap_In _ _ _ _ Lb)))) as (R0 & _ & _ & R4 & _).
        clear - Ha R0 R4 ATL LOSP AL AH. dlia. }

    pose proof SQ as (CORE & _). unfold InflateIeq.icoreq in CORE.
    injection CORE as Emode Elast Ewrap Ehd Eflags Edmax Etotal Ehead Ewbits Ewsize Ewhave Ewnext Ewblk Ehold Ebits Elc Edc
      Enext Esane Eback Eself.
    assert (BRG : 0 <= is_bits st' < 2^32)
      by (pose proof RG as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X & _); exact X). rewrite Ebits in BRG.
    assert (CKF : Inflate.inflateStateCheck ist = false).
    { unfold Inflate.inflateStateCheck. apply orb_false_iff. unfold HEAD, SYNC. split; apply Z.ltb_ge; dlia. }

    pose proof (IS6.is6_bits _ _ _ _ SC) as CBITS. cbn [is_bits iset_head] in CBITS. rewrite Ebits in CBITS.
    assert (BTC : rw_cells psegsUS m (S + 104) [C4 (Z_to_bv 64 (is_bits ist))]) by (eapply ZiUpdU.cell_rw_C4; [exact CBITS| exact WRS| dlia| dlia]).
    pose proof (IS6.is6_have _ _ _ _ SC) as CHAVE. cbn [is_have iset_head] in CHAVE.
    assert (HVC : rw_cells psegsUS m (S + 156) [C4 (Z_to_bv 64 (is_have st'))]) by (eapply ZiUpdU.cell_rw_C4; [exact CHAVE| exact WRS| dlia| dlia]).
    assert (HVR : 0 <= is_have st' < 2^32)
      by (pose proof RG as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X & _); exact X).

    assert (SAT_FR : forall (m' : mem) s, munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m' ->
              inf_blks s = inf_blks st' -> ZiRepU.srep_inf_at m L HA pv z s S W h0 -> ZiRepU.srep_inf_at m' L HA pv z s S W h0).
    { intros m' s MU' EIB SAs. apply (ZiLawsU.srep_inf_at_frame_gen m m' L HA pv z s S W h0 SAs).
      - intros a Ha. rewrite EIB in Ha. destruct (FPB a (or_intror Ha)) as (A64 & AF). apply MU'. rewrite wa_unsigned by exact A64.
        cbn [outside]. split; [dlia| exact I].
      - pose proof SAs as (ZSs & _). apply (ZdLawsU.zsrep_agree m m' pv S z ZSs). intros x Hx.
        assert (FS : fp_strm pv x) by (unfold fp_strm, DslZlib.SIZEOF_z_stream; cbn; dlia).
        destruct (FPB x (or_introl FS)) as (A64 & AF). apply MU'. rewrite wa_unsigned by exact A64. cbn [outside]. split; [dlia| exact I].
      - pose proof SAs as (_ & _ & _ & _ & _ & _ & _ & (_ & _ & WZs) & _).
        eapply ZdLawsU.wr_at_agree; [exact WZs|]. intros x Hx.
        assert (FS : fp_strm pv x) by (unfold fp_strm, DslZlib.SIZEOF_z_stream; cbn; dlia).
        destruct (FPB x (or_introl FS)) as (A64 & AF). apply MU'. rewrite wa_unsigned by exact A64. cbn [outside]. split; [dlia| exact I]. }

    assert (PREh : hide (zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab)) by exact PRE. clear PRE.
    assert (CBh : hide (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st))
                        <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried)) by exact CB. clear CB.
    assert (RESETh : hide (@ZiResetCurWU.inflateReset_stmtU_cur_e_hW rc ZRepU.HK_FA req_fa)) by exact RESET. clear RESET.
    assert (NDBh : hide (List.NoDup (map blk_id (LB ++ LBL)))) by exact NDB. clear NDB.
    assert (PBnwh : hide (In pb LB \/ (In pb LBL /\ forall i, In i (inf_blks ist) -> bmap (d_blocks d) LBL i <> Some pb)))
      by exact PBnw. clear PBnw.
    hidec CKTIE.
    clear AEFU LBR SCH AN0 AN1 CFG IDS ERR.
    pose proof (bytes_at_bound psegsUS m inp (to_bytes inb) INB) as INBB. unfold to_bytes in INBB. rewrite length_map in INBB.
    assert (INBh : hide (bytes_at psegsUS m inp (to_bytes inb))) by exact INB. clear INB.

    pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp)] m) as MU.
    pose proof (wmono_refl psegsUS m) as WM.
    apply ZiCopyWalkULem.implM_prefix'.

    zstep. carve_frame 64%nat ST. zstep. zstep. zstep. zstep. zstep. zstep.

    zstep. zstep. bf B0. zstep. zstep. br_f_by B1 ltac:(apply B1; apply land7_mod8; dlia). try clear B1.

    zstep. zstep. bf B2. zstep. zstep. bf B3.

    zstep. zstep. bf B4. zstep. zstep. br_f_by B5 ltac:(apply B5; apply land7_mod8; dlia). try clear B5.

    zstep. zstep. bf B6.

    zstep. rewrite (Stdio_pure.sx32_small (is_mode ist)) by dlia.
    zstep. zstep. zstep. zstep. zstep.
    rewrite (ZiEndWalkUProof.swrap_mode_e (is_mode ist)) by dlia. rewrite (ZiEndWalkUProof.mode_ltu_e (is_mode ist)) by dlia. bf B7.

    zstep. zstep.

    match goal with |- evt ?sg ?Q (MS ?R ?FF _ ?fcc ?rv ?mm ?ro) =>
      assert (BODY : forall x1 x3 : word, (ZIface.zlength inb =? 0) && (is_bits ist <? 8) = false ->
                 evt sg Q (MS (bvmap_set (13%bv : reg) x3 (bvmap_set (11%bv : reg) x1 R)) FF
                             (Z_to_bv 64 (addr! (AddrUS.f_inflateSync + 0x88))) fcc rv mm ro))
    end.
    { exact (zsync_bodyU d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FRf fc lo ab pv inp no ao errv inb z ist SR CQ CW WC BITS PVAB pb PB0 PB1 m1 CNI CAI CNO CAO INR INL INAP INRR INAB CKTIE RC HP AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM st' S W h0 SQ RQ SAt ZST ZOP ISTRM IMODE WRS S8 SHI PV0 PV8 PVH MR EMD ESB EWB NLT SC SA RG BLK APt IV IBL sb SBL SB0 SB1 BR0 BR1 BR2 BR3 PBin PR4 PVF INF INP0 INTOP SF PVSa XS IBLE FPB Emode Elast Ewrap Ehd Eflags Edmax Etotal Ehead Ewbits Ewsize Ewhave Ewnext Ewblk Ehold Ebits Elc Edc Enext Esane Eback Eself BRG CKF CBITS BTC CHAVE HVC HVR SAT_FR PREh CBh RESETh NDBh PBnwh INBB INBh MU WM ST junk FR B0 B1). }
    if_cases KA; zify_cond KA.
    -
      eapply BODY. apply andb_false_iff. left. apply Z.eqb_neq. intros E. apply KA. apply (proj2 (sx32_u0 (ZIface.zlength inb) ltac:(dlia))). exact E.
    -
      assert (NL0 : 0 <= ZIface.zlength inb) by (unfold ZIface.zlength; dlia).
      apply (proj1 (sx32_u0 (ZIface.zlength inb) ltac:(dlia))) in KA.
      zstep. rewrite (Stdio_pure.sx32_small (is_bits ist)) by dlia. zstep. zstep.
      destruct (Z_lt_le_dec (is_bits ist) 8) as [B8|B8].
      + bf B9.

        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        release_frame FR ST (bv_unsigned sp). zstep. zstep.
        apply evt_done.
        assert (BUFT : (ZIface.zlength inb =? 0) && (is_bits ist <? 8) = true)
          by (rewrite KA, (proj2 (Z.ltb_lt _ _) B8); reflexivity).
        unfold zliftD. apply ZiCopyWalkULem.implM_getD'. cbv beta.
        rewrite (sync14_buf _ (hooksD req_fa G0) ist inb z _ CKF BUFT).
        cbv beta iota. cbn [zg_log rev replayD zg_tick].
        apply ZiCopyWalkULem.implM_ret_then. apply ZiCopyWalkULem.implM_modify_ret'. apply evt_done.
        cbv beta iota. cbn [zr_rc zr_consumed zr_strm].
        unfold hide in PREh.
        eapply ZiSyncPostUE.sync_post_nohook_e with (S := S) (sb := sb) (pb := pb) (errv := errv);
          [exact PREh| exact CBh| exact SBL| exact SB0| exact SB1| exact XS| exact PBin| exact PB0| exact PB1
          | eapply munch_weaken; [| exact MU]; subfp| exact WM| exact MI| exact ST| unfold Z_BUF_ERROR; dlia|].
        split; [reflexivity|].
        split; [destruct (is_window_blk ist); reflexivity|].
        split; [apply Permutation_refl|].
        split.
        { exists st'. split; [exact (conj SQ RQ)|]. exists S, W, h0. exact (SAT_FR _ st' MU eq_refl SAt). }
        split; [dlia|].
        split; [rewrite Z.add_0_r, Z.sub_0_r; exact (conj CNI (conj CAI (conj CNO CAO)))| exact CQ].
      + bt B9. eapply BODY. apply andb_false_iff. right. apply Z.ltb_ge. dlia.
  Qed.

   
  Theorem zi_sync_U_eW : @ZiResetCurWU.inflateReset_stmtU_cur_e_hW rc ZRepU.HK_FA req_fa -> inflateSync_stmtU_eW.
  Proof.
    intros RESET. pose proof (zi_sync_U_ck_eW RESET) as K. unfold inflateSync_stmtU_ck_eW in K.
    unfold inflateSync_stmtU_eW. intros. eapply K; try eassumption.
    intros W0.
    match goal with H : InflateCarReq.CARw _ |- _ => apply (proj2 (proj2 H)) end. rewrite W0. reflexivity.
  Qed.

   
  Local Lemma HZA_fa : 0 < ZRepU.hk_za ZRepU.HK_FA < 2^64.
  Proof. cbv [ZRepU.HK_FA ZRepU.hk_za]. lia. Qed.
  Local Lemma HZF_fa : 0 < ZRepU.hk_zf ZRepU.HK_FA < 2^64.
  Proof. cbv [ZRepU.HK_FA ZRepU.hk_zf]. lia. Qed.
  Local Lemma HHDR_fa : 0 <= ZRepU.hk_hdr ZRepU.HK_FA <= 32.
  Proof. cbv [ZRepU.HK_FA ZRepU.hk_hdr HookHdrU.HOOK_HDR]. lia. Qed.
  Local Lemma HZF2_fa : ZRepU.hk_zf ZRepU.HK_FA mod 2 = 0.
  Proof. cbv [ZRepU.HK_FA ZRepU.hk_zf]. reflexivity. Qed.

   
  Theorem zi_sync_U_eW_ok : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rfree_stmt -> inflateSync_stmtU_eW.
  Proof.
    intros FREE. pose proof (@ZiResetCurWU.zi_resetH_cur_e_hW rc ZRepU.HK_FA req_fa) as T.
    repeat first [ specialize (T HZA_fa) | specialize (T HZF_fa) | specialize (T HHDR_fa) | specialize (T HZF2_fa)
                 | specialize (T (HookRawUProof.zfree_hook_raw_ok FREE)) ].
    exact (zi_sync_U_eW (CursorUbsan.reset T)).
  Qed.
End SyncU.
