(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_hnO PA_model P_aflag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_A15_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
 
 
Lemma u8_val_aflagS : forall v P, S_A15_walk.u8_val v P = P_aflag.u8_val v P.
Proof. reflexivity. Qed.
Lemma u8_pc_aflagS : forall v, S_A15_walk.u8_pc v = P_aflag.u8_pc v.
Proof. reflexivity. Qed.
Lemma iwbS_of : forall b md, iwbS b md = ZArmsGen.iwb_of b md.
Proof. reflexivity. Qed.

 
 
 
Lemma implMD_run_bindS : forall {A B} (f : MD PState bptr DslZlibS.zt DslZlibS.zobj A) (g : DS -> A * DS)
    (k : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
  (forall st0, f d st0 = mret (g d) st0) ->
  implM psegsS (k (fst (g d)) (snd (g d))) st Q ms -> implM psegsS (bindD f k d) st Q ms.
Proof.
  intros A B f g k d st Q ms RUN H.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = g d /\ s' = st /\ ms' = ms).
  - unfold implM. rewrite RUN. apply impl_ret_ok. apply evt_done. auto.
  - intros a d' s' ms' (E & -> & ->). destruct (g d) as [a0 d0]. inversion E; subst. exact H.
Qed.

Lemma implMD_bind_cpsS : forall {A B} (mm : MD PState bptr DslZlibS.zt DslZlibS.zobj A)
    (f : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
  implM psegsS (mm d) st (fun r st' ms' => implM psegsS (f (fst r) (snd r)) st' Q ms') ms -> implM psegsS (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H'. exact H'. Qed.



Lemma u8D_stepsS : forall d : DS, d_steps (snd (A26D.u8D d)) = d_steps d.
Proof. intros d. unfold A26D.u8D. destruct (d_fe d <=? d_pc d); reflexivity. Qed.

 
Lemma gz_bound_refileS : forall (d : DS) (slot : N) (e1 e2 : handle DslZlibS.zobj) (steps : Z)
    (P : Z -> GzStateS.gzst -> Prop),
  (N.to_nat slot < length (d_h d))%nat -> (forall g, h_p e2 <> Some (ZO_gz g)) ->
  (forall i g, (i < 16)%N -> h_p (nthN i (set_nthN slot (d_h d) e1) h_empty) = Some (ZO_gz g) -> P steps g) ->
  forall i g, (i < 16)%N -> h_p (nthN i (set_nthN slot (d_h d) e2) h_empty) = Some (ZO_gz g) -> P steps g.
Proof.
  intros d slot e1 e2 steps P L NG H i g Hi Hg.
  rewrite set_nthN_set_nth, nthN_nth in Hg.
  destruct (Nat.eq_dec (N.to_nat i) (N.to_nat slot)) as [E|NE].
  - rewrite E, nth_set_nth_same in Hg by exact L. exfalso. exact (NG g Hg).
  - rewrite nth_set_nth_other in Hg by exact NE.
    apply (H i g Hi). rewrite set_nthN_set_nth, nthN_nth, nth_set_nth_other by exact NE. exact Hg.
Qed.

 
 
 
Lemma hstore_dinvS : forall (d : DS) i kind (o' : DslZlibS.zobj) n',
  dinv d -> lib_payload (Some o') = true -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
  dinv (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o'; h_n := n' |})).
Proof.
  intros d i kind o' n' D Hl Hk Hn'. pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
  apply dinv_set_h; [exact D| rewrite length_set_nthN; exact Hlen| | |].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (vw_h _ (di_wf _ D))| cbn; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_h0 _ D)| cbn; intros; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_bytes _ D)| intros bs [E|E]; injection E as E2; subst o'; discriminate Hl].
Qed.
Lemma hstore_mf0S : forall k (d0 d : DS) hs, mf k d0 d -> mf 0 d (sd_h d hs).
Proof.
  intros k d0 d hs F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

 
 
 
Definition reset_lineS (which wb rcx : Z) : list Z :=
  s"inf_reset which=" ++ udecZ which ++ s" wb=" ++ sdecZ wb ++ s" rc=" ++ sdecZ rcx ++ nl.
Lemma reset_lineS_len : forall w b r, 1 <= zlength (reset_lineS w b r) <= 239.
Proof.
  intros w b r. unfold reset_lineS, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (PA_model.udecZ_length w) as L1. pose proof (PA_model.sdecZ_length b) as L2. pose proof (PA_model.sdecZ_length r) as L3.
  cbv delta [DslBytes.byte] in L1, L2, L3.
  generalize dependent (udecZ w). generalize dependent (sdecZ b). generalize dependent (sdecZ r). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma reset_lineS_bytes : forall w b r, Forall (fun ch => 0 <= ch < 256) (reset_lineS w b r).
Proof.
  intros w b r. unfold reset_lineS, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
Lemma reset_lineS_renders : forall which wb rc, 0 <= which < 2^32 -> -2^31 <= wb < 2^31 -> -2^31 <= rc < 2^31 ->
  renders ZF_inf_reset_which [PA_u which; PA_i wb; PA_i rc] (s"inf_reset which=" ++ udecZ which ++ s" wb=" ++ sdecZ wb ++ s" rc=" ++ sdecZ rc ++ [10]).
Proof. intros. pp_zline. Qed.

 
Lemma mod64_mod32S : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma arg_i_ofS : forall i, -2^31 <= i < 2^31 -> Pf_iface.arg_static (Z_to_bv 64 i) (PA_i i).
Proof. intros i R. split; [exact R|]. rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). apply mod64_mod32S. Qed.
Lemma arg_u_ofS : forall u, 0 <= u < 2^32 -> Pf_iface.arg_static (Z_to_bv 64 u) (PA_u u).
Proof.
  intros u R. split; [exact R|]. rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). rewrite mod64_mod32S.
  apply Z.mod_small. lia.
Qed.

Lemma iwb_of_rangeS : forall k md, 0 <= k < 8 -> -15 <= ZArmsGen.iwb_of (8 + k) md <= 47.
Proof.
  intros k md Hk. unfold ZArmsGen.iwb_of.
  destruct (md =? 0)%N; [lia|]. destruct (md =? 1)%N; [lia|]. destruct (md =? 2)%N; [lia|]. destruct (md =? 3)%N; lia.
Qed.

 
 
 
Definition hset_cS (c : vmc) (i : N) (k p n : Z) : vmc := VmCells.set_h c (set_nth (N.to_nat i) (mv_h c) (k, p, n)).

Section HsetRelS.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  Lemma hset_updS_at : forall (hs : list (Z * Z * Z)) (i : nat) (k p n : Z),
    (i < length hs)%nat -> (let '(k0, p0, _) := nth i hs (0, 0, 0) in k0 = k /\ p0 = p) ->
    (forall j, (j < i)%nat -> let '(kj, pj, _) := nth j hs (0, 0, 0) in ~ (kj = k /\ pj = p)) ->
    hset_updS hs k p p n = Some (set_nth i hs (k, p, n)).
  Proof.
    induction hs as [|[[k0 p0] n0] hs IH]; intros i k p n Hi Hat Hb; cbn in Hi; [lia|].
    destruct i as [|i].
    - cbn in Hat. destruct Hat as [-> ->]. cbn [hset_updS]. rewrite !Z.eqb_refl. reflexivity.
    - cbn [hset_updS]. pose proof (Hb 0%nat ltac:(lia)) as H0. cbn in H0.
      destruct (Z.eqb_spec k0 k); destruct (Z.eqb_spec p0 p); try (exfalso; tauto); cbn [andb];
      (rewrite (IH i k p n ltac:(lia) Hat (fun j Hj => Hb (S j) ltac:(lia))); reflexivity).
  Qed.

  Lemma hs_rel_setS : forall (hs : list (handle DslZlibS.zobj)) cs i e' c',
    hs_rel hp hs cs -> h_rel hp e' c' -> hs_rel hp (set_nth i hs e') (set_nth i cs c').
  Proof.
    induction hs as [|x hs IH]; intros [|y cs] [|i] e' c' R Hc; cbn in R |- *; try contradiction; try exact I.
    - destruct R as [_ R']. split; [exact Hc| exact R'].
    - destruct R as [R1 R']. split; [exact R1| apply IH; assumption].
  Qed.

  Lemma vm_rel_hsetS : forall PAY CFG (d : DS) c i e' k p n,
    vm_rel hp PAY CFG d c -> h_rel hp e' (k, p, n) ->
    vm_rel hp PAY CFG (sd_h d (set_nthN i (d_h d) e')) (hset_cS c i k p n).
  Proof.
    intros PAY CFG d c i e' k p n R Hc. unfold hset_cS. rewrite set_nthN_set_nth.
    pose proof R as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19 & r20 & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
    unfold vm_rel. destruct d; destruct c; cbn in *.
    repeat (split; [assumption|]). split; [| split; assumption].
    apply hs_rel_setS; assumption.
  Qed.

  Lemma pws_nthS : forall c j, nth j (pws c) 0 = snd (fst (nth j (mv_h c) (0, 0, 0))).
  Proof.
    intros c j. unfold pws. change 0 with ((fun x : Z * Z * Z => snd (fst x)) (0, 0, 0)) at 1. rewrite map_nth. reflexivity.
  Qed.

  Lemma hset_cS_pws : forall c i k p n, (N.to_nat i < length (mv_h c))%nat -> nthN i (pws c) 0 = p -> pws (hset_cS c i k p n) = pws c.
  Proof.
    intros c i k p n Hi E. unfold hset_cS, pws in *.
    replace (mv_h (VmCells.set_h c (set_nth (N.to_nat i) (mv_h c) (k, p, n)))) with (set_nth (N.to_nat i) (mv_h c) (k, p, n)) by reflexivity.
    rewrite nthN_nth in E. remember (mv_h c) as hs eqn:EHS. clear EHS. remember (N.to_nat i) as j eqn:EJ. clear EJ.
    revert j Hi E. induction hs as [|[[k0 p0] n0] hs IH]; intros j Hj E; cbn in Hj; [lia|].
    destruct j as [|j]; cbn in E |- *; [rewrite E; reflexivity| f_equal; apply IH; [lia| exact E]].
  Qed.

   
  Lemma hsetS_rel : forall PAY CFG (d : DS) (c : vmc) (i : N) (e' : handle DslZlibS.zobj) (p n' : Z),
    vm_rel hp PAY CFG d c -> vm_wf d -> vmc_wf c ->
    (i < 16)%N -> nthN i (pws c) 0 = p -> h_kind (nthN i (d_h d) h_empty) = h_kind e' ->
    (forall j, (j < i)%N -> h_kind (nthN j (d_h d) h_empty) = h_kind e' -> nthN j (pws c) 0 <> p) ->
    h_n e' = n' -> hp (h_p e') p -> 0 <= p < 2^64 -> 0 <= n' < 2^64 -> 0 <= h_kind e' < 2^31 ->
    hset_vmcS c (h_kind e') p p n' = hset_cS c i (h_kind e') p n'
    /\ vm_rel hp PAY CFG (sd_h d (set_nthN i (d_h d) e')) (hset_cS c i (h_kind e') p n')
    /\ vmc_wf (hset_cS c i (h_kind e') p n') /\ pws (hset_cS c i (h_kind e') p n') = pws c.
  Proof.
    intros PAY CFG d c i e' p n' REL WF WFC Hi Ep Ek FIRST En Hp Pr Nr Kr.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HSR & _).
    pose proof (hs_rel_length hp _ _ HSR) as HL. rewrite (vw_h_len _ WF) in HL.
    set (k := h_kind e') in *.
    assert (UPD : hset_updS (mv_h c) k p p n' = Some (set_nth (N.to_nat i) (mv_h c) (k, p, n'))).
    { apply hset_updS_at; [lia| |].
      - pose proof (hs_rel_nth hp _ _ (N.to_nat i) h_empty (0, 0, 0) HSR ltac:(rewrite (vw_h_len _ WF); lia)) as R.
        destruct (nth (N.to_nat i) (mv_h c) (0, 0, 0)) as [[ki pi] ni] eqn:EC. cbn in R. destruct R as (R1 & _ & _ & _).
        split; [rewrite R1, <- nthN_nth; exact Ek|]. rewrite nthN_nth, pws_nthS, EC in Ep. exact Ep.
      - intros j Hj. pose proof (hs_rel_nth hp _ _ j h_empty (0, 0, 0) HSR ltac:(rewrite (vw_h_len _ WF); lia)) as R.
        destruct (nth j (mv_h c) (0, 0, 0)) as [[kj pj] nj] eqn:EC. cbn in R. destruct R as (R1 & _ & _ & _).
        intros [Ek' Ep']. apply (FIRST (N.of_nat j) ltac:(lia)).
        + rewrite nthN_nth, Nat2N.id. rewrite <- R1. exact Ek'.
        + rewrite nthN_nth, Nat2N.id, pws_nthS, EC. exact Ep'. }
    assert (EH : hset_vmcS c k p p n' = hset_cS c i k p n') by (unfold hset_vmcS, hset_cS; rewrite UPD; reflexivity).
    split; [exact EH|].
    split; [apply vm_rel_hsetS; [exact REL| cbn; repeat split; try reflexivity; try exact Hp; lia]|].
    split; [rewrite <- EH; apply hset_wfS; [exact WFC| unfold zu64; lia| unfold zu64; lia]|].
    apply hset_cS_pws; [lia| exact Ep].
  Qed.
End HsetRelS.

 
 
 
 
Lemma stk_store_cellS : forall m m' lo hi A cs W,
  stk psegsS m lo hi -> lo <= A -> A + Z.of_nat (cells_size cs) <= hi ->
  munch W m m' -> wmono psegsS m m' -> disjoint_from W lo (A - lo) ->
  disjoint_from W (A + Z.of_nat (cells_size cs)) (hi - (A + Z.of_nat (cells_size cs))) ->
  rw_cells psegsS m' A cs -> stk psegsS m' lo hi.
Proof.
  intros m m' lo hi A cs W ST L H MU WM D1 D2 RW.
  destruct (stk_split psegsS m lo A hi ST ltac:(lia)) as [S1 S2].
  destruct (stk_split psegsS m A (A + Z.of_nat (cells_size cs)) hi S2 ltac:(lia)) as [_ S3].
  eapply stk_merge; [eapply stk_transport_disjoint; [exact S1| exact MU| exact WM| exact D1]| | lia].
  eapply stk_merge; [apply stk_of_rw_cells; exact RW| eapply stk_transport_disjoint; [exact S3| exact MU| exact WM| exact D2]| lia].
Qed.

 
Lemma locals_closeS : forall m A l0 w l2,
  rw_cells psegsS m A [CB 112 l0] -> rw_cells psegsS m (A + 112) [C8 w] -> rw_cells psegsS m (A + 112 + 8) [CB 112 l2] ->
  exists loc', rw_cells psegsS m A [CB 232 loc'].
Proof.
  intros m A l0 w l2 H0 H1 H2.
  assert (H12 : rw_cells psegsS m (A + 112) ([C8 w] ++ [CB 112 l2])).
  { apply (proj2 (rw_cells_app psegsS m (A + 112) [C8 w] [CB 112 l2])). split; [exact H1|]. exact H2. }
  assert (H012 : rw_cells psegsS m A ([CB 112 l0] ++ ([C8 w] ++ [CB 112 l2]))).
  { apply (proj2 (rw_cells_app psegsS m A [CB 112 l0] _)). split; [exact H0|]. exact H12. }
  destruct (rw_cells_forget psegsS m A _ H012) as (junk & J). exists junk. exact J.
Qed.

 
Definition W15S (F : actxS) (a : Z) : Prop :=
  winVS F a \/ (ac_sp F - S_DS_FRAME + 112 <= a < ac_sp F - S_DS_FRAME + 120).
Lemma W15S_arm : forall F a, W15S F a -> winArmS F a.
Proof. intros F a [H|H]; [left; exact H| right; unfold winDS, S_DS_SAVES_OFF; lia]. Qed.
Lemma winVS_W15S : forall F a, winVS F a -> W15S F a.
Proof. intros F a H. left. exact H. Qed.

Section StoreS.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.

  

  Lemma s15_minv_store : forall F (d d' : DS) st m m' (c c' : vmc) l h,
    sactx_ok F -> MemInvSc librep hp F d st m c -> munch [(l, h)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
    stk psegsS m' (ac_lo F) (ac_sp F) -> ac_sp F - S_DS_FRAME <= l -> h <= ac_sp F + S_V_OFF + 648 ->
    VAT psegsS m' (ac_sp F + S_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c ->
    mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d -> d_steps d' = d_steps d ->
    MemInvSc librep hp F d' st m' c' /\ presS F (fun a => l <= a < h) m m'.
  Proof.
    intros F d d' st m m' c c' l h AOK MC MU WM MI' ST' L1 H1 V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN EST.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold ARM_STACK_S, S_DS_FRAME in *.
    split.
    - eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d d' st m m' [(l, h)] c c'); try eassumption;
        try (clear - EST; lia).
      unfold PA_fr_lib.wbelow. repeat constructor; cbn; lia.
    - pose proof MC as (LA & LBL & _ & _ & _ & _ & _ & HP & _).
      eapply (PA_hnO.presS_storeO F st (LA ++ LBL) m m' _ l h); [exact HP| exact AOK| unfold S_DS_FRAME; lia| exact MU| exact WM|].
      intros a Ha. exact Ha.
  Qed.
End StoreS.

 
 
 
Section Pre.
  Context {rc : runConstT}.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  Lemma u8_pre_ofS : forall F (d : DS) st m c LA LBL,
    sactx_ok F ->
    VAT psegsS m (ac_sp F + S_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegsS m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F ->
    ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    vmc_wf c /\ u8_pre (ac_sp F + S_V_OFF) c (to_bytes (d_prog d)) /\ 0 < ac_pay F /\ ac_pay F + zlength (d_prog d) <= ATOP.
  Proof.
    intros F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *. pose proof PA_fr_lib.S_V_OFF_val as EVO.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (vw_prog_len _ WF) as PL. pose proof (vw_cfg_len _ WF) as CL. pose proof (vw_cur _ WF) as CUR.
    assert (ZL : 0 <= zlength (d_cfg d) /\ 0 <= zlength (d_prog d)) by (unfold zlength; Lia.lia).
    assert (WFC : vmc_wf c).
    { eapply (PA_fr_lib.vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try Lia.lia.
      all: try (eapply (PA_fr_lib.arena_head_range st); [exact CH| exact HP| intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb]).
      all: exact (proj1 (PA_fr_lib.VAT_lengths _ _ _ V)). }
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    split; [exact WFC|]. split; [| Lia.lia].
    unfold u8_pre, VSIZE. rewrite E1, E2, E3, E5. unfold zlength in *. rewrite PA_fr_lib.to_bytes_length.
    split; [exact WFC|]. split; [Z.div_mod_to_equations; Lia.lia|]. repeat split; try Lia.lia.
  Qed.
End Pre.
