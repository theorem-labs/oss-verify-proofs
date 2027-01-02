(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLogFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import HookRawU ZiEndWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import HookU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiCopyWalkULem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require HookUProof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcHookU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require A_closeL.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require Import ZdRawU ZdModelU ZdEndRawU ZdEndWalkZU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Definition DE_STACK_U : Z := 16384.

 
Definition de_frees (ds : deflate_state) : list N :=
  oblk (ds_pending_buf_blk ds) ++ oblk (ds_head_blk ds) ++ oblk (ds_prev_blk ds) ++ oblk (ds_window_blk ds) ++ [ds_self_blk ds].

 
Definition dptr (bl : list (N * (bptr * Z))) (LBL : list block) (ob : option N) (P : Z) : Prop :=
  match ob with
  | Some b => exists blk, bmap bl LBL b = Some blk /\ P = blk_addr blk
  | None => P = 0
  end.

 
Lemma deflateEnd_run : forall (req garb : Z -> Z -> Z) ds zc (g : zghost), Deflate.deflateStateCheck ds = false ->
  Deflate.deflateEnd_m (hooksD req garb) ds zc g
  = Prog.MRet (zret0 (zc_strm zc) (if ds_status ds =? BUSY_STATE then Z_DATA_ERROR else Z_OK),
               mkG (zg_tick g) (zg_sched32 g) (zg_cfg g) (ZLogFacts.dend_frees ds ++ zg_log g)).
Proof.
  intros req garb ds zc g C. unfold Deflate.deflateEnd_m. rewrite C.
  unfold Deflate.deflateEnd_core, Deflate.try_free, ZLogFacts.dend_frees, ZLogFacts.ofree.
  destruct (ds_pending_buf_blk ds), (ds_head_blk ds), (ds_prev_blk ds), (ds_window_blk ds); reflexivity.
Qed.

Lemma rev_dend_frees : forall ds, rev (ZLogFacts.dend_frees ds) = map ZF (de_frees ds).
Proof.
  intros ds. unfold ZLogFacts.dend_frees, de_frees, ZLogFacts.ofree, oblk.
  destruct (ds_pending_buf_blk ds), (ds_head_blk ds), (ds_prev_blk ds), (ds_window_blk ds); reflexivity.
Qed.

Lemma map_ZF_oblk : forall ob, map ZF (oblk ob) = oZF ob.
Proof. intros [b|]; reflexivity. Qed.

 
 

Lemma brems_app : forall A B (bl : list (N * (bptr * Z))), brems (A ++ B) bl = brems B (brems A bl).
Proof. induction A as [|b A IH]; intros B bl; cbn; [reflexivity| apply IH]. Qed.

Lemma lrems_app : forall A B (bl : list (N * (bptr * Z))) L, lrems (A ++ B) bl L = lrems B (brems A bl) (lrems A bl L).
Proof. induction A as [|b A IH]; intros B bl L; cbn; [reflexivity| apply IH]. Qed.

Lemma In_lb_remove_keep : forall p x L, In x L -> blk_id x <> p -> In x (lb_remove p L).
Proof.
  intros p x L. induction L as [|b L IH]; intros H NE; [destruct H|].
  destruct H as [<-|H].
  - rewrite HookUProof.lb_remove_cons_keep by exact NE. left. reflexivity.
  - destruct (bptr_eqb (blk_id b) p) eqn:E.
    + apply HookUProof.bptr_eqb_true in E. rewrite HookUProof.lb_remove_cons_drop by exact E. apply IH; assumption.
    + rewrite HookUProof.lb_remove_cons_keep by (intros E'; subst p; rewrite HookUProof.bptr_eqb_self in E; discriminate E).
      right. apply IH; assumption.
Qed.

 
Lemma bmap_ids_neq : forall bl L b1 b2 x y, lbl_rel bl L -> List.NoDup (map blk_id L) ->
  bmap bl L b1 = Some x -> bmap bl L b2 = Some y -> b1 <> b2 -> blk_id x <> blk_id y.
Proof.
  induction bl as [|[i [p n]] bl IH]; intros [|blk L] b1 b2 x y Hr ND H1 H2 NE; cbn in Hr, H1, H2; try discriminate; try contradiction.
  cbn [map] in ND. apply NoDup_cons_iff in ND. destruct ND as [NI ND'].
  destruct Hr as (Ei & _ & Hr).
  destruct (N.eqb_spec i b1) as [E1|N1]; destruct (N.eqb_spec i b2) as [E2|N2].
  - exfalso. apply NE. congruence.
  - injection H1 as <-. intros E. apply NI. rewrite E. apply in_map. eapply bmap_In. exact H2.
  - injection H2 as <-. intros E. apply NI. rewrite <- E. apply in_map. eapply bmap_In. exact H1.
  - exact (IH L b1 b2 x y Hr ND' H1 H2 NE).
Qed.

 
Lemma de_stage : forall (d : DS) LBo L (ob : option N) P (p0 : bptr),
  lbl_rel (d_blocks d) L -> List.NoDup (map fst (d_blocks d)) -> List.NoDup (map blk_id (LBo ++ L)) ->
  dptr (d_blocks d) L ob P ->
  exists p A n, de_slot d (LBo ++ L) ob p A n P
    /\ de_lb (LBo ++ L) ob p = LBo ++ lrems (oblk ob) (d_blocks d) L
    /\ de_d d ob = sd_blocks d (brems (oblk ob) (d_blocks d))
    /\ (forall b, ob = Some b -> bmap (d_blocks d) L b = Some (p, A, n)).
Proof.
  intros d LBo L ob P p0 LR NDB NDL DP. destruct ob as [b|]; cbn [dptr oblk de_slot de_lb de_d lrems brems] in *.
  - destruct DP as (blk & BM & EP). destruct blk as [[p A] n].
    destruct (HookUProof.bmap_facts _ _ _ _ LR BM) as [LKb INb]. cbn [blk_id blk_size] in LKb.
    exists p, A, n. split; [split; [exact LKb|]; split; [apply in_or_app; right; exact INb| exact EP]|].
    rewrite map_app in NDL. apply HookUProof.nodup_app_split in NDL. destruct NDL as [NDL DJ].
    split.
    + rewrite HookUProof.lb_remove_app.
      rewrite (HookUProof.lb_remove_notin' p LBo).
      2: { intros Hp. apply (DJ p Hp). apply in_map_iff. exists (p, A, n). split; [reflexivity| exact INb]. }
      f_equal. rewrite (A_closeL.lrem_lb_remove b (d_blocks d) L (p, A, n) LR BM NDL). reflexivity.
    + split; [rewrite brem_remove; reflexivity|].
      intros b' E. injection E as <-. exact BM.
  - exists p0, 0, 0. split; [exact DP|]. split; [reflexivity|].
    split; [rewrite HookUProof.sd_blocks_id; reflexivity| intros b' E; discriminate E].
Qed.

Lemma lbl_next : forall bl L ob, lbl_rel bl L -> lbl_rel (brems (oblk ob) bl) (lrems (oblk ob) bl L).
Proof. intros bl L [b|] H; cbn; [rewrite brem_remove; apply lbl_rel_rem; exact H| exact H]. Qed.

Lemma blk_remove_keys : forall b (bl : list (N * (bptr * Z))) x, In x (map fst (blk_remove b bl)) -> In x (map fst bl).
Proof.
  intros b bl x. induction bl as [|[i pq] bl IH]; cbn; [tauto|].
  destruct (i =? b)%N; cbn; [tauto|]. intros [H|H]; [left; exact H| right; apply IH; exact H].
Qed.

Lemma nodup_next : forall bl ob, List.NoDup (map fst bl) -> List.NoDup (map fst (brems (oblk ob) bl)).
Proof.
  intros bl [b|] H; cbn; [rewrite brem_remove| exact H].
  induction bl as [|[i pq] bl IH]; cbn in *; [constructor|].
  apply NoDup_cons_iff in H. destruct H as [NI ND].
  destruct (i =? b)%N; [exact ND|]. cbn. constructor; [| apply IH; exact ND].
  intros Hi. apply NI. eapply blk_remove_keys. exact Hi.
Qed.

Lemma bmap_next : forall bl L ob x blk, List.NoDup (map fst bl) -> lbl_rel bl L -> ob <> Some x ->
  bmap bl L x = Some blk -> bmap (brems (oblk ob) bl) (lrems (oblk ob) bl L) x = Some blk.
Proof.
  intros bl L [b|] x blk ND LR NE H; cbn; [| exact H].
  rewrite brem_remove. rewrite bmap_rem; [exact H| exact ND| intros E; apply NE; rewrite E; reflexivity| exact LR].
Qed.

Lemma dptr_next : forall bl L ob ob2 P, List.NoDup (map fst bl) -> lbl_rel bl L ->
  (forall b, ob2 = Some b -> ob <> Some b) -> dptr bl L ob2 P -> dptr (brems (oblk ob) bl) (lrems (oblk ob) bl L) ob2 P.
Proof.
  intros bl L ob [b2|] P ND LR NE DP; cbn [dptr] in *; [| exact DP].
  destruct DP as (blk & BM & EP). exists blk. split; [| exact EP].
  apply bmap_next; [exact ND| exact LR| apply NE; reflexivity| exact BM].
Qed.

 
Lemma oblk_disj : forall a (l : list N) x, List.NoDup (oblk a ++ l) -> In x l -> a <> Some x.
Proof.
  intros [b|] l x ND Hx E; [| discriminate E]. injection E as ->. cbn in ND.
  apply NoDup_cons_iff in ND. destruct ND as [NI _]. exact (NI Hx).
Qed.
Lemma nodup_drop_oblk : forall a (l : list N), List.NoDup (oblk a ++ l) -> List.NoDup l.
Proof. intros [b|] l ND; cbn in ND; [apply NoDup_cons_iff in ND; exact (proj2 ND)| exact ND]. Qed.
Lemma in_oblk_app : forall a (l : list N) x, a = Some x -> In x (oblk a ++ l).
Proof. intros a l x ->. left. reflexivity. Qed.

 
Lemma lrem_sub : forall b bl L x, In x (lrem b bl L) -> In x L.
Proof.
  intros b. induction bl as [|[b' pq] bl IH]; intros [|blk L] x H; cbn in H; try exact H.
  destruct (b' =? b)%N; [right; exact H|].
  destruct H as [<-|H]; [left; reflexivity| right; exact (IH L x H)].
Qed.
Lemma lrems_sub : forall F bl L x, In x (lrems F bl L) -> In x L.
Proof. induction F as [|b F IH]; intros bl L x H; cbn in H; [exact H|]. exact (lrem_sub b bl L x (IH _ _ _ H)). Qed.

 
Lemma lrems_keep_nf : forall F bl L k, lbl_rel bl L -> List.NoDup (map fst bl) -> List.NoDup F -> In k L ->
  (forall b, In b F -> bmap bl L b <> Some k) -> In k (lrems F bl L).
Proof.
  induction F as [|b F IH]; intros bl L k Hr ND NDF Hk HN; [exact Hk|].
  cbn [lrems]. apply NoDup_cons_iff in NDF. destruct NDF as (NIb & NDF').
  apply IH.
  - apply lrem_brem_rel. exact Hr.
  - apply NoDup_brem. exact ND.
  - exact NDF'.
  - destruct (bmap bl L b) as [blk|] eqn:EB.
    + destruct (Permutation_in _ (Permutation_sym (lrem_perm b bl L blk Hr EB)) Hk) as [E|H]; [| exact H].
      exfalso. apply (HN b (or_introl eq_refl)). rewrite EB, E. reflexivity.
    + rewrite (lrem_none b bl L Hr EB). exact Hk.
  - intros b' Hb'. rewrite brem_remove, bmap_rem; [exact (HN b' (or_intror Hb'))| exact ND| intros ->; exact (NIb Hb')| exact Hr].
Qed.

 
Lemma nodup_id_eq : forall (L : list block) k1 k2, List.NoDup (map blk_id L) -> In k1 L -> In k2 L ->
  blk_id k1 = blk_id k2 -> k1 = k2.
Proof.
  induction L as [|x L IH]; intros k1 k2 ND I1 I2 E; [destruct I1|].
  cbn [map] in ND. apply List.NoDup_cons_iff in ND. destruct ND as (NI & ND').
  destruct I1 as [<-|I1], I2 as [<-|I2]; [reflexivity| | | exact (IH k1 k2 ND' I1 I2 E)].
  - exfalso. apply NI. rewrite E. apply in_map. exact I2.
  - exfalso. apply NI. rewrite <- E. apply in_map. exact I1.
Qed.

 
Lemma rclient_range_incl : forall L1 L2 SP A n, (forall b, In b L1 -> In b L2) -> rclient_range L1 SP A n ->
  rclient_range L2 SP A n.
Proof.
  intros L1 L2 SP A n HI [H|[H|(b & Hb & H1 & H2)]]; [left; exact H| right; left; exact H|].
  right; right. exists b. split; [exact (HI b Hb)| split; assumption].
Qed.

Lemma rclient_range_app_l' : forall LB L SP A n, rclient_range LB SP A n -> rclient_range (LB ++ L) SP A n.
Proof.
  intros LB L SP A n [H|[H|(b & Hb & H1 & H2)]]; [left; exact H| right; left; exact H|].
  right; right. exists b. split; [apply in_or_app; left; exact Hb| split; assumption].
Qed.

Section DEW.
  Context {rc : runConstT}.
  Hypothesis ZFR : ZcHookU.zc_zfree_raw.

  Definition dend_walkZ_gz (req : Z -> Z -> Z) : Prop :=
    forall (d : DS) (st : PState) (LB LBL K : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab : Z) (errv : word)
           (ds : deflate_state) (z : zstrm) (pv S opq PB HD PR WN : Z),
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> List.NoDup (map fst (d_blocks d)) ->
      rw_cells psegsUS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsUS m ->
      stk psegsUS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + DE_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      tp = Z_to_bv 64 RATP ->
      

      rw_cells psegsUS m (pv + 56) (zs4_cells S AddrUS.f_zcalloc AddrUS.f_zcfree opq) ->
      0 < pv -> pv + 112 <= 2^47 -> pv mod 8 = 0 -> rclient_range (LB ++ K) (bv_unsigned sp) pv 112 ->
      (forall k, In k K -> In k LBL /\ forall b, In b (de_frees ds) -> bmap (d_blocks d) LBL b <> Some k) ->
      pv + 112 <= ab ->
      (pv + 112 <= lo \/ bv_unsigned sp <= pv) ->
       
      rw_cells psegsUS m S [C8 (Z_to_bv 64 pv)] -> rw_cells psegsUS m (S + 8) [C4 (Z_to_bv 64 (ds_status ds))] ->
      rw_cells psegsUS m (S + 16) [C8 (Z_to_bv 64 PB)] -> rw_cells psegsUS m (S + 96) [C8 (Z_to_bv 64 WN)] ->
      rw_cells psegsUS m (S + 112) [C8 (Z_to_bv 64 PR)] -> rw_cells psegsUS m (S + 120) [C8 (Z_to_bv 64 HD)] ->
      0 < S -> S + 5968 <= 2^47 -> S mod 8 = 0 ->
      Deflate.deflateStateCheck ds = false -> -2^31 <= ds_status ds < 2^31 ->
       
      (exists bS, bmap (d_blocks d) LBL (ds_self_blk ds) = Some bS /\ S = blk_addr bS
                  /\ S + 5968 <= blk_addr bS + blk_size bS) ->
      dptr (d_blocks d) LBL (ds_pending_buf_blk ds) PB -> dptr (d_blocks d) LBL (ds_head_blk ds) HD ->
      dptr (d_blocks d) LBL (ds_prev_blk ds) PR -> dptr (d_blocks d) LBL (ds_window_blk ds) WN ->
      List.NoDup (de_frees ds) ->
      implM psegsUS (zliftD raw_malloc raw_free req G0 (fun hk => Deflate.deflateEnd_m hk ds (mkZCall [] 0 z)) d) st
        (fun r st' ms' => let '(zr, d') := r in
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1' a2' a3' a4' a5' a6' a7'
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR (ret_pc ra) fc None m' (seg_rom psegsUS)
             /\ zr = zret0 z (if ds_status ds =? BUSY_STATE then Z_DATA_ERROR else Z_OK)
             /\ d' = sd_alloc_n (sd_blocks d (brems (de_frees ds) (d_blocks d))) (d_alloc_n d)
             /\ RHEAP st' (LB ++ lrems (de_frees ds) (d_blocks d) LBL) m' /\ ps_so st' = ps_so st
             /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp) /\ rw_cells psegsUS m' RERRNO [C4 errv] /\ rauxv_ok m' ab
             /\ rw_cells psegsUS m' (pv + 56) (zs4_cells 0 AddrUS.f_zcalloc AddrUS.f_zcfree opq)
             /\ rpres (LB ++ lrems (de_frees ds) (d_blocks d) LBL) (bv_unsigned sp)
                  (fun a => pv + 56 <= a < pv + 64) m m')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 AddrUS.f_deflateEnd) fc None m (seg_rom psegsUS)).

  Theorem dend_walkZ_gz_proof : forall req, dend_walkZ_gz req.
  Proof using ZFR.
    intros req. unfold dend_walkZ_gz. intros until WN.
    intros HP LBL0 NDB ERR AUX MI ST ATL LOSP SPAB AB TP ZS PV0 PVH PV8 PVR PKK PVA PVS
           CSTRM CSTAT C16 C96 C112 C120 S0 SH S8 CHK STR BS DPB DHD DPR DWN NDF.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold DE_STACK_U in LOSP.
    pose proof (proj1 ST) as LO0.
    destruct BS as ([[pS AS] nS] & BMS & ES & ESZ). cbn [blk_addr blk_size fst snd] in ES, ESZ.
    assert (INS : In (pS, AS, nS) LBL) by (eapply bmap_In; exact BMS).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (pS, AS, nS) HP ltac:(apply in_or_app; right; exact INS))
      as (RS1 & RS2 & RS3 & RS4 & _).
    cbn [blk_addr blk_size fst snd] in RS1, RS2, RS3, RS4.
   
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as NDH.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (rewrite unsigned_lit by lia; lia).
     
    unfold zliftD. apply implM_getD'. rewrite (deflateEnd_run _ _ _ _ _ CHK). cbn [zg_log zg_tick zg_sched32 zg_cfg].
    rewrite app_nil_r, rev_dend_frees. unfold de_frees at 1. rewrite !map_app, !map_ZF_oblk. cbn [map].
    apply implMD_bind_cps.
    apply implM_prefix'.
    set (FS := ds_self_blk ds) in *. set (OP := ds_pending_buf_blk ds) in *. set (OH := ds_head_blk ds) in *.
    set (OR := ds_prev_blk ds) in *. set (OW := ds_window_blk ds) in *.
    unfold de_frees in NDF. fold OP OH OR OW FS in NDF.
    assert (NDLL : List.NoDup (map blk_id LBL)) by (pose proof NDH as N0; rewrite map_app in N0; exact (NoDup_app_remove_l _ _ N0)).
    assert (KF : forall F G, oblk OP ++ oblk OH ++ oblk OR ++ oblk OW ++ [FS] = F ++ G ->
                   forall b, In b K -> In b (lrems F (d_blocks d) LBL)).
    { intros F G EQ b Hb. destruct (PKK b Hb) as (IbL & NI).
      apply lrems_keep_nf; [exact LBL0| exact NDB| rewrite EQ in NDF; exact (NoDup_app_remove_r _ _ NDF)| exact IbL|].
      intros x Hx. apply NI. change (In x (oblk OP ++ oblk OH ++ oblk OR ++ oblk OW ++ [FS])). rewrite EQ.
      apply in_or_app. left. exact Hx. }
     
    assert (RZK : forall SP, SP <= bv_unsigned sp -> rclient_range (LB ++ K) SP (pv + 56) 32).
    { intros SP HSP. destruct PVR as [H|[H|(b & Hb & H1 & H2)]]; [left; lia| right; left| right; right].
      - unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. lia.
      - exists b. split; [exact Hb| lia]. }
    assert (INCL : forall L, rclient_range (LB ++ K) (bv_unsigned sp + -32) (pv + 56) 32 ->
                    rclient_range ((LB ++ K) ++ L) (bv_unsigned sp + -32) (pv + 56) 32).
    { intros L [H|[H|(b & Hb & H1 & H2)]]; [left; exact H| right; left; exact H| right; right].
      exists b. split; [apply in_or_app; left; exact Hb| lia]. }
    assert (RSK : rclient_range ((LB ++ K) ++ [(pS, AS, nS)]) (bv_unsigned sp + -32) S 128).
    { right; right. exists (pS, AS, nS). split; [apply in_or_app; right; left; reflexivity| cbn [blk_addr blk_size fst snd]; lia]. }
    pose proof (de_zs4_split _ _ _ _ _ _ ZS) as (ZST & ZZA & ZZF & ZOP).
    assert (PVRL : rclient_range (LB ++ LBL) (bv_unsigned sp) pv 112).
    { apply (rclient_range_incl (LB ++ K)); [| exact PVR]. intros b Hb. apply in_app_or in Hb.
      destruct Hb as [Hb|Hb]; apply in_or_app; [left; exact Hb| right; exact (proj1 (PKK b Hb))]. }
    pose proof (rclient_range_statics _ _ _ _ _ _ HP PVRL ltac:(lia) ltac:(lia)) as (DE & DA).
     
    eapply (de_entry _ m FR fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              lo pv S (ds_status ds) (Z_to_bv 64 AddrUS.f_zcalloc) (Z_to_bv 64 AddrUS.f_zcfree));
      [exact MI| exact ST| lia| lia| lia| exact PV8| lia| lia| exact S8| lia| lia
      | exact (proj1 ZZA)| rewrite unsigned_lit by lia; lia| exact (proj1 ZZF)| rewrite unsigned_lit by lia; lia
      | exact (proj1 ZST)| rewrite Z.add_0_r; exact (proj1 CSTRM)| exact (proj1 CSTAT)
      | apply deflateStateCheck_false; exact CHK| ].
    intros m0 j a4' a5' MI0 ST0 FR0 MU0 WM0.
    apply evt_done.
     
    assert (HP0 : RHEAP st (LB ++ LBL) m0)
      by (eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU0| exact WM0| constructor; [left; cbn [fst snd]; lia| constructor]]).
    assert (ERR0 : rw_cells psegsUS m0 RERRNO [C4 errv])
      by (eapply rw_cells_transport; [exact ERR| exact MU0| exact WM0| cbn [disjoint_from]; simpl_sizes; unfold RERRNO in *; lia]).
    assert (AUX0 : rauxv_ok m0 ab)
      by (eapply rauxv_ok_frame; [exact AUX| exact MU0| exact WM0| unfold RAUXV_CELL in *; constructor; [cbn [fst snd]; lia| constructor]]).
    assert (XP : forall A cs, rw_cells psegsUS m A cs -> (A + Z.of_nat (cells_size cs) <= lo \/ bv_unsigned sp <= A) ->
                   rw_cells psegsUS m0 A cs).
    { intros A cs H HA. eapply rw_cells_transport; [exact H| exact MU0| exact WM0|]. cbn [disjoint_from]. lia. }
    assert (CAR0 : de_carry m0 pv S opq PB HD PR WN (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32))) [CB 8 j; C8 s1; C8 s0; C8 ra]).
    { rewrite USP. unfold de_carry.
      refine (conj (XP _ _ ZS ltac:(unfold zs4_cells; simpl_sizes; lia)) (conj (XP _ _ C16 ltac:(simpl_sizes; lia)) (conj (XP _ _ C96 ltac:(simpl_sizes; lia))
               (conj (XP _ _ C112 ltac:(simpl_sizes; lia)) (conj (XP _ _ C120 ltac:(simpl_sizes; lia)) FR0))))). }
     
    assert (R00 : rpres (LB ++ LBL) (bv_unsigned sp) (fun a => pv + 56 <= a < pv + 64) m m0)
      by (eapply (USpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo);
          [exact HP| exact MU0| exact WM0| constructor; [right; cbn [fst snd]; split; lia| constructor]| exact ATL| lia]).
     
    assert (NE1 : forall x, In x (oblk OH ++ oblk OR ++ oblk OW ++ [FS]) -> OP <> Some x) by (intros x Hx; exact (oblk_disj OP _ x NDF Hx)).
    pose proof (nodup_drop_oblk _ _ NDF) as NDF1.
    destruct (de_stage d LB LBL OP PB pS LBL0 NDB NDH DPB) as (pP & AP & nP & SL1 & ELB1 & ED1 & _).
    assert (BMS1 : bmap (brems (oblk OP) (d_blocks d)) (lrems (oblk OP) (d_blocks d) LBL) FS = Some (pS, AS, nS))
      by (apply bmap_next; [exact NDB| exact LBL0| apply NE1; repeat (apply in_or_app; right); left; reflexivity| exact BMS]).
    eapply (de_pend ZFR _ _ d st (LB ++ LBL) ((LB ++ K) ++ [(pS, AS, nS)]) m0 FR fc ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2
              (Z_to_bv 64 (ds_status ds)) s1 (Z_to_bv 64 (-2)) a4' a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              lo ab pv S opq PB HD PR WN errv [CB 8 j; C8 s1; C8 s0; C8 ra] OP pP AP nP);
      [exact HP0| exact ERR0| exact AUX0| exact MI0| rewrite USP; exact ST0| exact ATL| rewrite USP; unfold HOOK_STACK_U; lia
      | rewrite USP; lia| exact AB| exact TP| exact CAR0| reflexivity| exact S0| exact S8| lia| exact PV0| lia
      | intros b Hb; rewrite ELB1; apply in_app_or in Hb; destruct Hb as [Hb|[<-|[]]];
          [apply in_app_or in Hb; destruct Hb as [Hb|Hb];
             [apply in_or_app; left; exact Hb| apply in_or_app; right; exact (KF (oblk OP) (oblk OH ++ oblk OR ++ oblk OW ++ [FS]) eq_refl b Hb)]
          | apply in_or_app; right; eapply bmap_In; exact BMS1]
      | rewrite USP; apply INCL; apply RZK; lia
      | rewrite USP; exact RSK
      | exact SL1| ].
    intros st1 m1 ra1 t0a t1a t2a a1a a3a a4a a5a a6a a7a t3a t4a t5a t6a HP1 SO1 MI1 ST1 ERR1 AUX1 CAR1 RP1.
    rewrite ELB1 in HP1, RP1. rewrite ED1.
     
    pose proof (lbl_next _ _ OP LBL0) as LR1. pose proof (nodup_next _ OP NDB) as ND1.
    pose proof (dptr_next _ _ OP OH HD NDB LBL0 (fun b Eb => NE1 b (in_oblk_app _ _ _ Eb)) DHD) as DHD1.
    pose proof (dptr_next _ _ OP OR PR NDB LBL0 (fun b Eb => NE1 b (in_or_app _ _ _ (or_intror (in_oblk_app _ _ _ Eb))))
                  DPR) as DPR1.
    pose proof (dptr_next _ _ OP OW WN NDB LBL0
                  (fun b Eb => NE1 b (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror (in_oblk_app _ _ _ Eb)))))) DWN) as DWN1.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP1) as NDH1.
    assert (NE2 : forall x, In x (oblk OR ++ oblk OW ++ [FS]) -> OH <> Some x) by (intros x Hx; exact (oblk_disj OH _ x NDF1 Hx)).
    pose proof (nodup_drop_oblk _ _ NDF1) as NDF2.
    destruct (de_stage (sd_blocks d (brems (oblk OP) (d_blocks d))) LB (lrems (oblk OP) (d_blocks d) LBL) OH HD pS
                ltac:(rewrite d_blocks_sd; exact LR1) ltac:(rewrite d_blocks_sd; exact ND1) NDH1 ltac:(rewrite d_blocks_sd; exact DHD1))
      as (pH & AHd & nH & SL2 & ELB2 & ED2 & _).
    rewrite d_blocks_sd in ELB2, ED2. rewrite sd_blocks_sd_blocks in ED2.
    assert (BMS2 : bmap (brems (oblk OH) (brems (oblk OP) (d_blocks d)))
                        (lrems (oblk OH) (brems (oblk OP) (d_blocks d)) (lrems (oblk OP) (d_blocks d) LBL)) FS = Some (pS, AS, nS))
      by (apply bmap_next; [exact ND1| exact LR1| apply NE2; repeat (apply in_or_app; right); left; reflexivity| exact BMS1]).
    eapply (de_head ZFR _ _ (sd_blocks d (brems (oblk OP) (d_blocks d))) st1 (LB ++ lrems (oblk OP) (d_blocks d) LBL)
              ((LB ++ K) ++ [(pS, AS, nS)]) m1 FR fc ra1 (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0a t1a t2a
              (Z_to_bv 64 (ds_status ds)) a1a a3a a4a a5a a6a a7a s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3a t4a t5a t6a
              lo ab pv S opq PB HD PR WN errv [CB 8 j; C8 s1; C8 s0; C8 ra] OH pH AHd nH);
      [exact HP1| exact ERR1| exact AUX1| exact MI1| exact ST1| exact ATL| rewrite USP; unfold HOOK_STACK_U; lia
      | rewrite USP; lia| exact AB| exact TP| exact CAR1| reflexivity| exact S0| exact S8| lia| exact PV0| lia
      | intros b Hb; rewrite ELB2; apply in_app_or in Hb; destruct Hb as [Hb|[<-|[]]];
          [apply in_app_or in Hb; destruct Hb as [Hb|Hb];
             [apply in_or_app; left; exact Hb| apply in_or_app; right; pose proof (KF (oblk OP ++ oblk OH) (oblk OR ++ oblk OW ++ [FS]) ltac:(rewrite <- !app_assoc; reflexivity) b Hb) as HK;
                rewrite !lrems_app in HK; exact HK]
          | apply in_or_app; right; eapply bmap_In; exact BMS2]
      | rewrite USP; apply INCL; apply RZK; lia
      | rewrite USP; exact RSK
      | exact SL2| ].
    intros st2 m2 ra2 t0b t1b t2b a1b a3b a4b a5b a6b a7b t3b t4b t5b t6b HP2 SO2 MI2 ST2 ERR2 AUX2 CAR2 RP2.
    rewrite ELB2 in HP2, RP2. rewrite ED2.
     
    pose proof (lbl_next _ _ OH LR1) as LR2. pose proof (nodup_next _ OH ND1) as ND2.
    pose proof (dptr_next _ _ OH OR PR ND1 LR1 (fun b Eb => NE2 b (in_oblk_app _ _ _ Eb)) DPR1) as DPR2.
    pose proof (dptr_next _ _ OH OW WN ND1 LR1 (fun b Eb => NE2 b (in_or_app _ _ _ (or_intror (in_oblk_app _ _ _ Eb))))
                  DWN1) as DWN2.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP2) as NDH2.
    assert (NE3 : forall x, In x (oblk OW ++ [FS]) -> OR <> Some x) by (intros x Hx; exact (oblk_disj OR _ x NDF2 Hx)).
    pose proof (nodup_drop_oblk _ _ NDF2) as NDF3.
    destruct (de_stage (sd_blocks d (brems (oblk OH) (brems (oblk OP) (d_blocks d)))) LB
                (lrems (oblk OH) (brems (oblk OP) (d_blocks d)) (lrems (oblk OP) (d_blocks d) LBL)) OR PR pS
                ltac:(rewrite d_blocks_sd; exact LR2) ltac:(rewrite d_blocks_sd; exact ND2) NDH2 ltac:(rewrite d_blocks_sd; exact DPR2))
      as (pR & AR & nR & SL3 & ELB3 & ED3 & _).
    rewrite d_blocks_sd in ELB3, ED3. rewrite sd_blocks_sd_blocks in ED3.
    assert (BMS3 : bmap (brems (oblk OR) (brems (oblk OH) (brems (oblk OP) (d_blocks d))))
                        (lrems (oblk OR) (brems (oblk OH) (brems (oblk OP) (d_blocks d)))
                           (lrems (oblk OH) (brems (oblk OP) (d_blocks d)) (lrems (oblk OP) (d_blocks d) LBL))) FS = Some (pS, AS, nS))
      by (apply bmap_next; [exact ND2| exact LR2| apply NE3; repeat (apply in_or_app; right); left; reflexivity| exact BMS2]).
    eapply (de_prev ZFR _ _ (sd_blocks d (brems (oblk OH) (brems (oblk OP) (d_blocks d)))) st2
              (LB ++ lrems (oblk OH) (brems (oblk OP) (d_blocks d)) (lrems (oblk OP) (d_blocks d) LBL))
              ((LB ++ K) ++ [(pS, AS, nS)]) m2 FR fc ra2 (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0b t1b t2b
              (Z_to_bv 64 (ds_status ds)) a1b a3b a4b a5b a6b a7b s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3b t4b t5b t6b
              lo ab pv S opq PB HD PR WN errv [CB 8 j; C8 s1; C8 s0; C8 ra] OR pR AR nR);
      [exact HP2| exact ERR2| exact AUX2| exact MI2| exact ST2| exact ATL| rewrite USP; unfold HOOK_STACK_U; lia
      | rewrite USP; lia| exact AB| exact TP| exact CAR2| reflexivity| exact S0| exact S8| lia| exact PV0| lia
      | intros b Hb; rewrite ELB3; apply in_app_or in Hb; destruct Hb as [Hb|[<-|[]]];
          [apply in_app_or in Hb; destruct Hb as [Hb|Hb];
             [apply in_or_app; left; exact Hb| apply in_or_app; right; pose proof (KF (oblk OP ++ oblk OH ++ oblk OR) (oblk OW ++ [FS]) ltac:(rewrite <- !app_assoc; reflexivity) b Hb) as HK;
                rewrite !lrems_app in HK; exact HK]
          | apply in_or_app; right; eapply bmap_In; exact BMS3]
      | rewrite USP; apply INCL; apply RZK; lia
      | rewrite USP; exact RSK
      | exact SL3| ].
    intros st3 m3 ra3 t0c t1c t2c a1c a3c a4c a5c a6c a7c t3c t4c t5c t6c HP3 SO3 MI3 ST3 ERR3 AUX3 CAR3 RP3.
    rewrite ELB3 in HP3, RP3. rewrite ED3.
     
    pose proof (lbl_next _ _ OR LR2) as LR3. pose proof (nodup_next _ OR ND2) as ND3.
    pose proof (dptr_next _ _ OR OW WN ND2 LR2 (fun b Eb => NE3 b (in_oblk_app _ _ _ Eb)) DWN2) as DWN3.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as NDH3.
    assert (NE4 : forall x, In x [FS] -> OW <> Some x) by (intros x Hx; exact (oblk_disj OW _ x NDF3 Hx)).
    destruct (de_stage (sd_blocks d (brems (oblk OR) (brems (oblk OH) (brems (oblk OP) (d_blocks d))))) LB
                (lrems (oblk OR) (brems (oblk OH) (brems (oblk OP) (d_blocks d)))
                   (lrems (oblk OH) (brems (oblk OP) (d_blocks d)) (lrems (oblk OP) (d_blocks d) LBL))) OW WN pS
                ltac:(rewrite d_blocks_sd; exact LR3) ltac:(rewrite d_blocks_sd; exact ND3) NDH3 ltac:(rewrite d_blocks_sd; exact DWN3))
      as (pW & AW & nW & SL4 & ELB4 & ED4 & _).
    rewrite d_blocks_sd in ELB4, ED4. rewrite sd_blocks_sd_blocks in ED4.
    set (B3 := brems (oblk OR) (brems (oblk OH) (brems (oblk OP) (d_blocks d)))) in *.
    set (L3 := lrems (oblk OR) (brems (oblk OH) (brems (oblk OP) (d_blocks d)))
                 (lrems (oblk OH) (brems (oblk OP) (d_blocks d)) (lrems (oblk OP) (d_blocks d) LBL))) in *.
    assert (BMS4 : bmap (brems (oblk OW) B3) (lrems (oblk OW) B3 L3) FS = Some (pS, AS, nS))
      by (apply bmap_next; [exact ND3| exact LR3| apply NE4; left; reflexivity| exact BMS3]).
    eapply (de_win ZFR _ _ (sd_blocks d B3) st3 (LB ++ L3) ((LB ++ K) ++ [(pS, AS, nS)]) m3 FR fc ra3 (Z_to_bv 64 (bv_unsigned sp + -32))
              gp tp t0c t1c t2c (Z_to_bv 64 (ds_status ds)) a1c a3c a4c a5c a6c a7c s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3c t4c t5c t6c
              lo ab pv S opq PB HD PR WN errv [CB 8 j; C8 s1; C8 s0; C8 ra] OW pW AW nW);
      [exact HP3| exact ERR3| exact AUX3| exact MI3| exact ST3| exact ATL| rewrite USP; unfold HOOK_STACK_U; lia
      | rewrite USP; lia| exact AB| exact TP| exact CAR3| reflexivity| exact S0| exact S8| lia| exact PV0| lia
      | intros b Hb; rewrite ELB4; apply in_app_or in Hb; destruct Hb as [Hb|[<-|[]]];
          [apply in_app_or in Hb; destruct Hb as [Hb|Hb];
             [apply in_or_app; left; exact Hb| apply in_or_app; right; pose proof (KF (oblk OP ++ oblk OH ++ oblk OR ++ oblk OW) [FS] ltac:(rewrite <- !app_assoc; reflexivity) b Hb) as HK;
                rewrite !lrems_app in HK; exact HK]
          | apply in_or_app; right; eapply bmap_In; exact BMS4]
      | rewrite USP; apply INCL; apply RZK; lia
      | rewrite USP; exact RSK
      | exact SL4| ].
    intros st4 m4 ra4 t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d HP4 SO4 MI4 ST4 ERR4 AUX4 CAR4 RP4.
    rewrite ELB4 in HP4, RP4. rewrite ED4.
     
    set (B4 := brems (oblk OW) B3) in *. set (L4 := lrems (oblk OW) B3 L3) in *.
    pose proof (lbl_next _ _ OW LR3) as LR4. fold B4 L4 in LR4.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP4) as NDH4.
    rewrite map_app in NDH4. apply HookUProof.nodup_app_split in NDH4. destruct NDH4 as [NDL4 DJ4].
    destruct (HookUProof.bmap_facts _ _ _ _ LR4 BMS4) as [LKS4 INS4]. cbn [blk_id blk_size fst snd] in LKS4.
    assert (NIS4 : ~ In pS (map blk_id LB)).
    { intros H0. apply (DJ4 pS H0). apply in_map_iff. exists (pS, AS, nS). split; [reflexivity| exact INS4]. }
    unfold HOOK_STACK_U in *.
    eapply (de_state ZFR _ _ (sd_blocks d B4) st4 (LB ++ L4) (LB ++ K) m4 FR fc ra4 sp gp tp t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3d t4d t5d t6d ra s0 s1 lo ab pv S opq PB HD PR WN (ds_status ds) errv j FS pS AS nS);
      [exact HP4| exact ERR4| exact AUX4| exact MI4| rewrite USP in ST4; exact ST4| exact ATL| unfold HOOK_STACK_U; lia
      | exact SPAB| exact AB| exact TP| rewrite USP in CAR4; exact CAR4| rewrite d_blocks_sd; exact LKS4
      | apply in_or_app; right; exact INS4| lia| exact PV0| lia| exact PV8
      | intros b Hb; apply in_app_or in Hb; destruct Hb as [Hb|Hb];
          [apply In_lb_remove_keep; [apply in_or_app; left; exact Hb| intros E; apply NIS4; rewrite <- E; apply in_map; exact Hb]
          | apply In_lb_remove_keep;
            [apply in_or_app; right;
             pose proof (KF (oblk OP ++ oblk OH ++ oblk OR ++ oblk OW) [FS] ltac:(rewrite <- !app_assoc; reflexivity) b Hb) as HK;
             rewrite !lrems_app in HK; exact HK
            | intros E; destruct (PKK b Hb) as (IbL & NI); apply (NI FS);
              [change (In FS (oblk OP ++ oblk OH ++ oblk OR ++ oblk OW ++ [FS])); repeat (apply in_or_app; right); left; reflexivity
              | rewrite BMS; f_equal; symmetry; apply (nodup_id_eq LBL); [exact NDLL| exact IbL| exact INS| exact E]]]]
      | apply RZK; lia| lia| lia| lia| lia| exact STR| ].
    intros st5 m5 t0e t1e t2e a1e a2e a3e a4e a5e a6e a7e t3e t4e t5e t6e HP5 SO5 MI5 ST5 ERR5 AUX5 ZS5 RP5.
    rewrite HookUProof.lb_remove_app, (HookUProof.lb_remove_notin' pS LB NIS4) in HP5, RP5.
     
    cbn [replayD]. apply implMD_ret. apply evt_done. apply implM_modify_ret'. apply evt_done.
     
    assert (EBR : brems (de_frees ds) (d_blocks d) = blk_remove FS B4).
    { unfold de_frees. fold OP OH OR OW FS. rewrite !brems_app. cbn [brems]. rewrite brem_remove. reflexivity. }
    assert (ELR : lrems (de_frees ds) (d_blocks d) LBL = lb_remove pS L4).
    { unfold de_frees. fold OP OH OR OW FS. rewrite !lrems_app. cbn [lrems].
      exact (A_closeL.lrem_lb_remove FS B4 L4 (pS, AS, nS) LR4 BMS4 NDL4). }
    rewrite EBR, ELR.
    assert (TL : forall Lk : list block, (forall x, In x (lb_remove pS L4) -> In x Lk) ->
                   forall b, In b (LB ++ lb_remove pS L4) -> In b (LB ++ Lk)).
    { intros Lk HS b Hb. apply in_app_or in Hb. destruct Hb as [Hb|Hb]; apply in_or_app; [left; exact Hb| right; apply HS; exact Hb]. }
    exists t0e, t1e, t2e, a1e, a2e, a3e, a4e, a5e, a6e, a7e, t3e, t4e, t5e, t6e, m5.
    split; [reflexivity|]. split; [reflexivity|].
    split; [cbn [snd]; rewrite d_blocks_sd, sd_blocks_sd_blocks; reflexivity|].
    split; [exact HP5|]. split; [rewrite SO5, SO4, SO3, SO2, SO1; reflexivity|].
    split; [exact MI5|]. split; [exact ST5|]. split; [exact ERR5|]. split; [exact AUX5|]. split; [exact ZS5|].
     
    eapply rpres_trans.
    { eapply rpres_weaken; [exact R00| lia| | intros a Ha; exact Ha].
      apply TL. intros x Hx. apply A_closeL.lb_remove_subC in Hx. unfold L4, L3 in Hx. do 4 apply lrems_sub in Hx. exact Hx. }
    eapply rpres_trans.
    { eapply rpres_weaken; [exact RP1| rewrite USP; lia| | intros a []].
      apply TL. intros x Hx. apply A_closeL.lb_remove_subC in Hx. unfold L4, L3 in Hx. do 3 apply lrems_sub in Hx. exact Hx. }
    eapply rpres_trans.
    { eapply rpres_weaken; [exact RP2| rewrite USP; lia| | intros a []].
      apply TL. intros x Hx. apply A_closeL.lb_remove_subC in Hx. unfold L4, L3 in Hx. do 2 apply lrems_sub in Hx. exact Hx. }
    eapply rpres_trans.
    { eapply rpres_weaken; [exact RP3| rewrite USP; lia| | intros a []].
      apply TL. intros x Hx. apply A_closeL.lb_remove_subC in Hx. unfold L4 in Hx. apply lrems_sub in Hx. exact Hx. }
    eapply rpres_trans.
    { eapply rpres_weaken; [exact RP4| rewrite USP; lia| | intros a []].
      apply TL. intros x Hx. apply A_closeL.lb_remove_subC in Hx. exact Hx. }
    eapply rpres_weaken; [exact RP5| lia| intros b Hb; exact Hb| intros a Ha; exact Ha].
  Qed.
End DEW.

Section Discharge.
  Context {rc : runConstT}.
  Hypothesis FREE : rfree_stmt.

  Theorem dend_walkZ_gz_ok : forall req, dend_walkZ_gz req.
  Proof using FREE. intros req. apply dend_walkZ_gz_proof. exact (ZcHookU.zc_zfree_raw_ok FREE). Qed.
End Discharge.
