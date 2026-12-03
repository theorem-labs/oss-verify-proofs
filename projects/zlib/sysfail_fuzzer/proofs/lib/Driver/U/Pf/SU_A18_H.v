(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep VmCells DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_model PA_minv USpPres U_u8 U_u32 H_u16 H_bounded.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib SU_A08_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import dsl_zalloc_spec_r2 LibRepPin_r2 HdNew_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import infhdr_siteOSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
 
 
Lemma implMD_ret_bind18U : forall {A B} (a : A) (k : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
  implM psegsUS (k a d) st Q ms -> implM psegsUS (bindD (ret a) k d) st Q ms.
Proof.
  intros A B a k d st Q ms H0.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = (a, d) /\ s' = st /\ ms' = ms).
  - apply implMD_ret. apply evt_done. auto.
  - intros a' d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
Qed.

 
Lemma implMD_hd_new18U : forall {B} (h : gz_header) (k : Z -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
  implM psegsUS (k (zt_next_hid (d_t d)) (sd_t d (snd (zt_new_head (d_t d) h)))) st Q ms ->
  implM psegsUS (bindD (ZArmsGen.hd_new h) k d) st Q ms.
Proof.
  intros B h k d st Q ms H. unfold ZArmsGen.hd_new.
  eapply implMD_bind with (Q1 := fun r s' ms' => r = (zt_next_hid (d_t d), sd_t d (snd (zt_new_head (d_t d) h))) /\ s' = st /\ ms' = ms).
  - unfold DslPrimD.tget. apply PA_fr_lib.implMD_pure_bind. cbn [fst snd]. unfold zt_new_head. cbn beta iota zeta.
    unfold DslPrimD.tput. apply PA_fr_lib.implMD_modify_bind. apply implMD_ret. apply evt_done. split; [reflexivity| split; reflexivity].
  - intros a d' s' ms' (E & -> & ->). injection E as -> ->. exact H.
Qed.

Lemma implMD_ib_put18U : forall {B} (id : Z) (b : ibufs) (k : unit -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
  implM psegsUS (k tt (sd_t d (zt_set_ibufs (d_t d) (ib_update (zt_ibufs (d_t d)) id b)))) st Q ms ->
  implM psegsUS (bindD (ZArmsGen.ib_put id b) k d) st Q ms.
Proof.
  intros B id b k d st Q ms H. unfold ZArmsGen.ib_put.
  eapply implMD_bind with (Q1 := fun r s' ms' => r = (tt, sd_t d (zt_set_ibufs (d_t d) (ib_update (zt_ibufs (d_t d)) id b))) /\ s' = st /\ ms' = ms).
  - unfold DslPrimD.tget. apply PA_fr_lib.implMD_pure_bind. cbn [fst snd]. unfold DslPrimD.tput. apply implMD_modify. apply evt_done. auto.
  - intros [] d' s' ms' (E & -> & ->). injection E as ->. exact H.
Qed.

Lemma implMD_hd_put18U : forall {B} (id : Z) (h : gz_header) (k : unit -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
  implM psegsUS (k tt (sd_t d (zt_set_heads (d_t d) (hd_update (zt_heads (d_t d)) id h)))) st Q ms ->
  implM psegsUS (bindD (ZArmsGen.hd_put id h) k d) st Q ms.
Proof.
  intros B id h k d st Q ms H. unfold ZArmsGen.hd_put.
  eapply implMD_bind with (Q1 := fun r s' ms' => r = (tt, sd_t d (zt_set_heads (d_t d) (hd_update (zt_heads (d_t d)) id h))) /\ s' = st /\ ms' = ms).
  - unfold DslPrimD.tget. apply PA_fr_lib.implMD_pure_bind. cbn [fst snd]. unfold DslPrimD.tput. apply implMD_modify. apply evt_done. auto.
  - intros [] d' s' ms' (E & -> & ->). injection E as ->. exact H.
Qed.

 
 
 
Lemma sd_t_sd_t18U : forall (d : DS) a b, sd_t (sd_t d a) b = sd_t d b.
Proof. intros d a b. destruct d; reflexivity. Qed.
Lemma dinv_sd_t18U : forall (d : DS) t, dinv d -> dinv (sd_t d t).
Proof. intros d t [W L A H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn; assumption. Qed.
Lemma mf_sd_t18U : forall k (d0 d : DS) t, mf k d0 d -> mf 0 d (sd_t d t).
Proof.
  intros k d0 d t F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.
Lemma mf_infhdr_d18U : forall k (d0 d : DS) g slot z ist hn, mf k d0 d -> mf 0 d (infhdr_d d g slot z ist hn).
Proof.
  intros k d0 d g slot z ist hn F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
  unfold infhdr_d. destruct (infhdr_call d g ist) as [[ist' r] h']. cbv zeta.
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.
Lemma steps_infhdr_d18U : forall (d : DS) g slot z ist hn, d_steps (infhdr_d d g slot z ist hn) = d_steps d.
Proof. intros d g slot z ist hn. unfold infhdr_d. destruct (infhdr_call d g ist) as [[ist' r] h']. destruct d; reflexivity. Qed.

Lemma zgrant_mf18U : forall (d : DS) p t, d_pc d <= d_fe d -> mf 0 d (zgrant d p t).
Proof.
  intros d p t LE. unfold zgrant. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.
Lemma zgrant_steps18U : forall (d : DS) p t, d_steps (zgrant d p t) = d_steps d /\ d_h (zgrant d p t) = d_h d.
Proof. intros d p t. unfold zgrant. destruct d; split; reflexivity. Qed.

 
Lemma upd_pr_upd18U : forall (d : DS) p1 r1 p2 r2, PA_model.upd_pr (PA_model.upd_pr d p1 r1) p2 r2 = PA_model.upd_pr d p2 r2.
Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_pc18U : forall (d : DS) p r, d_pc (PA_model.upd_pr d p r) = p.   Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_rng18U : forall (d : DS) p r, d_rng (PA_model.upd_pr d p r) = r. Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_fe18U : forall (d : DS) p r, d_fe (PA_model.upd_pr d p r) = d_fe d. Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_steps18U : forall (d : DS) p r, d_steps (PA_model.upd_pr d p r) = d_steps d. Proof. intros; destruct d; reflexivity. Qed.
Lemma prstep_trans18U : forall d1 d2 d3, PA_model.prstep d1 d2 -> PA_model.prstep d2 d3 -> PA_model.prstep d1 d3.
Proof.
  intros d1 d2 d3 (p1 & r1 & -> & B1 & R1) (p2 & r2 & -> & B2 & R2). rewrite upd_pr_upd18U.
  rewrite upd_pr_pc18U, upd_pr_fe18U in B2. rewrite upd_pr_rng18U in R2.
  exists p2, r2. split; [reflexivity|]. split; [lia| tauto].
Qed.
Lemma prstep_steps18U : forall d1 d2, PA_model.prstep d1 d2 -> d_steps d2 = d_steps d1.
Proof. intros d1 d2 (p & r & -> & _ & _). apply upd_pr_steps18U. Qed.
Lemma set_pc2_18U : forall v a b, set_pc (set_pc v a) b = set_pc v b.
Proof. intros v a b. destruct v; reflexivity. Qed.

 
 
 
Lemma bounded_val18U : forall cap (d : DS), (cap <= 65536)%N ->
  A26D.boundedD cap d = ((Z.to_N (fst (A26D.u16D d)) mod (cap + 1))%N, snd (A26D.u16D d)).
Proof.
  intros cap d H. unfold A26D.boundedD. destruct (A26D.u16D d) as [x d1]. cbn [fst snd].
  assert (E : (DSL_BUF_MAX DslZlib.Lz <? cap)%N = false) by (apply N.ltb_ge; change (DSL_BUF_MAX DslZlib.Lz) with 65536%N; exact H).
  rewrite E. reflexivity.
Qed.

 
Lemma u16_sim18U : forall (hp : option DslZlibS.zobj -> Z -> Prop) PAY CFG (d : DS) c,
  vm_rel hp PAY CFG d c -> vm_wf d ->
  fst (A26D.u16D d) = H_u16.u16_val c (to_bytes (d_prog d))
  /\ vm_rel hp PAY CFG (snd (A26D.u16D d)) (set_pc c (H_u16.u16_pc c (to_bytes (d_prog d))))
  /\ vm_wf (snd (A26D.u16D d)) /\ PA_model.dkeep d (snd (A26D.u16D d)) /\ PA_model.prstep d (snd (A26D.u16D d)).
Proof.
  intros hp PAY CFG d c R WF.
  pose proof (PA_model.u8_sim hp PAY CFG d c R WF) as (U1 & R1 & W1 & K1).
  pose proof (PA_model.u8D_prstep d) as S1.
  unfold A26D.u16D. destruct (A26D.u8D d) as [a d1] eqn:E1. cbn [fst snd] in U1, R1, W1, K1, S1.
  pose proof (PA_model.u8_sim hp PAY CFG d1 _ R1 W1) as (U2 & R2 & W2 & K2).
  pose proof (PA_model.u8D_prstep d1) as S2.
  destruct (A26D.u8D d1) as [b d2] eqn:E2. cbn [fst snd] in U2, R2, W2, K2, S2 |- *.
  pose proof K1 as (P1 & _). rewrite P1 in U2.
  set (P := to_bytes (d_prog d)) in *.
  assert (OB : forall (c0 : vmc), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.obyte (mv_frame_end c0) P (mv_pc c0)
                                  = (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val c0 P, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c0)).
  { intros c0. rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u8_val_obyte c0 P),
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u8_pc_obyte c0 P).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.obyte _ _ _); reflexivity. }
  assert (FE : forall (c0 : vmc) p, mv_frame_end (set_pc c0 p) = mv_frame_end c0) by (intros [] p; reflexivity).
  assert (PC : forall (c0 : vmc) p, mv_pc (set_pc c0 p) = p) by (intros [] p; reflexivity).
  pose proof (OB c) as O1. rewrite <- U1 in O1.
  pose proof (OB (set_pc c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c))) as O2. rewrite <- U2, FE, PC in O2.
  rewrite set_pc2_18U in R2.
  unfold H_u16.u16_val, H_u16.u16_pc, H_u16.u16_fun.
  rewrite O1. cbn beta iota. rewrite O2. cbn [fst snd].
  split; [reflexivity|]. split; [exact R2|]. split; [exact W2|]. split.
  - eapply PA_model.dkeep_trans; [exact K1| exact K2].
  - eapply prstep_trans18U; [exact S1| exact S2].
Qed.

Lemma cap_clamp18U : forall cap, 0 <= cap <= 65536 -> H_bounded.cap_clamp cap = cap.
Proof.
  intros cap H. unfold H_bounded.cap_clamp.
  destruct (Z.ltb_spec H_bounded.DSL_BUF_MAX cap) as [X|X]; [| reflexivity].
  exfalso. unfold H_bounded.DSL_BUF_MAX in X. lia.
Qed.

Lemma N_mod_to18U : forall u (k : N), 0 <= u -> (0 < k)%N -> (Z.to_N u mod k)%N = Z.to_N (u mod Z.of_N k).
Proof. intros u k Hu Hk. rewrite Z2N.inj_mod by lia. rewrite N2Z.id. reflexivity. Qed.

 
 
 
Lemma rw_cells_nil18U : forall m A, 0 <= A <= 2^64 -> rw_cells psegsUS m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

Lemma rw_cells_addr18U : forall m A B cs, A = B -> rw_cells psegsUS m A cs -> rw_cells psegsUS m B cs.
Proof. intros m A B cs -> H. exact H. Qed.

Lemma cs_mapC8_18U : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity| cbn [map cells_size csize length]; rewrite IH; lia]. Qed.

Lemma le8_bytes18Uh : forall l : list byte, length l = 8%nat -> le8 (Z_to_bv 64 (bytes_le_to_Z l)) = l.
Proof. intros l L. rewrite CellBridge.le8_Z_to_bv. rewrite <- L at 1. apply Z_to_le_bytes_to_Z. Qed.
Lemma le4_bytes18Uh : forall l : list byte, length l = 4%nat -> le4 (Z_to_bv 64 (bytes_le_to_Z l)) = l.
Proof. intros l L. rewrite CellBridge.le4_Z_to_bv. rewrite <- L at 1. apply Z_to_le_bytes_to_Z. Qed.

 
Lemma ihdr_seg18U : forallb (fun i : nat =>
    match wview psegsUS (fun _ => None) (wa (AddrUS.d_ihdr + Z.of_nat i)), seg_rom psegsUS (wa (AddrUS.d_ihdr + Z.of_nat i)) with
    | Some _, Some _ => true
    | _, _ => false
    end) (seq 0 48) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma wview_none18U : forall (m : mem) x, m x = None -> wview psegsUS m x = wview psegsUS (fun _ => None) x.
Proof. intros m x E. unfold wview. rewrite E. reflexivity. Qed.
Lemma mrd_none18U : forall (m : mem) x, m x = None -> mrd psegsUS m x = seg_rom psegsUS x.
Proof. intros m x E. unfold mrd. rewrite E. reflexivity. Qed.

Lemma ihdr_any18U : forall (m : mem) i, (i < 48)%nat ->
  wview psegsUS m (wa (AddrUS.d_ihdr + Z.of_nat i)) <> None /\ exists b, mrd psegsUS m (wa (AddrUS.d_ihdr + Z.of_nat i)) = Some b.
Proof.
  intros m i Hi. pose proof ihdr_seg18U as E. rewrite forallb_forall in E.
  specialize (E i ltac:(apply in_seq; lia)).
  destruct (m (wa (AddrUS.d_ihdr + Z.of_nat i))) as [b|] eqn:EM.
  - split; [unfold wview; rewrite EM; discriminate| exists b; unfold mrd; rewrite EM; reflexivity].
  - rewrite (wview_none18U m _ EM), (mrd_none18U m _ EM).
    destruct (wview psegsUS (fun _ => None) (wa (AddrUS.d_ihdr + Z.of_nat i))) as [x1|]; [| discriminate E].
    destruct (seg_rom psegsUS (wa (AddrUS.d_ihdr + Z.of_nat i))) as [x2|]; [| discriminate E].
    split; [discriminate| exists x2; reflexivity].
Qed.

 
Lemma ihdr_cells18U : forall m : mem, exists w0 w1 w2 w3 w4 w5 w6 w7 : word,
  rw_cells psegsUS m AddrUS.d_ihdr [C8 w0; C8 w1; C8 w2; C8 w3; C4 w4; C4 w5; C4 w6; C4 w7].
Proof.
  intros m.
  pose (f := fun i : nat => match mrd psegsUS m (wa (AddrUS.d_ihdr + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end).
  pose (bs := map f (seq 0 48)).
  assert (L : length bs = 48%nat) by (unfold bs; rewrite length_map, length_seq; reflexivity).
  assert (NTH : forall i, (i < 48)%nat -> mrd psegsUS m (wa (AddrUS.d_ihdr + Z.of_nat i)) = nth_error bs i).
  { intros i Hi. destruct (ihdr_any18U m i Hi) as [_ [b Eb]]. unfold bs.
    rewrite nth_error_map, (nth_error_nth' (seq 0 48) 0%nat) by (rewrite length_seq; lia).
    rewrite seq_nth by lia. cbn [option_map Nat.add]. unfold f. rewrite Eb. reflexivity. }
  assert (DR : 0 <= AddrUS.d_ihdr /\ AddrUS.d_ihdr + 48 <= 2^64) by (cbn; lia).
  assert (H48 : rw_cells psegsUS m AddrUS.d_ihdr [CB 48 bs]).
  { split; [split|].
    - cbn [cells_wf cell_wf]. split; [exact L| exact I].
    - cbn [cells_bytes cbytes]. rewrite app_nil_r. split; [lia|]. split; [rewrite L; cbn; lia|].
      intros i Hi. rewrite L in Hi. exact (NTH i Hi).
    - split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi.
      destruct (ihdr_any18U m (Z.to_nat i) ltac:(lia)) as [W _]. rewrite Z2Nat.id in W by lia. exact W. }
  clearbody bs. clear NTH f.
  exists (Z_to_bv 64 (bytes_le_to_Z (firstn 8 bs))), (Z_to_bv 64 (bytes_le_to_Z (firstn 8 (skipn 8 bs)))),
         (Z_to_bv 64 (bytes_le_to_Z (firstn 8 (skipn 16 bs)))), (Z_to_bv 64 (bytes_le_to_Z (firstn 8 (skipn 24 bs)))),
         (Z_to_bv 64 (bytes_le_to_Z (firstn 4 (skipn 32 bs)))), (Z_to_bv 64 (bytes_le_to_Z (firstn 4 (skipn 36 bs)))),
         (Z_to_bv 64 (bytes_le_to_Z (firstn 4 (skipn 40 bs)))), (Z_to_bv 64 (bytes_le_to_Z (firstn 4 (skipn 44 bs)))).
  eapply rw_cells_recast; [exact H48| cbn; tauto| | reflexivity].
  cbn [cells_bytes cbytes].
  rewrite !le8_bytes18Uh, !le4_bytes18Uh by (rewrite ?length_firstn, ?length_skipn, L; reflexivity).
  clear - L. do 48 (destruct bs as [|? bs]; [discriminate L|]). destruct bs; [reflexivity| discriminate L].
Qed.

 
 
 
 
Lemma hz_cells18U : forall (m : mem) s,
  rw_cells psegsUS m s [CB (Z.to_nat 80) (repeat (Z_to_bv 8 0) (Z.to_nat 80))] ->
  rw_cells psegsUS m s [C4 (Z_to_bv 64 0)] /\ rw_cells psegsUS m (s + 8) [C8 (Z_to_bv 64 0)]
  /\ rw_cells psegsUS m (s + 16) [C4 (Z_to_bv 64 0)] /\ rw_cells psegsUS m (s + 20) [C4 (Z_to_bv 64 0)]
  /\ rw_cells psegsUS m (s + 24) [C8 (Z_to_bv 64 0)] /\ rw_cells psegsUS m (s + 32) [C4 (Z_to_bv 64 0)]
  /\ rw_cells psegsUS m (s + 36) [C4 (Z_to_bv 64 0)] /\ rw_cells psegsUS m (s + 40) [C8 (Z_to_bv 64 0)]
  /\ rw_cells psegsUS m (s + 48) [C4 (Z_to_bv 64 0)] /\ rw_cells psegsUS m (s + 56) [C8 (Z_to_bv 64 0)]
  /\ rw_cells psegsUS m (s + 64) [C4 (Z_to_bv 64 0)] /\ rw_cells psegsUS m (s + 68) [C4 (Z_to_bv 64 0)]
  /\ rw_cells psegsUS m (s + 72) [C4 (Z_to_bv 64 0)].
Proof.
  intros m s Z0.
  assert (RC : rw_cells psegsUS m s
                 [C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
                  C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
                  CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
                  CB 4 (repeat (Z_to_bv 8 0) 4)]).
  { eapply rw_cells_recast; [exact Z0| cbn; repeat (split; try reflexivity; try exact I)| vm_compute; reflexivity| reflexivity]. }
  pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) RC) as [H0 R1]. cbn [cells_size csize Nat.add] in R1.
  pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) R1) as [_ R2]. cbn [cells_size csize Nat.add] in R2.
  pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) R2) as [H8 R3]. cbn [cells_size csize Nat.add] in R3.
  pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) R3) as [H16 R4]. cbn [cells_size csize Nat.add] in R4.
  pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) R4) as [H20 R5]. cbn [cells_size csize Nat.add] in R5.
  pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) R5) as [H24 R6]. cbn [cells_size csize Nat.add] in R6.
  pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) R6) as [H32 R7]. cbn [cells_size csize Nat.add] in R7.
  pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) R7) as [H36 R8]. cbn [cells_size csize Nat.add] in R8.
  pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) R8) as [H40 R9]. cbn [cells_size csize Nat.add] in R9.
  pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) R9) as [H48 R10]. cbn [cells_size csize Nat.add] in R10.
  pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) R10) as [_ R11]. cbn [cells_size csize Nat.add] in R11.
  pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) R11) as [H56 R12]. cbn [cells_size csize Nat.add] in R12.
  pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) R12) as [H64 R13]. cbn [cells_size csize Nat.add] in R13.
  pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) R13) as [H68 R14]. cbn [cells_size csize Nat.add] in R14.
  pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) R14) as [H72 _].
  split; [exact H0|].
  split; [eapply rw_cells_addr18U; [| exact H8]; cbn; lia|].
  split; [eapply rw_cells_addr18U; [| exact H16]; cbn; lia|].
  split; [eapply rw_cells_addr18U; [| exact H20]; cbn; lia|].
  split; [eapply rw_cells_addr18U; [| exact H24]; cbn; lia|].
  split; [eapply rw_cells_addr18U; [| exact H32]; cbn; lia|].
  split; [eapply rw_cells_addr18U; [| exact H36]; cbn; lia|].
  split; [eapply rw_cells_addr18U; [| exact H40]; cbn; lia|].
  split; [eapply rw_cells_addr18U; [| exact H48]; cbn; lia|].
  split; [eapply rw_cells_addr18U; [| exact H56]; cbn; lia|].
  split; [eapply rw_cells_addr18U; [| exact H64]; cbn; lia|].
  split; [eapply rw_cells_addr18U; [| exact H68]; cbn; lia|].
  eapply rw_cells_addr18U; [| exact H72]; cbn; lia.
Qed.

 
Lemma hdr_after18U : forall (m m' : mem) s (g : gz_header) pe pn pc,
  gzh_text g = 0 -> gzh_time g = 0 -> gzh_xflags g = 0 -> gzh_os g = 0 -> gzh_extra_len g = 0 -> gzh_hcrc g = 0 -> gzh_done g = 0 ->
  0 <= s -> s + 80 <= 2^64 ->
  rw_cells psegsUS m s [CB (Z.to_nat 80) (repeat (Z_to_bv 8 0) (Z.to_nat 80))] ->
  munch [(s + 24, s + 32); (s + 36, s + 40); (s + 40, s + 48); (s + 48, s + 52); (s + 56, s + 64); (s + 64, s + 68)] m m' ->
  wmono psegsUS m m' ->
  rw_cells psegsUS m' (s + 24) [C8 (Z_to_bv 64 pe)] -> rw_cells psegsUS m' (s + 36) [C4 (Z_to_bv 64 (gzh_extra_max g))] ->
  rw_cells psegsUS m' (s + 40) [C8 (Z_to_bv 64 pn)] -> rw_cells psegsUS m' (s + 48) [C4 (Z_to_bv 64 (gzh_name_max g))] ->
  rw_cells psegsUS m' (s + 56) [C8 (Z_to_bv 64 pc)] -> rw_cells psegsUS m' (s + 64) [C4 (Z_to_bv 64 (gzh_comm_max g))] ->
  hdr_cellsO m' s g pe pn pc.
Proof.
  intros m m' s g pe pn pc E1 E2 E3 E4 E5 E6 E7 S0 S1 Z0 MU WM C24 C36 C40 C48 C56 C64.
  destruct (hz_cells18U m s Z0) as (H0 & H8 & H16 & H20 & _ & H32 & _ & _ & _ & _ & _ & H68 & H72).
  assert (T : forall A cs, rw_cells psegsUS m A cs ->
                disjoint_from [(s + 24, s + 32); (s + 36, s + 40); (s + 40, s + 48); (s + 48, s + 52); (s + 56, s + 64); (s + 64, s + 68)]
                  A (Z.of_nat (cells_size cs)) -> rw_cells psegsUS m' A cs).
  { intros A cs H D. eapply rw_cells_transport; [exact H| exact MU| exact WM| exact D]. }
  unfold hdr_cellsO. rewrite E1, E2, E3, E4, E5, E6, E7.
  replace (s + AddrUS.o_gz_header__text) with s by (cbn; lia).
  split; [apply T; [exact H0| cbn; lia]|].
  split; [eapply rw_cells_addr18U; [| apply T; [exact H8| cbn; lia]]; cbn; lia|].
  split; [eapply rw_cells_addr18U; [| apply T; [exact H16| cbn; lia]]; cbn; lia|].
  split; [eapply rw_cells_addr18U; [| apply T; [exact H20| cbn; lia]]; cbn; lia|].
  split; [eapply rw_cells_addr18U; [| exact C24]; cbn; lia|].
  split; [eapply rw_cells_addr18U; [| apply T; [exact H32| cbn; lia]]; cbn; lia|].
  split; [eapply rw_cells_addr18U; [| exact C36]; cbn; lia|].
  split; [eapply rw_cells_addr18U; [| exact C40]; cbn; lia|].
  split; [eapply rw_cells_addr18U; [| exact C48]; cbn; lia|].
  split; [eapply rw_cells_addr18U; [| exact C56]; cbn; lia|].
  split; [eapply rw_cells_addr18U; [| exact C64]; cbn; lia|].
  split; [eapply rw_cells_addr18U; [| apply T; [exact H68| cbn; lia]]; cbn; lia|].
  eapply rw_cells_addr18U; [| apply T; [exact H72| cbn; lia]]; cbn; lia.
Qed.

 
 
 
Lemma zeros_repeatN18U : forall n, 0 <= n ->
  length (repeatN (Z.to_N n) 0) = Z.to_nat n /\ map (fun v => Z_to_bv 8 v) (repeatN (Z.to_N n) 0) = repeat (Z_to_bv 8 0) (Z.to_nat n).
Proof. intros n Hn. rewrite repeatN_repeat, Z_N_nat. split; [apply repeat_length| apply map_repeat]. Qed.
Lemma bytes_repeatN18U : forall k, Forall (fun v => 0 <= v < 256) (repeatN k 0).
Proof. intros k. rewrite repeatN_repeat. apply Forall_forall. intros x Hx. apply repeat_spec in Hx. lia. Qed.

 
Lemma max_eq18U : forall (ok : bool) (p e : Z), (ok = true -> 0 < p) -> (ok = false -> p = 0) -> 0 <= e ->
  (if p =? 0 then 0 else e) = (if ok then Z.of_N (Z.to_N e) else 0).
Proof.
  intros ok p e T F0 E0. destruct ok.
  - pose proof (T eq_refl) as P. replace (p =? 0) with false by (symmetry; apply Z.eqb_neq; lia). rewrite Z2N.id by exact E0. reflexivity.
  - rewrite (F0 eq_refl). reflexivity.
Qed.

Lemma max_ok18U : forall (ok : bool) (e : Z), 0 <= e -> (ok = true -> e <> 0) ->
  infhdr_max_ok (if ok then Some (repeatN (Z.to_N e) 0) else None) (if ok then Z.of_N (Z.to_N e) else 0).
Proof.
  intros ok e E0 NZ. destruct ok; cbn [infhdr_max_ok]; [| reflexivity].
  pose proof (NZ eq_refl) as N. destruct (zeros_repeatN18U e E0) as [LL _]. rewrite LL, Z2N.id, Z2Nat.id by exact E0. split; [reflexivity| lia].
Qed.

Lemma hbuf_ok18U : forall (m : mem) (pre : list block) (ok : bool) (b : block) (e p : Z), 0 <= e <= 256 ->
  (ok = true -> In b pre /\ p = blk_addr b + 16 /\ blk_size b = 16 + e
                /\ rw_cells psegsUS m p [CB (Z.to_nat e) (repeat (Z_to_bv 8 0) (Z.to_nat e))]) ->
  (ok = false -> p = 0) ->
  hbufO m pre (if ok then Some (repeatN (Z.to_N e) 0) else None) b p.
Proof.
  intros m pre ok b e p E0 T F0. destruct ok; cbn [hbufO]; [| exact (F0 eq_refl)].
  destruct (T eq_refl) as (IN & EP & BS & Z0). destruct (zeros_repeatN18U e ltac:(lia)) as [LL ML].
  rewrite LL, ML. split; [exact IN|]. split; [exact EP|]. split; [rewrite BS, Z2Nat.id by lia; lia|].
  split; [exact Z0|]. split; [apply bytes_repeatN18U| rewrite Z2Nat.id by lia; lia].
Qed.

 
 
 
Definition hdr_line18U (wb em nm cm rc : Z) : list Z :=
  s"inf_header wb=" ++ sdecZ wb ++ s" emax=" ++ udecZ em ++ s" nmax=" ++ udecZ nm ++ s" cmax=" ++ udecZ cm ++ s" rc=" ++ sdecZ rc ++ nl.
Lemma zline_inf_header18U : forall wb em nm cm rc, -2^31 <= wb < 2^31 -> 0 <= em < 2^32 -> 0 <= nm < 2^32 -> 0 <= cm < 2^32 ->
  -2^31 <= rc < 2^31 ->
  renders ZF_inf_header_wb [PA_i wb; PA_u em; PA_u nm; PA_u cm; PA_i rc]
    (s"inf_header wb=" ++ sdecZ wb ++ s" emax=" ++ udecZ em ++ s" nmax=" ++ udecZ nm ++ s" cmax=" ++ udecZ cm ++ s" rc=" ++ sdecZ rc ++ [10]).
Proof. intros. pp_zline. Qed.
Lemma hdr_line18U_len : forall wb em nm cm rc, 1 <= zlength (hdr_line18U wb em nm cm rc) <= 239.
Proof.
  intros wb em nm cm rc. unfold hdr_line18U, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length wb) as L1. pose proof (PA_model.udecZ_length em) as L2. pose proof (PA_model.udecZ_length nm) as L3.
  pose proof (PA_model.udecZ_length cm) as L4. pose proof (PA_model.sdecZ_length rc) as L5. cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5.
  generalize dependent (sdecZ wb). generalize dependent (udecZ em). generalize dependent (udecZ nm). generalize dependent (udecZ cm).
  generalize dependent (sdecZ rc). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma hdr_line18U_bytes : forall wb em nm cm rc, Forall (fun ch => 0 <= ch < 256) (hdr_line18U wb em nm cm rc).
Proof.
  intros wb em nm cm rc. unfold hdr_line18U, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

 
Lemma wb_eq18U : forall hnv, hnv mod 256 + -64 = WB_OF hnv.
Proof. intros hnv. unfold WB_OF, WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. lia. Qed.
Lemma wb_range18U : forall hnv, -2^31 <= WB_OF hnv < 2^31.
Proof. intros hnv. rewrite <- wb_eq18U. pose proof (Z.mod_pos_bound hnv 256 ltac:(lia)). lia. Qed.

 
 
 
 
Lemma disj_sub18U : forall W A n A' n', disjoint_from W A n -> A <= A' -> A' + n' <= A + n -> disjoint_from W A' n'.
Proof.
  induction W as [|[l h] W IH]; intros A n A' n' D H1 H2; cbn in *; [exact I|].
  destruct D as [D1 D2]. split; [lia| eapply IH; eassumption].
Qed.

 
Lemma sys_cells_keep18U : forall m m' W (z : SysState.sysS),
  TrampSysStmtSU.sys_cells m z -> munch W m m' -> wmono psegsUS m m' ->
  disjoint_from W (AddrUS.d_fabsent - 1054208) (AddrUS.d_fabsent + 1624 - (AddrUS.d_fabsent - 1054208)) -> TrampSysStmtSU.sys_cells m' z.
Proof.
  intros m m' W z SC MU WM D.
  unfold TrampSysStmtSU.sys_cells, TrampSysStmt.sys_cells in *.
  destruct SC as (S1 & S2 & S3 & S4 & (junk & S5) & WF).
  pose proof WF as (_ & _ & LF & _ & _ & LL & LP & LC & _).
  assert (C4L : forall l, cells_size (map (fun v => C4 (Z_to_bv 64 v)) l) = (4 * length l)%nat).
  { induction l as [|x l IH]; cbn; [reflexivity| rewrite IH; lia]. }
  assert (CDL : forall l, cells_size (concat (map TrampSysStmt.desc_cells l)) = (24 * length l)%nat).
  { induction l as [|x l IH]; cbn; [reflexivity|]. rewrite IH. lia. }
  unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.FBYTES, TrampSysStmt.SINK in *.
  split; [| split; [| split; [| split; [| split]]]].
  - eapply rw_cells_transport; [exact S1| exact MU| exact WM| eapply disj_sub18U; [exact D| lia| cbn; lia]].
  - eapply rw_cells_transport; [exact S2| exact MU| exact WM|]. eapply disj_sub18U; [exact D| lia|].
    rewrite !cells_size_app, !C4L, CDL, LF, LL, LP, LC. unfold SysState.NFD. cbn. lia.
  - eapply rw_cells_transport; [exact S3| exact MU| exact WM|]. eapply disj_sub18U; [exact D| lia|].
    replace (Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (SysState.s_tab z)))])) with 1536 by reflexivity. lia.
  - eapply rw_cells_transport; [exact S4| exact MU| exact WM|]. eapply disj_sub18U; [exact D| lia|].
    replace (Z.of_nat (cells_size [CB 1048576 (map (Z_to_bv 8) (SysState.s_bytes z))])) with 1048576 by (vm_compute; reflexivity). lia.
  - exists junk. eapply rw_cells_transport; [exact S5| exact MU| exact WM|]. eapply disj_sub18U; [exact D| lia|].
    replace (Z.of_nat (cells_size [CB 4096 junk])) with 4096 by reflexivity. lia.
  - exact WF.
Qed.

 
Lemma sbufs_keep18U : forall m m' W,
  sbufs_cellsSU m -> munch W m m' -> wmono psegsUS m m' ->
  disjoint_from W SU_SC_IO 32769 -> disjoint_from W SU_SC_FILE 65536 -> disjoint_from W SU_SC_ASTR 40001 ->
  disjoint_from W SU_SER_WIN 32768 -> sbufs_cellsSU m'.
Proof.
  intros m m' W ((io & B1) & (fb & B2) & (sa & B3) & (sw & B4)) MU WM D1 D2 D3 D4.
  split; [| split; [| split]].
  - exists io. eapply rw_cells_transport; [exact B1| exact MU| exact WM|].
    replace (Z.of_nat (cells_size [CB 32769 io])) with 32769 by (vm_compute; reflexivity). exact D1.
  - exists fb. eapply rw_cells_transport; [exact B2| exact MU| exact WM|].
    replace (Z.of_nat (cells_size [CB 65536 fb])) with 65536 by (vm_compute; reflexivity). exact D2.
  - exists sa. eapply rw_cells_transport; [exact B3| exact MU| exact WM|].
    replace (Z.of_nat (cells_size [CB 40001 sa])) with 40001 by (vm_compute; reflexivity). exact D3.
  - exists sw. eapply rw_cells_transport; [exact B4| exact MU| exact WM|].
    replace (Z.of_nat (cells_size [CB 32768 sw])) with 32768 by (vm_compute; reflexivity). exact D4.
Qed.

 
Lemma arena_chain_hdr_keep18U : forall (m m' : mem) head ar LA,
  (forall b cs, In b LA -> 16 <= blk_size b -> Z.of_nat (cells_size cs) = 16 -> rw_cells psegsUS m (blk_addr b) cs ->
     rw_cells psegsUS m' (blk_addr b) cs) ->
  arena_chain psegsUS m head ar LA -> arena_chain psegsUS m' head ar LA.
Proof.
  intros m m' head ar. revert head. induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] K CH; cbn in CH |- *; try exact CH.
  destruct CH as (E1 & E2 & E3 & AP & TR & next & RC & CH'). subst.
  repeat (split; [first [reflexivity| assumption]|]). exists next. split.
  - apply (K (b, A, t)); [left; reflexivity| cbn; lia| reflexivity| exact RC].
  - apply IH; [| exact CH']. intros b0 cs Hb0. apply K. right. exact Hb0.
Qed.

 
Lemma ihdr_apart18U :
  AddrUS.img_lo <= AddrUS.d_ihdr /\ AddrUS.d_ihdr + 48 <= AddrUS.img_hi
  /\ PLIB_W_LO <= AddrUS.d_ihdr /\ AddrUS.d_ihdr + 48 <= PLIB_W_HI
  /\ disjoint_from [(AddrUS.d_ihdr, AddrUS.d_ihdr + 48)] (AddrUS.d_fabsent - 1054208) (AddrUS.d_fabsent + 1624 - (AddrUS.d_fabsent - 1054208))
  /\ disjoint_from [(AddrUS.d_ihdr, AddrUS.d_ihdr + 48)] SU_SC_IO 32769
  /\ disjoint_from [(AddrUS.d_ihdr, AddrUS.d_ihdr + 48)] SU_SC_FILE 65536
  /\ disjoint_from [(AddrUS.d_ihdr, AddrUS.d_ihdr + 48)] SU_SC_ASTR 40001
  /\ disjoint_from [(AddrUS.d_ihdr, AddrUS.d_ihdr + 48)] SU_SER_WIN 32768
  /\ (AddrUS.d_ihdr + 48 <= RERRNO \/ RERRNO + 4 <= AddrUS.d_ihdr)
  /\ (AddrUS.d_ihdr + 48 <= RAUXV_CELL \/ RAUXV_CELL + 8 <= AddrUS.d_ihdr)
  /\ (AddrUS.d_ihdr + 48 <= PDSL_STATICS + 8 \/ PDSL_STATICS + 40 <= AddrUS.d_ihdr).
Proof. unfold PLIB_W_LO, PLIB_W_HI, SU_SC_IO, SU_SC_FILE, SU_SC_ASTR, SU_SER_WIN, RERRNO, RAUXV_CELL, PDSL_STATICS. cbn. lia. Qed.

Section NLStores.
  Context {rc : runConstT}.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

   
  Lemma minvnl_blkstore18U : forall F (d : DS) st (m m' : mem) c (LA LBL : list block) errv (hb : block) l h,
    suactx_ok F -> MemInvSUcNL hp F d st m c LA LBL errv -> In hb LA -> blk_size hb <= 4096 ->
    blk_addr hb + 16 <= l -> h <= blk_addr hb + blk_size hb -> l <= h ->
    munch [(l, h)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
    MemInvSUcNL hp F d st m' c LA LBL errv.
  Proof using.
    intros F d st m m' c LA LBL errv hb l h AOK NL HB HBS L1 H1 LH MU WM MI'.
    destruct NL as (V & REL & WF & CH & SCR & HP & C6B & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX
                    & G23).
    lazymatch type of G23 with _ /\ _ => destruct G23 as [G23 ASTRm] | _ => idtac end.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in *. pose proof PA_fr_lib.SU_V_OFF_val as EVO.
    set (L := ac_lb F ++ LA ++ LBL) in HP.
    assert (HBL : In hb L) by (unfold L; apply in_or_app; right; apply in_or_app; left; exact HB).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HBL) as (R1 & R2 & R3 & R4 & R5).
    assert (IMG : h <= AddrUS.img_lo \/ AddrUS.img_hi <= l) by lia.
    assert (APART : forall b0, In b0 L -> b0 <> hb -> forall a, blk_addr b0 <= a < blk_addr b0 + blk_size b0 -> a < l \/ h <= a).
    { intros b0 Hb0 NE a Ha. destruct (SU_A08_lib.blk_apart8U st L m b0 hb HP Hb0 HBL NE); lia. }
    assert (LBHB : forall b0, In b0 (ac_lb F) -> b0 <> hb).
    { intros b0 Hb0 E. subst b0. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. unfold L in ND.
      exact (PA_minv.nodup_map_split _ _ _ hb hb ND Hb0 ltac:(apply in_or_app; left; exact HB) eq_refl). }
    assert (DUP : forall A n, ac_lo F <= A -> disjoint_from [(l, h)] A n) by (intros A n HA; cbn; split; [lia| exact I]).
    unfold MemInvSUcNL.
    split; [eapply rw_cells_transport; [exact V| exact MU| exact WM| apply DUP; lia]|].
    split; [exact REL|]. split; [exact WF|].
    split. { eapply SU_A08_lib.arena_chain_store8U; [exact CH| exact MU| exact WM|]. intros b0 Hb0.
             assert (Hb0L : In b0 L) by (unfold L; apply in_or_app; right; apply in_or_app; left; exact Hb0).
             destruct (PA_minv.bptr_eq_dec (blk_id b0) (blk_id hb)) as [EI|NI].
             - assert (E : b0 = hb) by (eapply PA_minv.nodup_map_inj; [exact (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP)| exact Hb0L| exact HBL| exact EI]).
               subst b0. right. lia.
             - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb0L) as (Q1 & _ & Q3 & _ & _).
               destruct (SU_A08_lib.blk_apart8U st L m b0 hb HP Hb0L HBL ltac:(intros E; apply NI; rewrite E; reflexivity)) as [X|X];
                 [right; lia| left; lia]. }
    split. { destruct SCR as (F1 & F2 & F3 & F4 & LAs & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & EQ & S8 & J1 & J2 & J3).
             split; [exact F1|]. split; [exact F2|]. split; [exact F3|]. split; [exact F4|].
             exists LAs, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact EQ|].
             assert (INs : forall bs, In bs [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> In bs L).
             { intros bs Hbs. unfold L. apply in_or_app. right. apply in_or_app. left. rewrite EQ. apply in_or_app. right. exact Hbs. }
             split. { eapply rw_cells_transport; [exact S8| exact MU| exact WM|]. cbn. split; [| exact I].
                      unfold PDSL_STATICS in *. lia. }
             split. { eapply rw_cells_transport; [exact J1| exact MU| exact WM|].
                      assert (SZ : Z.of_nat (cells_size [CB 8192%nat j1]) = 8192) by reflexivity.
                      cbn [disjoint_from]. rewrite SZ. split; [| exact I].
                      assert (D1 : (p1, A1, 8208) <> hb) by (intros E; rewrite <- E in HBS; cbn in HBS; lia).
                      pose proof (SU_A08_lib.blk_apart8U st L m (p1, A1, 8208) hb HP (INs (p1, A1, 8208) ltac:(cbn; tauto)) HBL D1) as X1.
                      cbn in X1. clear - X1 L1 LH H1. lia. }
             split. { eapply rw_cells_transport; [exact J2| exact MU| exact WM|].
                      assert (SZ : Z.of_nat (cells_size [CB 16384%nat j2]) = 16384) by reflexivity.
                      cbn [disjoint_from]. rewrite SZ. split; [| exact I].
                      assert (D2 : (p2, A2, 16400) <> hb) by (intros E; rewrite <- E in HBS; cbn in HBS; lia).
                      pose proof (SU_A08_lib.blk_apart8U st L m (p2, A2, 16400) hb HP (INs (p2, A2, 16400) ltac:(cbn; tauto)) HBL D2) as X2.
                      cbn in X2. clear - X2 L1 LH H1. lia. }
             eapply rw_cells_transport; [exact J3| exact MU| exact WM|].
             assert (SZ : Z.of_nat (cells_size [CB 32768%nat j3]) = 32768) by reflexivity.
             cbn [disjoint_from]. rewrite SZ. split; [| exact I].
             assert (D3 : (p3, A3, 32784) <> hb) by (intros E; rewrite <- E in HBS; cbn in HBS; lia).
             pose proof (SU_A08_lib.blk_apart8U st L m (p3, A3, 32784) hb HP (INs (p3, A3, 32784) ltac:(cbn; tauto)) HBL D3) as X3.
             cbn in X3. clear - X3 L1 LH H1. lia. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             constructor; [| constructor]. right. right. exists hb. split; [exact HBL| cbn; lia]. }
    split; [exact C6B|].
    split; [exact (SU_A08_lib.aef_cells_store1 m m' l h d AEF MU WM IMG)|].
    split; [exact (SU_A08_lib.stdout_file_store1 m m' l h (ps_so st) SO MU WM IMG)|].
    split. { eapply bytes_at_transport; [exact PAY| exact MU|]. cbn. split; [| exact I].
             destruct (SU_A08_lib.blk_apart8U st L m (ac_buf F) hb HP ltac:(unfold L; apply in_or_app; left; exact INB) HBL (LBHB _ INB));
               unfold zlength in *; rewrite PA_fr_lib.to_bytes_length; lia. }
    split. { eapply bytes_at_transport; [exact CFG| exact MU|]. cbn. split; [| exact I].
             destruct (SU_A08_lib.blk_apart8U st L m (ac_buf F) hb HP ltac:(unfold L; apply in_or_app; left; exact INB) HBL (LBHB _ INB));
               unfold zlength in *; rewrite PA_fr_lib.to_bytes_length; lia. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| cbn; split; [lia| exact I]]. }
    split; [exact (SU_A08_lib.stdout_ptr_cells_store1 m m' l h UP MU WM IMG)|].
    split; [exact (SU_A08_lib.prelro_cells0_store1 m m' l h UR MU IMG)|].
    split; [exact (SU_A08_lib.sys_cells_store1 m m' l h _ SYS MU WM IMG)|].
    split; [exact (SU_A08_lib.sbufs_cellsSU_store1 m m' l h SB MU WM IMG)|].
    split; [exact MI'|].
    split; [eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; split; [lia| exact I]]|].
    split. { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. constructor; [| constructor]. cbn. unfold RAUXV_CELL. lia. }
    lazymatch goal with |- _ /\ _ => split; [exact G23|] | |- _ => exact G23 end.
    all: destruct ASTRm as (saK & CK & AOKK).
    all: exists saK; split; [| exact AOKK].
    all: eapply rw_cells_transport; [exact CK| exact MU| exact WM|].
    all: replace (Z.of_nat (cells_size [Cells.CB 40001%nat saK])) with 40001 by (vm_compute; reflexivity).
    all: assert (ASI : AddrUS.img_lo <= SU_SC_ASTR /\ SU_SC_ASTR + 40001 <= AddrUS.img_hi) by (clear; unfold SU_SC_ASTR; cbn; lia).
    all: cbn [disjoint_from]; split; [| exact I]; clear - IMG ASI; lia.
  Qed.

   
  Lemma minvnl_recstore18U : forall F (d : DS) st (m m' : mem) c (LA LBL : list block) errv hid,
    suactx_ok F -> MemInvSUcNL hp F d st m c LA LBL errv ->
    munch [(AddrUS.d_ihdr, AddrUS.d_ihdr + 48)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
    MemInvSUcNL hp F (sd_t d (zt_set_ihdr (d_t d) hid)) st m' c LA LBL errv.
  Proof using.
    intros F d st m m' c LA LBL errv hid AOK NL MU WM MI'.
    destruct NL as (V & REL & WF & CH & SCR & HP & C6B & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX
                    & G23).
    lazymatch type of G23 with _ /\ _ => destruct G23 as [G23 ASTRm] | _ => idtac end.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in *. pose proof PA_fr_lib.SU_V_OFF_val as EVO.
    pose proof ihdr_apart18U as (RI1 & RI2 & RW1 & RW2 & DSYS & DIO & DFI & DAS & DSW & DERR & DAUX & DST).
    assert (T : forall A0 cs, rw_cells psegsUS m A0 cs -> A0 + Z.of_nat (cells_size cs) <= AddrUS.d_ihdr \/ AddrUS.d_ihdr + 48 <= A0 ->
                rw_cells psegsUS m' A0 cs).
    { intros A0 cs H D. eapply rw_cells_transport; [exact H| exact MU| exact WM|]. cbn [disjoint_from]. split; [exact D| exact I]. }
    assert (TB : forall b A0 cs, In b (ac_lb F ++ LA ++ LBL) -> blk_addr b <= A0 ->
                   A0 + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b -> rw_cells psegsUS m A0 cs -> rw_cells psegsUS m' A0 cs).
    { intros b A0 cs Hb B1 B2 H.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (Q1 & Q2 & Q3 & Q4 & Q5).
      apply T; [exact H| clear - B1 B2 Q5 RI1 RI2; lia]. }
    assert (IA : forall A n, AddrUS.img_lo <= A -> A + n <= AddrUS.img_hi ->
                 (A + n <= AddrUS.d_ihdr \/ AddrUS.d_ihdr + 48 <= A) -> disjoint_from [(AddrUS.d_ihdr, AddrUS.d_ihdr + 48)] A n).
    { intros A n _ _ D. cbn. split; [lia| exact I]. }
    unfold MemInvSUcNL.
    split. { unfold VAT in *. apply T; [exact V| right; unfold SU_V_OFF; clear - ALO ALS AL RI1 RI2; lia]. }
    split; [exact REL|]. split; [destruct WF; constructor; cbn; assumption|].
    split. { eapply arena_chain_hdr_keep18U; [| exact CH]. intros b0 cs Hb0 B16 SZ H.
             assert (Hb0L : In b0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb0).
             apply (TB b0); [exact Hb0L| clear; lia| rewrite SZ; clear - B16; lia| exact H]. }
    split. { destruct SCR as (Q1 & Q2 & Q3 & Q4 & LA0' & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA' & SCC & J1 & J2 & J3).
             assert (IN1 : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL))
               by (apply in_or_app; right; apply in_or_app; left; rewrite ELA'; apply in_or_app; right; cbn; tauto).
             assert (IN2 : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL))
               by (apply in_or_app; right; apply in_or_app; left; rewrite ELA'; apply in_or_app; right; cbn; tauto).
             assert (IN3 : In (p3, A3, 32784) (ac_lb F ++ LA ++ LBL))
               by (apply in_or_app; right; apply in_or_app; left; rewrite ELA'; apply in_or_app; right; cbn; tauto).
             split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
             exists LA0', p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA'|].
             split; [apply T; [exact SCC| cbn [cells_size csize Nat.add]; clear - DST; lia]|].
             split; [apply (TB _ _ _ IN1); [cbn [blk_addr fst snd]; clear; lia
                                              | change (Z.of_nat (cells_size [CB 8192 j1])) with 8192; cbn [blk_addr blk_size fst snd]; clear; lia| exact J1]|].
             split; [apply (TB _ _ _ IN2); [cbn [blk_addr fst snd]; clear; lia
                                              | change (Z.of_nat (cells_size [CB 16384 j2])) with 16384; cbn [blk_addr blk_size fst snd]; clear; lia| exact J2]|].
             apply (TB _ _ _ IN3); [cbn [blk_addr fst snd]; clear; lia
                                   | change (Z.of_nat (cells_size [CB 32768 j3])) with 32768; cbn [blk_addr blk_size fst snd]; clear; lia| exact J3]. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             constructor; [right; left; cbn [fst snd]; clear; unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP; cbn; lia| constructor]. }
    split; [exact C6B|].
    split. { destruct AEF as (AEa & AEb & AEc & rest & LRr & AEd). unfold aef_cells.
             split; [apply T; [exact AEa| clear; unfold PAEF_BLOCK; cbn; lia]|].
             split; [apply T; [exact AEb| clear; unfold PAEF_BLOCK; cbn; lia]|].
             split; [apply T; [exact AEc| clear; unfold PAEF_BLOCK; cbn; lia]|].
             exists rest. split; [exact LRr|]. apply T; [exact AEd|]. PA_fr_lib.dvcbn.
             change (Z.of_nat (cells_size [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])) with 4096.
             clear; unfold PAEF_EXT; cbn; lia. }
    split. { destruct SO as (flags & mode & tail & bufbytes & SF1 & SF2 & SF3 & SF4 & SF5 & SF6).
             exists flags, mode, tail, bufbytes. split; [apply T; [exact SF1| clear; unfold file_cells; cbn; lia]|].
             split; [exact SF2|]. split; [apply T; [exact SF3| clear; cbn; lia]| auto]. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (QI1 & QI2 & QI3 & QI4 & QI5).
    split. { eapply bytes_at_transport; [exact PAY| exact MU|]. rewrite PA_fr_lib.to_bytes_length. PA_fr_lib.dvcbn. cbn [disjoint_from].
             split; [| exact I]. unfold zlength in *. clear - IB1 IB2 IB3 QI1 QI3 QI4 QI5 RI1 RI2. lia. }
    split. { eapply bytes_at_transport; [exact CFG| exact MU|]. rewrite PA_fr_lib.to_bytes_length. PA_fr_lib.dvcbn. cbn [disjoint_from].
             split; [| exact I]. unfold zlength in *. clear - IB1 IB2 IB3 QI1 QI3 QI4 QI5 RI1 RI2. lia. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [apply T; [exact ERR| cbn [cells_size csize Nat.add]; clear - DERR; lia]|].
    split. { destruct UP as [UPa UPb]. split; [apply T; [exact UPa| clear; unfold PGOT_STDOUT; cbn; lia]|].
             apply T; [exact UPb| clear; unfold PSTDOUT_CONST; cbn; lia]. }
    split. { intros a Ha. pose proof (UR a Ha) as U. unfold wz in *. rewrite (MU (Z_to_bv 64 a)); [exact U|].
             assert (Ha' : AddrUS.img_lo <= a < AddrUS.img_hi /\ (a < AddrUS.d_ihdr \/ AddrUS.d_ihdr + 48 <= a))
               by (clear - Ha; unfold PRELRO_LO, PRELRO_HI in Ha; cbn in Ha |- *; lia).
             rewrite (unsigned_lit a) by (clear - Ha' AL; cbn in Ha'; lia). cbn [outside]. split; [| exact I].
             clear - Ha'. lia. }
    split. { cbn [DslZlibS.zt_sys]. eapply sys_cells_keep18U; [exact SYS| exact MU| exact WM| exact DSYS]. }
    split. { eapply sbufs_keep18U; [exact SB| exact MU| exact WM| exact DIO| exact DFI| exact DAS| exact DSW]. }
    split; [exact MI'|].
    split. { eapply stk_transport_disjoint; [exact ST| exact MU| exact WM|]. cbn [disjoint_from]. split; [| exact I].
             clear - ALO ALS AL RI1 RI2. lia. }
    split. { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
             constructor; [cbn [fst snd]; split; [clear - ALO ALS AAB AL RI1 RI2; lia| clear - DAUX; unfold RAUXV_CELL in *; lia]| constructor]. }
    lazymatch goal with |- _ /\ _ => split; [exact G23|] | |- _ => exact G23 end.
    all: destruct ASTRm as (saK & CK & AOKK).
    all: exists saK; split; [| exact AOKK].
    all: apply T; [exact CK|].
    all: replace (Z.of_nat (cells_size [Cells.CB 40001%nat saK])) with 40001 by (vm_compute; reflexivity).
    all: clear - DAS; cbn [disjoint_from] in DAS; lia.
  Qed.

   
  Lemma presSU_blk18U : forall F st (L : list block) (b : block) (m m' : mem) (W : Z -> Prop) (q n : Z),
    suactx_ok F -> RHEAP st (ac_lb F ++ L) m -> In b L -> blk_addr b <= q -> q + n <= blk_addr b + blk_size b ->
    munch [(q, q + n)] m m' -> wmono psegsUS m m' -> presSU F W m m'.
  Proof using.
    intros F st L b m m' W q n AOK HP Hb B1 B2 MU WM a Ha HC.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold ARM_STACK_SU, SU_TR_FRAME, SU_DS_FRAME in *.
    assert (INbL : In b (ac_lb F ++ L)) by (apply in_or_app; right; exact Hb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INbL) as (Q1 & Q2 & Q3 & Q4 & Q5).
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia. cbn [outside]. split; [| exact I].
    unfold pclientSU, plib_wSU, GLOBALS_TOP, PRELRO_LO, SU_DS_FRAME in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - clear - H1 Q4 ALO ALS AL B1 B2. lia.
    - destruct HC as (b' & Hb' & Hr').
      assert (NI : blk_id b' <> blk_id b).
      { apply (PA_minv.nodup_map_split blk_id (ac_lb F) L b' b); [exact (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP)| exact Hb'| exact Hb]. }
      pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb') INbL NI) as DJ.
      clear - DJ Hr' B1 B2. destruct Hr' as [Hr1 Hr2]. lia.
    - clear - HC Q5 B1 B2. lia.
  Qed.

   
  Lemma presSU_rec18U : forall F st (L : list block) (m m' : mem) (W : Z -> Prop),
    suactx_ok F -> RHEAP st (ac_lb F ++ L) m -> munch [(AddrUS.d_ihdr, AddrUS.d_ihdr + 48)] m m' -> wmono psegsUS m m' ->
    presSU F W m m'.
  Proof using.
    intros F st L m m' W AOK HP MU WM a Ha HC.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold ARM_STACK_SU, SU_TR_FRAME, SU_DS_FRAME in *.
    pose proof ihdr_apart18U as (RI1 & RI2 & RW1 & RW2 & _).
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia. cbn [outside]. split; [| exact I].
    unfold pclientSU, GLOBALS_TOP, PRELRO_LO, SU_DS_FRAME in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - clear - H1 ALO ALS AL RI1 RI2. lia.
    - destruct HC as (b & Hb & Hr).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & Q5).
      clear - Hr Q1 Q4 Q5 RI1 RI2. destruct Hr as [Hr1 Hr2]. lia.
    - intros X. apply NU. unfold plib_wSU. left. clear - X RW1 RW2. lia.
  Qed.

   
  Lemma minvnl_reframe18U : forall F (d d' : DS) st (m m' : mem) W (c c' : vmc) (LA LBL : list block),
    suactx_ok F -> MemInvSUcNL hp F d st m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) ->
    munch W m m' -> wmono psegsUS m m' -> PA_fr_lib.wbelow W (ac_lo F) (ac_sp F + SU_V_OFF + 648) -> mem_inv psegsUS m' ->
    stk psegsUS m' (ac_lo F) (ac_sp F) ->
    VAT psegsUS m' (ac_sp F + SU_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c ->
    mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d -> d_steps d' = d_steps d ->
    MemInvSUcNL hp F d' st m' c' LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d'))).
  Proof using.
    intros F d d' st m m' W c c' LA LBL AOK NL MU WM WB MI' ST' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN EST.
    destruct NL as (V & REL & WF & CH & SCR & HP & C6B & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX
                    & G23).
    pose (R := fun (_ : mem) (_ : DS) (_ : list Z) (LA0 LBL0 : list block) => LA0 = LA /\ LBL0 = LBL).
    assert (MC : MemInvSUc R hp F d' st m' c').
    { eapply (PA_fr_lib.minvc_reframe R hp (fun _ _ _ _ _ _ H _ _ => H) (fun _ _ _ _ _ _ H _ _ _ _ => H)
                F d d' st m m' W c c' LA LBL);
        try first [ exact V | exact REL | exact WF | exact CH | exact SCR | exact HP | exact C6B | exact AEF | exact SO | exact PAY
                  | exact CFG | exact IB1 | exact IB2 | exact IB3 | exact ERR | exact UP | exact UR | exact SYS | exact SB | exact AUX | exact G23
                  | exact AOK | exact MU | exact WM | exact WB | exact MI' | exact ST' | exact V' | exact REL' | exact WF'
                  | exact EAR | exact EHV | exact EA | exact EH | exact ET | exact EB | exact EP | exact EC | exact ES | exact EN | exact EST
                  | (split; reflexivity) ].
      all: try (eapply PA_fr_lib.arena_chain_blocks_of; exact CH).
      all: unfold zlength in *; clear - IB1 IB2 IB3; lia. }
    destruct MC as (LA' & LBL' & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & CB2 & (E1 & E2) & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32
                    & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & G232).
    subst LA' LBL'.
    exact (conj V2 (conj REL2 (conj WF2 (conj CH2 (conj SCR2 (conj HP2 (conj CB2 (conj AEF2 (conj SO2 (conj PAY2 (conj CFG2
          (conj IB12 (conj IB22 (conj IB32 (conj ERR2 (conj UP2 (conj UR2 (conj SYS2 (conj SB2 (conj MEMI2 (conj ST2 (conj AUX2 G232)))))))))))))))))))))).
  Qed.
End NLStores.

Section NLFacts.
  Context {rc : runConstT}.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  Lemma nl_mem_inv18U : forall F (d : DS) st (m : mem) c LA LBL errv, MemInvSUcNL hp F d st m c LA LBL errv -> mem_inv psegsUS m.
  Proof using. intros F d st m c LA LBL errv NL. destruct NL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _). exact MI. Qed.
  Lemma nl_heap18U : forall F (d : DS) st (m : mem) c LA LBL errv, MemInvSUcNL hp F d st m c LA LBL errv -> RHEAP st (ac_lb F ++ LA ++ LBL) m.
  Proof using. intros F d st m c LA LBL errv NL. destruct NL as (_ & _ & _ & _ & _ & HP & _). exact HP. Qed.
  Lemma nl_chain18U : forall F (d : DS) st (m : mem) c LA LBL errv, MemInvSUcNL hp F d st m c LA LBL errv ->
    arena_chain psegsUS m (mv_arena c) (d_arena d) LA.
  Proof using. intros F d st m c LA LBL errv NL. destruct NL as (_ & _ & _ & CH & _). exact CH. Qed.

   
  Lemma rpres_facts18U : forall F st (m m' : mem) (LA LBL : list block) sp,
    suactx_ok F -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> sp <= ac_sp F - SU_DS_FRAME -> ac_lo F <= sp ->
    USpPres.rpres (ac_lb F ++ LA ++ LBL) sp (vwin_al (ac_sp F + SU_V_OFF)) m m' ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a))
    /\ (forall A0 cs, rw_cells psegsUS m A0 cs ->
          (exists b, In b LA /\ blk_addr b <= A0 /\ A0 + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b) -> rw_cells psegsUS m' A0 cs).
  Proof using.
    intros F st m m' LA LBL sp AOK HP SPU SPL RP.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold ARM_STACK_SU, SU_TR_FRAME, SU_DS_FRAME in *.
    assert (PW : AddrUS.seg2_lo <= PLIB_W_LO /\ PLIB_W_HI <= AddrUS.img_hi /\ PLIB_W_HI <= RLIBC /\ PLIB_W_HI <= RERRNO
                 /\ PLIB_W_HI <= RSSP_GUARD /\ RGOT_SSP + 8 <= PLIB_W_LO /\ RLIBC <= RCTX + 928 /\ 0 <= PLIB_W_LO)
      by (clear; unfold PLIB_W_LO, PLIB_W_HI, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia).
    assert (IMGT : AddrUS.img_hi <= ATOP) by (clear - AL; cbn; lia).
    split.
    - intros a Ha.
      assert (R : (0 <= a < ATOP /\ in_block (ac_lb F ++ LA ++ LBL) a) \/ (PLIB_W_LO <= a < PLIB_W_HI)).
      { destruct Ha as [Ha|[Ha|Ha]]; [left| left| right; exact Ha].
        - destruct Ha as (b & Hb & Hr).
          assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (R1 & _ & _ & R4 & _).
          split; [lia| exists b; split; [exact HbL| exact Hr]].
        - destruct Ha as (b & Hb & Hr). apply PA_fr_lib.In_lib_arena in Hb.
          assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (R1 & _ & _ & R4 & _).
          split; [lia| exists b; split; [exact HbL| exact Hr]]. }
      assert (Ra : 0 <= a < 2^64) by (clear - R PW IMGT AL AH; destruct R as [[R _]|R]; lia).
      assert (CL : rclient_addr (ac_lb F ++ LA ++ LBL) sp a).
      { destruct R as [[_ R]|R]; [right; right; exact R|]. right; left. split; [clear - R PW IMGT AL; lia|].
        unfold ralloc_static. clear - R PW. lia. }
      assert (NX : ~ vwin_al (ac_sp F + SU_V_OFF) a).
      { unfold vwin_al, SU_V_OFF. clear - R PW IMGT AL ALO ALS. destruct R as [[R _]|R]; lia. }
      exact (proj1 (RP a Ra CL NX)).
    - intros A0 cs H (b & Hb & B1 & B2).
      assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (R1 & _ & _ & R4 & _).
      eapply USpPres.rpres_rw_cells; [exact RP| exact H| right; right; exists b; split; [exact HbL| split; assumption]|].
      intros a Ha X. unfold vwin_al, SU_V_OFF in X. clear - Ha X B1 B2 R4 AL ALO ALS. lia.
  Qed.
End NLFacts.
