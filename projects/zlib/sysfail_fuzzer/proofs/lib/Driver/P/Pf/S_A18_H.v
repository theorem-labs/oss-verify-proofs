(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP TrampSysStmtS TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep VmCells DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_u16_u64 PA_fr_lib PA_model PSpPres P_aflag PA_minv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A18_W1 S_A18_W2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import dsl_zalloc_spec_r2 zinl_mallocO_r2 zinl_grantO_r2 LibRepPin_r2 HdNew_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import infhdr_siteOS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
 
 
Lemma implMD_run_bind18 : forall {A B} (f : MD PState bptr DslZlibS.zt DslZlibS.zobj A) (g : DS -> A * DS)
    (k : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
  (forall st0, f d st0 = mret (g d) st0) ->
  implM psegsS (k (fst (g d)) (snd (g d))) st Q ms -> implM psegsS (bindD f k d) st Q ms.
Proof.
  intros A B f g k d st Q ms RUN H.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = g d /\ s' = st /\ ms' = ms).
  - unfold implM. rewrite RUN. apply impl_ret_ok. apply evt_done. auto.
  - intros a d' s' ms' (E & -> & ->). destruct (g d) as [a0 d0]. inversion E; subst. exact H.
Qed.

Lemma implMD_ret_bind18 : forall {A B} (a : A) (k : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
  implM psegsS (k a d) st Q ms -> implM psegsS (bindD (ret a) k d) st Q ms.
Proof.
  intros A B a k d st Q ms H0.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = (a, d) /\ s' = st /\ ms' = ms).
  - apply implMD_ret. apply evt_done. auto.
  - intros a' d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
Qed.

 
Lemma implMD_hd_new18 : forall {B} (h : gz_header) (k : Z -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
  implM psegsS (k (zt_next_hid (d_t d)) (sd_t d (snd (zt_new_head (d_t d) h)))) st Q ms ->
  implM psegsS (bindD (ZArmsGen.hd_new h) k d) st Q ms.
Proof.
  intros B h k d st Q ms H. unfold ZArmsGen.hd_new.
  eapply implMD_bind with (Q1 := fun r s' ms' => r = (zt_next_hid (d_t d), sd_t d (snd (zt_new_head (d_t d) h))) /\ s' = st /\ ms' = ms).
  - unfold DslPrimD.tget. apply PA_fr_lib.implMD_pure_bind. cbn [fst snd]. unfold zt_new_head. cbn beta iota zeta.
    unfold DslPrimD.tput. apply PA_fr_lib.implMD_modify_bind. apply implMD_ret. apply evt_done. split; [reflexivity| split; reflexivity].
  - intros a d' s' ms' (E & -> & ->). injection E as -> ->. exact H.
Qed.

Lemma implMD_ib_put18 : forall {B} (id : Z) (b : ibufs) (k : unit -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
  implM psegsS (k tt (sd_t d (zt_set_ibufs (d_t d) (ib_update (zt_ibufs (d_t d)) id b)))) st Q ms ->
  implM psegsS (bindD (ZArmsGen.ib_put id b) k d) st Q ms.
Proof.
  intros B id b k d st Q ms H. unfold ZArmsGen.ib_put.
  eapply implMD_bind with (Q1 := fun r s' ms' => r = (tt, sd_t d (zt_set_ibufs (d_t d) (ib_update (zt_ibufs (d_t d)) id b))) /\ s' = st /\ ms' = ms).
  - unfold DslPrimD.tget. apply PA_fr_lib.implMD_pure_bind. cbn [fst snd]. unfold DslPrimD.tput. apply implMD_modify. apply evt_done. auto.
  - intros [] d' s' ms' (E & -> & ->). injection E as ->. exact H.
Qed.

Lemma implMD_hd_put18 : forall {B} (id : Z) (h : gz_header) (k : unit -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
  implM psegsS (k tt (sd_t d (zt_set_heads (d_t d) (hd_update (zt_heads (d_t d)) id h)))) st Q ms ->
  implM psegsS (bindD (ZArmsGen.hd_put id h) k d) st Q ms.
Proof.
  intros B id h k d st Q ms H. unfold ZArmsGen.hd_put.
  eapply implMD_bind with (Q1 := fun r s' ms' => r = (tt, sd_t d (zt_set_heads (d_t d) (hd_update (zt_heads (d_t d)) id h))) /\ s' = st /\ ms' = ms).
  - unfold DslPrimD.tget. apply PA_fr_lib.implMD_pure_bind. cbn [fst snd]. unfold DslPrimD.tput. apply implMD_modify. apply evt_done. auto.
  - intros [] d' s' ms' (E & -> & ->). injection E as ->. exact H.
Qed.

 
 
 
Lemma sd_t_sd_t18 : forall (d : DS) a b, sd_t (sd_t d a) b = sd_t d b.
Proof. intros d a b. destruct d; reflexivity. Qed.
Lemma dinv_sd_t18 : forall (d : DS) t, dinv d -> dinv (sd_t d t).
Proof. intros d t [W L A H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn; assumption. Qed.
Lemma mf_sd_t18 : forall k (d0 d : DS) t, mf k d0 d -> mf 0 d (sd_t d t).
Proof.
  intros k d0 d t F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.
Lemma mf_infhdr_d18 : forall k (d0 d : DS) g slot z ist hn, mf k d0 d -> mf 0 d (infhdr_d d g slot z ist hn).
Proof.
  intros k d0 d g slot z ist hn F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
  unfold infhdr_d. destruct (infhdr_call d g ist) as [[ist' r] h']. cbv zeta.
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

Lemma zgrant_mf18 : forall (d : DS) p t, d_pc d <= d_fe d -> mf 0 d (zgrant d p t).
Proof.
  intros d p t LE. unfold zgrant. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.
Lemma zgrow_wf18 : forall (d : DS) p t, vm_wf d -> 0 <= t -> d_live d + t <= 4194304 -> vm_wf (zgrant d p t).
Proof. intros d p t WF T0 TL. destruct WF; constructor; unfold zgrant; PA_fr_lib.dvcbn; try assumption. lia. Qed.
Lemma zgrant_fields18 : forall (d : DS) p t,
  d_arena (zgrant d p t) = (p, t) :: d_arena d /\ d_h (zgrant d p t) = d_h d
  /\ d_t (zgrant d p t) = d_t d /\ d_blocks (zgrant d p t) = d_blocks d
  /\ d_prog (zgrant d p t) = d_prog d /\ d_cfg (zgrant d p t) = d_cfg d
  /\ d_sched32 (zgrant d p t) = d_sched32 d /\ d_alloc_n (zgrant d p t) = d_alloc_n d
  /\ d_live (zgrant d p t) = d_live d + t /\ d_pc (zgrant d p t) = d_pc d
  /\ d_fe (zgrant d p t) = d_fe d /\ d_out_bytes (zgrant d p t) = d_out_bytes d.
Proof. intros d p t. unfold zgrant. PA_fr_lib.dvcbn. repeat split; reflexivity. Qed.
Lemma zgrant_dinv18 : forall (d : DS) p t, dinv d -> 16 <= t <= 16 + 65536 -> d_live d + t <= 4194304 -> dinv (zgrant d p t).
Proof.
  intros d p t [W L A H0 HB HI] T TL. pose proof (vw_live _ W) as RL.
  constructor; unfold zgrant; PA_fr_lib.dvcbn; try assumption.
  - apply zgrow_wf18; [exact W| lia| exact TL].
  - rewrite L. change (arena_total ((p, t) :: d_arena d)) with (snd (p, t) + arena_total (d_arena d)). cbn [snd]. lia.
  - constructor; [cbn; lia| exact A].
Qed.

 
Lemma upd_pr_upd18 : forall (d : DS) p1 r1 p2 r2, PA_model.upd_pr (PA_model.upd_pr d p1 r1) p2 r2 = PA_model.upd_pr d p2 r2.
Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_pc18 : forall (d : DS) p r, d_pc (PA_model.upd_pr d p r) = p.   Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_rng18 : forall (d : DS) p r, d_rng (PA_model.upd_pr d p r) = r. Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_fe18 : forall (d : DS) p r, d_fe (PA_model.upd_pr d p r) = d_fe d. Proof. intros; destruct d; reflexivity. Qed.
Lemma prstep_trans18 : forall d1 d2 d3, PA_model.prstep d1 d2 -> PA_model.prstep d2 d3 -> PA_model.prstep d1 d3.
Proof.
  intros d1 d2 d3 (p1 & r1 & -> & B1 & R1) (p2 & r2 & -> & B2 & R2). rewrite upd_pr_upd18.
  rewrite upd_pr_pc18, upd_pr_fe18 in B2. rewrite upd_pr_rng18 in R2.
  exists p2, r2. split; [reflexivity|]. split; [lia| tauto].
Qed.
Lemma set_pc2_18 : forall v a b, set_pc (set_pc v a) b = set_pc v b.
Proof. intros v a b. destruct v; reflexivity. Qed.

 
Lemma bounded_val18 : forall cap (d : DS), (cap <= 65536)%N ->
  A26D.boundedD cap d = ((Z.to_N (fst (A26D.u16D d)) mod (cap + 1))%N, snd (A26D.u16D d)).
Proof.
  intros cap d H. unfold A26D.boundedD. destruct (A26D.u16D d) as [x d1]. cbn [fst snd].
  assert (E : (DSL_BUF_MAX DslZlib.Lz <? cap)%N = false) by (apply N.ltb_ge; change (DSL_BUF_MAX DslZlib.Lz) with 65536%N; exact H).
  rewrite E. reflexivity.
Qed.

 
Lemma obyte_u8_18 : forall v P, P_u16_u64.obyte (mv_frame_end v) P (mv_pc v) = (P_aflag.u8_val v P, P_aflag.u8_pc v).
Proof. intros v P. unfold P_u16_u64.obyte, P_aflag.u8_val, P_aflag.u8_pc. destruct (mv_pc v <? mv_frame_end v); reflexivity. Qed.

 
Lemma u16_sim18 : forall (hp : option DslZlibS.zobj -> Z -> Prop) PAY CFG (d : DS) c,
  vm_rel hp PAY CFG d c -> vm_wf d ->
  fst (A26D.u16D d) = fst (P_u16_u64.u16_fun (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c))
  /\ vm_rel hp PAY CFG (snd (A26D.u16D d)) (set_pc c (snd (P_u16_u64.u16_fun (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c))))
  /\ vm_wf (snd (A26D.u16D d)) /\ PA_model.dkeep d (snd (A26D.u16D d)) /\ PA_model.prstep d (snd (A26D.u16D d)).
Proof.
  intros hp PAY CFG d c R WF.
  destruct (PA_model.u8_sim hp PAY CFG d c R WF) as (V1 & R1 & W1 & K1).
  destruct (PA_model.u8_sim hp PAY CFG (snd (A26D.u8D d)) (set_pc c (P_aflag.u8_pc c)) R1 W1) as (V2 & R2 & W2 & K2).
  pose proof (PA_model.u8D_prstep d) as S1. pose proof (PA_model.u8D_prstep (snd (A26D.u8D d))) as S2.
  pose proof K1 as (KP1 & _). rewrite KP1 in V2.
  rewrite set_pc2_18 in R2.
  unfold A26D.u16D, P_u16_u64.u16_fun. rewrite obyte_u8_18.
  change (P_u16_u64.obyte (mv_frame_end c) (to_bytes (d_prog d)) (P_aflag.u8_pc c))
    with (P_u16_u64.obyte (mv_frame_end (set_pc c (P_aflag.u8_pc c))) (to_bytes (d_prog d)) (mv_pc (set_pc c (P_aflag.u8_pc c)))).
  rewrite obyte_u8_18.
  rewrite (surjective_pairing (A26D.u8D d)). cbv beta iota.
  rewrite (surjective_pairing (A26D.u8D (snd (A26D.u8D d)))). cbv beta iota. cbn [fst snd].
  split; [rewrite V1, V2; reflexivity|].
  split; [exact R2|]. split; [exact W2|]. split.
  - eapply PA_model.dkeep_trans; [exact K1| exact K2].
  - eapply prstep_trans18; [exact S1| exact S2].
Qed.

 
 
 
Lemma rw_cells_nil18 : forall m A, 0 <= A <= 2^64 -> rw_cells psegsS m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

Lemma rw_cells_addr18 : forall m A B cs, A = B -> rw_cells psegsS m A cs -> rw_cells psegsS m B cs.
Proof. intros m A B cs -> H. exact H. Qed.

Lemma le8_bytes18h : forall l : list byte, length l = 8%nat -> le8 (Z_to_bv 64 (bytes_le_to_Z l)) = l.
Proof. intros l L. rewrite le8_Z_to_bv. rewrite <- L at 1. apply Z_to_le_bytes_to_Z. Qed.
Lemma le4_bytes18h : forall l : list byte, length l = 4%nat -> le4 (Z_to_bv 64 (bytes_le_to_Z l)) = l.
Proof. intros l L. rewrite CellBridge.le4_Z_to_bv. rewrite <- L at 1. apply Z_to_le_bytes_to_Z. Qed.

 
Lemma ihdr_seg18 : forallb (fun i : nat =>
    match wview psegsS (fun _ => None) (wa (AddrPS.d_ihdr + Z.of_nat i)), seg_rom psegsS (wa (AddrPS.d_ihdr + Z.of_nat i)) with
    | Some _, Some _ => true
    | _, _ => false
    end) (seq 0 48) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma wview_none18 : forall (m : mem) x, m x = None -> wview psegsS m x = wview psegsS (fun _ => None) x.
Proof. intros m x E. unfold wview. rewrite E. reflexivity. Qed.
Lemma mrd_none18 : forall (m : mem) x, m x = None -> mrd psegsS m x = seg_rom psegsS x.
Proof. intros m x E. unfold mrd. rewrite E. reflexivity. Qed.

Lemma ihdr_any18 : forall (m : mem) i, (i < 48)%nat ->
  wview psegsS m (wa (AddrPS.d_ihdr + Z.of_nat i)) <> None /\ exists b, mrd psegsS m (wa (AddrPS.d_ihdr + Z.of_nat i)) = Some b.
Proof.
  intros m i Hi. pose proof ihdr_seg18 as E. rewrite forallb_forall in E.
  specialize (E i ltac:(apply in_seq; lia)).
  destruct (m (wa (AddrPS.d_ihdr + Z.of_nat i))) as [b|] eqn:EM.
  - split; [unfold wview; rewrite EM; discriminate| exists b; unfold mrd; rewrite EM; reflexivity].
  - rewrite (wview_none18 m _ EM), (mrd_none18 m _ EM).
    destruct (wview psegsS (fun _ => None) (wa (AddrPS.d_ihdr + Z.of_nat i))) as [x1|]; [| discriminate E].
    destruct (seg_rom psegsS (wa (AddrPS.d_ihdr + Z.of_nat i))) as [x2|]; [| discriminate E].
    split; [discriminate| exists x2; reflexivity].
Qed.

 
Lemma ihdr_cells18 : forall m : mem, exists w40 w48 w56 w64 w72 w76 w80 w84 : word,
  rw_cells psegsS m AddrPS.d_ihdr [C8 w40; C8 w48; C8 w56; C8 w64; C4 w72; C4 w76; C4 w80; C4 w84].
Proof.
  intros m.
  pose (f := fun i : nat => match mrd psegsS m (wa (AddrPS.d_ihdr + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end).
  pose (bs := map f (seq 0 48)).
  assert (L : length bs = 48%nat) by (unfold bs; rewrite length_map, length_seq; reflexivity).
  assert (NTH : forall i, (i < 48)%nat -> mrd psegsS m (wa (AddrPS.d_ihdr + Z.of_nat i)) = nth_error bs i).
  { intros i Hi. destruct (ihdr_any18 m i Hi) as [_ [b Eb]]. unfold bs.
    rewrite nth_error_map, (nth_error_nth' (seq 0 48) 0%nat) by (rewrite length_seq; lia).
    rewrite seq_nth by lia. cbn [option_map Nat.add]. unfold f. rewrite Eb. reflexivity. }
  assert (DR : 0 <= AddrPS.d_ihdr /\ AddrPS.d_ihdr + 48 <= 2^64) by (cbn; lia).
  assert (H48 : rw_cells psegsS m AddrPS.d_ihdr [CB 48 bs]).
  { split; [split|].
    - cbn [cells_wf cell_wf]. split; [exact L| exact I].
    - cbn [cells_bytes cbytes]. rewrite app_nil_r. split; [lia|]. split; [rewrite L; cbn; lia|].
      intros i Hi. rewrite L in Hi. exact (NTH i Hi).
    - split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi.
      destruct (ihdr_any18 m (Z.to_nat i) ltac:(lia)) as [W _]. rewrite Z2Nat.id in W by lia. exact W. }
  clearbody bs. clear NTH f.
  exists (Z_to_bv 64 (bytes_le_to_Z (firstn 8 bs))), (Z_to_bv 64 (bytes_le_to_Z (firstn 8 (skipn 8 bs)))),
         (Z_to_bv 64 (bytes_le_to_Z (firstn 8 (skipn 16 bs)))), (Z_to_bv 64 (bytes_le_to_Z (firstn 8 (skipn 24 bs)))),
         (Z_to_bv 64 (bytes_le_to_Z (firstn 4 (skipn 32 bs)))), (Z_to_bv 64 (bytes_le_to_Z (firstn 4 (skipn 36 bs)))),
         (Z_to_bv 64 (bytes_le_to_Z (firstn 4 (skipn 40 bs)))), (Z_to_bv 64 (bytes_le_to_Z (firstn 4 (skipn 44 bs)))).
  eapply rw_cells_recast; [exact H48| cbn; tauto| | reflexivity].
  cbn [cells_bytes cbytes].
  rewrite !le8_bytes18h, !le4_bytes18h by (rewrite ?length_firstn, ?length_skipn, L; reflexivity).
  clear - L. do 48 (destruct bs as [|? bs]; [discriminate L|]). destruct bs; [reflexivity| discriminate L].
Qed.

 
Lemma hdrO_of_hcells18 : forall m s g pe pn pc,
  gzh_text g = 0 -> gzh_time g = 0 -> gzh_xflags g = 0 -> gzh_os g = 0 -> gzh_extra_len g = 0 -> gzh_hcrc g = 0 -> gzh_done g = 0 ->
  rw_cells psegsS m s (hcellsIH pe (gzh_extra_max g) pn (gzh_name_max g) pc (gzh_comm_max g)) ->
  hdr_cellsO m s g pe pn pc.
Proof.
  intros m s g pe pn pc E1 E2 E3 E4 E5 E6 E7 H. unfold hcellsIH in H. unfold hdr_cellsO.
  rewrite E1, E2, E3, E4, E5, E6, E7.
  pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) H) as [H0 R1]. cbn [cells_size csize Nat.add] in R1.
  pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) R1) as [H1 R2]. cbn [cells_size csize Nat.add] in R2.
  pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) R2) as [H2 R3]. cbn [cells_size csize Nat.add] in R3.
  pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) R3) as [H3 R4]. cbn [cells_size csize Nat.add] in R4.
  pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) R4) as [H4 R5]. cbn [cells_size csize Nat.add] in R5.
  pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) R5) as [H5 R6]. cbn [cells_size csize Nat.add] in R6.
  pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) R6) as [H6 R7]. cbn [cells_size csize Nat.add] in R7.
  pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) R7) as [H7 R8]. cbn [cells_size csize Nat.add] in R8.
  pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) R8) as [H8 R9]. cbn [cells_size csize Nat.add] in R9.
  pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) R9) as [H9 R10]. cbn [cells_size csize Nat.add] in R10.
  pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) R10) as [H10 R11]. cbn [cells_size csize Nat.add] in R11.
  pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) R11) as [H11 R12]. cbn [cells_size csize Nat.add] in R12.
  pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) R12) as [H12 R13]. cbn [cells_size csize Nat.add] in R13.
  pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) R13) as [H13 R14]. cbn [cells_size csize Nat.add] in R14.
  pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) R14) as [H14 R15]. cbn [cells_size csize Nat.add] in R15.
  clear H1 H10 R15.
  split; [eapply rw_cells_addr18; [| exact H0]; cbn; lia|].
  split; [eapply rw_cells_addr18; [| exact H2]; cbn; lia|].
  split; [eapply rw_cells_addr18; [| exact H3]; cbn; lia|].
  split; [eapply rw_cells_addr18; [| exact H4]; cbn; lia|].
  split; [eapply rw_cells_addr18; [| exact H5]; cbn; lia|].
  split; [eapply rw_cells_addr18; [| exact H6]; cbn; lia|].
  split; [eapply rw_cells_addr18; [| exact H7]; cbn; lia|].
  split; [eapply rw_cells_addr18; [| exact H8]; cbn; lia|].
  split; [eapply rw_cells_addr18; [| exact H9]; cbn; lia|].
  split; [eapply rw_cells_addr18; [| exact H11]; cbn; lia|].
  split; [eapply rw_cells_addr18; [| exact H12]; cbn; lia|].
  split; [eapply rw_cells_addr18; [| exact H13]; cbn; lia|].
  eapply rw_cells_addr18; [| exact H14]; cbn; lia.
Qed.

Lemma zeros_repeatN18 : forall n, 0 <= n ->
  length (repeatN (Z.to_N n) 0) = Z.to_nat n /\ map (fun v => Z_to_bv 8 v) (repeatN (Z.to_N n) 0) = repeat (Z_to_bv 8 0) (Z.to_nat n).
Proof. intros n Hn. rewrite repeatN_repeat, Z_N_nat. split; [apply repeat_length| apply map_repeat]. Qed.
Lemma bytes_repeatN18 : forall k, Forall (fun v => 0 <= v < 256) (repeatN k 0).
Proof. intros k. rewrite repeatN_repeat. apply Forall_forall. intros x Hx. apply repeat_spec in Hx. lia. Qed.

 
Lemma disj_sub18 : forall W A n A' n', disjoint_from W A n -> A <= A' -> A' + n' <= A + n -> disjoint_from W A' n'.
Proof.
  induction W as [|[l h] W IH]; intros A n A' n' D H1 H2; cbn in *; [exact I|].
  destruct D as [D1 D2]. split; [lia| eapply IH; eassumption].
Qed.

 
Lemma sys_cells_keep18 : forall m m' W (z : SysState.sysS),
  TrampSysStmtS.sys_cells m z -> munch W m m' -> wmono psegsS m m' ->
  disjoint_from W (AddrPS.d_fabsent - 1054208) (1054208 + 1624) -> TrampSysStmtS.sys_cells m' z.
Proof.
  intros m m' W z SC MU WM D.
  unfold TrampSysStmtS.sys_cells, TrampSysStmt.sys_cells in *.
  destruct SC as (S1 & S2 & S3 & S4 & (junk & S5) & WF).
  pose proof WF as (_ & _ & LF & _ & _ & LL & LP & LC & _).
  assert (C4L : forall l, cells_size (map (fun v => C4 (Z_to_bv 64 v)) l) = (4 * length l)%nat).
  { induction l as [|x l IH]; cbn; [reflexivity| rewrite IH; lia]. }
  assert (CDL : forall l, cells_size (concat (map TrampSysStmt.desc_cells l)) = (24 * length l)%nat).
  { induction l as [|x l IH]; cbn; [reflexivity|]. rewrite IH. lia. }
  unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.FBYTES, TrampSysStmt.SINK in *.
  split; [| split; [| split; [| split; [| split]]]].
  - eapply rw_cells_transport; [exact S1| exact MU| exact WM| eapply disj_sub18; [exact D| lia| cbn; lia]].
  - eapply rw_cells_transport; [exact S2| exact MU| exact WM|]. eapply disj_sub18; [exact D| lia|].
    rewrite !cells_size_app, !C4L, CDL, LF, LL, LP, LC. unfold SysState.NFD. cbn. lia.
  - eapply rw_cells_transport; [exact S3| exact MU| exact WM|]. eapply disj_sub18; [exact D| lia|].
    replace (Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (SysState.s_tab z)))])) with 1536 by reflexivity. lia.
  - eapply rw_cells_transport; [exact S4| exact MU| exact WM|]. eapply disj_sub18; [exact D| lia|].
    replace (Z.of_nat (cells_size [CB 1048576 (map (Z_to_bv 8) (SysState.s_bytes z))])) with 1048576 by (vm_compute; reflexivity). lia.
  - exists junk. eapply rw_cells_transport; [exact S5| exact MU| exact WM|]. eapply disj_sub18; [exact D| lia|].
    replace (Z.of_nat (cells_size [CB 4096 junk])) with 4096 by reflexivity. lia.
  - exact WF.
Qed.

 
Lemma sbufs_keep18 : forall m m' W,
  sbufs_cellsS m -> munch W m m' -> wmono psegsS m m' ->
  disjoint_from W S_SC_IO 32769 -> disjoint_from W S_SC_FILE 65536 -> disjoint_from W S_SC_ASTR 40001 ->
  disjoint_from W S_SER_WIN 32768 -> sbufs_cellsS m'.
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

 
 
 
Definition hdr_line18 (wb em nm cm rc : Z) : list Z :=
  s"inf_header wb=" ++ sdecZ wb ++ s" emax=" ++ udecZ em ++ s" nmax=" ++ udecZ nm ++ s" cmax=" ++ udecZ cm ++ s" rc=" ++ sdecZ rc ++ nl.
Lemma zline_inf_header18 : forall wb em nm cm rc, -2^31 <= wb < 2^31 -> 0 <= em < 2^32 -> 0 <= nm < 2^32 -> 0 <= cm < 2^32 ->
  -2^31 <= rc < 2^31 ->
  renders ZF_inf_header_wb [PA_i wb; PA_u em; PA_u nm; PA_u cm; PA_i rc]
    (s"inf_header wb=" ++ sdecZ wb ++ s" emax=" ++ udecZ em ++ s" nmax=" ++ udecZ nm ++ s" cmax=" ++ udecZ cm ++ s" rc=" ++ sdecZ rc ++ [10]).
Proof. intros. pp_zline. Qed.
Lemma hdr_line18_len : forall wb em nm cm rc, 1 <= zlength (hdr_line18 wb em nm cm rc) <= 239.
Proof.
  intros wb em nm cm rc. unfold hdr_line18, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length wb) as L1. pose proof (PA_model.udecZ_length em) as L2. pose proof (PA_model.udecZ_length nm) as L3.
  pose proof (PA_model.udecZ_length cm) as L4. pose proof (PA_model.sdecZ_length rc) as L5. cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5.
  generalize dependent (sdecZ wb). generalize dependent (udecZ em). generalize dependent (udecZ nm). generalize dependent (udecZ cm).
  generalize dependent (sdecZ rc). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma hdr_line18_bytes : forall wb em nm cm rc, Forall (fun ch => 0 <= ch < 256) (hdr_line18 wb em nm cm rc).
Proof.
  intros wb em nm cm rc. unfold hdr_line18, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Lemma mod64_mod32_18 : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma arg_i_of18 : forall i, -2^31 <= i < 2^31 -> Pf_iface.arg_static (Z_to_bv 64 i) (PA_i i).
Proof. intros i R. split; [exact R|]. rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). apply mod64_mod32_18. Qed.
Lemma arg_u_of18 : forall u, 0 <= u < 2^32 -> Pf_iface.arg_static (Z_to_bv 64 u) (PA_u u).
Proof.
  intros u R. split; [exact R|]. rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). rewrite mod64_mod32_18.
  apply Z.mod_small. lia.
Qed.

 
Lemma wb_eq18 : forall hnv, hnv mod 256 - 64 = WB_OF hnv.
Proof. intros hnv. unfold WB_OF, WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma wb_range18 : forall hnv, -2^31 <= WB_OF hnv < 2^31.
Proof. intros hnv. rewrite <- wb_eq18. pose proof (Z.mod_pos_bound hnv 256 ltac:(lia)). lia. Qed.

 
 
 
 
Lemma img_bounds18 : 65536 <= AddrPS.img_lo /\ AddrPS.img_lo <= AddrPS.seg2_lo /\ AddrPS.img_hi <= 1667072.
Proof. cbn. lia. Qed.

 
Lemma arena_chain_hdr_keep18 : forall (m m' : mem) head ar LA,
  (forall b cs, In b LA -> 16 <= blk_size b -> Z.of_nat (cells_size cs) = 16 -> rw_cells psegsS m (blk_addr b) cs ->
     rw_cells psegsS m' (blk_addr b) cs) ->
  arena_chain psegsS m head ar LA -> arena_chain psegsS m' head ar LA.
Proof.
  intros m m' head ar. revert head. induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] K CH; cbn in CH |- *; try exact CH.
  destruct CH as (E1 & E2 & E3 & AP & TR & next & RC & CH'). subst.
  repeat (split; [first [reflexivity| assumption]|]). exists next. split.
  - apply (K (b, A, t)); [left; reflexivity| cbn; lia| reflexivity| exact RC].
  - apply IH; [| exact CH']. intros b0 cs Hb0. apply K. right. exact Hb0.
Qed.

Section NLStores.
  Context {rc : runConstT}.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

   
  Lemma minvnl_blkstore18 : forall F (d : DS) st (m m' : mem) c (LA LBL : list block) errv (hb : block) l h,
    sactx_ok F -> MemInvScNL hp F d st m c LA LBL errv -> In hb LA -> blk_size hb = 96 ->
    blk_addr hb + 16 <= l -> h <= blk_addr hb + 96 -> l <= h ->
    munch [(l, h)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
    MemInvScNL hp F d st m' c LA LBL errv.
  Proof using.
    intros F d st m m' c LA LBL errv hb l h AOK NL HB HBS L1 H1 LH MU WM MI'.
    destruct NL as (V & REL & WF & CH & SCR & HP & C6B & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *.
    pose proof img_bounds18 as IMG.
    assert (HBL : In hb (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact HB).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HBL) as (R1 & R2 & R3 & R4 & R5). rewrite HBS in R3, R4, R5.
    assert (T : forall A0 cs, rw_cells psegsS m A0 cs -> A0 + Z.of_nat (cells_size cs) <= l \/ h <= A0 -> rw_cells psegsS m' A0 cs).
    { intros A0 cs H D. eapply rw_cells_transport; [exact H| exact MU| exact WM|]. cbn [disjoint_from]. split; [exact D| exact I]. }
    assert (DI : forall A0 n, AddrPS.img_lo <= A0 -> A0 + n <= AddrPS.img_hi -> disjoint_from [(l, h)] A0 n).
    { intros A0 n B1 B2. cbn [disjoint_from]. split; [| exact I]. clear - B1 B2 IMG R5 L1 H1 LH. lia. }
    assert (TI : forall A0 cs, rw_cells psegsS m A0 cs -> AddrPS.img_lo <= A0 -> A0 + Z.of_nat (cells_size cs) <= AddrPS.img_hi ->
                 rw_cells psegsS m' A0 cs).
    { intros A0 cs H B1 B2. eapply rw_cells_transport; [exact H| exact MU| exact WM| apply DI; assumption]. }
    assert (TB : forall b A0 cs, In b (ac_lb F ++ LA ++ LBL) -> b <> hb -> blk_addr b <= A0 ->
                   A0 + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b -> rw_cells psegsS m A0 cs -> rw_cells psegsS m' A0 cs).
    { intros b A0 cs Hb NE B1 B2 H.
      assert (NI : blk_id b <> blk_id hb).
      { intros E. apply NE. exact (PA_minv.nodup_map_inj blk_id _ b hb (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) Hb HBL E). }
      pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP Hb HBL NI) as DJ. rewrite HBS in DJ.
      apply T; [exact H| clear - B1 B2 DJ L1 H1 LH; lia]. }
    unfold MemInvScNL.
    split. { unfold VAT in *. apply T; [exact V| right; unfold S_V_OFF; clear - ALO ALS AL R4 H1; lia]. }
    split; [exact REL|]. split; [exact WF|].
    split. { eapply arena_chain_hdr_keep18; [| exact CH]. intros b0 cs Hb0 B16 SZ H.
             assert (Hb0L : In b0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb0).
             destruct (Z.eq_dec (blk_addr b0) (blk_addr hb)) as [EA|NA].
             - apply T; [exact H| left; rewrite EA, SZ; clear - L1; lia].
             - apply (TB b0); [exact Hb0L| intros E; apply NA; rewrite E; reflexivity| clear; lia| rewrite SZ; clear - B16; lia| exact H]. }
    split. { destruct SCR as (Q1 & Q2 & Q3 & Q4 & LA0' & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA' & SCC & J1 & J2 & J3).
             assert (IN1 : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL))
               by (apply in_or_app; right; apply in_or_app; left; rewrite ELA'; apply in_or_app; right; cbn; tauto).
             assert (IN2 : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL))
               by (apply in_or_app; right; apply in_or_app; left; rewrite ELA'; apply in_or_app; right; cbn; tauto).
             assert (IN3 : In (p3, A3, 32784) (ac_lb F ++ LA ++ LBL))
               by (apply in_or_app; right; apply in_or_app; left; rewrite ELA'; apply in_or_app; right; cbn; tauto).
             split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
             exists LA0', p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA'|].
             split; [apply TI; [exact SCC| clear; unfold PDSL_STATICS; cbn; lia| clear; unfold PDSL_STATICS; cbn; lia]|].
             split; [apply (TB _ _ _ IN1); [intros E; rewrite <- E in HBS; cbn in HBS; lia| cbn [blk_addr fst snd]; clear; lia
                                              | change (Z.of_nat (cells_size [CB 8192 j1])) with 8192; cbn [blk_addr blk_size fst snd]; clear; lia| exact J1]|].
             split; [apply (TB _ _ _ IN2); [intros E; rewrite <- E in HBS; cbn in HBS; lia| cbn [blk_addr fst snd]; clear; lia
                                              | change (Z.of_nat (cells_size [CB 16384 j2])) with 16384; cbn [blk_addr blk_size fst snd]; clear; lia| exact J2]|].
             apply (TB _ _ _ IN3); [intros E; rewrite <- E in HBS; cbn in HBS; lia| cbn [blk_addr fst snd]; clear; lia
                                   | change (Z.of_nat (cells_size [CB 32768 j3])) with 32768; cbn [blk_addr blk_size fst snd]; clear; lia| exact J3]. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             constructor; [right; right; exists hb; split; [exact HBL| rewrite HBS; cbn [fst snd]; clear - L1 H1 LH; lia]| constructor]. }
    split; [exact C6B|].
    split. { destruct AEF as (AEa & AEb & AEc & rest & LRr & AEd). unfold aef_cells.
             split; [apply TI; [exact AEa| clear; unfold PAEF_BLOCK; cbn; lia| clear; unfold PAEF_BLOCK; cbn; lia]|].
             split; [apply TI; [exact AEb| clear; unfold PAEF_BLOCK; cbn; lia| clear; unfold PAEF_BLOCK; cbn; lia]|].
             split; [apply TI; [exact AEc| clear; unfold PAEF_BLOCK; cbn; lia| clear; unfold PAEF_BLOCK; cbn; lia]|].
             exists rest. split; [exact LRr|]. apply TI; [exact AEd| clear; unfold PAEF_EXT; cbn; lia|].
             change (Z.of_nat (cells_size [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])) with 4096.
             clear; unfold PAEF_EXT; cbn; lia. }
    split. { destruct SO as (flags & mode & tail & bufbytes & SF1 & SF2 & SF3 & SF4 & SF5 & SF6).
             exists flags, mode, tail, bufbytes. split; [apply TI; [exact SF1| clear; cbn; lia| clear; unfold file_cells; cbn; lia]|].
             split; [exact SF2|]. split; [apply TI; [exact SF3| clear; cbn; lia| clear; cbn; lia]| auto]. }
    assert (INBL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    assert (NOTB : blk_id (ac_buf F) <> blk_id hb).
    { apply (PA_minv.nodup_map_split blk_id (ac_lb F) (LA ++ LBL) (ac_buf F) hb); [exact (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP)| exact INB|].
      apply in_or_app. left. exact HB. }
    pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP INBL HBL NOTB) as DJB. rewrite HBS in DJB.
    split. { eapply bytes_at_transport; [exact PAY| exact MU|]. rewrite PA_fr_lib.to_bytes_length. cbn [disjoint_from]. split; [| exact I].
             unfold zlength in *. clear - IB1 IB2 IB3 DJB L1 H1 LH. lia. }
    split. { eapply bytes_at_transport; [exact CFG| exact MU|]. rewrite PA_fr_lib.to_bytes_length. cbn [disjoint_from]. split; [| exact I].
             unfold zlength in *. clear - IB1 IB2 IB3 DJB L1 H1 LH. lia. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [apply TI; [exact ERR| clear; unfold RERRNO; cbn; lia| clear; unfold RERRNO; cbn; lia]|].
    split. { destruct UP as [UPa UPb]. split; [apply TI; [exact UPa| clear; unfold PGOT_STDOUT; cbn; lia| clear; unfold PGOT_STDOUT; cbn; lia]|].
             apply TI; [exact UPb| clear; unfold PSTDOUT_CONST; cbn; lia| clear; unfold PSTDOUT_CONST; cbn; lia]. }
    split. { intros a Ha. pose proof (UR a Ha) as U. unfold wz in *. rewrite (MU (Z_to_bv 64 a)); [exact U|].
             assert (Ha' : AddrPS.img_lo <= a < AddrPS.img_hi) by (clear - Ha; unfold PRELRO_LO, PRELRO_HI in Ha; cbn in Ha |- *; lia).
             rewrite (unsigned_lit a) by (clear - Ha' IMG; lia). cbn [outside]. split; [| exact I].
             clear - Ha' IMG R5 L1 H1 LH. lia. }
    split. { eapply sys_cells_keep18; [exact SYS| exact MU| exact WM|]. apply DI; clear; cbn; lia. }
    split. { eapply sbufs_keep18; [exact SB| exact MU| exact WM| | | |]; apply DI; clear; unfold S_SC_IO, S_SC_FILE, S_SC_ASTR, S_SER_WIN; cbn; lia. }
    split; [exact MI'|].
    split. { eapply stk_transport_disjoint; [exact ST| exact MU| exact WM|]. cbn [disjoint_from]. split; [| exact I].
             clear - ALO ALS AL R4 H1. lia. }
    split; [| first [ exact GZ
                    | split; [ exact (proj1 GZ)
                             | destruct (proj2 GZ) as (saR1 & CKR1 & AOR1); exists saR1; split; [| exact AOR1];
                               eapply rw_cells_transport; [exact CKR1| exact MU| exact WM|];
                               match goal with |- context [Z.of_nat (cells_size ?L)] => replace (Z.of_nat (cells_size L)) with 40001 by (vm_compute; reflexivity) end; apply DI; clear; unfold S_SC_ASTR; cbn; lia ] ] ].    
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    assert (RX : AddrPS.img_lo <= RAUXV_CELL /\ RAUXV_CELL + 8 <= AddrPS.img_hi) by (clear; unfold RAUXV_CELL; cbn; lia).
    constructor; [cbn [fst snd]; split; [clear - ALO ALS AAB AL R4 H1; lia| clear - RX IMG R5 L1 H1 LH; lia]| constructor].
  Qed.

   
  Lemma minvnl_recstore18 : forall F (d : DS) st (m m' : mem) c (LA LBL : list block) errv hid,
    sactx_ok F -> MemInvScNL hp F d st m c LA LBL errv ->
    munch [(AddrPS.d_ihdr, AddrPS.d_ihdr + 48)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
    MemInvScNL hp F (sd_t d (zt_set_ihdr (d_t d) hid)) st m' c LA LBL errv.
  Proof using.
    intros F d st m m' c LA LBL errv hid AOK NL MU WM MI'.
    destruct NL as (V & REL & WF & CH & SCR & HP & C6B & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *.
    pose proof img_bounds18 as IMG.
    assert (RI : AddrPS.img_lo <= AddrPS.d_ihdr /\ AddrPS.d_ihdr + 48 <= AddrPS.img_hi) by (clear; cbn; lia).
    assert (T : forall A0 cs, rw_cells psegsS m A0 cs -> A0 + Z.of_nat (cells_size cs) <= AddrPS.d_ihdr \/ AddrPS.d_ihdr + 48 <= A0 ->
                rw_cells psegsS m' A0 cs).
    { intros A0 cs H D. eapply rw_cells_transport; [exact H| exact MU| exact WM|]. cbn [disjoint_from]. split; [exact D| exact I]. }
    assert (TB : forall b A0 cs, In b (ac_lb F ++ LA ++ LBL) -> blk_addr b <= A0 ->
                   A0 + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b -> rw_cells psegsS m A0 cs -> rw_cells psegsS m' A0 cs).
    { intros b A0 cs Hb B1 B2 H.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (Q1 & Q2 & Q3 & Q4 & Q5).
      apply T; [exact H| clear - B1 B2 Q5 IMG RI; lia]. }
    unfold MemInvScNL.
    split. { unfold VAT in *. apply T; [exact V| right; unfold S_V_OFF; clear - ALO ALS AL IMG RI; lia]. }
    split; [exact REL|]. split; [destruct WF; constructor; cbn; assumption|].
    split. { eapply arena_chain_hdr_keep18; [| exact CH]. intros b0 cs Hb0 B16 SZ H.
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
             split; [apply T; [exact SCC| left; clear; unfold PDSL_STATICS; cbn; lia]|].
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
             split; [| exact I]. unfold zlength in *. clear - IB1 IB2 IB3 QI1 QI3 QI4 QI5 IMG RI. lia. }
    split. { eapply bytes_at_transport; [exact CFG| exact MU|]. rewrite PA_fr_lib.to_bytes_length. PA_fr_lib.dvcbn. cbn [disjoint_from].
             split; [| exact I]. unfold zlength in *. clear - IB1 IB2 IB3 QI1 QI3 QI4 QI5 IMG RI. lia. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [apply T; [exact ERR| clear; unfold RERRNO; cbn; lia]|].
    split. { destruct UP as [UPa UPb]. split; [apply T; [exact UPa| clear; unfold PGOT_STDOUT; cbn; lia]|].
             apply T; [exact UPb| clear; unfold PSTDOUT_CONST; cbn; lia]. }
    split. { intros a Ha. pose proof (UR a Ha) as U. unfold wz in *. rewrite (MU (Z_to_bv 64 a)); [exact U|].
             assert (Ha' : AddrPS.img_lo <= a < AddrPS.img_hi /\ (a < AddrPS.d_ihdr \/ AddrPS.d_ihdr + 48 <= a))
               by (clear - Ha; unfold PRELRO_LO, PRELRO_HI in Ha; cbn in Ha |- *; lia).
             rewrite (unsigned_lit a) by (clear - Ha' IMG; lia). cbn [outside]. split; [| exact I].
             clear - Ha'. lia. }
    split. { eapply sys_cells_keep18; [exact SYS| exact MU| exact WM|]. cbn [disjoint_from]. split; [| exact I]. clear; cbn; lia. }
    split. { eapply sbufs_keep18; [exact SB| exact MU| exact WM| | | |]; cbn [disjoint_from]; (split; [| exact I]);
             clear; unfold S_SC_IO, S_SC_FILE, S_SC_ASTR, S_SER_WIN; cbn; lia. }
    split; [exact MI'|].
    split. { eapply stk_transport_disjoint; [exact ST| exact MU| exact WM|]. cbn [disjoint_from]. split; [| exact I].
             clear - ALO ALS AL IMG RI. lia. }
    split; [| first [ exact GZ
                    | split; [ exact (proj1 GZ)
                             | destruct (proj2 GZ) as (saR1 & CKR1 & AOR1); exists saR1; split; [| exact AOR1];
                               eapply rw_cells_transport; [exact CKR1| exact MU| exact WM|];
                               match goal with |- context [Z.of_nat (cells_size ?L)] => replace (Z.of_nat (cells_size L)) with 40001 by (vm_compute; reflexivity) end; cbn [disjoint_from]; split; [| exact I]; clear; unfold S_SC_ASTR; cbn; lia ] ] ].    
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    constructor; [cbn [fst snd]; split; [clear - ALO ALS AAB AL IMG RI; lia| clear; unfold RAUXV_CELL; cbn; lia]| constructor].
  Qed.

   
  Lemma presS_blk18 : forall F st (L : list block) (b : block) (m m' : mem) (W : Z -> Prop) (q n : Z),
    sactx_ok F -> RHEAP st (ac_lb F ++ L) m -> In b L -> blk_addr b <= q -> q + n <= blk_addr b + blk_size b ->
    munch [(q, q + n)] m m' -> wmono psegsS m m' -> presS F W m m'.
  Proof using.
    intros F st L b m m' W q n AOK HP Hb B1 B2 MU WM a Ha HC.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *. pose proof img_bounds18 as IMG.
    assert (INbL : In b (ac_lb F ++ L)) by (apply in_or_app; right; exact Hb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INbL) as (Q1 & Q2 & Q3 & Q4 & Q5).
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia. cbn [outside]. split; [| exact I].
    unfold pclientS, plib_wS, GLOBALS_TOP, PRELRO_LO, S_DS_FRAME in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - clear - H1 Q4 ALO ALS AL B1 B2. lia.
    - destruct HC as (b' & Hb' & Hr').
      assert (NI : blk_id b' <> blk_id b).
      { apply (PA_minv.nodup_map_split blk_id (ac_lb F) L b' b); [exact (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP)| exact Hb'| exact Hb]. }
      pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb') INbL NI) as DJ.
      clear - DJ Hr' B1 B2. destruct Hr' as [Hr1 Hr2]. lia.
    - clear - HC Q5 B1 B2 IMG. lia.
  Qed.

   
  Lemma presS_rec18 : forall F st (L : list block) (m m' : mem) (W : Z -> Prop),
    sactx_ok F -> RHEAP st (ac_lb F ++ L) m -> munch [(AddrPS.d_ihdr, AddrPS.d_ihdr + 48)] m m' -> wmono psegsS m m' ->
    presS F W m m'.
  Proof using.
    intros F st L m m' W AOK HP MU WM a Ha HC.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *. pose proof img_bounds18 as IMG.
    assert (RI : AddrPS.img_lo <= AddrPS.d_ihdr /\ AddrPS.d_ihdr + 48 <= AddrPS.img_hi) by (clear; cbn; lia).
    assert (RW : PLIB_W_LO <= AddrPS.d_ihdr /\ AddrPS.d_ihdr + 48 <= PLIB_W_HI) by (clear; unfold PLIB_W_LO, PLIB_W_HI; cbn; lia).
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia. cbn [outside]. split; [| exact I].
    unfold pclientS, plib_wS, GLOBALS_TOP, PRELRO_LO, S_DS_FRAME in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - clear - H1 ALO ALS AL IMG RI. lia.
    - destruct HC as (b & Hb & Hr).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & Q5).
      clear - Hr Q1 Q4 Q5 IMG RI. destruct Hr as [Hr1 Hr2]. lia.
    - intros X. apply NU. left. clear - X RW. lia.
  Qed.

  

  Lemma minvnl_reframe18 : forall F (d d' : DS) st (m m' : mem) W (c c' : vmc) (LA LBL : list block),
    sactx_ok F -> MemInvScNL hp F d st m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) ->
    munch W m m' -> wmono psegsS m m' -> PA_fr_lib.wbelow W (ac_lo F) (ac_sp F + S_V_OFF + 648) -> mem_inv psegsS m' ->
    stk psegsS m' (ac_lo F) (ac_sp F) ->
    VAT psegsS m' (ac_sp F + S_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c ->
    mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    d_steps d' = d_steps d ->
    MemInvScNL hp F d' st m' c' LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d'))).
  Proof using.
    intros F d d' st m m' W c c' LA LBL AOK NL MU WM WB MI' ST' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN EST.
    destruct NL as (V & REL & WF & CH & SCR & HP & C6B & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
    pose (R := fun (_ : mem) (_ : DS) (_ : list Z) (LA0 LBL0 : list block) => LA0 = LA /\ LBL0 = LBL).
    assert (MC : MemInvSc R hp F d' st m' c').
    { eapply (PA_fr_lib.minvc_reframe R hp (fun _ _ _ _ _ _ H _ _ => H) (fun _ _ _ _ _ _ H _ _ _ _ => H)
                F d d' st m m' W c c' LA LBL);
        try first [ exact V | exact REL | exact WF | exact CH | exact SCR | exact HP | exact C6B | exact AEF | exact SO | exact PAY
                  | exact CFG | exact IB1 | exact IB2 | exact IB3 | exact ERR | exact UP | exact UR | exact SYS | exact SB | exact AUX
                  | exact AOK | exact MU | exact WM | exact WB | exact MI' | exact ST' | exact V' | exact REL' | exact WF'
                  | exact EAR | exact EHV | exact EA | exact EH | exact ET | exact EB | exact EP | exact EC | exact ES | exact EN
                  | exact GZ | exact EST
                  | (split; reflexivity) ].
      all: try (eapply PA_fr_lib.arena_chain_blocks_of; exact CH).
      all: unfold zlength in *; clear - IB1 IB2 IB3; lia. }
    destruct MC as (LA' & LBL' & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & CB2 & (E1 & E2) & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32
                    & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & GZ2).
    subst LA' LBL'.
    exact (conj V2 (conj REL2 (conj WF2 (conj CH2 (conj SCR2 (conj HP2 (conj CB2 (conj AEF2 (conj SO2 (conj PAY2 (conj CFG2
          (conj IB12 (conj IB22 (conj IB32 (conj ERR2 (conj UP2 (conj UR2 (conj SYS2 (conj SB2 (conj MEMI2 (conj ST2 (conj AUX2 GZ2)))))))))))))))))))))).
  Qed.
End NLStores.

Section NLFacts.
  Context {rc : runConstT}.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  Lemma nl_mem_inv18 : forall F (d : DS) st (m : mem) c LA LBL errv, MemInvScNL hp F d st m c LA LBL errv -> mem_inv psegsS m.
  Proof using. intros F d st m c LA LBL errv NL. destruct NL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _). exact MI. Qed.
  Lemma nl_heap18 : forall F (d : DS) st (m : mem) c LA LBL errv, MemInvScNL hp F d st m c LA LBL errv -> RHEAP st (ac_lb F ++ LA ++ LBL) m.
  Proof using. intros F d st m c LA LBL errv NL. destruct NL as (_ & _ & _ & _ & _ & HP & _). exact HP. Qed.
  Lemma nl_chain18 : forall F (d : DS) st (m : mem) c LA LBL errv, MemInvScNL hp F d st m c LA LBL errv ->
    arena_chain psegsS m (mv_arena c) (d_arena d) LA.
  Proof using. intros F d st m c LA LBL errv NL. destruct NL as (_ & _ & _ & CH & _). exact CH. Qed.

   
  Lemma u8_pre_of18 : forall F (d : DS) st (m : mem) c LA LBL,
    sactx_ok F ->
    VAT psegsS m (ac_sp F + S_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegsS m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F ->
    ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    vmc_wf c /\ P_aflag.u8_pre (ac_sp F + S_V_OFF) c (to_bytes (d_prog d)) /\ 0 < ac_pay F /\ ac_pay F + zlength (d_prog d) <= ATOP.
  Proof using.
    intros F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *. pose proof PA_fr_lib.S_V_OFF_val as EVO.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (vw_prog_len _ WF) as PL. pose proof (vw_cfg_len _ WF) as CL. pose proof (vw_cur _ WF) as CUR.
    assert (ZL : 0 <= zlength (d_cfg d) /\ 0 <= zlength (d_prog d)) by (unfold zlength; lia).
    assert (WFC : vmc_wf c).
    { eapply (PA_fr_lib.vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      all: try (eapply (PA_fr_lib.arena_head_range st); [exact CH| exact HP| intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb]).
      all: exact (proj1 (PA_fr_lib.VAT_lengths _ _ _ V)). }
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    split; [exact WFC|]. split; [| lia].
    unfold P_aflag.u8_pre, VSIZE. rewrite E1, E2, E3, E5. unfold zlength in *. rewrite PA_fr_lib.to_bytes_length.
    split; [exact WFC|]. split; [Z.div_mod_to_equations; lia|]. repeat split; try lia.
  Qed.

   
  Lemma rpres_facts18 : forall F st (m m' : mem) (LA LBL : list block),
    sactx_ok F -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    PSpPres.rpres (ac_lb F ++ LA ++ LBL) (ac_sp F - S_DS_FRAME) (vwin_al (ac_sp F + S_V_OFF)) m m' ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a))
    /\ (forall A0 cs, rw_cells psegsS m A0 cs ->
          (exists b, In b LA /\ blk_addr b <= A0 /\ A0 + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b) -> rw_cells psegsS m' A0 cs).
  Proof using.
    intros F st m m' LA LBL AOK HP RP.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *.
    assert (PW : AddrPS.seg2_lo <= PLIB_W_LO /\ PLIB_W_HI <= AddrPS.img_hi /\ PLIB_W_HI <= RLIBC /\ PLIB_W_HI <= RERRNO
                 /\ PLIB_W_HI <= RSSP_GUARD /\ RGOT_SSP + 8 <= PLIB_W_LO /\ RLIBC <= RCTX + 928 /\ 0 <= PLIB_W_LO)
      by (clear; unfold PLIB_W_LO, PLIB_W_HI, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia).
    pose proof img_bounds18 as IMG.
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
      assert (Ra : 0 <= a < 2^64) by (clear - R PW IMG AL AH; destruct R as [[R _]|R]; lia).
      assert (CL : rclient_addr (ac_lb F ++ LA ++ LBL) (ac_sp F - 336) a).
      { destruct R as [[_ R]|R]; [right; right; exact R|]. right; left. split; [clear - R PW IMG; lia|].
        unfold ralloc_static. clear - R PW. lia. }
      assert (NX : ~ vwin_al (ac_sp F + S_V_OFF) a).
      { unfold vwin_al, S_V_OFF. clear - R PW IMG AL ALO ALS. destruct R as [[R _]|R]; lia. }
      exact (proj1 (RP a Ra CL NX)).
    - intros A0 cs H (b & Hb & B1 & B2).
      assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (R1 & _ & _ & R4 & _).
      eapply PSpPres.rpres_rw_cells; [exact RP| exact H| right; right; exists b; split; [exact HbL| split; assumption]|].
      intros a Ha X. unfold vwin_al, S_V_OFF in X. clear - Ha X B1 B2 R4 AL ALO ALS. lia.
  Qed.
End NLFacts.

 
Lemma N_mod_to18 : forall u (k : N), 0 <= u -> (0 < k)%N -> (Z.to_N u mod k)%N = Z.to_N (u mod Z.of_N k).
Proof. intros u k Hu Hk. rewrite Z2N.inj_mod by lia. rewrite N2Z.id. reflexivity. Qed.
