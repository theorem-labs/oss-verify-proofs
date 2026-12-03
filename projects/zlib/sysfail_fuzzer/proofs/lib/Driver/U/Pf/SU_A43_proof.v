(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_lib PA_model PA_hnO A26_sim A26_model H_u16 H_bounded ZtGzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift ZArmsGen OIdef ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP ExitKitUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap GzRunFacts ZHooksS GzqS GzqLeaf GzBoundS GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFuel GzGetsM StrError GzErrorS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdSFuel GzReadRun GzCloseOI GzCloseRunS GzGrowS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzGetsArmS GzGetsDinv43S GzGetsRunOI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSExitP ZliftSRefileP SysCellsP GzStateP GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RDriver_kit GzqStmtSU GzRepsC GzHandleSU U_u16_SU U_u16_SU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzOIBridgeSU GzRepsCWQ.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzArmRdF2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzqLeafPfU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP GzGetsOut43.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A43_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A43_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require hget0_siteSU u8_pre_ofA_r2 u8_pre_ofA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require note_siteGSU report_siteGPSU towrite_proof_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require strlen_spec_r2 strlen_spec_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require gzgets_sitePSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require LocalePresSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A43.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).


 
#[local] Abbreviation GGMK g len :=
  (fun hk => GzGetsM.gzgets_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
               (@GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL) hk (GzRdSFuel.GZ_RD_SFUEL g)
               GzReadM.GZ_RD_FUEL len g).

Lemma S43_ENTRY_arm : SU_ARM_ENTRY 43 = S43_ENTRY.
Proof. vm_compute. reflexivity. Qed.

Lemma mf_sd_pc43 : forall (d : DS) x, d_pc d <= x <= d_fe d -> mf 0 d (sd_pc d x).
Proof. intros d x R. destruct d; constructor; cbn in *; try reflexivity; try lia; try (exists []; reflexivity). Qed.
Lemma vm_wf_sd_pc43 : forall (d : DS) x, vm_wf d -> d_op_off d <= x <= d_fe d -> vm_wf (sd_pc d x).
Proof. intros d x W R. destruct d. destruct W. constructor; cbn in *; try assumption; lia. Qed.
Lemma dinv_sd_pc43 : forall (d : DS) x, dinv d -> d_op_off d <= x <= d_fe d -> dinv (sd_pc d x).
Proof.
  intros d x DI R. destruct DI as [W L A H0 B I]. constructor.
  - apply vm_wf_sd_pc43; [exact W| exact R].
  - destruct d; exact L.
  - destruct d; exact A.
  - destruct d; exact H0.
  - destruct d; exact B.
  - destruct d; exact I.
Qed.
Lemma cells_size_map_C8_43 : forall (l : list word), Z.of_nat (cells_size (map C8 l)) = 8 * Z.of_nat (length l).
Proof.
  induction l as [|x l IH]; [reflexivity|]. cbn [map cells_size length]. rewrite Nat2Z.inj_add, IH. cbn [csize]. lia.
Qed.
Lemma cells_size_C4_43 : forall w, Z.of_nat (cells_size [C4 w]) = 4.
Proof. intros w. reflexivity. Qed.

 
Lemma arm_room_mf0 : forall (d d' : DS), mf 0 d d' -> arm_room d -> arm_room d'.
Proof.
  intros d d' M (R1 & R2 & R3). destruct M. unfold arm_room. split; [lia|]. split; lia.
Qed.

Lemma sd_pc_h43 : forall (d : DS) x, d_h (sd_pc d x) = d_h d.
Proof. intros d x. destruct d. reflexivity. Qed.
Lemma sd_pc_t43 : forall (d : DS) x, d_t (sd_pc d x) = d_t d.
Proof. intros d x. destruct d. reflexivity. Qed.

 
Lemma prstep_steps43 : forall (d d' : DS), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep d d' -> d_steps d' = d_steps d.
Proof. intros d d' (p & r & -> & _). destruct d; reflexivity. Qed.

 
Lemma ticks_small43 : forall k t, 0 <= t -> t + Z.of_nat k < 2^32 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks k t = t + Z.of_nat k.
Proof.
  induction k as [|k IH]; intros t H0 H1; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks]; [lia|].
  rewrite IH by lia. rewrite ZliftSRefileP.rf_m32_small by lia. lia.
Qed.

 
Lemma bounded_io_range : forall c P, 0 <= H_bounded.bounded_val c P 32768 <= 32768.
Proof.
  intros c P. unfold H_bounded.bounded_val.
  assert (CC : H_bounded.cap_clamp 32768 = 32768) by (vm_compute; reflexivity). rewrite CC.
  pose proof (Z.mod_pos_bound (H_u16.u16_val c P) 32769 ltac:(lia)). lia.
Qed.

 
Lemma locals_C4_43 : forall segs (m : word -> option byte) A (bs : list byte), rw_cells segs m A [CB 248 bs] ->
  exists x y w, length x = 128%nat /\ length y = 116%nat /\ rw_cells segs m A [CB 128 x; C4 w; CB 116 y].
Proof.
  intros segs m A bs H.
  pose proof (proj1 (proj1 H)) as WF. cbn [cells_wf cell_wf] in WF. destruct WF as [LB _].
  pose proof (Step.rw_cells_cb_split segs m A [CB 248 bs] _ 128 4 H eq_refl eq_refl) as H2. cbn in H2.
  assert (L4 : length (firstn 4 (skipn 128 bs)) = 4%nat) by (rewrite length_firstn, length_skipn; lia).
  destruct (firstn 4 (skipn 128 bs)) as [|b0 [|b1 [|b2 [|b3 [|b4 r]]]]] eqn:EB; cbn in L4; try discriminate L4.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_kit.le4_of_bytes b0 b1 b2 b3) as [w Hw4].
  exists (firstn 128 bs), (skipn 132 bs), w.
  split; [rewrite length_firstn; lia|]. split; [rewrite length_skipn; lia|].
  destruct H2 as [[Wf Hb] Hw]. split; [split|].
  - cbn in Wf |- *. tauto.
  - cbn [cells_bytes cbytes] in Hb |- *. rewrite Hw4. exact Hb.
  - cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.
Lemma locals_merge43 : forall segs (m : word -> option byte) A x y w, length x = 128%nat -> length y = 116%nat ->
  rw_cells segs m A [CB 128 x; C4 w; CB 116 y] -> rw_cells segs m A [CB 248 (x ++ le4 w ++ y)].
Proof.
  intros segs m A x y w Lx Ly [[Wf Hb] Hw]. split; [split|].
  - cbn [cells_wf cell_wf]. split; [rewrite !length_app, Mem.length_le4, Lx, Ly; reflexivity| exact I].
  - cbn [cells_bytes cbytes] in Hb |- *. rewrite !app_nil_r in *. exact Hb.
  - cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

 
Lemma gzrep_gzerror_cells43 : forall segs gz_defrep gz_infrep (m : word -> option byte) L p g,
  GzStateP.gzrep segs gz_defrep gz_infrep m L p g -> 0 < p ->
  exists msg, GzqLeaf.gzerror_cells segs m p (GzStateS.gz_mode g) (GzStateS.gz_err g) msg.
Proof.
  intros segs gz_defrep gz_infrep m L p g HR P0.
  pose proof (GzqRepCellsP.gzrep_bounds segs gz_defrep gz_infrep m L p g HR) as (B0 & B1 & Hr).
  destruct HR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                  Hs & Hc & L1 & L2 & L3 & L4 & _).
  unfold GzStateS.gz_ranges in Hr. exists (bv_unsigned (Z_to_bv 64 ma)).
  unfold GzqLeaf.gzerror_cells.
  split; [exact P0|]. split; [exact B1|]. split; [tauto|]. split; [tauto|].
  split; [pose proof (bv_unsigned_in_range 64 (Z_to_bv 64 ma)) as R; unfold bv_modulus in R; exact R|].
  split; [pose proof (GzqRepCellsP.rw_cells_slice segs m p _ 4 1 Hc) as X; cbn in X; exact X|].
  split; [pose proof (GzqRepCellsP.rw_cells_slice segs m p _ 23 1 Hc) as X; cbn in X; exact X|].
  pose proof (GzqRepCellsP.rw_cells_slice segs m p _ 25 1 Hc) as X; cbn in X. rewrite Z_to_bv_bv_unsigned. exact X.
Qed.

 
Lemma gzrep_bytes_ok43 : forall segs gz_defrep gz_infrep (m : word -> option byte) L p g,
  GzStateP.gzrep segs gz_defrep gz_infrep m L p g -> GzStateS.gz_bytes_ok g.
Proof.
  intros segs gz_defrep gz_infrep m L p g HR.
  pose proof (GzqRepCellsP.gzrep_bounds segs gz_defrep gz_infrep m L p g HR) as (_ & _ & Hr).
  unfold GzStateS.gz_ranges in Hr. tauto.
Qed.

 
Lemma errnum_valid43 : forall g, (GzStateS.gz_mode g = GzStateS.GZ_READ \/ GzStateS.gz_mode g = GzStateS.GZ_WRITE) ->
  GzqS.gz_errnum g = GzStateS.gz_err g.
Proof.
  intros g M. unfold GzqS.gz_errnum, GzqS.gz_valid.
  destruct M as [M|M]; rewrite M; [rewrite Z.eqb_refl; reflexivity|].
  rewrite Z.eqb_refl, orb_true_r. reflexivity.
Qed.
Lemma eof_val43 : forall p g, p <> 0 -> GzqLeaf.gzeof_val p (GzStateS.gz_mode g) (GzStateS.gz_past g) = GzqS.gzeof_m g.
Proof.
  intros p g P. unfold GzqLeaf.gzeof_val, GzqS.gzeof_m. rewrite (proj2 (Z.eqb_neq p 0) P). reflexivity.
Qed.

 
Lemma oi_read43 : forall g, OIdef.OI_D (ZO_gz g) ->
  GzCloseRunS.gzclose_ok g /\ (GzStateS.gz_mode g = GzStateS.GZ_READ -> OIdef.WQ g)
  /\ (GzStateS.gz_mode g = GzStateS.GZ_READ -> OIdef.GzUI g) /\ (GzStateS.gz_mode g = GzStateS.GZ_READ -> OIdef.GzWB g).
Proof.
  intros g H. split; [exact (GzCloseOI.gzclose_ok_of_OI_D g H)|].
  apply (proj1 (OIdef.OI_D_gz g)) in H as (_ & [(_ & _ & WQ & UI & WB & _) | (MW & _)] & _).
  - split; [intros _; exact WQ|]. split; [intros _; exact UI| intros _; exact WB].
  - assert (NR : GzStateS.gz_mode g <> GzStateS.GZ_READ)
      by (rewrite MW; unfold GzStateS.GZ_READ, GzStateS.GZ_WRITE; discriminate).
    split; [intros E; contradiction|]. split; intros E; contradiction.
Qed.

 
Lemma zstrlen_split43 : forall l, In 0 l ->
  l = firstn (DeflateApi2.zstrlen l) l ++ 0 :: skipn (S (DeflateApi2.zstrlen l)) l.
Proof.
  induction l as [|c r IH]; intros H; [destruct H|].
  cbn [DeflateApi2.zstrlen]. destruct (Z.eqb_spec c 0) as [E|NE].
  - subst c. reflexivity.
  - cbn [firstn skipn app]. f_equal. apply IH. destruct H as [H|H]; [congruence| exact H].
Qed.
Lemma zstrlen_nz43 : forall l, Forall (fun b => 0 <= b < 256) l ->
  Forall (fun b => 0 < b < 256) (firstn (DeflateApi2.zstrlen l) l).
Proof.
  induction l as [|c r IH]; intros H; [constructor|].
  inversion H as [|? ? Hc Hr]; subst. cbn [DeflateApi2.zstrlen].
  destruct (Z.eqb_spec c 0) as [E|NE]; [constructor|].
  cbn [firstn]. constructor; [lia| exact (IH Hr)].
Qed.
Lemma zstrlen_le43 : forall l, (DeflateApi2.zstrlen l <= length l)%nat.
Proof. induction l as [|c r IH]; cbn; [lia|]. destruct (c =? 0); lia. Qed.

 
Lemma nonul43 : forall s, Forall (fun c => 0 < c < 256) s -> ~ In (Z_to_bv 8 0) (map (Z_to_bv 8) s).
Proof.
  intros s F H. apply in_map_iff in H as (c & E & I). pose proof (proj1 (Forall_forall _ _) F c I) as R.
  assert (U : forall z, 0 <= z < 256 -> bv_unsigned (Z_to_bv 8 z) = z).
  { intros z Hz. rewrite Z_to_bv_unsigned. change (bv_modulus 8) with 256. apply Z.mod_small. exact Hz. }
  cbv beta in R. apply (f_equal bv_unsigned) in E. rewrite (U c), (U 0) in E by lia. lia.
Qed.

Lemma unsigned_small43 : forall z, 0 <= z < 2^64 -> bv_unsigned (Z_to_bv 64 z) = z.
Proof. intros z H. rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). apply Z.mod_small. exact H. Qed.

 
Lemma frame_size43 : forall X (sv : list word), length sv = 13%nat ->
  Z.of_nat (cells_size ([CB 248 X] ++ map C8 sv)) = 352.
Proof.
  intros X sv L. cbn [app cells_size]. rewrite Nat2Z.inj_add, cells_size_map_C8_43, L. cbn [csize]. lia.
Qed.



Lemma scio_str43 : forall (m : word -> option byte) (A : Z) (io : list byte) (l : list Z),
  rw_cells psegsUS m A [CB 32769 io] -> bytes_at psegsUS m A (to_bytes l) ->
  In 0 l -> Z.of_nat (length l) <= 32768 -> A mod 8 = 0 ->
  exists slack,
    bytes_at psegsUS m A (to_bytes (firstn (DeflateApi2.zstrlen l) l) ++ Z_to_bv 8 0 :: slack)
    /\ (- (A + Z.of_nat (length (to_bytes (firstn (DeflateApi2.zstrlen l) l))) + 1)) mod 8 <= Z.of_nat (length slack).
Proof.
  intros m A io l RW BL I0 LL A8.
  pose proof (zstrlen_le43 l) as KL.
  pose proof (f_equal (@length Z) (zstrlen_split43 l I0)) as EL.
  rewrite length_app, length_firstn in EL. cbn [length] in EL.
  set (k := DeflateApi2.zstrlen l) in *.
  assert (LK : length (to_bytes (firstn k l)) = k) by (unfold to_bytes; rewrite length_map, length_firstn; lia).
  rewrite LK.
  pose proof (proj1 (proj1 RW)) as WF. cbn [cells_wf cell_wf] in WF. destruct WF as [LIO _].
  pose proof (rw_cells_bytes_at _ _ _ _ RW) as BIO. cbn [cells_bytes cbytes] in BIO. rewrite app_nil_r in BIO.
  set (s := Z.to_nat ((- (A + Z.of_nat k + 1)) mod 8)).
  assert (S8 : Z.of_nat s = (- (A + Z.of_nat k + 1)) mod 8)
    by (unfold s; rewrite Z2Nat.id; [reflexivity| apply Z.mod_pos_bound; lia]).
  clearbody s.
  assert (KS : (S k + s <= 32768)%nat).
  { assert (KZ : Z.of_nat (S k + s) <= 32768); [| exact (proj2 (Nat2Z.inj_le (S k + s) 32768) KZ)].
    rewrite Nat2Z.inj_add, S8. clear - A8 EL LL. Z.div_mod_to_equations. lia. }
  rewrite (zstrlen_split43 l I0) in BL. fold k in BL. unfold to_bytes in BL |- *. rewrite map_app in BL. cbn [map] in BL.
  apply bytes_at_app in BL as [B1 B2].
  change (Z_to_bv 8 0 :: map (Z_to_bv 8) (skipn (S k) l)) with ([Z_to_bv 8 0] ++ map (Z_to_bv 8) (skipn (S k) l)) in B2.
  apply bytes_at_app in B2 as [B3 _].
  rewrite <- (firstn_skipn (S k) io) in BIO. apply bytes_at_app in BIO as [_ BIO2].
  rewrite <- (firstn_skipn s (skipn (S k) io)) in BIO2. apply bytes_at_app in BIO2 as [BS _].
  assert (KS1 : (S k + s <= 32769)%nat) by exact (Nat.le_trans _ 32768 _ KS (Nat.le_succ_diag_r 32768)).
  assert (LF : length (firstn (S k) io) = S k).
  { rewrite length_firstn. apply Nat.min_l. rewrite LIO. exact (Nat.le_trans _ _ _ (Nat.le_add_r (S k) s) KS1). }
  rewrite LF in BS.
  exists (firstn s (skipn (S k) io)).
  split.
  - apply bytes_at_app. split; [exact B1|].
    change (Z_to_bv 8 0 :: firstn s (skipn (S k) io)) with ([Z_to_bv 8 0] ++ firstn s (skipn (S k) io)).
    apply bytes_at_app. split; [exact B3|].
    unfold to_bytes in LK. rewrite LK.
    match goal with |- bytes_at _ _ ?a _ =>
      replace a with (A + Z.of_nat (S k)) by (cbn [length]; first [solve [clear S8 A8; lia] | lia]) end.
    exact BS.
  - rewrite length_firstn, length_skipn. rewrite <- S8. apply (proj1 (Nat2Z.inj_le _ _)).
    apply Nat.min_glb; [apply Nat.le_refl|]. rewrite LIO. apply Nat.le_add_le_sub_l. exact KS1.
Qed.

Section SU43.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable zstepS : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : DslZlibS.zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_KINDS : LR_KINDS_lawSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawSU hp.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawSU hp.
  Hypothesis LR_REFILE_GZ : LR_REFILE_GZ_lawSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawSU librep.
  Hypothesis LR_BLKS : LR_BLKS_lawSU librep.
  Hypothesis Z43S : zstepS 43%N = GzGetsArmS.op_gz_gets raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK43S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 43%N.
  Hypothesis BKK43S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 43%N.
  Hypothesis HGET0 : hget0_siteSU.hget0_siteSU_stmt.
  Hypothesis NOTE : note_siteGSU.note_siteGSU_stmt.
  Hypothesis REPORT : report_siteGPSU.report_siteGPSU_stmt.
   
  Hypothesis GZGETS : gzgets_sitePSU.gzgets_sitePSU_stmt.
   
  Lemma GZEA : forall m L p g,
       GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m L p g ->
       GzStateS.gz_mode g = GzStateS.GZ_READ ->
       (GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 ->
        GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0).
  Proof using (). exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsCWQ.GZEA_inst. Qed.
   
  Lemma gz_msgok_of_rep43 : forall segs gd gi (m0 : mem) L p g, GzStateP.gzrep segs gd gi m0 L p g -> GzReadRun.gz_msgok g.
  Proof using ().
    intros segs gd gi m0 L p g HR.
    destruct HR as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                    _ & _ & _ & _ & _ & _ & _ & (_ & _ & MO & _) & _).
    unfold GzReadRun.gz_msgok, GzStateP.msg_ok in *. intros E.
    destruct (GzStateS.gz_msg g) as [|b s]; [reflexivity | destruct MO as [NE _]; contradiction].
  Qed.
  

  Lemma gzrh43 : forall m L p g,
    GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m L p g ->
    GzStateS.gz_mode g = GzStateS.GZ_READ ->
    GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g
    /\ (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0)
    /\ (GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 ->
        GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0).
  Proof using ().
    intros m L p g HI MR. pose proof HI as (GR & HRIu & _). destruct (HRIu MR) as (RH & WQ & UI & WB & CP & _ & EA).
    exact (conj RH (conj WQ (conj UI (conj (gz_msgok_of_rep43 _ _ _ _ _ _ _ GR) (conj WB (conj CP EA)))))).
  Qed.
   
  Lemma GZGETS_RUN : GzGetsDinv43S.gzgets_run_stmt.
  Proof using (). exact GzGetsRunOI.gzgets_run_of_OI. Qed.
   
  Lemma OI_GZ : forall F (d : DS) st (m : mem) c (i : N) g, MemInvSUc librep hp F d st m c -> dinv d ->
    (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> OIdef.OI_D (ZO_gz g).
  Proof using LR_KINDS LR_BLKS. exact (@GzOIBridgeSU.OI_GZ_of_laws rc librep hp LR_KINDS LR_BLKS). Qed.
   
  Hypothesis ERRNO_R : forall (m : mem) (d : DS) ps LA LBL, librep m d ps LA LBL ->
    -2^31 <= DslZlibS.zt_errno (d_t d) < 2^31.

  Lemma presSU_monoG43 : forall F (W W' : Z -> Prop) (m m' : mem), presSU F W m m' -> (forall a, W a -> W' a) -> presSU F W' m m'.
  Proof using.
    intros F W W' m m' P H a Ha HC. apply P; [exact Ha|].
    unfold pclientSU in *. destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2, H, X]| right; exact HC].
  Qed.

   
  Lemma presSU_of_munchG43 : forall F (Wp : Z -> Prop) (Wl : list (Z * Z)) (m m' : mem),
    (forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < ac_sp F - SU_DS_FRAME) ->
    GLOBALS_TOP <= ac_sp F - SU_DS_FRAME ->
    munch Wl m m' -> wmono psegsUS m m' ->
    Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> Wp a /\ ac_sp F - SU_DS_FRAME <= a) Wl ->
    presSU F Wp m m'.
  Proof using.
    intros F Wp Wl m m' KB GT MU WM FW a Ha HC. split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, (~ Wp x \/ x < ac_sp F - SU_DS_FRAME) -> outside Wl x).
    { intros x Hx. clear MU. induction Wl as [|[l h] Wr IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. intros R. destruct (F1 x R) as [F1a F1b]. destruct Hx as [Hx|Hx]; [apply Hx; exact F1a| lia]. }
    apply OUT. unfold pclientSU in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]]; [left; exact H2| right| right].
    - destruct HC as (b & Hb & Hr). exact (KB b a Hb Hr).
    - unfold PRELRO_LO in HC. lia.
  Qed.

   
  Lemma presSU_store2_43 : forall F st (L : list block) m m' (W : Z -> Prop) l h l2 h2,
    RHEAP st (ac_lb F ++ L) m -> suactx_ok F -> ac_sp F - SU_DS_FRAME <= l -> ATOP <= l2 -> h2 <= ac_sp F - SU_DS_FRAME ->
    munch [(l, h); (l2, h2)] m m' -> wmono psegsUS m m' -> (forall a, l <= a < h -> W a) ->
    presSU F W m m'.
  Proof using Type.
    intros F st L m m' W l h l2 h2 HP AOK SPL L2 H2B MU WM HW a Ha HC.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold ARM_STACK_SU in ALO.
    split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. cbn.
    unfold pclientSU, GLOBALS_TOP in HC. destruct HC as [[H1 H2]|[HC|[HC _]]].
    - split; [intros Hin; exact (H2 (HW a Hin))| split; [lia| exact I]].
    - destruct HC as (b & Hb & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _).
      split; [lia| split; [lia| exact I]].
    - split; [lia| split; [lia| exact I]].
  Qed.

  Lemma presSU_nil43 : forall F (W : Z -> Prop) (m m' : mem), munch [] m m' -> wmono psegsUS m m' -> presSU F W m m'.
  Proof using.
    intros F W m m' MU WM a Ha HC. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. cbn. exact I.
  Qed.

  Theorem su43_core : arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 43%N.
  Proof using ERRNO_R GZGETS HGET0 LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME LR_KINDS LR_REFILE_GZ
    LR_VM LR_ZTINV NOTE REPORT Z43S.
    unfold arm_stmtSUx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GR XK.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    set (SPD := ac_sp F - SU_DS_FRAME) in *.
    assert (SPA : ATOP <= SPD) by (unfold SPD, ARM_STACK_SU, SU_DS_FRAME in *; lia).
     
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((43 =? 27)%N) with false. change ((28 <=? 43)%N) with true. cbv iota.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    rewrite (proj2 (Z.ltb_ge _ _) (proj1 (FSZ ltac:(lia)))).
    rewrite Z43S. unfold GzGetsArmS.op_gz_gets.
    rewrite S43_ENTRY_arm.
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'. apply ss43_s0. apply evt_done.
    eapply implMD_bind.
    { unfold wz.
      eapply (HGET0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC librep hp LR_FRAME LR_VM
                LR_KINDS LR_HP_NZ F d st m c K_GZ SPD);
        first [ exact AOK | exact MC | (cbn; tauto) | (unfold SPD, ARM_STACK_SU, SU_DS_FRAME in *; lia)
              | (match goal with |- ?G => idtac "SU43_HG_LEFT" G end; fail 1) ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (y1 & y11 & y12 & y13 & y14 & y15 & m2 & -> & -> & ED & MC2 & A0R & FOUND & MU2 & WM2 & PR2).
    cbn [snd] in ED, MC2. cbn [fst] in A0R, FOUND. subst d2. cbn [fst snd].
    set (pv := match w with Some (slot, _) => nthN slot (pws c) 0 | None => 0 end) in *.
    set (d2 := sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) in *.
    set (c2 := set_pc c (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) in *.
    assert (MF2 : mf 0 d d2).
    { apply mf_sd_pc43. pose proof (vw_cur _ (di_wf _ DI)) as CUR. destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    assert (DI2 : dinv d2).
    { apply dinv_sd_pc43; [exact DI|]. pose proof (vw_cur _ (di_wf _ DI)) as CUR.
      destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    rewrite (ret_pc_even S43_RET_HGET) by (unfold S43_RET_HGET; cbn; lia).
     
    pose proof MC2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & BRK2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22
                       & IB32 & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & GZB2).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_lib.u8_pre_ofA hp F d2 st m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as (WFC2 & PRE2 & PPOS2 & PTOP2).
    pose proof REL2 as (G1 & G2 & G3 & G4 & G5 & Grest).
    pose proof PRE2 as (_ & _ & _ & _ & PL2 & _).
    assert (PLO2 : mv_prog c2 + mv_prog_len c2 <= ac_lo F).
    { rewrite <- PL2, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.to_bytes_length, G1. clear - PTOP2 ALO SPA AL. unfold zlength in PTOP2. lia. }
    destruct (stk_split psegsUS m2 (ac_lo F) SPD (ac_sp F) ST2 ltac:(unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia))
      as [STL2 STH2].
    set (P2 := to_bytes (d_prog d2)) in *.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    apply ss43_s1.
    eapply evt_cut; [eapply (U_u16_SU_proof.U_dsl_bounded_SU_proof SPD (ac_sp F + SU_V_OFF) c2 P2 32768 (ac_lo F) m2);
                     [ exact V2| rewrite G1; unfold u8ro; exact PAY2| exact MEMI2| exact PRE2| lia| exact STL2
                     | unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia| unfold SPD, SU_V_OFF, SU_DS_FRAME in *; lia| exact PLO2]|].
    cbv beta. intros ms3 (z1 & w11 & w12 & w13 & w14 & w15 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3 & STL3).
    rewrite (ret_pc_even S43_RET_BND) by (unfold S43_RET_BND; cbn; lia).
    apply evt_done.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_lib.implMD_run_bind _ (A26D.boundedD SC_IO)); [intros st0; apply A26D.dsl_bounded_run|].
    cbv beta zeta.
    pose proof (A26_sim.bounded_sim hp (ac_pay F) (ac_cfg F) SC_IO d2 c2 REL2 WF2) as (BV & RELb & WFb & Kb).
    change (Z.of_N SC_IO) with 32768 in BV. fold P2 in BV, RELb.
    set (n := H_bounded.bounded_val c2 P2 32768) in *.
    pose proof (bounded_io_range c2 P2) as NR. fold n in NR.
    set (d3 := snd (A26D.boundedD SC_IO d2)) in *.
    set (c3 := set_pc c2 (H_u16.u16_pc c2 P2)) in *.
    pose proof Kb as (KbP & KbC & KbF & KbH & KbT & KbA & KbB & KbS & KbN & KbO & KbW & KbD & KbTE).
    pose proof (A26_model.boundedD_prstep SC_IO d2) as PS3. fold d3 in PS3.
    pose proof (prstep_steps43 _ _ PS3) as SS3.
    assert (ST3 : stk psegsUS m3 (ac_lo F) (ac_sp F)).
    { eapply (stk_merge psegsUS m3 _ SPD); [exact STL3| | unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia].
      eapply stk_transport_disjoint; [exact STH2| exact MU3| exact WM3|]. cbn. unfold SPD, SU_V_OFF, SU_DS_FRAME in *. lia. }
    assert (MC3 : MemInvSUc librep hp F d3 st m3 c3).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d2 d3 st m2 m3
                [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (SPD - 32, SPD)] c2 c3);
        first [ exact AOK | exact MC2 | exact MU3 | exact WM3 | exact MI3 | exact ST3 | exact V3 | exact RELb | exact WFb
              | exact SS3 | (rewrite SS3; apply Z.le_refl) | exact (Z.eq_le_incl _ _ (eq_sym SS3)) | apply Z.le_refl
              | (destruct c2; reflexivity) | assumption
              | (repeat constructor; cbn; unfold SPD, SU_V_OFF, ARM_STACK_SU, SU_DS_FRAME in *; lia)
              | (match goal with |- ?G => idtac "SU43_MC3_LEFT" G end; fail 1) ]. }
    assert (MF23 : mf 0 d2 d3).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_mf _ _ PS3). pose proof (mf_pc _ _ _ MF2). pose proof (mf_fe _ _ _ MF2). lia. }
    assert (DI3 : dinv d3).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_dinv _ _ PS3); [pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia| exact DI2]. }
    assert (MF03 : mf (0 + 0) d d3) by (eapply mf_trans; [exact MF2| exact MF23| lia| lia]).
    assert (ROOM3 : arm_room d3) by (eapply arm_room_mf0; [exact MF03| exact ROOM]).
    assert (DH3 : d_h d3 = d_h d) by (rewrite KbH; unfold d2; apply sd_pc_h43).
    assert (DT3 : d_t d3 = d_t d) by (rewrite KbT; unfold d2; apply sd_pc_t43).
     
    assert (SV3 : rw_cells psegsUS m3 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
    { pose proof (cells_size_map_C8_43 sv) as CS. rewrite LSV in CS.
      eapply (rw_cells_transport psegsUS); [| exact MU3| exact WM3| rewrite CS; cbn [disjoint_from]; unfold SPD, SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF in *; lia].
      eapply (rw_cells_transport psegsUS); [exact SV| exact MU2| exact WM2| rewrite CS; cbn [disjoint_from]; unfold SPD, SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF in *; lia]. }
    assert (LOC3 : rw_cells psegsUS m3 SPD [CB 248 loc]).
    { eapply (rw_cells_transport psegsUS); [| exact MU3| exact WM3| cbn [cells_size csize disjoint_from]; unfold SPD, SU_V_OFF, SU_DS_FRAME in *; lia].
      eapply (rw_cells_transport psegsUS); [exact LOC| exact MU2| exact WM2| cbn [cells_size csize disjoint_from]; unfold SPD, SU_V_OFF, SU_DS_FRAME in *; lia]. }
    assert (PRA3 : presSU F (winArmSU F) m m3).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [eapply presSU_monoG43; [exact PR2| intros q X; left; exact X]|].
      eapply (presSU_store2_43 F st (LA2 ++ LBL2) m2 m3 (winArmSU F) (ac_sp F + SU_V_OFF + 16) (ac_sp F + SU_V_OFF + 24) (SPD - 32) SPD);
        [exact HP2| exact AOK| unfold SPD, SU_DS_FRAME, SU_V_OFF; lia| unfold SPD, ARM_STACK_SU, SU_DS_FRAME in *; lia| lia
        | exact MU3| exact WM3|].
      intros q Hq. left. unfold winVSU, SU_V_OFF in *. lia. }
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'. unfold wz in *.
    eapply (ss43_s2 _ SPD pv n); [exact A0R| exact NR| |].
    -  
      intros PZ. apply evt_done.
      destruct w as [[slot e]|].
      + exfalso. destruct FOUND as (_ & _ & _ & _ & _ & P0). unfold pv in PZ. lia.
      + cbv iota. apply implMD_ret. apply evt_done.
        unfold arm_postSU. do 31 eexists.
        split; [reflexivity|]. split; [exact FRM|]. split; [unfold DSL_SKIP; lia|].
        split; [exists c3; exact MC3|]. split; [exact SV3|]. split; [exact LOC3|]. split; [exact PRA3|].
        apply (mf_arm_frame (0 + 0) d d3 MF03). unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia.
    -  
      intros PNZ.
      destruct w as [[slot e]|]; [| exfalso; apply PNZ; reflexivity].
      assert (PVE : pv = nthN slot (pws c) 0) by reflexivity.
      destruct FOUND as (SL & EE & HK & HPN & HPA & P0). rewrite <- PVE in HPA, P0.
      apply evt_done.
      destruct (proj1 (MemInvSUc_NL librep hp F d3 st m3 c3) MC3) as (LA3 & LBL3 & MNL3 & LR3).
      pose proof MNL3 as (V3' & REL3 & WF3 & CH3 & SCR3 & HP3 & BRK3 & AEF3 & SO3 & PAY3 & CFG3 & B13 & B23 & B33 & ERR3
                          & SOP3 & PRE3 & SYS3 & SB3 & MEMI3 & ST3' & AUX3 & GZB3).
      lazymatch type of GZB3 with _ /\ _ => destruct GZB3 as [GZB3 ASTRm3] | _ => idtac end.
      destruct (LR_KINDS m3 d3 (pws c3) LA3 LBL3 LR3) as (KE & KG & _).
      assert (EIN : In e (d_h d3)).
      { rewrite DH3, EE. rewrite nthN_nth. apply nth_In. pose proof (vw_h_len _ WF3) as HL. rewrite DH3 in HL. lia. }
      pose proof (KE e EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
      destruct (proj1 KGZ HK) as (g & HPG).
      assert (HPG3 : h_p (nthN slot (d_h d3) h_empty) = Some (ZO_gz g)) by (rewrite DH3, <- EE; exact HPG).
      assert (SLOT3 : nthN slot (d_h d3) h_empty = {| h_kind := K_GZ; h_p := Some (ZO_gz g); h_n := h_n e |}).
      { rewrite DH3, <- EE. clear - HK HPG. destruct e as [ek ep en]. cbn in *. subst. reflexivity. }
      pose proof (KG slot g SL HPG3) as HINV.
      change (pws c3) with (pws c) in HINV. rewrite <- PVE in HINV.
      assert (PTR : 0 < pv /\ pv mod 8 = 0).
      { split; [lia|].
        destruct HINV as ((pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                            & BI & _) & _).
        destruct BI as (k & Lk & Ak & Sk).
        pose proof (LibBlkMap.bmap_In _ _ _ _ Lk) as KIN.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3
                      (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror KIN))))) as (R1 & R2 & _).
        rewrite <- Ak. Z.div_mod_to_equations. lia. }
       
      cbv iota. rewrite HPG. cbv iota.
      rewrite BV.
       
      pose proof (OI_GZ F d3 st m3 c3 slot g MC3 DI3 SL HPG3) as OIg.
      destruct (oi_read43 g OIg) as (CLO & RWQ & RUI & RWB).
      destruct (GZGETS_RUN g n CLO RWQ RUI RWB ltac:(lia)) as [j RUN].
      pose proof (SysCellsP.sys_cells_wf _ _ _ _ SYS3) as SWF3.
      destruct (RUN (ZHooksS.gs0 d3) SWF3) as (a0' & gh' & es & EQR & LOGR & S32R & CFGR & EVR & TKR & NTR & RQR & PKR & SWR & _).
      unfold GzGetsDinv43S.GZGETS_TICKS_S in *.
      assert (STR : 0 <= d_steps d3 <= GzBoundS.GZ_STEPS_MAX).
      { pose proof (vw_steps _ WF3) as STP. pose proof (vw_budget _ WF3) as BUD. pose proof (vw_step_max _ WF3) as SMX.
        unfold GzBoundS.GZ_STEPS_MAX. destruct SMX as [SX|[SX|[SX|SX]]]; rewrite SX in BUD; lia. }
      pose proof (GzBoundS_proof.gz_runU_bnd (d_steps d3) g STR (GZB3 slot g SL HPG3)) as BND.
       
      assert (HPGd : h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g)) by (rewrite <- DH3; exact HPG3).
      assert (DS3 : d_steps d3 = d_steps d) by (rewrite SS3; exact (mf_steps _ _ _ MF2)).
      assert (GRU : GzBoundS.gz_runU (d_steps d3 - 1) g) by (rewrite DS3; exact (proj2 GR slot g SL HPGd)).
      pose proof (FSZ ltac:(lia)) as [FS43 SA43].
      assert (FSZ3 : SysState.sysm_file_size (DslZlibS.zt_sys (d_t d3)) <= SysState.FILE_MAX) by (rewrite DT3; exact FS43).
      assert (F2g : SysState.desc_of (DslZlibS.zt_sys (d_t d3)) (GzStateS.gz_fd g) <> None ->
                    SysState.s_size (DslZlibS.zt_sys (d_t d3)) <= GzReadM.GZ_RD_FILE_MAX)
        by (rewrite DT3; exact (GzArmRdF2.rd_f2_of_guard _ (GzStateS.gz_fd g) FS43 SA43)).
      pose proof (ERRNO_R m3 d3 (pws c3) LA3 LBL3 LR3) as ERRR3.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsCWQ.GZSZ0_inst _ _ _ _ HINV) as SZ0g.
      

      pose proof (gzrh43 _ _ _ _ HINV) as SLBU.
      pose proof (LocalePresSU.LOCALE_OK_presSU F (winArmSU F) m m3 PRA3 (proj2 (proj2 XK))) as LOCOK3.
      destruct (proj1 SB3) as [io IO3].
       
      eapply implMD_bind.
      { eapply (ZliftSExitP.zliftS_exit_implM psegsUS _ ZHooksD.G0 _ d3 a0' gh' st _ _ EQR).
        eapply (GZGETS librep hp LR_FRAME LR_KINDS LR_HP_NZ LR_HP_SOME LR_REFILE_GZ LR_ZTINV LR_BLKS
                  F d3 st m3 c3 slot (h_n e) g n io);
          match goal with
          | |- suactx_ok _ => exact AOK
          | |- MemInvSUc _ _ _ _ _ _ _ => exact MC3
          | |- dinv _ => exact DI3
          | |- arm_room _ => exact ROOM3
          | |- (_ < 16)%N => exact SL
          | |- nthN _ _ _ = _ => exact SLOT3
          | |- GzHandleSU.gz_ptrU _ => unfold GzHandleSU.gz_ptrU; exact PTR
          | |- GzBoundS.gz_bndU _ => exact BND
          | |- GzBoundS.gz_runU _ _ => exact GRU
          | |- GzStateS.gz_mode _ = _ -> _ => first [exact SZ0g | exact SLBU]
          | |- _ mod 4 = 0 => vm_compute; reflexivity
          | |- rw_cells _ _ _ _ => exact IO3
          | |- frm0 _ => exact FRM
          | |- GzLocaleP.LOCALE_OK _ _ _ => exact LOCOK3
          | |- SysState.desc_of _ _ <> None -> _ => exact F2g
          | |- SysState.sys_wf _ => exact SWF3
          | |- (_ <= _)%nat => apply Nat.le_refl
          | |- - 2 ^ 31 <= _ < 2 ^ 31 => exact ERRR3
          | |- 0 <= _ <= _ => lia
          | |- _ + gzgets_sitePSU.GZGETS_STACK_SU <= _ =>
              unfold SPD, gzgets_sitePSU.GZGETS_STACK_SU, ARM_STACK_SU, SU_DS_FRAME in *; lia
          | |- ?G => idtac "SU43_GZGETS_LEFT" G; fail 1
          end. }
      cbv beta. intros [out g'] d4 st4 ms4 (PO4 & EA4 & ZX4 & AN4 & SO4).
      cbn [fst snd] in EA4, ZX4, AN4.
      cbv beta iota zeta in PO4.
      destruct PO4 as (q0 & q1 & q2 & qa0 & qa1 & qa2 & qa3 & qa4 & qa5 & qa6 & qa7 & q3 & q4 & q5 & q6 & FR4 & fc4 & m4 & io4
                       & -> & FC4 & A04 & MC4 & PR4 & IO4 & OUT4).
      set (rv := match out with Some _ => SU_SC_IO | None => 0 end) in *.
      assert (A04' : qa0 = Z_to_bv 64 rv) by (unfold rv; destruct out; exact A04).
      clear A04. subst qa0.
      assert (RVR : 0 <= rv < 2^64) by (unfold rv, SU_SC_IO; destruct out; lia).
       
      assert (PC3 : d_pc d3 <= d_fe d3) by (destruct ROOM3 as (RP & _); exact RP).
      assert (AN34 : d_alloc_n d3 <= d_alloc_n d4 <= d_alloc_n d3 + 8).
      { rewrite AN4, TKR. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
        destruct ROOM3 as (_ & RM2 & _). unfold ARM_TICKS_MAX in RM2.
        pose proof (vw_alloc_n _ WF3) as ANR.
        rewrite ticks_small43 by first [solve [clear - ANR RM2 NTR; lia] | lia]. lia. }
      assert (MF34 : mf 8 d3 d4).
      { clear - ZX4 AN34 PC3. clearbody d3. unfold ZliftSExitP.zexit_shape in ZX4. rewrite ZX4.
        constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity). }
      assert (DH43 : d_h d4 = d_h d3) by (clear - ZX4; clearbody d3; unfold ZliftSExitP.zexit_shape in ZX4; rewrite ZX4; reflexivity).
      assert (OB43 : d_out_bytes d4 = d_out_bytes d3)
        by (clear - ZX4; clearbody d3; unfold ZliftSExitP.zexit_shape in ZX4; rewrite ZX4; reflexivity).
       
      cbv beta iota.
      unfold ZArmsGen.hstore.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_modify_bind. cbv beta.
      set (d5 := sd_h d4 (set_nthN slot (d_h d4) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |})) in *.
      assert (MF45 : mf 0 d4 d5).
      { assert (PC4 : d_pc d4 <= d_fe d4)
          by (pose proof (mf_pc _ _ _ MF34) as MPC; pose proof (mf_fe _ _ _ MF34) as MFE;
              first [solve [clear - PC3 MPC MFE; lia] | lia]).
        clear - PC4. subst d5. destruct d4; constructor; cbn in *; try reflexivity; try lia; try (exists []; reflexivity). }
      destruct (proj1 (MemInvSUc_NL librep hp F d5 st4 m4 c3) MC4) as (LA4 & LBL4 & MNL4 & LR4).
      pose proof MNL4 as (V4 & REL4 & WF4 & CH4 & SCR4 & HP4 & BRK4 & AEF4 & SO4' & PAY4 & CFG4 & B14 & B24 & B34 & ERR4
                          & SOP4 & PRE4 & SYS4 & SB4 & MEMI4 & ST4 & AUX4 & GZB4).
       
      assert (HPG5 : h_p (nthN slot (d_h d5) h_empty) = Some (ZO_gz g')).
      { change (d_h d5) with (set_nthN slot (d_h d4) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |}).
        rewrite nthN_nth, set_nthN_set_nth, nth_set_nth_same; [reflexivity|].
        rewrite DH43. pose proof (vw_h_len _ WF3) as HL. first [solve [clear - HL SL; lia] | lia]. }
      destruct (LR_KINDS m4 d5 (pws c3) LA4 LBL4 LR4) as (_ & KG4 & _).
      pose proof (KG4 slot g' SL HPG5) as HINV5.
      change (pws c3) with (pws c) in HINV5. rewrite <- PVE in HINV5.
      pose proof HINV5 as (GZR5 & _ & _).
      destruct (gzrep_gzerror_cells43 psegsUS _ _ m4 _ pv g' GZR5 ltac:(lia)) as (msg & GEC4).
      pose proof (GzqRepCellsP.gzrep_gzeof_cells psegsUS _ _ m4 _ pv g' GZR5 ltac:(lia)) as GEOF4.
      assert (MD5 : GzStateS.gz_mode g' = GzStateS.GZ_READ \/ GzStateS.gz_mode g' = GzStateS.GZ_WRITE).
      { destruct GZR5 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                          & _ & _ & _ & _ & _ & _ & _ & _ & _ & MD & _).
        exact MD. }
      assert (MODE5 : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g') = true).
      { unfold GzqLeaf.gz_mode_ok. destruct MD5 as [-> | ->]; [reflexivity| apply orb_true_r]. }
      assert (PHI : pv + 248 <= SPD + 128).
      { destruct GZR5 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                          & BI & _). destruct BI as (k & Lk & Ak & Sk).
        pose proof (LibBlkMap.bmap_In _ _ _ _ Lk) as KIN.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4
                      (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror KIN))))) as (R1 & R2 & R3 & R4 & _).
        clear - R1 R2 R3 R4 Ak Sk SPA. lia. }
       
      assert (PR04 : presSU F (winArmSU F) m m4) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PRA3| exact PR4]).
      assert (CSV : Z.of_nat (cells_size (map C8 sv)) = 104) by (rewrite cells_size_map_C8_43, LSV; reflexivity).
      assert (SV4 : rw_cells psegsUS m4 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_hnO.rw_cells_presSU_keepO F (winArmSU F) m m4);
          [ exact SV
          | exact PR04
          | first [ solve [unfold SPD, SU_DS_SAVES_OFF; clear - A16; lia] | unfold SPD, SU_DS_SAVES_OFF; lia ]
          | rewrite CSV;
            first [ solve [unfold SPD; clear - ATR AB47; unfold SU_DS_SAVES_OFF, SU_DS_FRAME, SU_TR_FRAME in *; lia]
                  | unfold SPD, SU_DS_SAVES_OFF, SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia ]
          | ].
        intros a Ha X. rewrite CSV in Ha. unfold SPD in Ha.
        unfold winArmSU, winVSU, winDSU, SU_DS_SAVES_OFF, SU_V_OFF, SU_DS_FRAME in *. destruct X as [X|X]; lia. }
      destruct (stk_split psegsUS m4 (ac_lo F) (SPD + 248) (ac_sp F) ST4
                  ltac:(unfold SPD, ARM_STACK_SU, SU_DS_FRAME in *; lia)) as [STA4 _].
      destruct (stk_carve psegsUS m4 (ac_lo F) (SPD + 248) 248 STA4
                  ltac:(unfold SPD, ARM_STACK_SU, SU_DS_FRAME in *; lia)) as [_ (loc4 & LOC4)].
      replace (SPD + 248 - Z.of_nat 248) with SPD in LOC4 by lia.
      destruct (locals_C4_43 psegsUS m4 _ loc4 LOC4) as (lx & ly & lw & Llx & Lly & SPL4).
      assert (CW4 : rw_cells psegsUS m4 (SPD + 128) [C4 lw]).
      { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m4 _ _ 1 1 SPL4) as X. cbn in X. exact X. }
       
      rewrite (ret_pc_even S43_RET_GZS) by (unfold S43_RET_GZS; cbn; lia).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
      eapply (ss43_s3 _ SPD rv _ _ lw m4); [exact RVR| exact MEMI4| exact CW4|].
      intros m5 CW5 MU5 WM5 MI5.
      assert (GEC5 : GzqLeaf.gzerror_cells psegsUS m5 pv (GzStateS.gz_mode g') (GzStateS.gz_err g') msg).
      { destruct GEC4 as (GE1 & GE2 & GE3 & GE4 & GE5 & GC1 & GC2 & GC3).
        split; [exact GE1|]. split; [exact GE2|]. split; [exact GE3|]. split; [exact GE4|]. split; [exact GE5|].
        split; [eapply (rw_cells_transport psegsUS); [exact GC1| exact MU5| exact WM5| cbn [disjoint_from cells_size csize]; lia]|].
        split; [eapply (rw_cells_transport psegsUS); [exact GC2| exact MU5| exact WM5| cbn [disjoint_from cells_size csize]; lia]|].
        eapply (rw_cells_transport psegsUS); [exact GC3| exact MU5| exact WM5| cbn [disjoint_from cells_size csize]; lia]. }
      eapply (GzqLeafPfU.gzerror_stmtSU_proof _ pv (SPD + 128) (GzStateS.gz_mode g') (GzStateS.gz_err g') msg m5 _ _).
      { exact MI5. }
      { right. split; [exact GEC5| unfold GzHandleSU.gz_ptrU; exact PTR]. }
      { right.
        split; [first [ solve [clear - SPA AR ALO ARS ATR AB47 A16; unfold SPD, ARM_STACK_SU, SU_DS_FRAME in *; lia]
                      | unfold SPD, ARM_STACK_SU, SU_DS_FRAME in *; lia ]|].
        split; [first [ solve [clear - SPA AR ALO ARS ATR AB47 A16; unfold SPD, SU_DS_FRAME, SU_TR_FRAME in *; lia]
                      | unfold SPD, SU_DS_FRAME, SU_TR_FRAME in *; lia ]|].
        split; [unfold SPD, SU_DS_FRAME; clear - A16; Z.div_mod_to_equations; lia|].
        split; [exists (Z_to_bv 64 0); exact CW5| right; lia]. }
      { intros e11 e12 e13 NS. exfalso. unfold GzqLeaf.gzerror_stores in NS. rewrite MODE5 in NS.
        rewrite (proj2 (Z.eqb_neq pv 0)) in NS by lia.
        rewrite (proj2 (Z.eqb_neq (SPD + 128) 0)) in NS
          by first [ solve [clear - SPA AR ALO ARS ATR AB47 A16; unfold SPD, ARM_STACK_SU, SU_DS_FRAME in *; lia]
                   | unfold SPD, ARM_STACK_SU, SU_DS_FRAME in *; lia ].
        cbn in NS. discriminate NS. }
      intros m6 e11 e12 e13 STO CE6 MU6 WM6 MI6.
      replace (SPD + 128 + 4) with (SPD + 132) in MU6 by lia.
      assert (MU46 : munch [(SPD + 128, SPD + 132)] m4 m6) by (eapply munch_trans; [exact MU5 | exact MU6]).
      assert (WM46 : wmono psegsUS m4 m6) by (eapply wmono_trans; [exact WM5 | exact WM6]).
       
      rewrite (ret_pc_even S43_RET_GZERR) by (unfold S43_RET_GZERR; cbn; lia).
      pose proof GEC5 as (_ & _ & _ & ER5 & _). unfold GzStateS.gz_s32 in ER5.
      eapply (ss43_s4 _ SPD (GzStateS.gz_err g')); [exact ER5| exact MI6| exact CE6|].
      assert (GEOF6 : GzqLeaf.gzeof_cells psegsUS m6 pv (GzStateS.gz_mode g') (GzStateS.gz_past g')).
      { destruct GEOF4 as (GF1 & GF2 & GF3 & GF4 & GFC1 & GFC2).
        split; [exact GF1|]. split; [exact GF2|]. split; [exact GF3|]. split; [exact GF4|].
        split; [eapply (rw_cells_transport psegsUS); [exact GFC1| exact MU46| exact WM46| cbn [disjoint_from cells_size csize]; lia]|].
        eapply (rw_cells_transport psegsUS); [exact GFC2| exact MU46| exact WM46| cbn [disjoint_from cells_size csize]; lia]. }
      pose proof GEOF6 as (_ & _ & _ & PS6 & _). unfold GzStateS.gz_s32 in PS6.
      eapply (GzqLeafPfU.gzeof_stmtSU_proof _ pv (GzStateS.gz_mode g') (GzStateS.gz_past g') m6 _ _).
      { exact MI6. }
      { right. split; [exact GEOF6| unfold GzHandleSU.gz_ptrU; exact PTR]. }
      intros y11' y12'.
      rewrite (ret_pc_even S43_RET_GZEOF) by (unfold S43_RET_GZEOF; cbn; lia).
      rewrite (eof_val43 pv g') by lia.
      rewrite <- (errnum_valid43 g' MD5).
      replace (if rv =? 0 then 1 else 0) with (match out with None => 1 | Some _ => 0 end)
        by (unfold rv; destruct out; reflexivity).
       
      eapply (ss43_s5 _ SPD).
      apply evt_done.
       
      assert (ST6 : stk psegsUS m6 (ac_lo F) (ac_sp F)).
      { destruct (stk_split psegsUS m4 (ac_lo F) (SPD + 128) (ac_sp F) ST4
                    ltac:(unfold SPD, ARM_STACK_SU, SU_DS_FRAME in *; lia)) as [SA7 SB7].
        destruct (stk_split psegsUS m4 (SPD + 128) (SPD + 132) (ac_sp F) SB7
                    ltac:(unfold SPD, SU_DS_FRAME; lia)) as [_ SC7].
        pose proof (stk_of_rw_cells psegsUS m6 _ _ CE6) as SM7. rewrite cells_size_C4_43 in SM7.
        replace (SPD + 128 + 4) with (SPD + 132) in SM7 by lia.
        eapply (stk_merge psegsUS m6 (ac_lo F) (SPD + 128) (ac_sp F));
          [ eapply (stk_transport_disjoint psegsUS); [exact SA7 | exact MU46 | exact WM46 | cbn [disjoint_from]; lia]
          | eapply (stk_merge psegsUS m6 _ (SPD + 132) (ac_sp F));
              [ exact SM7
              | eapply (stk_transport_disjoint psegsUS); [exact SC7 | exact MU46 | exact WM46 | cbn [disjoint_from]; lia]
              | unfold SPD, SU_DS_FRAME; lia ]
          | unfold SPD, ARM_STACK_SU, SU_DS_FRAME in *; lia ]. }
      assert (V6 : VAT psegsUS m6 (ac_sp F + SU_V_OFF) c3).
      { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V4 | exact MU46 | exact WM46 |].
        rewrite vcells_size. cbn [disjoint_from]. unfold SPD, SU_V_OFF, SU_DS_FRAME; lia. }
      assert (MCI6 : MemInvSUc librep hp F d5 st4 m6 c3).
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d5 d5 st4 m4 m6 [(SPD + 128, SPD + 132)] c3 c3);
          first [ exact AOK | exact MC4 | exact MU46 | exact WM46 | exact MI6 | exact ST6 | exact V6 | exact REL4
                | exact WF4 | reflexivity | apply Z.le_refl
                | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow; repeat constructor; cbn; unfold SPD, ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF in *; lia)
                | (match goal with |- ?G => idtac "SU43_MCI6_LEFT" G end; fail 1) ]. }
       
      assert (LX6 : rw_cells psegsUS m6 SPD [CB 128 lx]).
      { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m4 _ _ 0 1 SPL4) as X. cbn in X. rewrite ?Z.add_0_r in X.
        eapply (rw_cells_transport psegsUS); [exact X| exact MU46| exact WM46| cbn [cells_size csize disjoint_from]; lia]. }
      assert (LY6 : rw_cells psegsUS m6 (SPD + 132) [CB 116 ly]).
      { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m4 _ _ 2 1 SPL4) as X. cbn in X.
        eapply (rw_cells_transport psegsUS); [exact X| exact MU46| exact WM46| cbn [cells_size csize disjoint_from]; lia]. }
      assert (LOC6 : rw_cells psegsUS m6 SPD [CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g')) ++ ly)]).
      { apply locals_merge43; [exact Llx| exact Lly|].
        apply (proj2 (Startup_kit.rw_cells_app psegsUS m6 _ [CB 128 lx] [C4 (Z_to_bv 64 (GzStateS.gz_err g')); CB 116 ly])).
        split; [exact LX6|].
        apply (proj2 (Startup_kit.rw_cells_app psegsUS m6 _ [C4 (Z_to_bv 64 (GzStateS.gz_err g'))] [CB 116 ly])).
        split.
        - match goal with |- rw_cells _ _ ?A _ => replace A with (SPD + 128) by (cbn; lia) end. exact CE6.
        - match goal with |- rw_cells _ _ ?A _ => replace A with (SPD + 132) by (cbn; lia) end. exact LY6. }
      assert (SV6 : rw_cells psegsUS m6 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
      { eapply (rw_cells_transport psegsUS); [exact SV4| exact MU46| exact WM46| rewrite CSV; cbn [disjoint_from]; unfold SU_DS_SAVES_OFF; lia]. }
      assert (FR6 : rw_cells psegsUS m6 SPD ([CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g')) ++ ly)] ++ map C8 sv)).
      { apply (proj2 (Startup_kit.rw_cells_app psegsUS m6 _ _ _)). split; [exact LOC6|].
        match goal with |- rw_cells _ _ ?A _ =>
          replace A with (SPD + SU_DS_SAVES_OFF) by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; lia) end.
        exact SV6. }
       
      set (nl := match out with None => 1 | Some _ => 0 end) in *.
      assert (NLR : -2^31 <= nl < 2^31) by (unfold nl; destruct out; lia).
      assert (ERR : -2^31 <= GzqS.gz_errnum g' < 2^31) by (rewrite (errnum_valid43 g' MD5); exact ER5).
      assert (EOFR : -2^31 <= GzqS.gzeof_m g' < 2^31) by (unfold GzqS.gzeof_m; destruct (_ =? _); lia).
      assert (OB5 : d_out_bytes d5 + 239 < 2^63).
      { change (d_out_bytes d5) with (d_out_bytes d4). rewrite OB43.
        destruct ROOM3 as (_ & _ & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. lia. }
       
      eapply implMD_bind.
      { eapply (NOTE librep hp LR_FRAME LR_VM towrite_proof_r2_proof.towrite_proof_r2 F SPD d5 st4 m6 c3
                  SU_A43_note.ZF_gz_gets43
                  (SU_A43_note.gg43_line n nl (GzqS.gz_errnum g') (GzqS.gzeof_m g'))
                  (SU_A43_note.gg43_args n nl (GzqS.gz_errnum g') (GzqS.gzeof_m g'))
                  S43_FMT [] ([CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g')) ++ ly)] ++ map C8 sv));
          [ exact AOK
          | exact MCI6
          | exact FR6
          | rewrite (frame_size43 _ sv LSV);
            first [ solve [clear - SPA AR ALO ARS ATR AB47 A16; unfold SPD, SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; lia]
                  | unfold SPD, SU_DS_FRAME in *; lia ]
          | unfold SPD, SU_DS_FRAME; clear - A16; lia
          | first [ solve [unfold SPD; apply Z.le_refl] | lia ]
          | first [ solve [clear - SPA AR ALO ARS ATR AB47 A16; unfold SPD, SU_VNOTE_DEPTH, ARM_STACK_SU, SU_DS_FRAME in *; lia]
                  | unfold SPD, SU_VNOTE_DEPTH, ARM_STACK_SU, SU_DS_FRAME in *; lia ]
          | cbn [u64s map app concat]; apply bytes_at_nil;
            first [ solve [clear - SPA AR ALO ARS ATR AB47 A16; unfold SPD, SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia]
                  | unfold SPD, SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia ]
          | exact SU_A43_note.gg43_fmt_static
          | apply SU_A43_note.gg43_args_static; first [ solve [clear - NR NLR ERR EOFR; lia] | lia ]
          | apply SU_A43_note.gg43_renders; first [ solve [clear - NR NLR ERR EOFR; lia] | lia ]
          | apply SU_A43_note.gg43_fp_calls
          | apply SU_A43_note.gg43_line_len
          | apply SU_A43_note.gg43_line_bytes
          | unfold zlength; cbn [length Z.of_nat];
            first [ solve [clear - SPA AR ALO ARS ATR AB47 A16; unfold SPD, SU_V_OFF, SU_DS_FRAME, SU_TR_FRAME in *; lia]
                  | unfold SPD, SU_V_OFF, SU_DS_FRAME; lia ]
          | exact OB5
          | exact FC4 ]. }
      cbv beta. intros [] d8 st8 ms8 PO8.
      destruct PO8 as (o0 & o1 & o2 & p0 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & o3 & o4 & o5 & o6 & FR8 & fc8 & m8 & -> & FC8 & Ed8
                       & MC8 & FRM8 & PR68 & MU8 & WM8).
      cbn [snd] in Ed8, MC8.
       
      assert (PC5 : d_pc d5 <= d_fe d5)
        by (pose proof (mf_pc _ _ _ MF45) as MPC5; pose proof (mf_fe _ _ _ MF45) as MFE5;
            first [solve [clear - MPC5 MFE5; lia] | lia]).
      pose proof (SU_A43_note.gg43_line_len n nl (GzqS.gz_errnum g') (GzqS.gzeof_m g')) as LL1.
      assert (MF58 : mf 1 d5 d8) by (rewrite Ed8; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf; [lia| exact PC5]).
      assert (MF08 : mf (0 + 0 + 8 + 0 + 1) d d8).
      { eapply mf_trans; [| exact MF58| lia| lia]. eapply mf_trans; [| exact MF45| lia| lia].
        eapply mf_trans; [exact MF03| exact MF34| lia| lia]. }
      assert (PC8 : d_pc d8 <= d_fe d8)
        by (pose proof (mf_pc _ _ _ MF58) as MPC8; pose proof (mf_fe _ _ _ MF58) as MFE8;
            first [solve [clear - MPC8 MFE8; lia] | lia]).
       
      assert (KB : forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < SPD).
      { intros b a Hb Hr. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 (in_or_app _ _ _ (or_introl Hb)))
          as (_ & _ & _ & R4 & _). clear - R4 Hr SPA. lia. }
      assert (GT : GLOBALS_TOP <= SPD) by (clear - SPA AL; unfold GLOBALS_TOP in *; lia).
      assert (PR46 : presSU F (winArmSU F) m4 m6).
      { eapply presSU_of_munchG43; [exact KB| exact GT| exact MU46| exact WM46|].
        apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. intros q Hq.
        split; [right; unfold winDSU, SU_DS_SAVES_OFF; fold SPD; clear - Hq; lia| clear - Hq; lia]. }
      assert (PR08 : presSU F (winArmSU F) m m8).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [| eapply presSU_monoG43; [exact PR68| intros q X; left; exact X]].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR04| exact PR46]. }
      pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) FRM8) as [LOC8 SV8].
      match type of SV8 with rw_cells _ _ ?A _ =>
        replace A with (SPD + SU_DS_SAVES_OFF) in SV8 by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; lia) end.
      assert (RVE : rv = match out with Some _ => SU_SC_IO | None => 0 end) by reflexivity.
      clearbody rv nl.
       
      rewrite (ret_pc_even S43_RET_NOTE) by (unfold S43_RET_NOTE; cbn; lia).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
      eapply (ss43_s6 _ SPD rv m8 FR8 fc8); [exact RVR| |].
      +  
        intros RZ. apply evt_done.
        destruct out as [l|]; [exfalso; rewrite RVE in RZ; unfold SU_SC_IO in RZ; lia|].
        cbv beta iota. apply implMD_ret. apply evt_done.
        unfold arm_postSU. do 31 eexists.
        split; [reflexivity|]. split; [exact FC8|]. split; [unfold DSL_LIBERR; lia|].
        split; [eexists; exact MC8|]. split; [exact SV8|]. split; [exact LOC8|]. split; [exact PR08|].
        apply (mf_arm_frame _ d d8 MF08). unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia.
      +  
        intros RNZ.
        destruct out as [l|]; [| exfalso; apply RNZ; rewrite RVE; reflexivity].
        subst rv. cbv beta iota.
        rewrite <- EA4 in EQR.
        assert (ENT43 : GzGrowS.gz_entry g) by exact (conj CLO (fun M => conj (RWQ M) (conj (RUI M) (RWB M)))).
        assert (GB43 : GzStateS.gz_bytes_ok g)
          by (pose proof HINV as (GZR3 & _); exact (gzrep_bytes_ok43 _ _ _ _ _ _ _ GZR3)).
        destruct (GzGetsOut43.gzgets_out43 g GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) n (ZHooksS.gs0 d3) (Some l, g') gh'
                    ENT43 GB43 SWF3 ltac:(first [solve [clear - NR; lia] | lia]) EQR l eq_refl) as (LB & L0 & LN).
        pose proof MC8 as (LA8 & LBL8 & V8 & REL8 & WF8 & CH8 & SCR8 & HP8 & BRK8 & LR8 & AEF8 & SO8 & PAY8 & CFG8 & IB18
                           & IB28 & IB38 & ERR8 & UP8 & UR8 & SYS8 & SB8 & MEMI8 & ST8 & AUX8 & GZB8).
        assert (SCIO_LO : SU_SC_IO + 32769 <= ac_lo F) by (unfold SU_SC_IO; first [solve [clear - ALO AR AL; lia] | lia]).
        assert (IMG : AddrUS.d___stdout_FILE + 232 <= SU_SC_IO
                      /\ SU_SC_IO + 32769 <= addr! (AddrUS.d_stdout__buf + 0x8)) by (unfold SU_SC_IO; vm_compute; split; discriminate).
        assert (LNB : Z.of_nat (length (to_bytes l)) <= 32768)
          by (unfold to_bytes; rewrite length_map; first [solve [clear - LN NR; lia] | lia]).
        assert (OUT8 : bytes_at psegsUS m8 SU_SC_IO (to_bytes l)).
        { eapply (bytes_at_transport psegsUS); [| exact MU8|].
          - eapply (bytes_at_transport psegsUS);
              [ exact OUT4
              | exact MU46
              | cbn [disjoint_from];
                first [ solve [clear - SCIO_LO LNB ARS; unfold SPD, ARM_STACK_SU, SU_DS_FRAME in *; lia]
                      | unfold SPD in *; lia ] ].
          - unfold note_siteGSU.noteW_GSU. cbn [disjoint_from].
            first [ solve [clear - SCIO_LO IMG LNB ARS; unfold SPD, SU_V_OFF, ARM_STACK_SU, SU_DS_FRAME in *; lia]
                  | (match goal with |- ?G => idtac "SU43_OUT8_LEFT" G end; fail 1) ]. }
        destruct (proj1 SB8) as [io8 IO8].
        destruct (scio_str43 m8 SU_SC_IO io8 l IO8 OUT8 L0 ltac:(first [solve [clear - LN NR; lia] | lia])
                    ltac:(unfold SU_SC_IO; reflexivity))
          as (slack & BSL & SLB).
        set (p := firstn (DeflateApi2.zstrlen l) l) in *.
        assert (PB : Forall (fun b => 0 <= b < 256) p).
        { eapply Forall_impl; [| exact (zstrlen_nz43 l LB)]. cbv beta. intros; lia. }
        assert (PL : Z.of_nat (length p) <= 32768)
          by (unfold p; rewrite length_firstn; first [solve [clear - LN NR; lia] | lia]).
         
        eapply evt_mono.
        { apply (strlen_spec_r2_proof.strlen_spec_r2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m8
                   (to_bytes p) slack);
            [ rewrite unsigned_small43 by (unfold SU_SC_IO; lia); exact BSL
            | exact (nonul43 p (zstrlen_nz43 l LB))
            | rewrite unsigned_small43 by (unfold SU_SC_IO; lia); exact SLB
            | exact MEMI8 ]. }
        intros ms9 (q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & q8' & q9' & q10' & q11' & q12' & q13' & m9 & -> & MU9 & WM9
                    & MI9 & BS9).
        rewrite (ret_pc_even S43_RET_STRLEN) by (unfold S43_RET_STRLEN; cbn; lia).
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'. apply ss43_s7. apply evt_done.
        assert (TR9 : forall A cs, rw_cells psegsUS m8 A cs -> rw_cells psegsUS m9 A cs)
          by (intros A0 cs H; eapply (rw_cells_transport psegsUS); [exact H| exact MU9| exact WM9| cbn; exact I]).
        match type of MC8 with MemInvSUc _ _ _ _ _ _ ?cc => set (c8 := cc) in MC8, V8, REL8, WF8 end.
        assert (MC9 : MemInvSUc librep hp F d8 st8 m9 c8).
        { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d8 d8 st8 m8 m9 [] _ _);
            first [ exact AOK | exact MC8 | exact MU9 | exact WM9 | exact MI9 | exact REL8 | exact WF8 | reflexivity
                  | apply Z.le_refl | apply N.le_refl | apply Nat.le_refl
                  | (eapply (stk_transport_disjoint psegsUS); [exact ST8| exact MU9| exact WM9| cbn; exact I])
                  | (unfold VAT in *; apply TR9; exact V8)
                  | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow; repeat constructor)
                  | (match goal with |- ?G => idtac "SU43_MC9_LEFT" G end; fail 1) ]. }
        assert (FR9 : rw_cells psegsUS m9 SPD ([CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g')) ++ ly)] ++ map C8 sv))
          by (apply TR9; exact FRM8).
        assert (BSP : bytes_at psegsUS m9 SU_SC_IO (to_bytes p)).
        { rewrite unsigned_small43 in BS9 by (unfold SU_SC_IO; lia). apply bytes_at_app in BS9. exact (proj1 BS9). }
        assert (OB8 : d_out_bytes d8 + 239 < 2^63).
        { pose proof (mf_out_bytes _ _ _ MF08) as O8.
          destruct ROOM as (_ & _ & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3.
          first [solve [clear - O8 RM3; lia] | lia]. }
        assert (LP : Z.of_nat (length (to_bytes p)) = zlength p) by (unfold to_bytes, zlength; rewrite length_map; reflexivity).
        rewrite LP.
         
        eapply implMD_bind.
        { eapply (REPORT librep hp LR_FRAME LR_VM towrite_proof_r2_proof.towrite_proof_r2 F SPD d8 st8 m9 _
                    _ p S43_LINE SU_SC_IO 0 ([CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g')) ++ ly)] ++ map C8 sv));
            [ exact AOK
            | exact MC9
            | exact FR9
            | rewrite (frame_size43 _ sv LSV);
              first [ solve [clear - SPA AR ALO ARS ATR AB47 A16; unfold SPD, SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; lia]
                    | unfold SPD, SU_DS_FRAME in *; lia ]
            | unfold SPD, SU_DS_FRAME; clear - A16; lia
            | first [ solve [unfold SPD; apply Z.le_refl] | lia ]
            | first [ solve [clear - SPA AR ALO ARS ATR AB47 A16; unfold SPD, SU_VNOTE_DEPTH, ARM_STACK_SU, SU_DS_FRAME in *; lia]
                    | unfold SPD, SU_VNOTE_DEPTH, ARM_STACK_SU, SU_DS_FRAME in *; lia ]
            | exact SU_A43_note.gg43_what_static
            | cbn; lia
            | lia
            | exact PB
            | unfold u8ro, F_fmt_fp_lib.zb; exact BSP
            | unfold SU_SC_IO; first [solve [clear - PL; lia] | lia]
            | unfold zlength, SU_SC_IO; first [solve [clear - PL; lia] | lia]
            | exact OB8
            | exact FC8 ]. }
        cbv beta. intros [] d10 st10 ms10 PO10.
        destruct PO10 as (n0 & n1 & n2 & h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & n3 & n4 & n5 & n6 & FR10 & fc10 & m10 & -> & FC10
                          & Ed10 & MC10 & FRM10 & PR910 & MU10 & WM10).
        cbn [snd] in Ed10, MC10. subst d10.
        rewrite (ret_pc_even S43_RET_REPORT) by (unfold S43_RET_REPORT; cbn; lia).
        apply implMD_ret.
        eapply (ss43_s8 _ SPD m10 FR10 fc10).
        apply evt_done.
         
        match goal with
        | |- context [firstn 239 (report_line ?w ?e0 ?p0)] => set (l2 := firstn 239 (report_line w e0 p0)) in *
        | _ : context [firstn 239 (report_line ?w ?e0 ?p0)] |- _ => set (l2 := firstn 239 (report_line w e0 p0)) in *
        end.
        assert (LL2 : zlength l2 <= 239) by (unfold l2, zlength; rewrite length_firstn; first [solve [clear - NR; lia] | lia]).
        assert (MF810 : mf 1 d8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l2 d8)) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf; [exact LL2| exact PC8]).
        assert (MF010 : mf (0 + 0 + 8 + 0 + 1 + 1) d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l2 d8))
          by (eapply mf_trans; [exact MF08| exact MF810| lia| lia]).
        pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) FRM10) as [LOC10 SV10].
        match type of SV10 with rw_cells _ _ ?A _ =>
          replace A with (SPD + SU_DS_SAVES_OFF) in SV10 by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; lia) end.
        unfold arm_postSU. cbv beta iota.
        do 31 eexists.
        split; [reflexivity|]. split; [exact FC10|]. split; [cbv [DSL_OK]; lia|].
        split; [eexists; exact MC10|]. split; [exact SV10|]. split; [exact LOC10|].
        split; [| eapply mf_arm_frame; [exact MF010| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [| eapply presSU_monoG43; [exact PR910| intros q X; left; exact X]].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR08|].
        eapply presSU_of_munchG43; [exact KB| exact GT| exact MU9| exact WM9| apply Forall_nil].
  Qed.

  Theorem SU_A43_proof : SU_A43.SU_A43_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK43S BKK43S ERRNO_R GZGETS HGET0 LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME LR_KINDS
    LR_REFILE_GZ LR_VM LR_ZTINV NOTE REPORT Z43S.
    unfold SU_A43.SU_A43_stmt. eapply arm_stmtSUxB_of0; [exact su43_core | exact BK43S | exact BKK43S].
  Qed.
End SU43.
