(*                          (row AU_V1_HEAD,                  ; shared with              's AU_V5_SUB5, its        word;
   api r2          ASAN+UBSAN, lps         ): D17b/DUAU/Tr2/Sp/AVser_lib.v, module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AVser_lib = the ONE AU home of the serializer helpers that the     
   (AU_V1_HEAD) and the obj check (AU_V5_SUB5) share, under their 11-15 names, from the 11-15 ASan+UBSan text
   D17b/Both/DUA/Sp/A_fr_V2A.v (      Both, 0 replay lines): l.81-100 stk2_bytesA / stk_rw_joinA, l.1546-1547 stk1_bytesA
   (with A_fr_V0A.v l.58-69 rw_cells_skipV / rw_cells_takeV, which it uses), l.102-126 ser_trA /
   ser_close_eqA / ser_acc_lengthA / fnv64_rangeA, l.182-197 dinv_set_pcA / pws_nthA / ser_refusesA, l.791-827
   z_serD_evalA / z_serD_refuseA, l.1472-1491 vnote_out_bytesA / vnote_keepsA / liveA0_rel, l.1432-1453 + l.1550-1560
   XAobj / XAobj_step / XAobj_noteA (Section FrXA, its one hypothesis EKP = 11-15 l.273-274); the 11-15 A_tr_V3A.v
   l.43-49 obj_closeA / wz_modV (the close of S.h, which the obj and      walks both compute;      its one AU home); the
   11-15 A_tr_V2A.v l.50-55 liveA_hit / liveA_count / liveA_count_range and A_tr_V4A.v l.44-45 snez_liveA (the live count;
            's AU live arm keeps its own live_* from P_tr_Vc, a different constant, its        word).
   r2 changes (counted, nothing else):
   - module paths: D17b/DUAU/DAUImg for Both/DUA/DAImg; the AU vocabulary D17b/DUAU/Tr2/{ArmStmtA, D6A}; the AU ASpMach
     D17b/DUAU/Tr2/Sp/ASpMach (            ,                      ) for the stream functions; DslSpec.DslZlibDA's AU target;
   - pws_nthA by nthN_nth and Z2N.id (             's ASan form), not by A_hsiteA.Z_nat_NA;
   - z_serD_evalA / z_serD_refuseA: Section FrSerA over the target's six variables only (11-15: inside FrV2A).
   One Section hypothesis, EKP (Section FrXA, word for word the 11-15 one over the AU vocabulary); no other.
   Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells DState ArmSpecA DslRunD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DslZlibD DslZlibDA DslMonad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require VmRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA ASpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpMach.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpKit.   (* dvcbnA *)

Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).

(** stacked words as the note site reads them (11-15 A_fr_V2A.v l.81-83) *)
Lemma stk2_bytesA : forall `{rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} m A w0 w1,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 w0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 w1)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m A (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s [Z_to_bv 64 w0; Z_to_bv 64 w1]).
Proof. intros rc m A w0 w1 [[_ B] _]. exact B. Qed.

(** one slot cell out of a cell list (11-15 A_fr_V0A.v l.58-69, A_fr_FL's rw_cells_skipA / rw_cells_takeA) *)
Lemma rw_cells_skipV : forall `{rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} m A cs k,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A cs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size (firstn k cs))) (skipn k cs).
Proof.
  intros rc m A cs k H. rewrite <- (firstn_skipn k cs) in H.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app in H. exact (proj2 H).
Qed.
Lemma rw_cells_takeV : forall `{rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} m A cs k,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A cs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A (firstn k cs).
Proof.
  intros rc m A cs k H. rewrite <- (firstn_skipn k cs) in H.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app in H. exact (proj1 H).
Qed.

(** one stacked word (11-15 A_fr_V2A.v l.1546-1547) *)
Lemma stk1_bytesA : forall `{rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} m A w cs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w :: cs) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m A (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s [w]).
Proof. intros rc m A w cs H. destruct (rw_cells_takeV m _ _ 1 H) as [[_ B] _]. exact B. Qed.

(** the stack fact below some cells, extended over them (11-15 A_fr_V2A.v l.86-100) *)
Lemma stk_rw_joinA : forall `{rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} m lo A cs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk psegs m lo A -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A cs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk psegs m lo (A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs)).
Proof.
  intros rc m lo A cs (T0 & T1 & T2) [[Hwf (B0 & B1 & B2)] (W0 & W1 & W2)].
  rewrite cells_bytes_length in B1 by exact Hwf.
  split; [exact T0|]. split; [exact W1|]. intros a Ha.
  destruct (Z_lt_le_dec a A) as [LT|GE]; [apply T2; lia|].
  split; [replace a with (A + (a - A)) by lia; apply W2; lia|].
  assert (LB : (Z.to_nat (a - A) < Datatypes.length (cells_bytes cs))%nat) by (rewrite cells_bytes_length by exact Hwf; lia).
  pose proof (B2 _ LB) as B. rewrite Z2Nat.id in B by lia. replace (A + (a - A)) with a in B by lia.
  destruct (nth_error (cells_bytes cs) (Z.to_nat (a - A))) as [bb|] eqn:NE.
  - exists bb. exact B.
  - apply nth_error_None in NE. lia.
Qed.

(** the obj /      close of S.h: (h ^ trunc) * the FNV prime (11-15 A_tr_V3A.v l.43-49) *)
Definition obj_closeA (h t : Z) : Z := (Z.lxor h t * 1099511628211) mod 2^64.

Lemma wz_modV : forall x, Z_to_bv 64 (x mod 2^64) = Z_to_bv 64 x.
Proof.
  intros x. rewrite <- (Z_to_bv_land64 x). f_equal. change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_ones by lia. reflexivity.
Qed.

(** ser_close, opened (11-15 A_fr_V2A.v l.102-126; never [change] / [cbn] a term holding [Z.to_nat 4194304]) *)
Definition ser_trA (stream : list Z) : Z := if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength stream <=? 4194304 then 0 else 1.

Lemma ser_close_eqA : forall (stream : list Z),
  sr_n (ser_close OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz stream) = lengthN (@firstn Z (Z.to_nat 4194304) stream)
  /\ sr_h (ser_close OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz stream) = obj_closeA (fnv64 (@firstn Z (Z.to_nat 4194304) stream)) (ser_trA stream)
  /\ sr_trunc (ser_close OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz stream) = negb (zlength stream <=? 4194304).
Proof.
  intros stream. unfold ser_close, ser_trA. rewrite lsplitN_firstn_skipn. cbn [DSL_SER_MAX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz].
  replace (N.to_nat 4194304) with (Z.to_nat 4194304) by lia.
  assert (T : match @skipn Z (Z.to_nat 4194304) stream with [] => false | _ :: _ => true end = negb (zlength stream <=? 4194304)).
  { unfold zlength. pose proof (length_skipn (Z.to_nat 4194304) stream) as L.
    destruct (skipn (Z.to_nat 4194304) stream) as [|x l] eqn:E; cbn [Datatypes.length] in L;
      destruct (Z.leb_spec (Z.of_nat (Datatypes.length stream)) 4194304); try reflexivity; exfalso; lia. }
  cbn [sr_n sr_h sr_trunc]. unfold DslBytes.byte in *. rewrite T. split; [reflexivity|]. split; [| reflexivity].
  unfold obj_closeA. rewrite fnv_step_spec. unfold fnv_prime, DslBytes.two64.
  destruct (zlength stream <=? 4194304); cbn [negb]; reflexivity.
Qed.

Lemma ser_acc_lengthA : forall (stream : list Z),
  zlength (@firstn Z (Z.to_nat 4194304) stream) <= 4194304 /\ zlength (@firstn Z (Z.to_nat 4194304) stream) <= zlength stream.
Proof. intros stream. unfold zlength. rewrite length_firstn. lia. Qed.

Lemma fnv64_rangeA : forall l, 0 <= fnv64 l < 2^64.
Proof. intros l. unfold fnv64. apply fnv_fold_range. unfold fnv_basis. lia. Qed.

(** a VM step that only moves pc keeps the D-state invariant (11-15 A_fr_V2A.v l.182-187) *)
Lemma dinv_set_pcA : forall (d : DS) q, dinv d -> d_pc d <= q <= d_fe d -> dinv (sd_pc d q).
Proof.
  intros d q DI R. destruct DI as [W L A H0 HB HID]. constructor; [| exact L| exact A| exact H0| exact HB| exact HID].
  destruct W; constructor; dvcbnA; try assumption. lia.
Qed.

(** the slot's word in the serializer's argument (11-15 A_fr_V2A.v l.189-193; the nat step as              's) *)
Lemma pws_nthA : forall c i kd p n, nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n) -> 0 <= i ->
  nthN (Z.to_N i) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.pws c) 0 = p.
Proof.
  intros c i kd p n NTH Hi. rewrite nthN_nth. replace (N.to_nat (Z.to_N i)) with (Z.to_nat i) by lia.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.pws.
  apply nth_error_nth. rewrite (map_nth_error _ _ _ NTH). reflexivity.
Qed.

(** patch 13's window refusal (11-15 A_fr_V2A.v l.195-196) *)
Definition ser_refusesA (o : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj) : bool :=
  match o with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_def _ ds => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.dslp_win13 ds | _ => false end.

(** the serializer's model step (11-15 A_fr_V2A.v l.791-827) over the AU target *)
Section FrSerA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z.
  Variable zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> list Z.
  #[local] Abbreviation TGT := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibDA.zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf).

  Lemma z_serD_evalA : forall kind (o : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj) (n : Z) (d : DS) st, ser_refusesA o = false ->
    exists stream,
      dtD_serialize TGT kind (Some o) n d st = mret (Some stream, d) st
      /\ ((exists bs, o = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_raw bs /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMach.ser_bytes_streamfA d o n = Some stream)
          \/ (exists bs, o = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_zbuf bs /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMach.ser_bytes_streamfA d o n = Some stream)
          \/ (exists z ds, o = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_def z ds /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMach.ser_def_streamfA zser_def d o n = Some stream)
          \/ (exists z ist, o = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_inf z ist /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMach.ser_inf_streamfA zser_inf d o n = Some stream)).
  Proof.
    intros kind o n d st RFS.
    destruct o as [bs|bs|z ds|z ist].
    - exists bs. split; [reflexivity|]. left. exists bs. split; reflexivity.
    - exists bs. split; [reflexivity|]. right; left. exists bs. split; reflexivity.
    - cbn [ser_refusesA] in RFS.
      exists (zser_def (d_t d) n z ds). split.
      + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibDA.zlib_targetDA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.zlib_targetD.
        cbn [dtD_serialize]. cbv beta iota delta [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.z_serD]. rewrite RFS. reflexivity.
      + right; right; left. exists z, ds. split; [reflexivity|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMach.ser_def_streamfA; rewrite RFS; reflexivity.
    - exists (zser_inf (d_t d) n z ist). split; [reflexivity|]. right; right; right. exists z, ist. split; reflexivity.
  Qed.

  Lemma z_serD_refuseA : forall RNG kind z ds n (d : DS) s Q ms,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.dslp_win13 ds = true ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
      (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.refuseD PStateA aptrA psa_so set_so_psa (option (list Z)) d) s
      (fun _ _ _ _ => False) ms ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (dtD_serialize TGT kind (Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_def z ds)) n d) s Q ms.
  Proof.
    intros RNG kind z ds n d s Q ms W H.
    assert (E : dtD_serialize TGT kind (Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_def z ds)) n d
                = @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.refuseD PStateA aptrA psa_so set_so_psa (option (list Z)) d).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibDA.zlib_targetDA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.zlib_targetD.
      cbn [dtD_serialize]. cbv beta iota delta [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.z_serD]. rewrite W. reflexivity. }
    rewrite E. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono; [exact H| intros a s' RNG' ms' []].
  Qed.
End FrSerA.

(** the live count over h (11-15 A_tr_V2A.v l.50-55; the     's state line and the live check) *)
Definition liveA_hit (kind : Z) (e : Z * Z * Z) : bool :=
  let '(k, _, _) := e in negb (k =? 0) && ((kind =? 0) || (k =? kind)).
Fixpoint liveA_count (kind : Z) (hs : list (Z * Z * Z)) : Z :=
  match hs with [] => 0 | e :: hs' => (if liveA_hit kind e then 1 else 0) + liveA_count kind hs' end.
Lemma liveA_count_range : forall kind hs, 0 <= liveA_count kind hs <= Z.of_nat (length hs).
Proof. induction hs as [|e hs IH]; cbn [liveA_count length]; [lia|]. destruct (liveA_hit kind e); lia. Qed.
(** the count loop's snez (11-15 A_tr_V4A.v l.44-45) *)
Lemma snez_liveA : forall hk, 0 <= hk -> Z.b2z (0 <? hk) = (if liveA_hit 0 (hk, 0, 0) then 1 else 0).
Proof. intros hk H. unfold liveA_hit. destruct (Z.ltb_spec 0 hk); destruct (Z.eqb_spec hk 0); cbn; lia. Qed.

(** the      state line's live count (11-15 A_fr_V2A.v l.1481-1491) *)
Lemma liveA0_rel : forall (hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop)
    (hs : list (handle OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj)) cs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.hs_rel hp hs cs -> Z.of_N (count_live hs) = liveA_count 0 cs.
Proof.
  intros hp. unfold count_live. induction hs as [|e hs IH]; intros [|[[k p] n] cs] HR;
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.hs_rel] in HR; try contradiction.
  - reflexivity.
  - destruct HR as [HR1 HR']. cbn in HR1. destruct HR1 as (Ek & _ & _ & En).
    specialize (IH cs HR'). rewrite stdpp.list_basics.list.filter_cons. cbn [liveA_count]. subst k. unfold liveA_hit.
    rewrite lengthN_length in IH |- *. destruct (h_kind e =? 0); cbn [negb andb orb Z.eqb].
    + destruct (decide (Is_true false)) as [HFF|?]; [destruct HFF|]. lia.
    + destruct (decide (Is_true true)) as [?|NE]; [| exfalso; apply NE; exact I]. cbn [length]. lia.
Qed.

(** a note's D-state (the AU note site's vnote_dA, 11-15 A_fr_V2A.v l.1472-1479) *)
Lemma vnote_out_bytesA : forall l (d : DS),
  d_out_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA false l d) = d_out_bytes d + zlength l.
Proof. intros l d. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA. destruct (d_terse d); [| destruct (262144 <? _)]; reflexivity. Qed.

Lemma vnote_keepsA : forall l (d : DS), let d' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA false l d in
  d_live d' = d_live d /\ d_arena d' = d_arena d /\ d_h d' = d_h d /\ d_blocks d' = d_blocks d /\ d_alloc_n d' = d_alloc_n d
  /\ d_n_fail d' = d_n_fail d.
Proof. intros l d. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA. cbv zeta. destruct (d_terse d); [| destruct (262144 <? _)]; repeat split. Qed.

(** the obj /      facts carried across the arm (11-15 A_fr_V2A.v l.1432-1453, l.1550-1560): the D-state invariant, the
    exit cells and the two free fake slots (classes 2 and 1) that the serializer's statements take *)
Section FrXA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable librep : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> DS -> list Z -> list (aptrA * Z * Z) -> list (aptrA * Z * Z) -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> Prop.
  Variable exit_kitA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> Prop.
  #[local] Abbreviation MINV := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.MemInvA librep hp AI glob_shzA).
  #[local] Abbreviation PRES F SPE := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.presFA AI F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.winFA F SPE)).
  (** the exit cells across a step that keeps the client addresses (11-15 A_fr_V2A.v l.273-274, EKP) *)
  Hypothesis EKP : forall F W m m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.presFA AI F W m m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.artcells m' -> glob_shzA m' -> exit_kitA m -> exit_kitA m'.

  Definition XAobj (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actxA) (d : DS) (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) : Prop :=
    dinv d /\ exit_kitA m
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) 2
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) 1.

  Lemma XAobj_step : forall F SPE RNG (d d' : DS) st (m m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem),
    XAobj F d m -> PRES F SPE m m' -> MINV F RNG d' st m' ->
    d_live d' = d_live d -> d_arena d' = d_arena d -> d_h d' = d_h d -> d_blocks d' = d_blocks d -> d_alloc_n d' = d_alloc_n d ->
    XAobj F d' m'.
  Proof.
    intros F SPE RNG d d' st m m' (DI & EKm & SMF) PR (c' & MC') EL EA EH EB EN.
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff librep hp AI glob_shzA F RNG d' st m' c') MC')
      as (LA' & LBL' & errv' & MO').
    pose proof MO' as (_ & _ & WF' & _ & _ & HP' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GLOB' & _).
    split; [| split; [| exact SMF]].
    - destruct DI as [W L A H0 HB HID].
      constructor; [exact WF'| rewrite EL, EA; exact L| rewrite EA; exact A| rewrite EH; exact H0| rewrite EH; exact HB
                   | rewrite EB, EN; exact HID].
    - eapply (EKP F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.winFA F SPE) m m' PR); [| exact GLOB'| exact EKm].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_rtcells. exact HP'.
  Qed.

  Lemma XAobj_noteA : forall F SPE RNG (d0 d : DS) l st (m m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem),
    XAobj F d0 m -> PRES F SPE m m' ->
    MINV F RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA false l d) st m' ->
    d_live d = d_live d0 -> d_arena d = d_arena d0 -> d_h d = d_h d0 -> d_blocks d = d_blocks d0 -> d_alloc_n d = d_alloc_n d0 ->
    XAobj F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA false l d) m'.
  Proof.
    intros F SPE RNG d0 d l st m m' XA PR MI E1 E2 E3 E4 E5.
    pose proof (vnote_keepsA l d) as KP. cbv zeta in KP. destruct KP as (K1 & K2 & K3 & K4 & K5 & _).
    eapply XAobj_step; [exact XA| exact PR| exact MI| ..]; congruence.
  Qed.
End FrXA.
