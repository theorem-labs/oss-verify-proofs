(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU ZtInvGzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarReq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
Local Notation wz z := (Z_to_bv 64 z).

Fixpoint lbl_relA (bl : list (N * (aptrA * Z))) (LBL : list ablk3) : Prop :=
  match bl, LBL with
  | [], [] => True
  | (b, (p, n)) :: bl', blk :: LBL' => fst (fst blk) = p /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size blk = n /\ lbl_relA bl' LBL'
  | _, _ => False
  end.
Fixpoint bmapA (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (b : N) : option ablk3 :=
  match bl, LBL with
  | (b', _) :: bl', blk :: LBL' => if (b' =? b)%N then Some blk else bmapA bl' LBL' b
  | _, _ => None
  end.

Fixpoint lremA (b : N) (bl : list (N * (aptrA * Z))) (LBL : list ablk3) : list ablk3 :=
  match bl, LBL with
  | (b', _) :: bl', blk :: LBL' => if (b' =? b)%N then LBL' else blk :: lremA b bl' LBL'
  | _, _ => LBL
  end.
Definition bremA (b : N) (bl : list (N * (aptrA * Z))) : list (N * (aptrA * Z)) :=
  match OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.blk_lookup b bl with Some _ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.blk_remove b bl | None => bl end.
Fixpoint lremsA (F : list N) (bl : list (N * (aptrA * Z))) (LBL : list ablk3) : list ablk3 :=
  match F with [] => LBL | b :: F' => lremsA F' (bremA b bl) (lremA b bl LBL) end.
Fixpoint bremsA (F : list N) (bl : list (N * (aptrA * Z))) : list (N * (aptrA * Z)) :=
  match F with [] => bl | b :: F' => bremsA F' (bremA b bl) end.

Definition hpA (o : option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) (pv : Z) : Prop := match o with None => pv = 0 | Some _ => 0 < pv < 2^64 end.
Definition kind_ofA (o : option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) : Z :=
  match o with None => 0 | Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_raw _) => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_RAW | Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_zbuf _) => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_ZBUF | Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_def _ _) => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_DEF
          | Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_inf _ _) => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_INF
          | Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz _) => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.K_GZ | Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_fd _) => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.K_FD end.
Definition oblkA (b : option N) : list N := match b with Some b => [b] | None => [] end.
Definition def_blksA (ds : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state) : list N :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_self_blk ds :: oblkA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_window_blk ds) ++ oblkA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_prev_blk ds) ++ oblkA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_head_blk ds)
  ++ oblkA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending_buf_blk ds).
Definition inf_blksA (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state) : list N := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_self_blk st :: oblkA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window_blk st).
Definition obj_blksA (o : option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) : list N :=
  match o with Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_def _ ds) => def_blksA ds | Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_inf _ st) => inf_blksA st | Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz g) => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g | _ => [] end.
Definition slots_blksA (h : list (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.handle OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)) : list N := flat_map (fun e => obj_blksA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e)) h.

Definition fp_blksA (L : N -> option ablk3) (ids : list N) (a : Z) : Prop :=
  exists b blk, In b ids /\ L b = Some blk /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr blk <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr blk + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size blk.

Definition fp_strmA (pv a : Z) : Prop := pv <= a < pv + 112.

Definition with_shadowA (P : Z -> Prop) (a : Z) : Prop := P a \/ exists a', P a' /\ a = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a'.

Definition keepsA (m m' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) (P : Z -> Prop) : Prop :=
  forall a, 0 <= a < 2^64 -> P a ->
    m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None).

Definition ihdr_rangeA (a : Z) : Prop := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_ihdr <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_ihdr + 48.

Definition zs_curwA (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) (pv : Z) (ni ai no ao : word) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.o_z_stream__next_in) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 ni] /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.o_z_stream__avail_in) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 ai]
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.o_z_stream__next_out) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 no] /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.o_z_stream__avail_out) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 ao].
Definition cur_ivlA (pv a : Z) : Prop :=
  (pv + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.o_z_stream__next_in <= a < pv + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.o_z_stream__next_in + 8)
  \/ (pv + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.o_z_stream__avail_in <= a < pv + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.o_z_stream__avail_in + 4)
  \/ (pv + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.o_z_stream__next_out <= a < pv + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.o_z_stream__next_out + 8)
  \/ (pv + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.o_z_stream__avail_out <= a < pv + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.o_z_stream__avail_out + 4).

Definition slot_words_apartA (h : list (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.handle OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)) (ps : list Z) : Prop :=
  forall i j, (i < 16)%nat -> (j < 16)%nat -> i <> j -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (nth i h OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) <> None ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (nth j h OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) <> None ->
    ~ ((exists fd, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (nth i h OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_fd fd)) /\ (exists fd, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (nth j h OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_fd fd))) ->
    nth i ps 0 <> nth j ps 0.

Definition CARS (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarDef.CAR st /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarReq.CARq st /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarReq.CARw st.
Lemma cars_step : forall s s', (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarDef.CAR s -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarDef.CAR s') -> (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarReq.CARq s -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarReq.CARq s') ->
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarReq.CARw s -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarReq.CARw s') -> CARS s -> CARS s'.
Proof. intros s s' HC HQ HW (C & Q & W). exact (conj (HC C) (conj (HQ Q) (HW W))). Qed.
Lemma cars_car : forall s, CARS s -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarDef.CAR s.
Proof. intros s H. exact (proj1 H). Qed.
Lemma cars_carq : forall s, CARS s -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarReq.CARq s.
Proof. intros s H. exact (proj1 (proj2 H)). Qed.
Lemma cars_carw : forall s, CARS s -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarReq.CARw s.
Proof. intros s H. exact (proj2 (proj2 H)). Qed.

Definition zt_slot_okA (t : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (e : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.handle OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) : Prop :=
  match OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e with
  | Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_def _ ds) =>
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_gzhead ds = 0
       \/ (In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_gzhead ds) (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads t)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.hdr_nul (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hd_lookup (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads t) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_gzhead ds))
           /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.hdr_xlen (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hd_lookup (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads t) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_gzhead ds)) /\ ~ In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_gzhead ds) (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ibufs t))))
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.def_hdr_ok t (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_n e) ds
  | Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_inf _ st) =>
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_head st = 0 \/ (In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_head st) (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ibufs t)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi.ZiHdKept.hfit (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hd_lookup (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads t) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_head st))))
      /\ CARS st
  | Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz g) => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvGzU.gz_mode_n g (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_n e)
  | _ => True
  end.
Definition strm_tfp_apartA (h : list (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.handle OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)) (ps : list Z) (T : Z -> Prop) : Prop :=
  forall i a, (i < 16)%nat -> ((exists z ds, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (nth i h OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_def z ds)) \/ (exists z st, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (nth i h OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_inf z st))) -> fp_strmA (nth i ps 0) a -> T a -> False.
Definition bytes_tfp_apartA (h : list (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.handle OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)) (ps : list Z) (T : Z -> Prop) : Prop :=
  forall i a bs, (i < 16)%nat -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (nth i h OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_raw bs) \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (nth i h OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_zbuf bs) ->
    nth i ps 0 <= a < nth i ps 0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength bs -> T a -> False.
Definition bytes_tfp_newA (T : Z -> Prop) (pv : Z) (e : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.handle OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) : Prop :=
  match OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e with
  | Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_raw bs) | Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_zbuf bs) => forall a, pv <= a < pv + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength bs -> T a -> False
  | _ => True
  end.

Definition statics_cellsA (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) : Prop :=
  (exists armed, 0 <= armed < 256 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl_alloc_armed [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 (Z_to_bv 8 armed)])
  /\ (exists w, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_in [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 w]) /\ (exists w, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_out [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 w])
  /\ (exists w, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_dict [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 w]) /\ (exists w, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_win [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 w]).
Definition fa_ready1A (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) : Prop := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fa_ready [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 (Z_to_bv 8 1)].

Definition statics_rngA (a : Z) : Prop :=
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl_alloc_armed <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl_alloc_armed + 1) \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fa_ready <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fa_ready + 1)
  \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_in <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_in + 8) \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_out <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_out + 8)
  \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_dict <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_dict + 8) \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_win <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_win + 8).

Definition in_lib_arenaA (LA : list ablk3) (pv n : Z) : Prop :=
  exists blk, In blk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.pay_arenaA LA) /\ pv = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr blk + 16 /\ 16 + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size blk.

Definition begun_okA (d : DS) : Prop :=
  Forall (fun e => e = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d = [] /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d) = [] /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ibufs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d) = []
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ihdr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d) = 0 /\ 1 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_next_hid (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d).

Section LawsA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable librep : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj -> Z -> Prop.

  Record lib_lawsA : Prop := mkLibLawsA {
    ll_frameA : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, 0 <= a < 2^64 ->
         ((exists b, In b LBL /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b) \/ (exists b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b) \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.A_DSLC_LO <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.A_DSLC_HI)
          \/ (exists a', ((exists b, In b LBL /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a' < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b) \/ (exists b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a' < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b)) /\ a = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a')) ->
         m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None)) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.arena_blocks_ofA d LA -> librep m' d ps LA LBL;
    ll_frame_sA : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, 0 <= a < 2^64 ->
         ((exists b, In b LBL /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b) \/ (exists b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b) \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fa_ready <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_win + 32)
          \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl_alloc_armed <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl_alloc_armed + 32)
          \/ (exists a', ((exists b, In b LBL /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a' < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b) \/ (exists b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a' < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b)) /\ a = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a')) ->
         m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None)) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.arena_blocks_ofA d LA -> librep m' d ps LA LBL;
    ll_vmA : forall m d d' ps LA LBL, librep m d ps LA LBL -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena d -> librep m d' ps LA LBL;
    ll_arenaA : forall m d ps LA LBL b p A n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena d = (p, n) :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena b -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h b -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t b ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL;
    ll_clearA : forall m d ps LA LBL i, librep m d ps LA LBL -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.lib_payload (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty)) = false ->
      librep m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.hclr i d) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.set_nthN i ps 0) LA LBL;
    ll_beginA : forall m d ps (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z),
      begun_okA d -> ps = repeat 0 16%nat -> length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) = 16%nat ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_win (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_make (Z.of_N OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.SC_WIN) 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_in [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz (A1 + 16))] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_out [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz (A2 + 16))] ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_dict [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz (A3 + 16))] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_win [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz (A4 + 16))] ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fa_ready [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 (Z_to_bv 8 1)] ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_ihdr [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 48 (repeat (Z_to_bv 8 0) 48)] ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (A4 + 16) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->

      (exists armed, 0 <= armed < 256 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl_alloc_armed [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 (Z_to_bv 8 armed)]) ->
      (- 2 ^ 31 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_errno (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d) < 2 ^ 31
       \/ (exists m' d' ps' LA' LBL', librep m' d' ps' LA' LBL'
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_errno (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d') = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_errno (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d))) ->
      librep m d ps [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] [];
    ll_emptyA : forall m d ps LA LBL, librep m d ps LA LBL -> Forall (fun e => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind e = 0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) ->
      LBL = [] /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d = [];
    ll_staticsA : forall m d ps LA LBL, librep m d ps LA LBL ->
      (exists armed, 0 <= armed < 256 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl_alloc_armed [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 (Z_to_bv 8 armed)])
      /\ (exists cs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size cs = 48%nat /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_ihdr cs)
      /\ (exists w, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_in [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 w]) /\ (exists w, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_out [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 w])
      /\ (exists w, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_dict [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 w]) /\ (exists w, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_win [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 w]);
    ll_fa_readyA : forall m d ps LA LBL, librep m d ps LA LBL -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fa_ready [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 (Z_to_bv 8 1)];
    ll_bytesA : forall m d ps LA LBL i o bs, librep m d ps LA LBL -> (i < 16)%N ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) = Some o -> (o = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_raw bs \/ o = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_zbuf bs) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_n (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength bs /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i ps 0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes bs)
      /\ exists p A t, In (p, A, t) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i ps 0 = A + 16 /\ 16 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength bs <= t;
    ll_kindsA : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) ->
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind e = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_DEF <-> exists z ds, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_def z ds))
      /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind e = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_INF <-> exists z st, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_inf z st))
      /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind e = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e = None) /\ (exists pv, hp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e) pv /\ 0 <= pv < 2^64)
      /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind e = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_RAW <-> exists bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_raw bs))
      /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind e = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_ZBUF <-> exists bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_zbuf bs))
      /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind e = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.K_GZ <-> exists g, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz g))
      /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind e = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.K_FD <-> exists f, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_fd f));
    ll_hp_noneA : forall pv, hp None pv <-> pv = 0;
    ll_hp_someA : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv;
    ll_hp_nzA : forall o pv, hp (Some o) pv -> 0 < pv;
    ll_zstrmA : forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) = Some o ->
      ((exists z ds, o = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_def z ds) \/ (exists z st, o = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_inf z st)) -> exists p A t, In (p, A, t) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) /\ A + 16 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i ps 0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i ps 0 + 112 <= A + t
  }.

  Definition lr_file_stmtA : Prop :=
    forall m d ps LA LBL i kind o bs pv, librep m d ps LA LBL -> (i < 16)%N ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty ->
    (kind = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_RAW /\ o = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_raw bs) \/ (kind = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_ZBUF /\ o = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_zbuf bs) -> 0 < pv < 2^64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes bs) ->
    (exists p A t, In (p, A, t) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.pay_arenaA LA) /\ pv = A + 16 /\ 16 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength bs <= t) ->
    (forall j, (j < 16)%N -> j <> i -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN j (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) <> None -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN j ps 0 <> pv) ->
    forall (m0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) (d0 : DS) ps0 LA0 LBL0 blk, librep m0 d0 ps0 LA0 LBL0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d0 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d -> LA = blk :: LA0 ->
    (forall a, pv <= a < pv + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength bs -> ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.A_DSLC_LO <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.A_DSLC_HI) /\ ~ (exists b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA0) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b)) ->
    librep m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_h d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.set_nthN i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.hput_eA kind o (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength bs)))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.set_nthN i ps pv) LA LBL.
End LawsA.

Section LibRepA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

  Variable srep_defA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable srep_infA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  Variable trepA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable gz_defrepA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> (N -> option ablk3) -> Z
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrepA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> (N -> option ablk3) -> Z
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  Variable gz_rhinvA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst -> Prop.

  Definition SREP_DEF_FRAME_A : Prop := forall m m' L HA pv z ds, srep_defA m L HA pv z ds ->
    keepsA m m' (with_shadowA (fun a => fp_strmA pv a \/ fp_blksA L (def_blksA ds) a)) -> srep_defA m' L HA pv z ds.
  Definition SREP_INF_FRAME_A : Prop := forall m m' L HA pv z st, srep_infA m L HA pv z st ->
    keepsA m m' (with_shadowA (fun a => fp_strmA pv a \/ fp_blksA L (inf_blksA st) a)) -> srep_infA m' L HA pv z st.

  Definition SREP_DEF_MAP_A : Prop := forall m L L' HA pv z ds, srep_defA m L HA pv z ds ->
    (forall b, In b (def_blksA ds) -> L' b = L b) -> srep_defA m L' HA pv z ds.
  Definition SREP_INF_MAP_A : Prop := forall m L L' HA pv z st, srep_infA m L HA pv z st ->
    (forall b, In b (inf_blksA st) -> L' b = L b) -> srep_infA m L' HA pv z st.

  Definition SREP_DEF_CUR_A : Prop := forall m L HA pv z ds, srep_defA m L HA pv z ds ->
    exists ni ai no ao : word, zs_curwA m pv ni ai no ao.
  Definition SREP_INF_CUR_A : Prop := forall m L HA pv z st, srep_infA m L HA pv z st ->
    exists ni ai no ao : word, zs_curwA m pv ni ai no ao.

  Definition SREP_DEF_CUR_FRAME_A : Prop := forall m m' L HA pv z ds, srep_defA m L HA pv z ds ->
    keepsA m m' (fun a => (fp_strmA pv a /\ ~ cur_ivlA pv a) \/ fp_blksA L (def_blksA ds) a
                          \/ (exists a', (fp_strmA pv a' \/ fp_blksA L (def_blksA ds) a') /\ a = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a')) ->
    (exists ni ai no ao : word, zs_curwA m' pv ni ai no ao) -> srep_defA m' L HA pv z ds.
  Definition SREP_INF_CUR_FRAME_A : Prop := forall m m' L HA pv z st, srep_infA m L HA pv z st ->
    keepsA m m' (fun a => (fp_strmA pv a /\ ~ cur_ivlA pv a) \/ fp_blksA L (inf_blksA st) a
                          \/ (exists a', (fp_strmA pv a' \/ fp_blksA L (inf_blksA st) a') /\ a = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a')) ->
    (exists ni ai no ao : word, zs_curwA m' pv ni ai no ao) -> srep_infA m' L HA pv z st.

  Definition SREP_DEF_HA_A : Prop := forall m L HA HA' pv z ds, srep_defA m L HA pv z ds ->
    HA' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_gzhead ds) = HA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_gzhead ds) -> srep_defA m L HA' pv z ds.
  Definition SREP_INF_HA_A : Prop := forall m L HA HA' pv z st, srep_infA m L HA pv z st ->
    HA' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_head st) = HA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_head st) -> srep_infA m L HA' pv z st.

  Definition TREP_FRAME_A : Prop := forall m m' t LA HA, trepA m t LA HA -> keepsA m m' (tfpA t LA HA) -> trepA m' t LA HA.
  Definition TREP_FP_A : Prop := forall m t LA HA a, trepA m t LA HA -> tfpA t LA HA a ->
    ihdr_rangeA a \/ (exists b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b).
  Definition TREP_ARENA_A : Prop := forall m t LA HA blk, trepA m t LA HA -> (3 <= length LA)%nat ->
    trepA m t (blk :: LA) HA /\ (forall a, tfpA t (blk :: LA) HA a -> tfpA t LA HA a).
  Definition TREP_CELLS_A : Prop := forall m t LA HA, trepA m t LA HA ->
    exists cs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size cs = 48%nat /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_ihdr cs.

  Definition TREP_BEGIN_A : Prop := forall m t (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z) (HA : Z -> option Z),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ihdr t = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads t = [] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ibufs t = [] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_win t = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_make (Z.of_N OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.SC_WIN) 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_ihdr [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 48 (repeat (Z_to_bv 8 0) 48)] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (A4 + 16) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
    trepA m t [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] HA.
  Definition TREP_T_A : Prop := forall m t t' LA HA, trepA m t LA HA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_win t' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_win t -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ihdr t' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ihdr t ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads t' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads t -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ibufs t' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ibufs t -> trepA m t' LA HA.
  Definition TFP_T_A : Prop := forall t t' LA HA a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_win t' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_win t -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ihdr t' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ihdr t ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads t' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads t -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ibufs t' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ibufs t -> tfpA t' LA HA a -> tfpA t LA HA a.
  Definition GZ_DEFREP_FRAME_A : Prop := forall m m' L pv z ds, gz_defrepA m L pv z ds ->
    keepsA m m' (with_shadowA (fun a => fp_strmA pv a \/ fp_blksA L (def_blksA ds) a)) -> gz_defrepA m' L pv z ds.
  Definition GZ_INFREP_FRAME_A : Prop := forall m m' L pv z st, gz_infrepA m L pv z st ->
    keepsA m m' (with_shadowA (fun a => fp_strmA pv a \/ fp_blksA L (inf_blksA st) a)) -> gz_infrepA m' L pv z st.
  Definition GZ_RHINV_FRAME_A : Prop := forall m m' L p g, gz_rhinvA m L p g ->
    keepsA m m' (with_shadowA (fun a => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateBlkA.gzfpA L p g a \/ fp_blksA L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g) a)) -> gz_rhinvA m' L p g.
  Definition GZ_DEFREP_MAP_A : Prop := forall m L L' pv z ds, gz_defrepA m L pv z ds ->
    (forall b, In b (def_blksA ds) -> L' b = L b) -> gz_defrepA m L' pv z ds.
  Definition GZ_INFREP_MAP_A : Prop := forall m L L' pv z st, gz_infrepA m L pv z st ->
    (forall b, In b (inf_blksA st) -> L' b = L b) -> gz_infrepA m L' pv z st.
  Definition GZ_RHINV_MAP_A : Prop := forall m L L' p g, gz_rhinvA m L p g ->
    (forall b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g) -> L' b = L b) -> gz_rhinvA m L' p g.
  Definition rep_lawsA : Prop :=
    SREP_DEF_FRAME_A /\ SREP_INF_FRAME_A /\ SREP_DEF_MAP_A /\ SREP_INF_MAP_A
    /\ TREP_FRAME_A /\ TREP_FP_A /\ TREP_ARENA_A /\ TREP_CELLS_A /\ TREP_BEGIN_A /\ TREP_T_A
    /\ GZ_DEFREP_FRAME_A /\ GZ_INFREP_FRAME_A /\ GZ_RHINV_FRAME_A /\ GZ_DEFREP_MAP_A /\ GZ_INFREP_MAP_A /\ GZ_RHINV_MAP_A /\ TFP_T_A.

  Definition slot_repA (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) (L : N -> option ablk3) (HA : Z -> option Z) (LA : list ablk3) (pv : Z)
      (e : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.handle OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind e = kind_ofA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e) /\ hpA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e) pv /\
    match OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e with
    | None => True
    | Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_raw bs) | Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_zbuf bs) =>
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_n e = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength bs /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes bs) /\ in_lib_arenaA LA pv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength bs)
    | Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_def z ds) => in_lib_arenaA LA pv 112 /\ srep_defA m L HA pv z ds
    | Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_inf z st) => in_lib_arenaA LA pv 112 /\ srep_infA m L HA pv z st
    | Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz g) => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzStateAU.gz_handle_invA gz_defrepA gz_infrepA gz_rhinvA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_whinvA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS) m L pv g
        /\ (forall a, with_shadowA (fun x => fp_blksA L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g) x) a -> ~ (statics_rngA a \/ ihdr_rangeA a))
        /\ (forall b s, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_in g = Some (b, s) -> s <> []) /\ (forall b s, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_out g = Some (b, s) -> s <> [])
    | Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_fd fd) => pv = fd + 1 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_n e = fd
        /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FD_BASE <= fd < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FD_BASE + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.NFD
    end.

  Definition librepAx (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) (d : DS) (ps : list Z) (LA LBL : list ablk3) (HA : Z -> option Z) : Prop :=
    (statics_cellsA m /\ fa_ready1A m)
    /\ (trepA m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d) LA HA
        /\ forall i, (i < 16)%nat -> slot_repA m (bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) HA LA (nth i ps 0) (nth i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty))
    /\ lbl_relA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL
    /\ Permutation (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d)) (slots_blksA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d))
    /\ strm_tfp_apartA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) ps (tfpA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d) LA HA)
    /\ (4 <= length LA)%nat /\ length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) = 16%nat /\ length ps = 16%nat
    /\ slot_words_apartA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) ps
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d
    /\ bytes_tfp_apartA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) ps (tfpA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d) LA HA).
  Definition librepA (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) (d : DS) (ps : list Z) (LA LBL : list ablk3) : Prop := exists HA, librepAx m d ps LA LBL HA.

  Definition librepAH (HA : Z -> option Z) : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop :=
    fun m d ps LA LBL => librepAx m d ps LA LBL HA.

  Definition slot_fpA (L : N -> option ablk3) (pv : Z) (e : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.handle OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) (a : Z) : Prop :=
    match OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e with
    | None => False
    | Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_raw bs) | Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_zbuf bs) => pv <= a < pv + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength bs
    | Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_def z ds) => with_shadowA (fun x => fp_strmA pv x \/ fp_blksA L (def_blksA ds) x) a
    | Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_inf z st) => with_shadowA (fun x => fp_strmA pv x \/ fp_blksA L (inf_blksA st) x) a
    | Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz g) => with_shadowA (fun x => fp_blksA L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g) x) a
    | Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_fd _) => False
    end.

  Definition LIB_LAWS_A : Prop := rep_lawsA -> lib_lawsA librepA hpA.

  Definition LIB_LAWS_AH : Prop := rep_lawsA -> forall HA, lib_lawsA (librepAH HA) hpA.
  Definition LR_FILE_AH : Prop := rep_lawsA -> forall HA, lr_file_stmtA (librepAH HA).

  Definition ARM_OF_H_A : Prop :=
    forall (RESV : list (Z * Z)) (zstepD : N -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj Z)
           (zkill_def : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj unit)
           (zkill_inf : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj unit)
           (zkill_gz : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj unit)
           (zser_def : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> list Z) (zser_inf : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> list Z)
           (zser_gz : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst -> list Z) (zser_fd : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt -> Z -> list Z)
           (AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface) (exit_kitA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> Prop)
           (k : N),
      (forall HA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.arm_stmtSAUx RESV zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (librepAH HA) hpA AI exit_kitA k) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.arm_stmtSAUx RESV zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librepA hpA AI exit_kitA k.

  Definition LU_REPLACE_A : Prop := rep_lawsA ->
    forall m m' d ps LA LBL HA i e' pv' (nb : list (N * (aptrA * Z))) (NL : list ablk3),
      librepAx m d ps LA LBL HA -> (i < 16)%nat ->
      lbl_relA nb NL -> (forall b x, In b (map fst nb) -> In x (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) -> fst x <> b) ->
      Permutation (map fst nb ++ obj_blksA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (nth i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty))) (obj_blksA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e')) ->
      keepsA m m' (fun a => statics_rngA a \/ tfpA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d) LA HA a
                            \/ (exists j, (j < 16)%nat /\ j <> i
                                          /\ slot_fpA (bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) (nth j ps 0) (nth j (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) a)) ->
      slot_repA m' (bmapA (nb ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) (NL ++ LBL)) HA LA pv' e' ->
      (((exists z ds, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e' = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_def z ds)) \/ (exists z st, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e' = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_inf z st))) -> forall a, fp_strmA pv' a -> tfpA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d) LA HA a -> False) ->
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e' <> None -> forall j, (j < 16)%nat -> j <> i -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (nth j (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) <> None -> nth j ps 0 <> pv') ->
      zt_slot_okA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d) e' ->
      bytes_tfp_newA (tfpA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d) LA HA) pv' e' ->
      librepAx m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_blocks (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_h d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.set_nth i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) e')) (nb ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.set_nth i ps pv') LA (NL ++ LBL) HA.

  Definition LU_SAME_A : Prop := rep_lawsA ->
    forall m m' d ps LA LBL HA i e' pv',
      librepAx m d ps LA LBL HA -> (i < 16)%nat ->
      Permutation (obj_blksA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (nth i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty))) (obj_blksA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e')) ->
      keepsA m m' (fun a => statics_rngA a \/ tfpA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d) LA HA a
                            \/ (exists j, (j < 16)%nat /\ j <> i
                                          /\ slot_fpA (bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) (nth j ps 0) (nth j (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) a)) ->
      slot_repA m' (bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) HA LA pv' e' ->
      (((exists z ds, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e' = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_def z ds)) \/ (exists z st, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e' = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_inf z st))) -> forall a, fp_strmA pv' a -> tfpA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d) LA HA a -> False) ->
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e' <> None -> forall j, (j < 16)%nat -> j <> i -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (nth j (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) <> None -> nth j ps 0 <> pv') ->
      zt_slot_okA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d) e' ->
      bytes_tfp_newA (tfpA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d) LA HA) pv' e' ->
      librepAx m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_h d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.set_nth i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) e')) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.set_nth i ps pv') LA LBL HA.

  Definition LU_KILL_A : Prop := rep_lawsA ->
    forall m d ps LA LBL HA i F,
      librepAx m d ps LA LBL HA -> (i < 16)%nat -> List.NoDup (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d)) ->
      Permutation F (obj_blksA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (nth i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty))) ->
      librepAx m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_blocks (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.hclr (N.of_nat i) d) (bremsA F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.set_nth i ps 0) LA (lremsA F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) HA.
  Definition LR_GZ_REP_LAW_A : Prop :=
    forall m d ps LA LBL (i : N) g, librepA m d ps LA LBL -> (i < 16)%N ->
      List.NoDup (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d)) ->
      List.NoDup (map (fun k : ablk3 => fst (fst k)) LBL) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz g) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzStateAU.gz_handle_invA gz_defrepA gz_infrepA gz_rhinvA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_whinvA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS) m (bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i ps 0) g
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateBlkA.gz_in_heapA (bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) g LBL.
  Definition LR_REFILE_GZ_A : Prop := rep_lawsA ->
   forall m m' d d' ps LA LBL LBL' i g g' s' e' (F : list N) (nb : list (N * (aptrA * Z))) (NL : list ablk3),
    librepA m d ps LA LBL -> (i < 16)%N -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz g) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.set_nthN i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) {| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.K_GZ; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p := Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz g'); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_n := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_n (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) |} ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_set_errno (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_set_sys (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d) s') e' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena d ->
    incl F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d' = nb ++ bremsA F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) -> LBL' = NL ++ lremsA F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL ->
    lbl_relA nb NL ->
    List.NoDup (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d)) -> List.NoDup (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d')) ->
    Permutation (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d')) (slots_blksA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d')) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzStateAU.gz_handle_invA gz_defrepA gz_infrepA gz_rhinvA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_whinvA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS) m' (bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d') LBL') (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i ps 0) g' ->
    ((forall b s, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_in g' = Some (b, s) -> s <> []) /\ (forall b s, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_out g' = Some (b, s) -> s <> [])) ->
    keepsA m m' (fun a => with_shadowA (fun x => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.in_ablk3 (lremsA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) x \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.in_ablk3 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) x) a \/
               (statics_rngA a \/ ihdr_rangeA a)) ->
    (forall a, with_shadowA (fun x => fp_blksA (bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d') LBL') (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g') x) a ->
       ~ with_shadowA (fun x => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.in_ablk3 (lremsA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) x) a /\ ~ with_shadowA (fun x => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.in_ablk3 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) x) a
       /\ ~ (statics_rngA a \/ ihdr_rangeA a)) ->
    librepA m' d' ps LA LBL'.
  Definition LR_DROP_GZ_A : Prop := rep_lawsA ->
   forall m m' d d' ps LA LBL i g s' e',
    librepA m d ps LA LBL -> (i < 16)%N -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz g) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.set_nthN i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_set_errno (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_set_sys (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d) s') e' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena d ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d' = bremsA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) ->
    List.NoDup (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d)) ->
    Permutation (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d')) (slots_blksA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d')) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d' ->
    keepsA m m' (fun a => with_shadowA (fun x => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.in_ablk3 (lremsA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) x \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.in_ablk3 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) x) a \/
               (statics_rngA a \/ ihdr_rangeA a)) ->
    librepA m' d' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.set_nthN i ps 0) LA (lremsA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL).
End LibRepA.
