(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
Definition TREP_NEW_HEAD_A : Prop :=
  forall (m m' : mem) (t : DslZlibS.zt) (LA LA' : list ablk3) (HA HA' : Z -> option Z) (g : gz_header) (pre : list ablk3),
    trepA m t LA HA ->
    0 < fst (DslZlibS.zt_new_head t g) -> ~ In (fst (DslZlibS.zt_new_head t g)) (map fst (DslZlibS.zt_heads t)) ->
    ~ In (fst (DslZlibS.zt_new_head t g)) (map fst (DslZlibS.zt_ibufs t)) ->
    LA' = pre ++ LA ->
    (let id := fst (DslZlibS.zt_new_head t g) in
     forall k, k <> id -> k <> hkeyA id 1 -> k <> hkeyA id 2 -> k <> hkeyA id 3 -> HA' k = HA k) ->
    head_repA m' LA' HA' (fst (DslZlibS.zt_new_head t g), g) ->
    ranges_apartA (trep_rangesA (snd (DslZlibS.zt_new_head t g)) LA' HA') ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.keepsA m m' (tfpA t LA HA) ->
    trepA m' (snd (DslZlibS.zt_new_head t g)) LA' HA'.
Definition ihdr_apartA (LA : list ablk3) : Prop :=
  forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.in_ablk3
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) a ->
    ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ihdr_rangeA a.
Definition TREP_SET_IHDR_A : Prop :=
  forall (m m' : mem) (t : DslZlibS.zt) (LA : list ablk3) (HA : Z -> option Z) (id : Z),
    trepA m t LA HA -> ihdr_apartA LA -> In id (map fst (DslZlibS.zt_heads t)) ->
    ihdr_repA m' (DslZlibS.zt_set_ihdr t id) HA ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.keepsA m m'
      (fun a => tfpA t LA HA a /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ihdr_rangeA a) ->
    trepA m' (DslZlibS.zt_set_ihdr t id) LA HA.
Definition TREP_IBUF_PUT_A : Prop :=
  forall (m : mem) (t : DslZlibS.zt) (LA : list ablk3) (HA : Z -> option Z) (id : Z) (b : DslZlib.ibufs),
    trepA m t LA HA ->
    0 < id ->
    DslZlibS.zt_ihdr t <> id ->
    (let g := DslZlib.hd_lookup (DslZlibS.zt_heads t) id in
     (forall l, gzh_extra g = Some l -> DslZlib.ib_extra b = Some l)
     /\ (forall l, gzh_name g = Some l -> DslZlib.ib_name b = Some l)
     /\ (forall l, gzh_comment g = Some l -> DslZlib.ib_comm b = Some l)
     /\ (gzh_extra g = None -> DslZlib.ib_extra b = None) /\ (gzh_name g = None -> DslZlib.ib_name b = None)
     /\ (gzh_comment g = None -> DslZlib.ib_comm b = None)) ->
    trepA m (DslZlibS.zt_set_ibufs t (DslZlib.ib_update (DslZlibS.zt_ibufs t) id b)) LA HA.
Definition same_bufsA (g g' : gz_header) : Prop :=
  (forall l, gzh_extra g = Some l -> exists l', gzh_extra g' = Some l' /\ length l' = length l)
  /\ (gzh_extra g = None -> gzh_extra g' = None)
  /\ (forall l, gzh_name g = Some l -> exists l', gzh_name g' = Some l' /\ length l' = length l)
  /\ (gzh_name g = None -> gzh_name g' = None)
  /\ (forall l, gzh_comment g = Some l -> exists l', gzh_comment g' = Some l' /\ length l' = length l)
  /\ (gzh_comment g = None -> gzh_comment g' = None)
  /\ gzh_extra_max g' = gzh_extra_max g /\ gzh_name_max g' = gzh_name_max g /\ gzh_comm_max g' = gzh_comm_max g.
Definition TREP_HEAD_PUT_A : Prop :=
  forall (m m' : mem) (t : DslZlibS.zt) (LA : list ablk3) (HA : Z -> option Z) (id : Z) (g' : gz_header),
    trepA m t LA HA -> ihdr_apartA LA -> In id (map fst (DslZlibS.zt_heads t)) ->
    same_bufsA (DslZlib.hd_lookup (DslZlibS.zt_heads t) id) g' ->
    head_repA m' LA HA (id, g') ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.keepsA m m'
      (fun a => tfpA t LA HA a /\ forall r, In r (head_rangesA HA (id, g')) -> ~ (fst r <= a < fst r + snd r)) ->
    (forall b, In (id, b) (DslZlibS.zt_ibufs t) ->
       (forall l, gzh_extra g' = Some l -> DslZlib.ib_extra b = Some l)
       /\ (forall l, gzh_name g' = Some l -> DslZlib.ib_name b = Some l)
       /\ (forall l, gzh_comment g' = Some l -> DslZlib.ib_comm b = Some l)) ->
    trepA m' (DslZlibS.zt_set_heads t (DslZlib.hd_update (DslZlibS.zt_heads t) id g')) LA HA.
