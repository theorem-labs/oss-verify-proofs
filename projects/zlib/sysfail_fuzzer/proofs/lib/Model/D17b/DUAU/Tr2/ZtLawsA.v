(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ZtRepA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.

Definition TREP_NEW_HEAD_A : Prop :=
  forall (m m' : mem) (t : DslZlib.zt) (LA LA' : list ablk3) (HA HA' : Z -> option Z) (g : gz_header) (pre : list ablk3),
    trepA m t LA HA ->
    0 < fst (DslZlib.zt_new_head t g) -> ~ In (fst (DslZlib.zt_new_head t g)) (map fst (DslZlib.zt_heads t)) ->
     
    ~ In (fst (DslZlib.zt_new_head t g)) (map fst (DslZlib.zt_ibufs t)) ->
    LA' = pre ++ LA ->
    (let id := fst (DslZlib.zt_new_head t g) in
     forall k, k <> id -> k <> hkeyA id 1 -> k <> hkeyA id 2 -> k <> hkeyA id 3 -> HA' k = HA k) ->
    head_repA m' LA' HA' (fst (DslZlib.zt_new_head t g), g) ->
    ranges_apartA (trep_rangesA (snd (DslZlib.zt_new_head t g)) LA' HA') ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.LibRepA.keepsA m m' (tfpA t LA HA) ->
    trepA m' (snd (DslZlib.zt_new_head t g)) LA' HA'.



Definition ihdr_apartA (LA : list ablk3) : Prop :=
  forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.in_ablk3
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) a ->
    ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.LibRepA.ihdr_rangeA a.

 
Definition TREP_SET_IHDR_A : Prop :=
  forall (m m' : mem) (t : DslZlib.zt) (LA : list ablk3) (HA : Z -> option Z) (id : Z),
    trepA m t LA HA -> ihdr_apartA LA -> In id (map fst (DslZlib.zt_heads t)) ->
    ihdr_repA m' (DslZlib.zt_set_ihdr t id) HA ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.LibRepA.keepsA m m'
      (fun a => tfpA t LA HA a /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.LibRepA.ihdr_rangeA a) ->
    trepA m' (DslZlib.zt_set_ihdr t id) LA HA.

 
Definition TREP_IBUF_PUT_A : Prop :=
  forall (m : mem) (t : DslZlib.zt) (LA : list ablk3) (HA : Z -> option Z) (id : Z) (b : DslZlib.ibufs),
    trepA m t LA HA ->
    

    0 < id ->
     
    DslZlib.zt_ihdr t <> id ->
    (let g := DslZlib.hd_lookup (DslZlib.zt_heads t) id in
     (forall l, gzh_extra g = Some l -> DslZlib.ib_extra b = Some l)
     /\ (forall l, gzh_name g = Some l -> DslZlib.ib_name b = Some l)
     /\ (forall l, gzh_comment g = Some l -> DslZlib.ib_comm b = Some l)
      
     /\ (gzh_extra g = None -> DslZlib.ib_extra b = None) /\ (gzh_name g = None -> DslZlib.ib_name b = None)
     /\ (gzh_comment g = None -> DslZlib.ib_comm b = None)) ->
    trepA m (DslZlib.zt_set_ibufs t (DslZlib.ib_update (DslZlib.zt_ibufs t) id b)) LA HA.



Definition same_bufsA (g g' : gz_header) : Prop :=
  (forall l, gzh_extra g = Some l -> exists l', gzh_extra g' = Some l' /\ length l' = length l)
  /\ (gzh_extra g = None -> gzh_extra g' = None)
  /\ (forall l, gzh_name g = Some l -> exists l', gzh_name g' = Some l' /\ length l' = length l)
  /\ (gzh_name g = None -> gzh_name g' = None)
  /\ (forall l, gzh_comment g = Some l -> exists l', gzh_comment g' = Some l' /\ length l' = length l)
  /\ (gzh_comment g = None -> gzh_comment g' = None)
   
  /\ gzh_extra_max g' = gzh_extra_max g /\ gzh_name_max g' = gzh_name_max g /\ gzh_comm_max g' = gzh_comm_max g.
Definition TREP_HEAD_PUT_A : Prop :=
  forall (m m' : mem) (t : DslZlib.zt) (LA : list ablk3) (HA : Z -> option Z) (id : Z) (g' : gz_header),
    trepA m t LA HA -> ihdr_apartA LA -> In id (map fst (DslZlib.zt_heads t)) ->
    same_bufsA (DslZlib.hd_lookup (DslZlib.zt_heads t) id) g' ->
    head_repA m' LA HA (id, g') ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.LibRepA.keepsA m m'
      (fun a => tfpA t LA HA a /\ forall r, In r (head_rangesA HA (id, g')) -> ~ (fst r <= a < fst r + snd r)) ->
     
    (forall b, In (id, b) (DslZlib.zt_ibufs t) ->
       (forall l, gzh_extra g' = Some l -> DslZlib.ib_extra b = Some l)
       /\ (forall l, gzh_name g' = Some l -> DslZlib.ib_name b = Some l)
       /\ (forall l, gzh_comment g' = Some l -> DslZlib.ib_comm b = Some l)) ->
    trepA m' (DslZlib.zt_set_heads t (DslZlib.hd_update (DslZlib.zt_heads t) id g')) LA HA.



Definition ranges_in_blocksA (rs : list (Z * Z)) (pre : list ablk3) : Prop :=
  forall r, In r rs -> exists b, In b pre
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b <= fst r
    /\ fst r + snd r <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b
                        + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ab3_size b.
Definition blocks_apartA (pre LA : list ablk3) : Prop :=
  forall b1 b2, In b1 pre -> In b2 LA ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b1 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ab3_size b1
      <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b2
    \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b2 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ab3_size b2
      <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b1.

Section LuNewHeadA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  #[local] Abbreviation LX := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.LibRepA.librepAx srep_defA srep_infA trepA tfpA).

  Definition LU_NEW_HEAD_A : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.LibRepA.rep_lawsA srep_defA srep_infA trepA tfpA ->
    forall (m : mem) (d : dstate aptrA DslZlib.zt DslZlib.zobj) (ps : list Z) (LA0 LBL pre : list ablk3)
           (HA HA' : Z -> option Z) (g : gz_header),
      LX m d ps LA0 LBL HA ->
      (let id := DslZlib.zt_next_hid (d_t d) in
       forall k, k <> id -> k <> hkeyA id 1 -> k <> hkeyA id 2 -> k <> hkeyA id 3 -> HA' k = HA k) ->
      head_repA m (pre ++ LA0) HA' (DslZlib.zt_next_hid (d_t d), g) ->
      ranges_apartA (head_rangesA HA' (DslZlib.zt_next_hid (d_t d), g)) ->
      ranges_in_blocksA (head_rangesA HA' (DslZlib.zt_next_hid (d_t d), g)) pre ->
      blocks_apartA pre LA0 ->
      LX m (sd_t d (snd (DslZlib.zt_new_head (d_t d) g))) ps (pre ++ LA0) LBL HA'.
End LuNewHeadA.
