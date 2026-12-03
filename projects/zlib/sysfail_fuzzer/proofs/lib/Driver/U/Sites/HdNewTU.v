(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateApi2.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtRepU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocRep RMalloc_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require LibRepP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Step.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.    
From Stdlib Require Import Permutation.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiBlkDefU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import HdNew_r2.    
Open Scope Z_scope.
Import ListNotations.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).    

Section HdNewTU.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp  : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Variable hfp  : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Z -> Prop.

  Definition HDNEW_T : Prop :=
    forall {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}    
           (m : mem) (t : DslZlibS.zt) (LA0 pre : list block) (HA : Z -> option Z) (g : gz_header)
           (hb eb nb cb : block) (pe pn pc : Z),
       
      trep m t LA0 HA ->
      In hb pre -> blk_size hb = 96 -> hdr_cellsO m (blk_addr hb + 16) g pe pn pc -> hdr_fitsO g ->
      hbufO m pre (gzh_extra g) eb pe -> hbufO m pre (gzh_name g) nb pn -> hbufO m pre (gzh_comment g) cb pc ->
      (gzh_extra g <> None -> eb <> hb) ->
      (gzh_name g <> None -> nb <> hb /\ (gzh_extra g <> None -> nb <> eb)) ->
      (gzh_comment g <> None -> cb <> hb /\ (gzh_extra g <> None -> cb <> eb) /\ (gzh_name g <> None -> cb <> nb)) ->
       
      0 < fst (DslZlibS.zt_new_head t g) -> ~ In (fst (DslZlibS.zt_new_head t g)) (map fst (DslZlibS.zt_heads t)) ->
      ~ In (fst (DslZlibS.zt_new_head t g)) (map fst (DslZlibS.zt_ibufs t)) ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rblock_range (blk_addr hb) (blk_size hb) ->
      (gzh_extra g <> None -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rblock_range (blk_addr eb) (blk_size eb)) ->
      (gzh_name g <> None -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rblock_range (blk_addr nb) (blk_size nb)) ->
      (gzh_comment g <> None -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rblock_range (blk_addr cb) (blk_size cb)) ->
      

      (forall b, In b LA0 -> blk_addr b + blk_size b <= blk_addr hb \/ blk_addr hb + blk_size hb <= blk_addr b) ->
      (gzh_extra g <> None -> forall b, In b LA0 -> blk_addr b + blk_size b <= blk_addr eb \/ blk_addr eb + blk_size eb <= blk_addr b) ->
      (gzh_name g <> None -> forall b, In b LA0 -> blk_addr b + blk_size b <= blk_addr nb \/ blk_addr nb + blk_size nb <= blk_addr b) ->
      (gzh_comment g <> None -> forall b, In b LA0 -> blk_addr b + blk_size b <= blk_addr cb \/ blk_addr cb + blk_size cb <= blk_addr b) ->
       
      (gzh_extra g <> None -> blk_addr eb + blk_size eb <= blk_addr hb \/ blk_addr hb + blk_size hb <= blk_addr eb) ->
      (gzh_name g <> None -> (blk_addr nb + blk_size nb <= blk_addr hb \/ blk_addr hb + blk_size hb <= blk_addr nb)
         /\ (gzh_extra g <> None -> blk_addr nb + blk_size nb <= blk_addr eb \/ blk_addr eb + blk_size eb <= blk_addr nb)) ->
      (gzh_comment g <> None -> (blk_addr cb + blk_size cb <= blk_addr hb \/ blk_addr hb + blk_size hb <= blk_addr cb)
         /\ (gzh_extra g <> None -> blk_addr cb + blk_size cb <= blk_addr eb \/ blk_addr eb + blk_size eb <= blk_addr cb)
         /\ (gzh_name g <> None -> blk_addr cb + blk_size cb <= blk_addr nb \/ blk_addr nb + blk_size nb <= blk_addr cb)) ->
      let hid := fst (DslZlibS.zt_new_head t g) in
      let t' := snd (DslZlibS.zt_new_head t g) in
      exists HA' : Z -> option Z,
        (forall a h, 0 < a -> HA a = Some h -> HA' a = Some h) /\ HA' hid = Some (blk_addr hb + 16)    
        /\ trep m t' (pre ++ LA0) HA'
        /\ (forall a, tfp t' (pre ++ LA0) HA' a -> tfp t LA0 HA a \/ hfp t' (pre ++ LA0) HA' hid a)
        /\ (forall a, hfp t' (pre ++ LA0) HA' hid a ->
              (blk_addr hb + 16 <= a < blk_addr hb + 96)
              \/ (gzh_extra g <> None /\ blk_addr eb + 16 <= a < blk_addr eb + blk_size eb)
              \/ (gzh_name g <> None /\ blk_addr nb + 16 <= a < blk_addr nb + blk_size nb)
              \/ (gzh_comment g <> None /\ blk_addr cb + 16 <= a < blk_addr cb + blk_size cb))
        /\ (forall m' : mem, (forall a, tfp t' (pre ++ LA0) HA' a -> m' (wa a) = m (wa a)) -> trep m' t' (pre ++ LA0) HA').

   
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable hrepH : mem -> (Z -> option Z) -> Z -> gz_header -> Prop.
  Variable hfpH  : (Z -> option Z) -> Z -> gz_header -> Z -> Prop.

   
  Definition SREP_HAX_T : Prop :=
    (forall m L HA HA' pv z ds, srep_def m L HA pv z ds -> (forall a h, 0 < a -> HA a = Some h -> HA' a = Some h) ->
      srep_def m L HA' pv z ds)
    /\ (forall m L HA HA' pv z st, srep_inf m L HA pv z st -> (forall a h, 0 < a -> HA a = Some h -> HA' a = Some h) ->
      srep_inf m L HA' pv z st).

  

  Definition HDUPD_T : Prop :=
    forall (m : mem) (t : DslZlibS.zt) (LA : list block) (HA : Z -> option Z) (g : gz_header),
      let hid := fst (DslZlibS.zt_new_head t g) in
      let t' := snd (DslZlibS.zt_new_head t g) in
      let v := {| DslZlib.ib_extra := gzh_extra g; DslZlib.ib_name := gzh_name g; DslZlib.ib_comm := gzh_comment g |} in
      let t2 := DslZlibS.zt_set_ibufs t' (DslZlib.ib_update (DslZlibS.zt_ibufs t') hid v) in
      trep m t' LA HA ->
       
      ~ In hid (map fst (DslZlibS.zt_ibufs t')) ->
       
      (forall a, hfp t' LA HA hid a -> ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.ihdr_range a) ->
       
      hrepH m HA hid g
      /\ (forall a, hfpH HA hid g a -> hfp t' LA HA hid a)
      /\ ZtRepU.ranges_apart (ZtRepU.head_ranges HA (hid, g))
       
      /\ (forall (m' : mem) (ist ist' : inflate_state) (rc : Z) (h' : gz_header),
            InflateApi2.inflateGetHeader_m ist hid g = (ist', rc, h') ->
            (forall a, tfp t' LA HA a -> ~ hfpH HA hid g a -> m' (wa a) = m (wa a)) ->
            hrepH m' HA hid h' ->
            trep m' (DslZlibS.zt_set_heads t2 (DslZlib.hd_update (DslZlibS.zt_heads t2) hid h')) LA HA).

   
  Definition TREP_FP_T : Prop :=
    forall m t LA HA a, trep m t LA HA -> tfp t LA HA a ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.ihdr_range a \/ in_block (lib_arena LA) a.

   
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

  

  Definition SLOTW_T : Prop :=
    forall m d ps LA LBL s LB blk m', librep m d ps LA LBL -> RHEAP s (LB ++ (blk :: LA) ++ LBL) m' -> 0 < blk_size blk ->
      16 < blk_size blk ->
      forall j, (j < 16)%nat -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> blk_addr blk + 16.

  

  Definition IHDRP_T : Prop :=
   forall m d ps LA LBL i z st,
    librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
    (exists (s : PState) (LB : list block), RHEAP s (LB ++ LA ++ LBL) m) ->
    exists HA : Z -> option Z,
      srep_inf m (LibBlkMap.bmap (d_blocks d) LBL) HA (nthN i ps 0) z st /\ trep m (d_t d) LA HA
      /\ forall (pre : list block) m' d' LBL' z' st' (F : list N) (nb : list (N * (bptr * Z))) (NL : list block)
                (HA' : Z -> option Z) (NEW : Z -> Prop) (hs pe pn pcm : Z) (g : gz_header),
        let hid := fst (DslZlibS.zt_new_head (d_t d) g) in
        let t1 := snd (DslZlibS.zt_new_head (d_t d) g) in
         
        (exists (s : PState) (LB : list block), RHEAP s (LB ++ (pre ++ LA) ++ LBL) m) ->
        d_h d' = set_nthN i (d_h d) {| h_kind := K_INF; h_p := Some (ZO_inf z' st'); h_n := h_n (nthN i (d_h d) h_empty) |} ->
        

        DslZlibS.zt_win (d_t d') = DslZlibS.zt_win (d_t d) ->
        DslZlibS.zt_ibufs (d_t d') = DslZlib.ib_update (DslZlibS.zt_ibufs (d_t d)) hid
          {| DslZlib.ib_extra := gzh_extra g; DslZlib.ib_name := gzh_name g; DslZlib.ib_comm := gzh_comment g |} ->
        DslZlibS.zt_ihdr (d_t d') = DslZlibS.zt_ihdr (d_t d) ->
        DslZlibS.zt_heads (d_t d') = DslZlibS.zt_heads t1 ->
        incl F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) ->
        d_blocks d' = nb ++ LibBlkMap.brems F (d_blocks d) -> LBL' = NL ++ LibBlkMap.lrems F (d_blocks d) LBL ->
        LibBlkMap.lbl_rel nb NL ->
        List.NoDup (map fst (d_blocks d)) -> List.NoDup (map fst (d_blocks d')) ->
        Permutation (map fst (d_blocks d')) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d')) -> ZtInvU.ztinv d' ->
        (forall a h, 0 < a -> HA a = Some h -> HA' a = Some h) ->
        trep m' (d_t d') (pre ++ LA) HA' ->
        srep_inf m' (LibBlkMap.bmap (d_blocks d') LBL') HA' (nthN i ps 0) z' st' ->
        

        (forall a, tfp t1 (pre ++ LA) HA' a -> tfp (d_t d) LA HA a \/ NEW a) ->
        (forall a, NEW a ->
           (exists blk, In blk (lib_arena (pre ++ LA)) /\ blk_addr blk <= a < blk_addr blk + blk_size blk
                        /\ forall j, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j ps 0 <> blk_addr blk + 16)
           /\ ~ (nthN i ps 0 <= a < nthN i ps 0 + 112)
           /\ ~ in_block (LibBlkMap.lrems (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) (d_blocks d) LBL) a) ->
        (forall a, in_block (LibBlkMap.lrems (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) (d_blocks d) LBL) a
                   \/ (in_block (lib_arena (pre ++ LA)) a /\ ~ (nthN i ps 0 <= a < nthN i ps 0 + 112) /\ ~ NEW a)
                   \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) -> m' (wa a) = m (wa a)) ->
        (forall a b k, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st') -> LibBlkMap.bmap (d_blocks d') LBL' b = Some k ->
           blk_addr k <= a < blk_addr k + blk_size k ->
           ~ in_block (LibBlkMap.lrems (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) (d_blocks d) LBL) a
           /\ ~ in_block (lib_arena (pre ++ LA)) a
           /\ ~ (PDSL_STATICS <= a < PDSL_STATICS + 88)) ->
         
        0 < hid -> HA' hid = Some hs ->
        trep m t1 (pre ++ LA) HA' -> hdr_cellsO m hs g pe pn pcm ->    
        0 <= pe < 2^64 -> 0 <= pn < 2^64 -> 0 <= pcm < 2^64 ->
        (forall l, gzh_extra g = Some l -> Z.of_nat (length l) = gzh_extra_max g) ->
        (forall l, gzh_name g = Some l -> Z.of_nat (length l) = gzh_name_max g) ->
        (forall l, gzh_comment g = Some l -> Z.of_nat (length l) = gzh_comm_max g) ->
        exists P : mem -> DS -> list Z -> list block -> list block -> Prop,
          LR_FRAME_lawSU P /\ LR_VM_lawSU P /\ (forall m0 d0 ps0 LA0 LBL0, P m0 d0 ps0 LA0 LBL0 -> librep m0 d0 ps0 LA0 LBL0)
          /\ P m' d' ps (pre ++ LA) LBL'
          /\ (forall (st0 : PState) (m1 m2 : mem) (d1 : DS) (ps1 : list Z) (LB1 LA1 LBL1 : list block),
                P m1 d1 ps1 LA1 LBL1 -> d_h d1 = d_h d' -> d_t d1 = d_t d' -> d_blocks d1 = d_blocks d' ->
                d_arena d1 = d_arena d' ->
                RHEAP st0 (LB1 ++ LA1 ++ LBL1) m1 ->
                rw_cells psegsUS m2 AddrUS.d_ihdr
                  [C8 (Z_to_bv 64 hs); C8 (Z_to_bv 64 pe); C8 (Z_to_bv 64 pn); C8 (Z_to_bv 64 pcm);
                   C4 (Z_to_bv 64 (gzh_extra_max g)); C4 (Z_to_bv 64 (gzh_name_max g)); C4 (Z_to_bv 64 (gzh_comm_max g));
                   C4 (Z_to_bv 64 0)] ->
                munch [(AddrUS.d_ihdr, AddrUS.d_ihdr + 48)] m1 m2 -> wmono psegsUS m1 m2 ->
                librep m2 (sd_t d1 (DslZlibS.zt_set_ihdr (d_t d1) hid)) ps1 LA1 LBL1).

  

  Definition LR_SLOT_DEFHDR_B_lawSU : Prop :=
   forall m d ps LA LBL i z ds,
    librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
    (exists (s : PState) (LB : list block), RHEAP s (LB ++ LA ++ LBL) m) ->
    exists HA : Z -> option Z,
      srep_def m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (d_blocks d) LBL) HA (nthN i ps 0) z ds /\ trep m (d_t d) LA HA
      /\ forall (pre : list block) m' d' LBL' z' ds' (F : list N) (nb : list (N * (bptr * Z))) (NL : list block)
                (HA' : Z -> option Z),
         
        (exists (s : PState) (LB : list block), RHEAP s (LB ++ (pre ++ LA) ++ LBL) m) ->
        d_h d' = set_nthN i (d_h d) {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := h_n (nthN i (d_h d) h_empty) |} ->
         
        DslZlibS.zt_win (d_t d') = DslZlibS.zt_win (d_t d) -> DslZlibS.zt_ibufs (d_t d') = DslZlibS.zt_ibufs (d_t d) ->
        DslZlibS.zt_ihdr (d_t d') = DslZlibS.zt_ihdr (d_t d) ->
        (forall k h, nth_error (DslZlibS.zt_heads (d_t d)) k = Some h -> nth_error (DslZlibS.zt_heads (d_t d')) k = Some h) ->
        incl F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) ->
        d_blocks d' = nb ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.brems F (d_blocks d) -> LBL' = NL ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems F (d_blocks d) LBL ->
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel nb NL ->
        List.NoDup (map fst (d_blocks d)) -> List.NoDup (map fst (d_blocks d')) ->
        Permutation (map fst (d_blocks d')) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d')) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d' ->
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.dsk_blk ds' ->
        (forall a h, 0 < a -> HA a = Some h -> HA' a = Some h) ->    
        trep m' (d_t d') (pre ++ LA) HA' ->
        srep_def m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (d_blocks d') LBL') HA' (nthN i ps 0) z' ds' ->
        (forall a, tfp (d_t d') (pre ++ LA) HA' a -> tfp (d_t d) LA HA a \/
           ((exists blk, In blk (lib_arena (pre ++ LA)) /\ blk_addr blk <= a < blk_addr blk + blk_size blk
                         /\ forall j, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j ps 0 <> blk_addr blk + 16)
            /\ ~ (nthN i ps 0 <= a < nthN i ps 0 + 112)
            /\ ~ in_block (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) (d_blocks d) LBL) a)) ->
        (forall a, in_block (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) (d_blocks d) LBL) a
                   \/ (in_block (lib_arena (pre ++ LA)) a /\ ~ (nthN i ps 0 <= a < nthN i ps 0 + 112))
                   \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) -> m' (wa a) = m (wa a)) ->
        (forall a b k, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds') -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (d_blocks d') LBL' b = Some k ->
           blk_addr k <= a < blk_addr k + blk_size k ->
           ~ in_block (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) (d_blocks d) LBL) a /\ ~ in_block (lib_arena (pre ++ LA)) a
           /\ ~ (PDSL_STATICS <= a < PDSL_STATICS + 88)) ->
        librep m' d' ps (pre ++ LA) LBL'.

   
  Definition TREP_FRAME_T : Prop :=
    forall m m' t LA HA, trep m t LA HA -> (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
End HdNewTU.


Section HdNewZSU.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.

  Definition LR_SLOT_DEFHDR_ZS_lawSU : Prop :=
   forall m d ps LA LBL i z ds,
    librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
    

    (exists (s : PState) (LB : list block), RHEAP s (LB ++ LA ++ LBL) m) ->
    exists HA : Z -> option Z,
      srep_def m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (d_blocks d) LBL) HA (nthN i ps 0) z ds /\ trep m (d_t d) LA HA
      /\ (forall a, tfp (d_t d) LA HA a -> ~ (nthN i ps 0 <= a < nthN i ps 0 + 112))
      /\ forall m' d' LBL' z' ds' (F : list N) (nb : list (N * (bptr * Z))) (NL : list block) (HA' : Z -> option Z),
        d_h d' = set_nthN i (d_h d) {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := h_n (nthN i (d_h d) h_empty) |} ->
        d_arena d' = d_arena d ->
        DslZlibS.zt_win (d_t d') = DslZlibS.zt_win (d_t d) -> DslZlibS.zt_ibufs (d_t d') = DslZlibS.zt_ibufs (d_t d) ->
        DslZlibS.zt_ihdr (d_t d') = DslZlibS.zt_ihdr (d_t d) ->
        (forall k h, nth_error (DslZlibS.zt_heads (d_t d)) k = Some h -> nth_error (DslZlibS.zt_heads (d_t d')) k = Some h) ->
        incl F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) ->
        d_blocks d' = nb ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.brems F (d_blocks d) -> LBL' = NL ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems F (d_blocks d) LBL ->
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel nb NL ->
        List.NoDup (map fst (d_blocks d)) -> List.NoDup (map fst (d_blocks d')) ->
        Permutation (map fst (d_blocks d')) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d')) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d' ->
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.dsk_blk ds' ->
        (forall a h, 0 < a -> HA a = Some h -> HA' a = Some h) ->
        trep m' (d_t d') LA HA' ->
        srep_def m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (d_blocks d') LBL') HA' (nthN i ps 0) z' ds' ->
        (forall a, tfp (d_t d') LA HA' a -> tfp (d_t d) LA HA a \/
           ((exists blk, In blk (lib_arena LA) /\ blk_addr blk <= a < blk_addr blk + blk_size blk
                         /\ forall j, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j ps 0 <> blk_addr blk + 16)
            /\ ~ (nthN i ps 0 <= a < nthN i ps 0 + 112)
            /\ ~ in_block (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) (d_blocks d) LBL) a)) ->
        (forall a, in_block (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) (d_blocks d) LBL) a
                   \/ (in_block (lib_arena LA) a /\ ~ (nthN i ps 0 <= a < nthN i ps 0 + 112))
                   \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) -> m' (wa a) = m (wa a)) ->
        (forall a b k, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds') -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (d_blocks d') LBL' b = Some k ->
           blk_addr k <= a < blk_addr k + blk_size k ->
           ~ in_block (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) (d_blocks d) LBL) a /\ ~ in_block (lib_arena LA) a
           /\ ~ (PDSL_STATICS <= a < PDSL_STATICS + 88)) ->
        librep m' d' ps LA LBL'.

  Definition LR_SLOT_INFHDR_ZS_lawSU : Prop :=
   forall m d ps LA LBL i z st,
    librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
     
    (exists (s : PState) (LB : list block), RHEAP s (LB ++ LA ++ LBL) m) ->
    exists HA : Z -> option Z,
      srep_inf m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (d_blocks d) LBL) HA (nthN i ps 0) z st /\ trep m (d_t d) LA HA
      /\ (forall a, tfp (d_t d) LA HA a -> ~ (nthN i ps 0 <= a < nthN i ps 0 + 112))
      /\ forall m' d' LBL' z' st' (F : list N) (nb : list (N * (bptr * Z))) (NL : list block) (HA' : Z -> option Z),
        d_h d' = set_nthN i (d_h d) {| h_kind := K_INF; h_p := Some (ZO_inf z' st'); h_n := h_n (nthN i (d_h d) h_empty) |} ->
        d_arena d' = d_arena d ->
        DslZlibS.zt_win (d_t d') = DslZlibS.zt_win (d_t d) -> DslZlibS.zt_ibufs (d_t d') = DslZlibS.zt_ibufs (d_t d) ->
        DslZlibS.zt_ihdr (d_t d') = DslZlibS.zt_ihdr (d_t d) ->
        (forall k h, nth_error (DslZlibS.zt_heads (d_t d)) k = Some h -> nth_error (DslZlibS.zt_heads (d_t d')) k = Some h) ->
        incl F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) ->
        d_blocks d' = nb ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.brems F (d_blocks d) -> LBL' = NL ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems F (d_blocks d) LBL ->
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel nb NL ->
        List.NoDup (map fst (d_blocks d)) -> List.NoDup (map fst (d_blocks d')) ->
        Permutation (map fst (d_blocks d')) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d')) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d' ->
        (forall a h, 0 < a -> HA a = Some h -> HA' a = Some h) ->
        trep m' (d_t d') LA HA' ->
        srep_inf m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (d_blocks d') LBL') HA' (nthN i ps 0) z' st' ->
        

        (forall a, tfp (d_t d') LA HA' a -> tfp (d_t d) LA HA a \/
           ((exists blk, In blk (lib_arena LA) /\ blk_addr blk <= a < blk_addr blk + blk_size blk
                         /\ forall j, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j ps 0 <> blk_addr blk + 16)
            /\ ~ (nthN i ps 0 <= a < nthN i ps 0 + 112)
            /\ ~ in_block (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) (d_blocks d) LBL) a)) ->
         
        (forall a, in_block (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) (d_blocks d) LBL) a
                   \/ (in_block (lib_arena LA) a /\ ~ (nthN i ps 0 <= a < nthN i ps 0 + 112)
                       /\ ~ (tfp (d_t d') LA HA' a /\ ~ tfp (d_t d) LA HA a))
                   \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) -> m' (wa a) = m (wa a)) ->
        (forall a b k, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st') -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (d_blocks d') LBL' b = Some k ->
           blk_addr k <= a < blk_addr k + blk_size k ->
           ~ in_block (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) (d_blocks d) LBL) a /\ ~ in_block (lib_arena LA) a
           /\ ~ (PDSL_STATICS <= a < PDSL_STATICS + 88)) ->
        librep m' d' ps LA LBL'.
End HdNewZSU.
