(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require ZtInvU.                   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiHdKept.              
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarDef.   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarReq.   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A_hsiteS.             
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA ZHooksD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ArmStmtA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
Local Notation wz z := (Z_to_bv 64 z).

 
 
 


Fixpoint lbl_relA (bl : list (N * (aptrA * Z))) (LBL : list ablk3) : Prop :=
  match bl, LBL with
  | [], [] => True
  | (b, (p, n)) :: bl', blk :: LBL' => fst (fst blk) = p /\ ab3_size blk = n /\ lbl_relA bl' LBL'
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
  match blk_lookup b bl with Some _ => blk_remove b bl | None => bl end.
Fixpoint lremsA (F : list N) (bl : list (N * (aptrA * Z))) (LBL : list ablk3) : list ablk3 :=
  match F with [] => LBL | b :: F' => lremsA F' (bremA b bl) (lremA b bl LBL) end.
Fixpoint bremsA (F : list N) (bl : list (N * (aptrA * Z))) : list (N * (aptrA * Z)) :=
  match F with [] => bl | b :: F' => bremsA F' (bremA b bl) end.

 
 
 
Definition hpA (o : option zobj) (pv : Z) : Prop := match o with None => pv = 0 | Some _ => 0 < pv < 2^64 end.
Definition kind_ofA (o : option zobj) : Z :=
  match o with None => 0 | Some (ZO_raw _) => K_RAW | Some (ZO_zbuf _) => K_ZBUF | Some (ZO_def _ _) => K_DEF
          | Some (ZO_inf _ _) => K_INF end.
Definition oblkA (b : option N) : list N := match b with Some b => [b] | None => [] end.
Definition def_blksA (ds : deflate_state) : list N :=
  ds_self_blk ds :: oblkA (ds_window_blk ds) ++ oblkA (ds_prev_blk ds) ++ oblkA (ds_head_blk ds)
  ++ oblkA (ds_pending_buf_blk ds).
Definition inf_blksA (st : inflate_state) : list N := is_self_blk st :: oblkA (is_window_blk st).
Definition obj_blksA (o : option zobj) : list N :=
  match o with Some (ZO_def _ ds) => def_blksA ds | Some (ZO_inf _ st) => inf_blksA st | _ => [] end.
Definition slots_blksA (h : list (handle zobj)) : list N := flat_map (fun e => obj_blksA (h_p e)) h.

 
 
 
 
Definition fp_blksA (L : N -> option ablk3) (ids : list N) (a : Z) : Prop :=
  exists b blk, In b ids /\ L b = Some blk /\ ab3_addr blk <= a < ab3_addr blk + ab3_size blk.
 
Definition fp_strmA (pv a : Z) : Prop := pv <= a < pv + 112.
 
Definition with_shadowA (P : Z -> Prop) (a : Z) : Prop := P a \/ exists a', P a' /\ a = shadow_of a'.
 
Definition keepsA (m m' : mem) (P : Z -> Prop) : Prop :=
  forall a, 0 <= a < 2^64 -> P a ->
    m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None).
 
Definition ihdr_rangeA (a : Z) : Prop := AddrA.d_ihdr <= a < AddrA.d_ihdr + 48.

 
Definition zs_curwA (m : mem) (pv : Z) (ni ai no ao : word) : Prop :=
  rw_cells psegs m (pv + AddrA.o_z_stream__next_in) [C8 ni] /\ rw_cells psegs m (pv + AddrA.o_z_stream__avail_in) [C4 ai]
  /\ rw_cells psegs m (pv + AddrA.o_z_stream__next_out) [C8 no] /\ rw_cells psegs m (pv + AddrA.o_z_stream__avail_out) [C4 ao].
Definition cur_ivlA (pv a : Z) : Prop :=
  (pv + AddrA.o_z_stream__next_in <= a < pv + AddrA.o_z_stream__next_in + 8)
  \/ (pv + AddrA.o_z_stream__avail_in <= a < pv + AddrA.o_z_stream__avail_in + 4)
  \/ (pv + AddrA.o_z_stream__next_out <= a < pv + AddrA.o_z_stream__next_out + 8)
  \/ (pv + AddrA.o_z_stream__avail_out <= a < pv + AddrA.o_z_stream__avail_out + 4).

 
 
 
Definition slot_words_apartA (h : list (handle zobj)) (ps : list Z) : Prop :=
  forall i j, (i < 16)%nat -> (j < 16)%nat -> i <> j -> h_p (nth i h h_empty) <> None ->
    h_p (nth j h h_empty) <> None -> nth i ps 0 <> nth j ps 0.


Definition CARS (st : inflate_state) : Prop :=
  InflateCarDef.CAR st /\ InflateCarReq.CARq st /\ InflateCarReq.CARw st.
Lemma cars_step : forall s s', (InflateCarDef.CAR s -> InflateCarDef.CAR s') -> (InflateCarReq.CARq s -> InflateCarReq.CARq s') ->
  (InflateCarReq.CARw s -> InflateCarReq.CARw s') -> CARS s -> CARS s'.
Proof. intros s s' HC HQ HW (C & Q & W). exact (conj (HC C) (conj (HQ Q) (HW W))). Qed.
Lemma cars_car : forall s, CARS s -> InflateCarDef.CAR s.
Proof. intros s H. exact (proj1 H). Qed.
Lemma cars_carq : forall s, CARS s -> InflateCarReq.CARq s.
Proof. intros s H. exact (proj1 (proj2 H)). Qed.
Lemma cars_carw : forall s, CARS s -> InflateCarReq.CARw s.
Proof. intros s H. exact (proj2 (proj2 H)). Qed.

Definition zt_slot_okA (t : zt) (e : handle zobj) : Prop :=
  match h_p e with
  | Some (ZO_def _ ds) =>
      (ds_gzhead ds = 0
       \/ (In (ds_gzhead ds) (map fst (zt_heads t)) /\ ZtInvU.hdr_nul (hd_lookup (zt_heads t) (ds_gzhead ds))
           /\ ZtInvU.hdr_xlen (hd_lookup (zt_heads t) (ds_gzhead ds)) /\ ~ In (ds_gzhead ds) (map fst (zt_ibufs t))))
      /\ ZtInvU.def_hdr_ok t (h_n e) ds
  | Some (ZO_inf _ st) =>
      (is_head st = 0 \/ (In (is_head st) (map fst (zt_ibufs t)) /\ ZiHdKept.hfit (hd_lookup (zt_heads t) (is_head st))))
      /\ CARS st    
  | _ => True
  end.
Definition strm_tfp_apartA (h : list (handle zobj)) (ps : list Z) (T : Z -> Prop) : Prop :=
  forall i a, (i < 16)%nat -> lib_payload (h_p (nth i h h_empty)) = true -> fp_strmA (nth i ps 0) a -> T a -> False.
Definition bytes_tfp_apartA (h : list (handle zobj)) (ps : list Z) (T : Z -> Prop) : Prop :=
  forall i a bs, (i < 16)%nat -> h_p (nth i h h_empty) = Some (ZO_raw bs) \/ h_p (nth i h h_empty) = Some (ZO_zbuf bs) ->
    nth i ps 0 <= a < nth i ps 0 + zlength bs -> T a -> False.
Definition bytes_tfp_newA (T : Z -> Prop) (pv : Z) (e : handle zobj) : Prop :=
  match h_p e with
  | Some (ZO_raw bs) | Some (ZO_zbuf bs) => forall a, pv <= a < pv + zlength bs -> T a -> False
  | _ => True
  end.

 
 
 
 
Definition statics_cellsA (m : mem) : Prop :=
  (exists armed, 0 <= armed < 256 /\ rw_cells psegs m AddrA.d_dsl_alloc_armed [C1 (Z_to_bv 8 armed)])
  /\ (exists w, rw_cells psegs m AddrA.d_sc_in [C8 w]) /\ (exists w, rw_cells psegs m AddrA.d_sc_out [C8 w])
  /\ (exists w, rw_cells psegs m AddrA.d_sc_dict [C8 w]) /\ (exists w, rw_cells psegs m AddrA.d_sc_win [C8 w]).
Definition fa_ready1A (m : mem) : Prop := rw_cells psegs m AddrA.d_fa_ready [C1 (Z_to_bv 8 1)].
 
Definition statics_rngA (a : Z) : Prop :=
  (AddrA.d_dsl_alloc_armed <= a < AddrA.d_dsl_alloc_armed + 1) \/ (AddrA.d_fa_ready <= a < AddrA.d_fa_ready + 1)
  \/ (AddrA.d_sc_in <= a < AddrA.d_sc_in + 8) \/ (AddrA.d_sc_out <= a < AddrA.d_sc_out + 8)
  \/ (AddrA.d_sc_dict <= a < AddrA.d_sc_dict + 8) \/ (AddrA.d_sc_win <= a < AddrA.d_sc_win + 8).


Definition in_lib_arenaA (LA : list ablk3) (pv n : Z) : Prop :=
  exists blk, In blk (A_hsiteS.pay_arenaA LA) /\ pv = ab3_addr blk + 16 /\ 16 + n <= ab3_size blk.
 
Definition begun_okA (d : DS) : Prop :=
  Forall (fun e => e = h_empty) (d_h d) /\ d_blocks d = [] /\ zt_heads (d_t d) = [] /\ zt_ibufs (d_t d) = []
  /\ zt_ihdr (d_t d) = 0 /\ 1 <= zt_next_hid (d_t d).

 
 
 
Section LawsA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
   
  Record lib_lawsA : Prop := mkLibLawsA {
    ll_frameA : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, 0 <= a < 2^64 ->
         (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
          \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
         m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
      arena_blocks_ofA d LA -> librep m' d ps LA LBL;
    ll_frame_sA : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, 0 <= a < 2^64 ->
         (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (AddrA.d_fa_ready <= a < AddrA.d_sc_win + 32)
          \/ (AddrA.d_dsl_alloc_armed <= a < AddrA.d_dsl_alloc_armed + 32)
          \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
         m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
      arena_blocks_ofA d LA -> librep m' d ps LA LBL;
    ll_vmA : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
      d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL;
    ll_arenaA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
      d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL;
    ll_clearA : forall m d ps LA LBL i, librep m d ps LA LBL -> lib_payload (h_p (nthN i (d_h d) h_empty)) = false ->
      librep m (hclr i d) (set_nthN i ps 0) LA LBL;
    ll_beginA : forall m d ps (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z),
      begun_okA d -> ps = repeat 0 16%nat -> length (d_h d) = 16%nat ->
      DslZlib.zt_win (d_t d) = arr_make (Z.of_N DslZlib.SC_WIN) 0 ->
      rw_cells psegs m AddrA.d_sc_in [C8 (wz (A1 + 16))] -> rw_cells psegs m AddrA.d_sc_out [C8 (wz (A2 + 16))] ->
      rw_cells psegs m AddrA.d_sc_dict [C8 (wz (A3 + 16))] -> rw_cells psegs m AddrA.d_sc_win [C8 (wz (A4 + 16))] ->
      rw_cells psegs m AddrA.d_fa_ready [C1 (Z_to_bv 8 1)] ->
      rw_cells psegs m AddrA.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
      rw_cells psegs m (A4 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
       
      (exists armed, 0 <= armed < 256 /\ rw_cells psegs m AddrA.d_dsl_alloc_armed [C1 (Z_to_bv 8 armed)]) ->
      librep m d ps [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] [];
    ll_emptyA : forall m d ps LA LBL, librep m d ps LA LBL -> Forall (fun e => h_kind e = 0) (d_h d) ->
      LBL = [] /\ d_blocks d = [];
    ll_staticsA : forall m d ps LA LBL, librep m d ps LA LBL ->
      (exists armed, 0 <= armed < 256 /\ rw_cells psegs m AddrA.d_dsl_alloc_armed [C1 (Z_to_bv 8 armed)])
      /\ (exists cs, cells_size cs = 48%nat /\ rw_cells psegs m AddrA.d_ihdr cs)
      /\ (exists w, rw_cells psegs m AddrA.d_sc_in [C8 w]) /\ (exists w, rw_cells psegs m AddrA.d_sc_out [C8 w])
      /\ (exists w, rw_cells psegs m AddrA.d_sc_dict [C8 w]) /\ (exists w, rw_cells psegs m AddrA.d_sc_win [C8 w]);
    ll_fa_readyA : forall m d ps LA LBL, librep m d ps LA LBL -> rw_cells psegs m AddrA.d_fa_ready [C1 (Z_to_bv 8 1)];
    ll_bytesA : forall m d ps LA LBL i o bs, librep m d ps LA LBL -> (i < 16)%N ->
      h_p (nthN i (d_h d) h_empty) = Some o -> (o = DslZlib.ZO_raw bs \/ o = DslZlib.ZO_zbuf bs) ->
      h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegs m (nthN i ps 0) (to_bytes bs)
      /\ exists p A t, In (p, A, t) (lib_arenaA LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t;
    ll_kindsA : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
      (h_kind e = DslZlib.K_DEF <-> exists z ds, h_p e = Some (DslZlib.ZO_def z ds))
      /\ (h_kind e = DslZlib.K_INF <-> exists z st, h_p e = Some (DslZlib.ZO_inf z st))
      /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
      /\ (h_kind e = DslZlib.K_RAW <-> exists bs, h_p e = Some (DslZlib.ZO_raw bs))
      /\ (h_kind e = DslZlib.K_ZBUF <-> exists bs, h_p e = Some (DslZlib.ZO_zbuf bs));
    ll_hp_noneA : forall pv, hp None pv <-> pv = 0;
    ll_hp_someA : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv;
    ll_hp_nzA : forall o pv, hp (Some o) pv -> 0 < pv;
    ll_zstrmA : forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
      lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arenaA LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t
  }.

  

  Definition lr_file_stmtA : Prop :=
    forall m d ps LA LBL i kind o bs pv, librep m d ps LA LBL -> (i < 16)%N ->
    nthN i (d_h d) h_empty = h_empty ->
    (kind = K_RAW /\ o = ZO_raw bs) \/ (kind = K_ZBUF /\ o = ZO_zbuf bs) -> 0 < pv < 2^64 -> bytes_at psegs m pv (to_bytes bs) ->
    (exists p A t, In (p, A, t) (A_hsiteS.pay_arenaA LA) /\ pv = A + 16 /\ 16 + zlength bs <= t) ->
    (forall j, (j < 16)%N -> j <> i -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j ps 0 <> pv) ->
    forall (m0 : mem) (d0 : DS) ps0 LA0 LBL0 blk, librep m0 d0 ps0 LA0 LBL0 -> d_t d0 = d_t d -> LA = blk :: LA0 ->
    (forall a, pv <= a < pv + zlength bs -> ~ (A_DSLC_LO <= a < A_DSLC_HI) /\ ~ in_ablk3 (lib_arenaA LA0) a) ->
    librep m (sd_h d (set_nthN i (d_h d) (A_hsiteS.hput_eA kind o (zlength bs)))) (set_nthN i ps pv) LA LBL.
End LawsA.

 
 
 
Section LibRepA.
  Context {rc : runConstT}.
  

  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.

  

   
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
                          \/ (exists a', (fp_strmA pv a' \/ fp_blksA L (def_blksA ds) a') /\ a = shadow_of a')) ->
    (exists ni ai no ao : word, zs_curwA m' pv ni ai no ao) -> srep_defA m' L HA pv z ds.
  Definition SREP_INF_CUR_FRAME_A : Prop := forall m m' L HA pv z st, srep_infA m L HA pv z st ->
    keepsA m m' (fun a => (fp_strmA pv a /\ ~ cur_ivlA pv a) \/ fp_blksA L (inf_blksA st) a
                          \/ (exists a', (fp_strmA pv a' \/ fp_blksA L (inf_blksA st) a') /\ a = shadow_of a')) ->
    (exists ni ai no ao : word, zs_curwA m' pv ni ai no ao) -> srep_infA m' L HA pv z st.
   
  Definition SREP_DEF_HA_A : Prop := forall m L HA HA' pv z ds, srep_defA m L HA pv z ds ->
    HA' (ds_gzhead ds) = HA (ds_gzhead ds) -> srep_defA m L HA' pv z ds.
  Definition SREP_INF_HA_A : Prop := forall m L HA HA' pv z st, srep_infA m L HA pv z st ->
    HA' (is_head st) = HA (is_head st) -> srep_infA m L HA' pv z st.
  

  Definition TREP_FRAME_A : Prop := forall m m' t LA HA, trepA m t LA HA -> keepsA m m' (tfpA t LA HA) -> trepA m' t LA HA.
  Definition TREP_FP_A : Prop := forall m t LA HA a, trepA m t LA HA -> tfpA t LA HA a ->
    ihdr_rangeA a \/ in_ablk3 (lib_arenaA LA) a.
  Definition TREP_ARENA_A : Prop := forall m t LA HA blk, trepA m t LA HA -> (3 <= length LA)%nat ->
    trepA m t (blk :: LA) HA /\ (forall a, tfpA t (blk :: LA) HA a -> tfpA t LA HA a).
  Definition TREP_CELLS_A : Prop := forall m t LA HA, trepA m t LA HA ->
    exists cs, cells_size cs = 48%nat /\ rw_cells psegs m AddrA.d_ihdr cs.
  

  Definition TREP_BEGIN_A : Prop := forall m t (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z) (HA : Z -> option Z),
    zt_ihdr t = 0 -> zt_heads t = [] -> zt_ibufs t = [] -> zt_win t = arr_make (Z.of_N SC_WIN) 0 ->
    rw_cells psegs m AddrA.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
    rw_cells psegs m (A4 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
    trepA m t [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] HA.
  Definition TREP_T_A : Prop := forall m t t' LA HA, trepA m t LA HA -> zt_win t' = zt_win t -> zt_ihdr t' = zt_ihdr t ->
    zt_heads t' = zt_heads t -> zt_ibufs t' = zt_ibufs t -> trepA m t' LA HA.
  Definition rep_lawsA : Prop :=
    SREP_DEF_FRAME_A /\ SREP_INF_FRAME_A /\ SREP_DEF_MAP_A /\ SREP_INF_MAP_A
    /\ TREP_FRAME_A /\ TREP_FP_A /\ TREP_ARENA_A /\ TREP_CELLS_A /\ TREP_BEGIN_A /\ TREP_T_A.

   
  Definition slot_repA (m : mem) (L : N -> option ablk3) (HA : Z -> option Z) (LA : list ablk3) (pv : Z)
      (e : handle zobj) : Prop :=
    h_kind e = kind_ofA (h_p e) /\ hpA (h_p e) pv /\
    match h_p e with
    | None => True
    | Some (ZO_raw bs) | Some (ZO_zbuf bs) =>
        h_n e = zlength bs /\ bytes_at psegs m pv (to_bytes bs) /\ in_lib_arenaA LA pv (zlength bs)
    | Some (ZO_def z ds) => in_lib_arenaA LA pv 112 /\ srep_defA m L HA pv z ds
    | Some (ZO_inf z st) => in_lib_arenaA LA pv 112 /\ srep_infA m L HA pv z st
    end.
  

  Definition librepAx (m : mem) (d : DS) (ps : list Z) (LA LBL : list ablk3) (HA : Z -> option Z) : Prop :=
    (statics_cellsA m /\ fa_ready1A m)
    /\ (trepA m (d_t d) LA HA
        /\ forall i, (i < 16)%nat -> slot_repA m (bmapA (d_blocks d) LBL) HA LA (nth i ps 0) (nth i (d_h d) h_empty))
    /\ lbl_relA (d_blocks d) LBL
    /\ Permutation (map fst (d_blocks d)) (slots_blksA (d_h d))
    /\ strm_tfp_apartA (d_h d) ps (tfpA (d_t d) LA HA)
    /\ (4 <= length LA)%nat /\ length (d_h d) = 16%nat /\ length ps = 16%nat
    /\ slot_words_apartA (d_h d) ps
    /\ ZtInvU.ztinv d
    /\ bytes_tfp_apartA (d_h d) ps (tfpA (d_t d) LA HA).
  Definition librepA (m : mem) (d : DS) (ps : list Z) (LA LBL : list ablk3) : Prop := exists HA, librepAx m d ps LA LBL HA.
   
  Definition librepAH (HA : Z -> option Z) : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop :=
    fun m d ps LA LBL => librepAx m d ps LA LBL HA.

   
  Definition slot_fpA (L : N -> option ablk3) (pv : Z) (e : handle zobj) (a : Z) : Prop :=
    match h_p e with
    | None => False
    | Some (ZO_raw bs) | Some (ZO_zbuf bs) => pv <= a < pv + zlength bs
    | Some (ZO_def z ds) => with_shadowA (fun x => fp_strmA pv x \/ fp_blksA L (def_blksA ds) x) a
    | Some (ZO_inf z st) => with_shadowA (fun x => fp_strmA pv x \/ fp_blksA L (inf_blksA st) x) a
    end.

   
   
   
   
  Definition LIB_LAWS_A : Prop := rep_lawsA -> lib_lawsA librepA hpA.
   
  Definition LIB_LAWS_AH : Prop := rep_lawsA -> forall HA, lib_lawsA (librepAH HA) hpA.
  Definition LR_FILE_AH : Prop := rep_lawsA -> forall HA, lr_file_stmtA (librepAH HA).
   
  Definition ARM_OF_H_A : Prop :=
    forall (RESV : list (Z * Z)) (zstepD : N -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PStateA aptrA zt zobj Z)
           (zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit)
           (zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit)
           (zser_def : zt -> Z -> zstrm -> deflate_state -> list Z) (zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z)
           (AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface) (glob_shzA exit_kitA : mem -> Prop)
           (k : N),
      (forall HA, arm_stmtAx RESV zstepD zkill_def zkill_inf zser_def zser_inf (librepAH HA) hpA AI glob_shzA exit_kitA k) ->
      arm_stmtAx RESV zstepD zkill_def zkill_inf zser_def zser_inf librepA hpA AI glob_shzA exit_kitA k.

  

  Definition LU_REPLACE_A : Prop := rep_lawsA ->
    forall m m' d ps LA LBL HA i e' pv' (nb : list (N * (aptrA * Z))) (NL : list ablk3),
      librepAx m d ps LA LBL HA -> (i < 16)%nat ->
      lbl_relA nb NL -> (forall b x, In b (map fst nb) -> In x (d_blocks d) -> fst x <> b) ->
      Permutation (map fst nb ++ obj_blksA (h_p (nth i (d_h d) h_empty))) (obj_blksA (h_p e')) ->
      keepsA m m' (fun a => statics_rngA a \/ tfpA (d_t d) LA HA a
                            \/ (exists j, (j < 16)%nat /\ j <> i
                                          /\ slot_fpA (bmapA (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a)) ->
      slot_repA m' (bmapA (nb ++ d_blocks d) (NL ++ LBL)) HA LA pv' e' ->
      (lib_payload (h_p e') = true -> forall a, fp_strmA pv' a -> tfpA (d_t d) LA HA a -> False) ->
      (h_p e' <> None -> forall j, (j < 16)%nat -> j <> i -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> pv') ->
      zt_slot_okA (d_t d) e' ->
      bytes_tfp_newA (tfpA (d_t d) LA HA) pv' e' ->
      librepAx m' (sd_blocks (sd_h d (set_nth i (d_h d) e')) (nb ++ d_blocks d)) (set_nth i ps pv') LA (NL ++ LBL) HA.
   
  Definition LU_SAME_A : Prop := rep_lawsA ->
    forall m m' d ps LA LBL HA i e' pv',
      librepAx m d ps LA LBL HA -> (i < 16)%nat ->
      Permutation (obj_blksA (h_p (nth i (d_h d) h_empty))) (obj_blksA (h_p e')) ->
      keepsA m m' (fun a => statics_rngA a \/ tfpA (d_t d) LA HA a
                            \/ (exists j, (j < 16)%nat /\ j <> i
                                          /\ slot_fpA (bmapA (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a)) ->
      slot_repA m' (bmapA (d_blocks d) LBL) HA LA pv' e' ->
      (lib_payload (h_p e') = true -> forall a, fp_strmA pv' a -> tfpA (d_t d) LA HA a -> False) ->
      (h_p e' <> None -> forall j, (j < 16)%nat -> j <> i -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> pv') ->
      zt_slot_okA (d_t d) e' ->
      bytes_tfp_newA (tfpA (d_t d) LA HA) pv' e' ->
      librepAx m' (sd_h d (set_nth i (d_h d) e')) (set_nth i ps pv') LA LBL HA.
   
  Definition LU_KILL_A : Prop := rep_lawsA ->
    forall m d ps LA LBL HA i F,
      librepAx m d ps LA LBL HA -> (i < 16)%nat -> List.NoDup (map fst (d_blocks d)) ->
      Permutation F (obj_blksA (h_p (nth i (d_h d) h_empty))) ->
      librepAx m (sd_blocks (hclr (N.of_nat i) d) (bremsA F (d_blocks d))) (set_nth i ps 0) LA (lremsA F (d_blocks d) LBL) HA.
End LibRepA.
