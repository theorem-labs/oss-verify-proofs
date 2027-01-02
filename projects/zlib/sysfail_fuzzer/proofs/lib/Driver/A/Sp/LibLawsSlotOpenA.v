(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg ArmStmtSA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA LibRepA LibLawsGlueA.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation memA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.mem.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation psegsAS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.psegsAS.
Local Notation rw_cells := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells.
Local Notation ab3_addr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr.
Local Notation ab3_size := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size.
Local Notation bmapA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.bmapA.
Local Notation bremsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.bremsA.
Local Notation lremsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.lremsA.
Local Notation lbl_relA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.lbl_relA.
Local Notation def_blksA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.def_blksA.
Local Notation inf_blksA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.inf_blksA.
Local Notation slots_blksA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.slots_blksA.
Local Notation keepsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.keepsA.
Local Notation with_shadowA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.with_shadowA.
Local Notation statics_rngA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.statics_rngA.
Local Notation ihdr_rangeA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.ihdr_rangeA.
Local Notation fp_strmA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.fp_strmA.
Local Notation fp_blksA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.fp_blksA.
Local Notation lib_arenaA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.lib_arenaA.
Local Notation in_ablk3 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.in_ablk3.
Local Notation ztinvA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv.
Local Notation dsk_blkA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.dsk_blk.
Local Notation K_DEFA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_DEF.
Local Notation K_INFA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_INF.
Local Notation SC_WINA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.SC_WIN.

 
Definition in_blk3A (LB : list ablk3) (a n : Z) : Prop :=
  exists b, In b LB /\ ab3_addr b <= a /\ a + n <= ab3_addr b + ab3_size b.



Definition rih_bufA (m : memA) (RNG : footprint) (LA : list ablk3) (lo sp : Z) (o : option (list Z)) (p cap : Z) : Prop :=
  match o with
  | None => p = 0
  | Some l => 0 < p /\ cap = zlength l /\ zlength l < 2^16 /\ Forall (fun v => 0 <= v < 256) l
              /\ u8ro psegsAS m p (to_bytes l) /\ (0 < zlength l -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shz psegsAS m p (zlength l))
              /\ p + zlength l + 16 <= 2^47 /\ (p + zlength l <= lo \/ sp <= p)
              /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG p (zlength l)
              /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shadow_of p)
                   (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.nshz p (zlength l)))
              /\ in_blk3A LA p (zlength l)
  end.

 
Definition rih_cellsA (m : memA) (RNG : footprint) (LA : list ablk3) (lo sp : Z) (t : zt) : Prop :=
  exists (h e n c emax nmax cmax : Z) (pad : list BvBase.byte),
    rw_cells psegsAS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_ihdr
      [C8 (wz h); C8 (wz e); C8 (wz n); C8 (wz c); C4 (wz emax); C4 (wz nmax); C4 (wz cmax); CB 4 pad]
    /\ (if zt_ihdr t =? 0 then h = 0
        else let g := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hd_lookup (zt_heads t) (zt_ihdr t) in
             let b := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_lookup (zt_ibufs t) (zt_ihdr t) in
             0 < h /\ h mod 8 = 0 /\ h + 80 <= lo /\ in_blk3A LA h 80
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shz0 psegsAS m h 80
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG h 80
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shadow_of h) 10
             /\ rw_cells psegsAS m h [C4 (wz (gzh_text g))] /\ rw_cells psegsAS m (h + 8) [C8 (wz (gzh_time g))]
             /\ rw_cells psegsAS m (h + 16) [C4 (wz (gzh_xflags g))] /\ rw_cells psegsAS m (h + 20) [C4 (wz (gzh_os g))]
             /\ rw_cells psegsAS m (h + 32) [C4 (wz (gzh_extra_len g))]
             /\ rw_cells psegsAS m (h + 68) [C4 (wz (gzh_hcrc g))] /\ rw_cells psegsAS m (h + 72) [C4 (wz (gzh_done g))]
             /\ -2^31 <= gzh_text g < 2^31 /\ 0 <= gzh_time g < 2^64 /\ -2^31 <= gzh_xflags g < 2^31
             /\ -2^31 <= gzh_os g < 2^31 /\ 0 <= gzh_extra_len g < 2^32 /\ -2^31 <= gzh_hcrc g < 2^31
             /\ -2^31 <= gzh_done g < 2^31
             /\ rih_bufA m RNG LA lo sp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_extra b) e emax
             /\ rih_bufA m RNG LA lo sp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_name b) n nmax
             /\ rih_bufA m RNG LA lo sp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_comm b) c cmax).

 
Definition hdr_cellsA (m : memA) (s : Z) (g : gz_header) (ex nm cm : Z) : Prop :=
  rw_cells psegsAS m (s + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.o_gz_header__text) [C4 (wz (gzh_text g))]
  /\ rw_cells psegsAS m (s + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.o_gz_header__time) [C8 (wz (gzh_time g))]
  /\ rw_cells psegsAS m (s + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.o_gz_header__xflags) [C4 (wz (gzh_xflags g))]
  /\ rw_cells psegsAS m (s + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.o_gz_header__os) [C4 (wz (gzh_os g))]
  /\ rw_cells psegsAS m (s + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.o_gz_header__extra) [C8 (wz ex)]
  /\ rw_cells psegsAS m (s + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.o_gz_header__extra_len) [C4 (wz (gzh_extra_len g))]
  /\ rw_cells psegsAS m (s + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.o_gz_header__extra_max) [C4 (wz (gzh_extra_max g))]
  /\ rw_cells psegsAS m (s + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.o_gz_header__name) [C8 (wz nm)]
  /\ rw_cells psegsAS m (s + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.o_gz_header__name_max) [C4 (wz (gzh_name_max g))]
  /\ rw_cells psegsAS m (s + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.o_gz_header__comment) [C8 (wz cm)]
  /\ rw_cells psegsAS m (s + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.o_gz_header__comm_max) [C4 (wz (gzh_comm_max g))]
  /\ rw_cells psegsAS m (s + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.o_gz_header__hcrc) [C4 (wz (gzh_hcrc g))]
  /\ rw_cells psegsAS m (s + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.o_gz_header__done) [C4 (wz (gzh_done g))].

Section LibLawsSlotOpenA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable librep : memA -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Variable srep_defA : memA -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : memA -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : memA -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
   
  Variable hfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Z -> Prop.

   
  Definition heap_atA (m : memA) (LA LBL : list ablk3) : Prop :=
    exists L RNG st (LB : list ablk3) FK,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI L RNG st
        (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.to_ablock (LB ++ LA ++ LBL) ++ FK) m.

  Definition LR_LBL_REL_lawA : Prop :=
    forall (m : memA) (d : DS) (ps : list Z) (LA LBL : list ablk3), librep m d ps LA LBL -> lbl_relA (d_blocks d) LBL.

  Definition LR_SLOT_DEF_lawA : Prop :=
   forall (m : memA) (d : DS) (ps : list Z) (LA LBL : list ablk3) (i : N) z ds,
    librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
    heap_atA m LA LBL ->
    exists HA : Z -> option Z,
      srep_defA m (bmapA (d_blocks d) LBL) HA (nthN i ps 0) z ds
      /\ forall (m' : memA) (d' : DS) LBL' z' ds' s' e' (F : list N) (nb : list (N * (aptrA * Z))) (NL : list ablk3),
        d_h d' = set_nthN i (d_h d) {| h_kind := K_DEFA; h_p := Some (ZO_def z' ds'); h_n := h_n (nthN i (d_h d) h_empty) |} ->
        d_t d' = zt_set_errno (zt_set_sys (d_t d) s') e' -> d_arena d' = d_arena d ->
        incl F (def_blksA ds) ->
        d_blocks d' = nb ++ bremsA F (d_blocks d) -> LBL' = NL ++ lremsA F (d_blocks d) LBL ->
        lbl_relA nb NL ->
        NoDup (map fst (d_blocks d)) -> NoDup (map fst (d_blocks d')) ->
        Permutation (map fst (d_blocks d')) (slots_blksA (d_h d')) -> ztinvA d' ->
        dsk_blkA ds' ->
        srep_defA m' (bmapA (d_blocks d') LBL') HA (nthN i ps 0) z' ds' ->
        keepsA m m' (fun a => with_shadowA (fun x => in_ablk3 (lremsA (def_blksA ds) (d_blocks d) LBL) x
                                                    \/ (in_ablk3 (lib_arenaA LA) x /\ ~ fp_strmA (nthN i ps 0) x)) a
                              \/ (statics_rngA a \/ ihdr_rangeA a)) ->
        (forall a, with_shadowA (fun x => fp_blksA (bmapA (d_blocks d') LBL') (def_blksA ds') x) a ->
           ~ with_shadowA (fun x => in_ablk3 (lremsA (def_blksA ds) (d_blocks d) LBL) x) a
           /\ ~ with_shadowA (fun x => in_ablk3 (lib_arenaA LA) x) a /\ ~ (statics_rngA a \/ ihdr_rangeA a)) ->
        librep m' d' ps LA LBL'.

  

  Definition LR_SLOT_INF_lawA : Prop :=
   forall (m : memA) (d : DS) (ps : list Z) (LA LBL : list ablk3) (i : N) z st,
    librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
    heap_atA m LA LBL ->
    exists HA : Z -> option Z,
      srep_infA m (bmapA (d_blocks d) LBL) HA (nthN i ps 0) z st /\ trepA m (d_t d) LA HA
       
      /\ (forall (m' : memA) (d' : DS) LBL' z' st' s' e' (F : list N) (nb : list (N * (aptrA * Z))) (NL : list ablk3),
        d_h d' = set_nthN i (d_h d) {| h_kind := K_INFA; h_p := Some (ZO_inf z' st'); h_n := h_n (nthN i (d_h d) h_empty) |} ->
        d_t d' = zt_set_errno (zt_set_sys (d_t d) s') e' -> d_arena d' = d_arena d ->
        incl F (inf_blksA st) ->
        d_blocks d' = nb ++ bremsA F (d_blocks d) -> LBL' = NL ++ lremsA F (d_blocks d) LBL ->
        lbl_relA nb NL ->
        NoDup (map fst (d_blocks d)) -> NoDup (map fst (d_blocks d')) ->
        Permutation (map fst (d_blocks d')) (slots_blksA (d_h d')) -> ztinvA d' ->
        srep_infA m' (bmapA (d_blocks d') LBL') HA (nthN i ps 0) z' st' ->
        keepsA m m' (fun a => with_shadowA (fun x => in_ablk3 (lremsA (inf_blksA st) (d_blocks d) LBL) x
                                                    \/ (in_ablk3 (lib_arenaA LA) x /\ ~ fp_strmA (nthN i ps 0) x)) a
                              \/ (statics_rngA a \/ ihdr_rangeA a)) ->
        (forall a, with_shadowA (fun x => fp_blksA (bmapA (d_blocks d') LBL') (inf_blksA st') x) a ->
           ~ with_shadowA (fun x => in_ablk3 (lremsA (inf_blksA st) (d_blocks d) LBL) x) a
           /\ ~ with_shadowA (fun x => in_ablk3 (lib_arenaA LA) x) a /\ ~ (statics_rngA a \/ ihdr_rangeA a)) ->
        librep m' d' ps LA LBL')
       
      /\ (forall (m' : memA) (d' : DS) LBL' z' st' (F : list N) (nb : list (N * (aptrA * Z))) (NL : list ablk3),
        is_head st <> 0 ->
        d_h d' = set_nthN i (d_h d) {| h_kind := K_INFA; h_p := Some (ZO_inf z' st'); h_n := h_n (nthN i (d_h d) h_empty) |} ->
        d_arena d' = d_arena d ->
        zt_win (d_t d') = zt_win (d_t d) -> zt_ibufs (d_t d') = zt_ibufs (d_t d) ->
        zt_ihdr (d_t d') = zt_ihdr (d_t d) ->
        map fst (zt_heads (d_t d')) = map fst (zt_heads (d_t d)) ->
        (forall k g, k <> is_head st -> (In (k, g) (zt_heads (d_t d')) <-> In (k, g) (zt_heads (d_t d)))) ->
        trepA m' (d_t d') LA HA ->
        (forall a, tfpA (d_t d') LA HA a -> tfpA (d_t d) LA HA a \/ hfpA (d_t d) LA HA (is_head st) a) ->
        incl F (inf_blksA st) ->
        d_blocks d' = nb ++ bremsA F (d_blocks d) -> LBL' = NL ++ lremsA F (d_blocks d) LBL ->
        lbl_relA nb NL ->
        NoDup (map fst (d_blocks d)) -> NoDup (map fst (d_blocks d')) ->
        Permutation (map fst (d_blocks d')) (slots_blksA (d_h d')) -> ztinvA d' ->
        srep_infA m' (bmapA (d_blocks d') LBL') HA (nthN i ps 0) z' st' ->
        keepsA m m' (fun a => with_shadowA (fun x => in_ablk3 (lremsA (inf_blksA st) (d_blocks d) LBL) x
                                                    \/ (in_ablk3 (lib_arenaA LA) x /\ ~ fp_strmA (nthN i ps 0) x
                                                        /\ ~ (tfpA (d_t d) LA HA x /\ hfpA (d_t d) LA HA (is_head st) x))) a
                              \/ (statics_rngA a \/ ihdr_rangeA a)) ->
        (forall a, with_shadowA (fun x => fp_blksA (bmapA (d_blocks d') LBL') (inf_blksA st') x) a ->
           ~ with_shadowA (fun x => in_ablk3 (lremsA (inf_blksA st) (d_blocks d) LBL) x) a
           /\ ~ with_shadowA (fun x => in_ablk3 (lib_arenaA LA) x) a /\ ~ (statics_rngA a \/ ihdr_rangeA a)) ->
        librep m' d' ps LA LBL').

  

  Definition LR_SLOT_DEFHDR_lawA : Prop :=
   forall (m : memA) (d : DS) (ps : list Z) (LA LBL : list ablk3) (i : N) z ds,
    librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
    heap_atA m LA LBL ->
    exists HA : Z -> option Z,
      srep_defA m (bmapA (d_blocks d) LBL) HA (nthN i ps 0) z ds /\ trepA m (d_t d) LA HA
      /\ forall (m' : memA) (d' : DS) LBL' z' ds' (F : list N) (nb : list (N * (aptrA * Z))) (NL : list ablk3) (HA' : Z -> option Z),
        d_h d' = set_nthN i (d_h d) {| h_kind := K_DEFA; h_p := Some (ZO_def z' ds'); h_n := h_n (nthN i (d_h d) h_empty) |} ->
        d_arena d' = d_arena d ->
        zt_win (d_t d') = zt_win (d_t d) -> zt_ibufs (d_t d') = zt_ibufs (d_t d) ->
        zt_ihdr (d_t d') = zt_ihdr (d_t d) ->
        (forall k h, nth_error (zt_heads (d_t d)) k = Some h -> nth_error (zt_heads (d_t d')) k = Some h) ->
        incl F (def_blksA ds) ->
        d_blocks d' = nb ++ bremsA F (d_blocks d) -> LBL' = NL ++ lremsA F (d_blocks d) LBL ->
        lbl_relA nb NL ->
        NoDup (map fst (d_blocks d)) -> NoDup (map fst (d_blocks d')) ->
        Permutation (map fst (d_blocks d')) (slots_blksA (d_h d')) -> ztinvA d' ->
        dsk_blkA ds' ->
        (forall a h, HA a = Some h -> HA' a = Some h) ->
        trepA m' (d_t d') LA HA' ->
        srep_defA m' (bmapA (d_blocks d') LBL') HA' (nthN i ps 0) z' ds' ->
        (forall a, tfpA (d_t d') LA HA' a -> tfpA (d_t d) LA HA a \/
           ((exists blk, In blk (lib_arenaA LA) /\ ab3_addr blk <= a < ab3_addr blk + ab3_size blk
                         /\ forall j, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j ps 0 <> ab3_addr blk + 16)
            /\ ~ fp_strmA (nthN i ps 0) a
            /\ ~ in_ablk3 (lremsA (def_blksA ds) (d_blocks d) LBL) a)) ->
        keepsA m m' (fun a => with_shadowA (fun x => in_ablk3 (lremsA (def_blksA ds) (d_blocks d) LBL) x
                                                    \/ (in_ablk3 (lib_arenaA LA) x /\ ~ fp_strmA (nthN i ps 0) x)) a
                              \/ (statics_rngA a \/ ihdr_rangeA a)) ->
        (forall a, with_shadowA (fun x => fp_blksA (bmapA (d_blocks d') LBL') (def_blksA ds') x) a ->
           ~ with_shadowA (fun x => in_ablk3 (lremsA (def_blksA ds) (d_blocks d) LBL) x) a
           /\ ~ with_shadowA (fun x => in_ablk3 (lib_arenaA LA) x) a /\ ~ (statics_rngA a \/ ihdr_rangeA a)) ->
        librep m' d' ps LA LBL'.

  Definition LR_SLOT_INFHDR_lawA : Prop :=
   forall (m : memA) (d : DS) (ps : list Z) (LA LBL : list ablk3) (i : N) z st,
    librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
    heap_atA m LA LBL ->
    exists HA : Z -> option Z,
      srep_infA m (bmapA (d_blocks d) LBL) HA (nthN i ps 0) z st /\ trepA m (d_t d) LA HA
      /\ forall (m' : memA) (d' : DS) LBL' z' st' (F : list N) (nb : list (N * (aptrA * Z))) (NL : list ablk3) (HA' : Z -> option Z),
        d_h d' = set_nthN i (d_h d) {| h_kind := K_INFA; h_p := Some (ZO_inf z' st'); h_n := h_n (nthN i (d_h d) h_empty) |} ->
        d_arena d' = d_arena d ->
        zt_win (d_t d') = zt_win (d_t d) -> zt_ibufs (d_t d') = zt_ibufs (d_t d) ->
        zt_ihdr (d_t d') = zt_ihdr (d_t d) ->
        (forall k h, nth_error (zt_heads (d_t d)) k = Some h -> nth_error (zt_heads (d_t d')) k = Some h) ->
        incl F (inf_blksA st) ->
        d_blocks d' = nb ++ bremsA F (d_blocks d) -> LBL' = NL ++ lremsA F (d_blocks d) LBL ->
        lbl_relA nb NL ->
        NoDup (map fst (d_blocks d)) -> NoDup (map fst (d_blocks d')) ->
        Permutation (map fst (d_blocks d')) (slots_blksA (d_h d')) -> ztinvA d' ->
        (forall a h, HA a = Some h -> HA' a = Some h) ->
        trepA m' (d_t d') LA HA' ->
        srep_infA m' (bmapA (d_blocks d') LBL') HA' (nthN i ps 0) z' st' ->
        (forall a, tfpA (d_t d') LA HA' a -> tfpA (d_t d) LA HA a \/
           ((exists blk, In blk (lib_arenaA LA) /\ ab3_addr blk <= a < ab3_addr blk + ab3_size blk
                         /\ forall j, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j ps 0 <> ab3_addr blk + 16)
            /\ ~ fp_strmA (nthN i ps 0) a
            /\ ~ in_ablk3 (lremsA (inf_blksA st) (d_blocks d) LBL) a)) ->
         
        keepsA m m' (fun a => with_shadowA (fun x => in_ablk3 (lremsA (inf_blksA st) (d_blocks d) LBL) x
                                                    \/ (in_ablk3 (lib_arenaA LA) x /\ ~ fp_strmA (nthN i ps 0) x
                                                        /\ ~ (tfpA (d_t d') LA HA' x /\ ~ tfpA (d_t d) LA HA x))) a
                              \/ (statics_rngA a \/ ihdr_rangeA a)) ->
        (forall a, with_shadowA (fun x => fp_blksA (bmapA (d_blocks d') LBL') (inf_blksA st') x) a ->
           ~ with_shadowA (fun x => in_ablk3 (lremsA (inf_blksA st) (d_blocks d) LBL) x) a
           /\ ~ with_shadowA (fun x => in_ablk3 (lib_arenaA LA) x) a /\ ~ (statics_rngA a \/ ihdr_rangeA a)) ->
        librep m' d' ps LA LBL'.

  

  Definition LR_SLOT_DEFHDR_B_lawA : Prop :=
   forall (m : memA) (d : DS) (ps : list Z) (LA LBL : list ablk3) (i : N) z ds,
    librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
    heap_atA m LA LBL ->
    exists HA : Z -> option Z,
      srep_defA m (bmapA (d_blocks d) LBL) HA (nthN i ps 0) z ds /\ trepA m (d_t d) LA HA
      /\ forall (pre : list ablk3) (m' : memA) (d' : DS) LBL' z' ds' (F : list N) (nb : list (N * (aptrA * Z))) (NL : list ablk3)
                (HA' : Z -> option Z),
        heap_atA m (pre ++ LA) LBL ->
        d_h d' = set_nthN i (d_h d) {| h_kind := K_DEFA; h_p := Some (ZO_def z' ds'); h_n := h_n (nthN i (d_h d) h_empty) |} ->
        zt_win (d_t d') = zt_win (d_t d) -> zt_ibufs (d_t d') = zt_ibufs (d_t d) ->
        zt_ihdr (d_t d') = zt_ihdr (d_t d) ->
        (forall k h, nth_error (zt_heads (d_t d)) k = Some h -> nth_error (zt_heads (d_t d')) k = Some h) ->
        incl F (def_blksA ds) ->
        d_blocks d' = nb ++ bremsA F (d_blocks d) -> LBL' = NL ++ lremsA F (d_blocks d) LBL ->
        lbl_relA nb NL ->
        NoDup (map fst (d_blocks d)) -> NoDup (map fst (d_blocks d')) ->
        Permutation (map fst (d_blocks d')) (slots_blksA (d_h d')) -> ztinvA d' ->
        dsk_blkA ds' ->
        (forall a h, 0 < a -> HA a = Some h -> HA' a = Some h) ->
        trepA m' (d_t d') (pre ++ LA) HA' ->
        srep_defA m' (bmapA (d_blocks d') LBL') HA' (nthN i ps 0) z' ds' ->
        (forall a, tfpA (d_t d') (pre ++ LA) HA' a -> tfpA (d_t d) LA HA a \/
           ((exists blk, In blk (lib_arenaA (pre ++ LA)) /\ ab3_addr blk <= a < ab3_addr blk + ab3_size blk
                         /\ forall j, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j ps 0 <> ab3_addr blk + 16)
            /\ ~ fp_strmA (nthN i ps 0) a
            /\ ~ in_ablk3 (lremsA (def_blksA ds) (d_blocks d) LBL) a)) ->
        keepsA m m' (fun a => with_shadowA (fun x => in_ablk3 (lremsA (def_blksA ds) (d_blocks d) LBL) x
                                                    \/ (in_ablk3 (lib_arenaA (pre ++ LA)) x /\ ~ fp_strmA (nthN i ps 0) x)) a
                              \/ (statics_rngA a \/ ihdr_rangeA a)) ->
        (forall a, with_shadowA (fun x => fp_blksA (bmapA (d_blocks d') LBL') (def_blksA ds') x) a ->
           ~ with_shadowA (fun x => in_ablk3 (lremsA (def_blksA ds) (d_blocks d) LBL) x) a
           /\ ~ with_shadowA (fun x => in_ablk3 (lib_arenaA (pre ++ LA)) x) a /\ ~ (statics_rngA a \/ ihdr_rangeA a)) ->
        librep m' d' ps (pre ++ LA) LBL'.

  

  Definition LR_SLOT_DEFHDR_ZS_lawA : Prop :=
   forall (m : memA) (d : DS) (ps : list Z) (LA LBL : list ablk3) (i : N) z ds,
    librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
    heap_atA m LA LBL ->
    exists HA : Z -> option Z,
      srep_defA m (bmapA (d_blocks d) LBL) HA (nthN i ps 0) z ds /\ trepA m (d_t d) LA HA
      /\ (forall a, tfpA (d_t d) LA HA a -> ~ fp_strmA (nthN i ps 0) a)
      /\ forall (m' : memA) (d' : DS) LBL' z' ds' (F : list N) (nb : list (N * (aptrA * Z))) (NL : list ablk3) (HA' : Z -> option Z),
        d_h d' = set_nthN i (d_h d) {| h_kind := K_DEFA; h_p := Some (ZO_def z' ds'); h_n := h_n (nthN i (d_h d) h_empty) |} ->
        d_arena d' = d_arena d ->
        zt_win (d_t d') = zt_win (d_t d) -> zt_ibufs (d_t d') = zt_ibufs (d_t d) ->
        zt_ihdr (d_t d') = zt_ihdr (d_t d) ->
        (forall k h, nth_error (zt_heads (d_t d)) k = Some h -> nth_error (zt_heads (d_t d')) k = Some h) ->
        incl F (def_blksA ds) ->
        d_blocks d' = nb ++ bremsA F (d_blocks d) -> LBL' = NL ++ lremsA F (d_blocks d) LBL ->
        lbl_relA nb NL ->
        NoDup (map fst (d_blocks d)) -> NoDup (map fst (d_blocks d')) ->
        Permutation (map fst (d_blocks d')) (slots_blksA (d_h d')) -> ztinvA d' ->
        dsk_blkA ds' ->
        (forall a h, 0 < a -> HA a = Some h -> HA' a = Some h) ->
        trepA m' (d_t d') LA HA' ->
        srep_defA m' (bmapA (d_blocks d') LBL') HA' (nthN i ps 0) z' ds' ->
        (forall a, tfpA (d_t d') LA HA' a -> tfpA (d_t d) LA HA a \/
           ((exists blk, In blk (lib_arenaA LA) /\ ab3_addr blk <= a < ab3_addr blk + ab3_size blk
                         /\ forall j, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j ps 0 <> ab3_addr blk + 16)
            /\ ~ fp_strmA (nthN i ps 0) a
            /\ ~ in_ablk3 (lremsA (def_blksA ds) (d_blocks d) LBL) a)) ->
        keepsA m m' (fun a => with_shadowA (fun x => in_ablk3 (lremsA (def_blksA ds) (d_blocks d) LBL) x
                                                    \/ (in_ablk3 (lib_arenaA LA) x /\ ~ fp_strmA (nthN i ps 0) x)) a
                              \/ (statics_rngA a \/ ihdr_rangeA a)) ->
        (forall a, with_shadowA (fun x => fp_blksA (bmapA (d_blocks d') LBL') (def_blksA ds') x) a ->
           ~ with_shadowA (fun x => in_ablk3 (lremsA (def_blksA ds) (d_blocks d) LBL) x) a
           /\ ~ with_shadowA (fun x => in_ablk3 (lib_arenaA LA) x) a /\ ~ (statics_rngA a \/ ihdr_rangeA a)) ->
        librep m' d' ps LA LBL'.

  Definition LR_SLOT_INFHDR_ZS_lawA : Prop :=
   forall (m : memA) (d : DS) (ps : list Z) (LA LBL : list ablk3) (i : N) z st,
    librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
    heap_atA m LA LBL ->
    exists HA : Z -> option Z,
      srep_infA m (bmapA (d_blocks d) LBL) HA (nthN i ps 0) z st /\ trepA m (d_t d) LA HA
      /\ (forall a, tfpA (d_t d) LA HA a -> ~ fp_strmA (nthN i ps 0) a)
      /\ forall (m' : memA) (d' : DS) LBL' z' st' (F : list N) (nb : list (N * (aptrA * Z))) (NL : list ablk3) (HA' : Z -> option Z),
        d_h d' = set_nthN i (d_h d) {| h_kind := K_INFA; h_p := Some (ZO_inf z' st'); h_n := h_n (nthN i (d_h d) h_empty) |} ->
        d_arena d' = d_arena d ->
        zt_win (d_t d') = zt_win (d_t d) -> zt_ibufs (d_t d') = zt_ibufs (d_t d) ->
        zt_ihdr (d_t d') = zt_ihdr (d_t d) ->
        (forall k h, nth_error (zt_heads (d_t d)) k = Some h -> nth_error (zt_heads (d_t d')) k = Some h) ->
        incl F (inf_blksA st) ->
        d_blocks d' = nb ++ bremsA F (d_blocks d) -> LBL' = NL ++ lremsA F (d_blocks d) LBL ->
        lbl_relA nb NL ->
        NoDup (map fst (d_blocks d)) -> NoDup (map fst (d_blocks d')) ->
        Permutation (map fst (d_blocks d')) (slots_blksA (d_h d')) -> ztinvA d' ->
        (forall a h, 0 < a -> HA a = Some h -> HA' a = Some h) ->
        trepA m' (d_t d') LA HA' ->
        srep_infA m' (bmapA (d_blocks d') LBL') HA' (nthN i ps 0) z' st' ->
        (forall a, tfpA (d_t d') LA HA' a -> tfpA (d_t d) LA HA a \/
           ((exists blk, In blk (lib_arenaA LA) /\ ab3_addr blk <= a < ab3_addr blk + ab3_size blk
                         /\ forall j, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j ps 0 <> ab3_addr blk + 16)
            /\ ~ fp_strmA (nthN i ps 0) a
            /\ ~ in_ablk3 (lremsA (inf_blksA st) (d_blocks d) LBL) a)) ->
        keepsA m m' (fun a => with_shadowA (fun x => in_ablk3 (lremsA (inf_blksA st) (d_blocks d) LBL) x
                                                    \/ (in_ablk3 (lib_arenaA LA) x /\ ~ fp_strmA (nthN i ps 0) x
                                                        /\ ~ (tfpA (d_t d') LA HA' x /\ ~ tfpA (d_t d) LA HA x))) a
                              \/ (statics_rngA a \/ ihdr_rangeA a)) ->
        (forall a, with_shadowA (fun x => fp_blksA (bmapA (d_blocks d') LBL') (inf_blksA st') x) a ->
           ~ with_shadowA (fun x => in_ablk3 (lremsA (inf_blksA st) (d_blocks d) LBL) x) a
           /\ ~ with_shadowA (fun x => in_ablk3 (lib_arenaA LA) x) a /\ ~ (statics_rngA a \/ ihdr_rangeA a)) ->
        librep m' d' ps LA LBL'.

  

  Definition LR_WIN_GET_lawA : Prop :=
    forall (m : memA) (d : DS) (ps : list Z) (LA LBL LA0 : list ablk3) (p4 : aptrA) (A4 : Z) (b3 b2 b1 : ablk3),
      librep m d ps LA LBL -> LA = LA0 ++ [(p4, A4, 32784); b3; b2; b1] ->
      rw_cells psegsAS m (A4 + 16) [CB (Z.to_nat (Z.of_N SC_WINA)) (to_bytes (arr_slice (zt_win (d_t d)) 0 (Z.of_N SC_WINA)))]
      /\ arr_len (zt_win (d_t d)) = Z.of_N SC_WINA /\ (forall j, 0 <= arr_get (zt_win (d_t d)) j < 256).

  

  Definition LR_WIN_SET_lawA : Prop :=
    forall (m m' : memA) (d : DS) (ps : list Z) (LA LBL LA0 : list ablk3) (p4 : aptrA) (A4 : Z) (b3 b2 b1 : ablk3) (w : arr),
      librep m d ps LA LBL -> heap_atA m LA LBL -> LA = LA0 ++ [(p4, A4, 32784); b3; b2; b1] ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.arena_blocks_ofA d LA ->
      keepsA m m' (fun a => (with_shadowA (fun x => in_ablk3 LBL x \/ in_ablk3 (lib_arenaA LA) x) a \/ (statics_rngA a \/ ihdr_rangeA a))
                            /\ ~ (A4 + 16 <= a < A4 + 16 + Z.of_N SC_WINA)) ->
      rw_cells psegsAS m' (A4 + 16) [CB (Z.to_nat (Z.of_N SC_WINA)) (to_bytes (arr_slice w 0 (Z.of_N SC_WINA)))] ->
      arr_len w = Z.of_N SC_WINA -> (forall j, 0 <= arr_get w j < 256) ->
      librep m' (sd_t d (zt_set_win (d_t d) w)) ps LA LBL.

   
  Definition LR_RIH_lawA : Prop :=
    forall (F : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.actxA) (LA LBL : list ablk3) (RNG : footprint) st (m : memA)
           (d : DS) (ps : list Z) (sp : Z),
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.actx_siteA F ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ac_L F) RNG st
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.LBa F LA LBL) m ->
      librep m d ps LA LBL -> rih_cellsA m RNG LA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ac_lo F) sp (d_t d).

   
  Definition SLOTW_TA : Prop :=
    forall (m : memA) (d : DS) (ps : list Z) (LA LBL : list ablk3) (blk : ablk3) (m' : memA),
      librep m d ps LA LBL -> heap_atA m' (blk :: LA) LBL -> 0 < ab3_size blk ->
      16 < ab3_size blk ->
      forall j, (j < 16)%nat -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> ab3_addr blk + 16.

  

  Definition IHDRP_TA : Prop :=
   forall (m : memA) (d : DS) (ps : list Z) (LA LBL : list ablk3) (i : N) z st,
    librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
    heap_atA m LA LBL ->
    exists HA : Z -> option Z,
      srep_infA m (bmapA (d_blocks d) LBL) HA (nthN i ps 0) z st /\ trepA m (d_t d) LA HA
      /\ forall (pre : list ablk3) (m' : memA) (d' : DS) LBL' z' st' (F : list N) (nb : list (N * (aptrA * Z))) (NL : list ablk3)
                (HA' : Z -> option Z) (NEW : Z -> Prop) (hs pe pn pcm : Z) (g : gz_header),
        let hid := fst (zt_new_head (d_t d) g) in
        let t1 := snd (zt_new_head (d_t d) g) in
        heap_atA m (pre ++ LA) LBL ->
        d_h d' = set_nthN i (d_h d) {| h_kind := K_INFA; h_p := Some (ZO_inf z' st'); h_n := h_n (nthN i (d_h d) h_empty) |} ->
        zt_win (d_t d') = zt_win (d_t d) ->
        zt_ibufs (d_t d') = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_update (zt_ibufs (d_t d)) hid
          {| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_extra := gzh_extra g; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_name := gzh_name g;
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_comm := gzh_comment g |} ->
        zt_ihdr (d_t d') = zt_ihdr (d_t d) ->
        zt_heads (d_t d') = zt_heads t1 ->
        incl F (inf_blksA st) ->
        d_blocks d' = nb ++ bremsA F (d_blocks d) -> LBL' = NL ++ lremsA F (d_blocks d) LBL ->
        lbl_relA nb NL ->
        NoDup (map fst (d_blocks d)) -> NoDup (map fst (d_blocks d')) ->
        Permutation (map fst (d_blocks d')) (slots_blksA (d_h d')) -> ztinvA d' ->
        (forall a h, 0 < a -> HA a = Some h -> HA' a = Some h) ->
        trepA m' (d_t d') (pre ++ LA) HA' ->
        srep_infA m' (bmapA (d_blocks d') LBL') HA' (nthN i ps 0) z' st' ->
        (forall a, tfpA t1 (pre ++ LA) HA' a -> tfpA (d_t d) LA HA a \/ NEW a) ->
        (forall a, NEW a ->
           (exists blk, In blk (lib_arenaA (pre ++ LA)) /\ ab3_addr blk <= a < ab3_addr blk + ab3_size blk
                        /\ forall j, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j ps 0 <> ab3_addr blk + 16)
           /\ ~ fp_strmA (nthN i ps 0) a
           /\ ~ in_ablk3 (lremsA (inf_blksA st) (d_blocks d) LBL) a) ->
        keepsA m m' (fun a => with_shadowA (fun x => in_ablk3 (lremsA (inf_blksA st) (d_blocks d) LBL) x
                                                    \/ (in_ablk3 (lib_arenaA (pre ++ LA)) x /\ ~ fp_strmA (nthN i ps 0) x /\ ~ NEW x)) a
                              \/ (statics_rngA a \/ ihdr_rangeA a)) ->
        (forall a, with_shadowA (fun x => fp_blksA (bmapA (d_blocks d') LBL') (inf_blksA st') x) a ->
           ~ with_shadowA (fun x => in_ablk3 (lremsA (inf_blksA st) (d_blocks d) LBL) x) a
           /\ ~ with_shadowA (fun x => in_ablk3 (lib_arenaA (pre ++ LA)) x) a /\ ~ (statics_rngA a \/ ihdr_rangeA a)) ->
         
        0 < hid -> HA' hid = Some hs ->
        trepA m t1 (pre ++ LA) HA' -> hdr_cellsA m hs g pe pn pcm ->
        0 <= pe < 2^64 -> 0 <= pn < 2^64 -> 0 <= pcm < 2^64 ->
        (forall l, gzh_extra g = Some l -> Z.of_nat (length l) = gzh_extra_max g) ->
        (forall l, gzh_name g = Some l -> Z.of_nat (length l) = gzh_name_max g) ->
        (forall l, gzh_comment g = Some l -> Z.of_nat (length l) = gzh_comm_max g) ->
        exists P : memA -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsGlueA.LR_FRAME_lawA P
          /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsGlueA.LR_VM_lawA P
          /\ (forall m0 d0 ps0 LA0 LBL0, P m0 d0 ps0 LA0 LBL0 -> librep m0 d0 ps0 LA0 LBL0)
          /\ P m' d' ps (pre ++ LA) LBL'
          /\ (forall (m1 m2 : memA) (d1 : DS) (ps1 : list Z) (LA1 LBL1 : list ablk3),
                P m1 d1 ps1 LA1 LBL1 -> d_h d1 = d_h d' -> d_t d1 = d_t d' -> d_blocks d1 = d_blocks d' ->
                d_arena d1 = d_arena d' ->
                heap_atA m1 LA1 LBL1 ->
                rw_cells psegsAS m2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_ihdr
                  [C8 (wz hs); C8 (wz pe); C8 (wz pn); C8 (wz pcm);
                   C4 (wz (gzh_extra_max g)); C4 (wz (gzh_name_max g)); C4 (wz (gzh_comm_max g)); C4 (wz 0)] ->
                munch [(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_ihdr, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_ihdr + 48)] m1 m2 ->
                wmono psegsAS m1 m2 ->
                librep m2 (sd_t d1 (zt_set_ihdr (d_t d1) hid)) ps1 LA1 LBL1).
End LibLawsSlotOpenA.

Section InstSlotOpenA.
  Variable srep_defA : memA -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : memA -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : memA -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable gz_defrepA : memA -> (N -> option ablk3) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrepA : memA -> (N -> option ablk3) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinvA : memA -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst -> Prop.

  #[local] Notation LR := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.librepA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA).

  Theorem LR_LBL_REL_lawA_ok : LR_LBL_REL_lawA LR.
  Proof. intros m d ps LA LBL [HA (ST & (TR & SL) & LB & _)]. exact LB. Qed.
End InstSlotOpenA.
