(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A08_walk.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import LibRepPin_r2 HdNew_r2.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).



Module HT8.
  Import -(notations) DeflateApi2.
  Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.
  Open Scope dmd_scope.
  Section T.
    Context {St ptr : Type}.
    Variable dmalloc : Z -> Monad.M St (option ptr).
    Variable dfree : ptr -> Monad.M St unit.
    Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
    #[local] Abbreviation ZMD := (MD St ptr zt zobj).
    #[local] Abbreviation dsl_zalloc := (DslPrimD.dsl_zalloc dmalloc).
    #[local] Abbreviation dsl_dup := (DslPrimD.dsl_dup dmalloc).
    #[local] Abbreviation dsl_cstr := (DslPrimD.dsl_cstr dmalloc).
    #[local] Abbreviation note := (znote (ptr:=ptr) get_so set_so).
    Definition hdr_hset8 (slot : N) (hn : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rewound : Z) (h : gz_header) : ZMD Z :=
      hid <- hd_new h ;;
      let '(ds2, rc) := deflateSetHeader_m ds1 hid in
      hstore slot K_DEF (ZO_def z1 ds2) hn1 ;;;
      note (s"def_header wb=" ++ sdecZ (WB_OF hn) ++ s" xlen=" ++ udecZ (gzh_extra_len h)
            ++ s" name=" ++ sdecZ (match gzh_name h with Some _ => 1 | None => 0 end)
            ++ s" comm=" ++ sdecZ (match gzh_comment h with Some _ => 1 | None => 0 end)
            ++ s" hcrc=" ++ sdecZ (gzh_hcrc h) ++ s" rw=" ++ sdecZ rewound ++ s" rc=" ++ sdecZ rc ++ nl) ;;;
      ret (rc_okZ rc).
    Definition hdr_rec8 (text : bool) (time : Z) (os xf : N) (hcrc : bool) (ex nm cm : option (list Z)) : gz_header :=
      mkGZH (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os)
            ex (match ex with Some l => zlength l | None => 0 end) 0
            nm 0 cm 0 (if hcrc then 1 else 0) 0.
    Definition hdr_comm8 (slot : N) (hn : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rewound : Z)
        (text : bool) (time : Z) (os xf : N) (hcrc : bool) (ex nm : option (list Z)) : ZMD Z :=
      fc <- dsl_flag ;;
      cm <- (if fc then dsl_cstr Lz 128 else ret None) ;;
      hdr_hset8 slot hn ds1 z1 hn1 rewound (hdr_rec8 text time os xf hcrc ex nm cm).
    Definition hdr_name8 (slot : N) (hn : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rewound : Z)
        (text : bool) (time : Z) (os xf : N) (hcrc : bool) (ex : option (list Z)) : ZMD Z :=
      fn <- dsl_flag ;;
      nm <- (if fn then dsl_cstr Lz 128 else ret None) ;;
      hdr_comm8 slot hn ds1 z1 hn1 rewound text time os xf hcrc ex nm.
    Definition hdr_extra8 (slot : N) (hn : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rewound : Z)
        (text : bool) (time : Z) (os xf : N) (hcrc : bool) : ZMD Z :=
      fe <- dsl_flag ;;
      ex <- (if fe then (lit <- dsl_take Lz 256 ;; dsl_dup Lz lit 0) else ret None) ;;
      hdr_name8 slot hn ds1 z1 hn1 rewound text time os xf hcrc ex.
    Definition hdr_fields8 (slot : N) (hn : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rewound : Z) : ZMD Z :=
      text <- dsl_flag ;; time <- dsl_u32 ;; os <- dsl_choice 256 ;; xf <- dsl_choice 256 ;; hcrc <- dsl_flag ;;
      hdr_extra8 slot hn ds1 z1 hn1 rewound text time os xf hcrc.
    Definition hdr_tail8 (slot : N) (hn : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rewound : Z) : ZMD Z :=
      ok <- dsl_zalloc Lz SIZEOF_gz_header ;;
      if negb ok then ret DSL_SKIP
      else hdr_fields8 slot hn ds1 z1 hn1 rewound.
  End T.
End HT8.

Section SU8Stages.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  #[local] Abbreviation ARMPOST F d m sv := (arm_postSU librep hp F 8%N d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)).
  #[local] Abbreviation TAIL8 := (HT8.hdr_tail8 raw_malloc ps_so set_so_ps).

  

  Definition su8_minvb (lr : mem -> DS -> list Z -> list block -> list block -> Prop) (F : actxSU) (d : DS) (s : PState)
      (m : mem) (c : vmc) (LA LBL : list block) : Prop :=
    VAT psegsUS m (ac_sp F + SU_V_OFF) c
    /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d
    /\ arena_chain psegsUS m (mv_arena c) (d_arena d) LA /\ scratch_ok m d LA
    /\ RHEAP s (ac_lb F ++ LA ++ LBL) m
    /\ Malloc.c_brk (Malloc.s_ctx (ps_m s)) <> Malloc.BrkUntried
    /\ lr m d (pws c) LA LBL
    /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d
    /\ stdout_file m (ps_so s)
    /\ bytes_at psegsUS m (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegsUS m (ac_cfg F) (to_bytes (d_cfg d))
    /\ blk_addr (ac_buf F) <= ac_cfg F /\ ac_cfg F + zlength (d_cfg d) <= ac_pay F
    /\ ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
    /\ rw_cells psegsUS m RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))]
    /\ stdout_ptr_cells m /\ prelro_cells0 m
    /\ TrampSysStmtSU.sys_cells m (DslZlibS.zt_sys (d_t d))
    /\ sbufs_cellsSU m
    /\ mem_inv psegsUS m /\ stk psegsUS m (ac_lo F) (ac_sp F) /\ rauxv_ok m (ac_ab F)
    /\ (forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g)
       /\ astr_okSU m.    

  

  Definition su8_bands (F : actxSU) (m : mem) (sv : list word) (hnv : Z) : Prop :=
    (exists (w0 : word) (j1 : list byte) (w80 : word) (j2 j3 : list byte),
       rw_cells psegsUS m (ac_sp F - 352) [C8 w0; CB 72 j1; C8 w80; CB 40 j2]
       /\ rw_cells psegsUS m (ac_sp F - 352 + 136) [CB 112 j3])
    /\ rw_cells psegsUS m (ac_sp F - 352 + 128) [C8 (Z_to_bv 64 hnv)]
    /\ length sv = 13%nat /\ rw_cells psegsUS m (ac_sp F - 352 + SU_DS_SAVES_OFF) (map C8 sv).

   
  Definition su8K (F : actxSU) (d : DS) (m : mem) (sv : list word) (slot : N) (hnv hn1 rw pv : Z) (z1 : zstrm)
      (ds1 : deflate_state) (LA0 : list block) (b : DS) (hb : block) (pre : list block) (dC : DS) (st : PState) (mC : mem)
      (cC : vmc) : Prop :=
    (exists LBL, su8_minvb (librepPin librep LA0 b) F dC st mC cC (pre ++ LA0) LBL)
    /\ d_arena dC = pin_names pre ++ d_arena b /\ d_h dC = d_h b /\ d_t dC = d_t b /\ d_blocks dC = d_blocks b
    /\ dinv dC /\ mf (6 + GzCloseM.GZCLOSE_TICKS_S) d dC
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk dC
    /\ (slot < 16)%N /\ nthN slot (d_h dC) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := hn1 |}
    /\ nthN slot (pws cC) 0 = pv /\ 0 < pv < 2^64 /\ 0 <= hnv < 2^64
    /\ (Z.land hn1 DEF_USED = 0 \/ WB_OF hn1 <= 15) /\ (rw = 0 \/ rw = 1)
    /\ In hb pre /\ blk_size hb = 96
    /\ su8_bands F mC sv hnv /\ presSU F (winArmSU F) m mC.    

  

  Definition su8_struct (m : mem) (A tx tm xfl osv xl hc pe pn pc : Z) : Prop :=
    rw_cells psegsUS m (A + 16) [C4 (Z_to_bv 64 tx); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 tm); C4 (Z_to_bv 64 xfl);
                                 C4 (Z_to_bv 64 osv)]
    /\ rw_cells psegsUS m (A + 40) [C8 (Z_to_bv 64 pe); C4 (Z_to_bv 64 xl); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 pn);
                                  C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 pc); C4 (Z_to_bv 64 0)]
    /\ rw_cells psegsUS m (A + 84) [C4 (Z_to_bv 64 hc)]
    /\ rw_cells psegsUS m (A + 88) [C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4)].
  Definition xlen8 (ex : option (list Z)) : Z := match ex with Some l => zlength l | None => 0 end.

  

  Definition su8_ms (F : actxSU) (hb : block) (rw pv : Z) (FR : bvmap 5 word) (fc : bv 32) (pc : Z) (mC : mem)
      (y1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) : machine_state :=
    MS (mkR y1 (Z_to_bv 64 (ac_sp F - 352)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) x9
            x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 rw) (Z_to_bv 64 pv) (Z_to_bv 64 (blk_addr hb + 16))
            x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       FR (Z_to_bv 64 pc) fc None mC (seg_rom psegsUS).

  

  Definition su8_G_stmt : Prop :=
    forall (F : actxSU) (d dj : DS) (m mj : mem) (st : PState) (cj : vmc) (sv : list word) (l0 l2 : list byte)
      (slot : N) (hnv : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rw pv : Z) (FR : bvmap 5 word) (fc : bv 32)
      (y1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    suactx_ok F -> arm_room d -> MemInvSUc librep hp F dj st mj cj -> dinv dj ->
    mf (6 + GzCloseM.GZCLOSE_TICKS_S) d dj -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk dj ->
    (slot < 16)%N -> nthN slot (d_h dj) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := hn1 |} ->
    nthN slot (pws cj) 0 = pv -> 0 < pv < 2^64 -> 0 <= hnv < 2^64 -> (rw = 0 \/ rw = 1) ->
    (Z.land hn1 DEF_USED = 0 \/ WB_OF hn1 <= 15) ->
    length sv = 13%nat -> rw_cells psegsUS mj (ac_sp F - 352 + SU_DS_SAVES_OFF) (map C8 sv) ->
    rw_cells psegsUS mj (ac_sp F - 352) [CB 128 l0] -> rw_cells psegsUS mj (ac_sp F - 352 + 128) [C8 (Z_to_bv 64 hnv)] ->
    rw_cells psegsUS mj (ac_sp F - 352 + 128 + 8) [CB 112 l2] ->
    presSU F (SU_A15_lib.W15SU F) m mj -> frm0 fc ->
    implM psegsUS (TAIL8 slot hnv ds1 z1 hn1 rw dj) st (ARMPOST F d m sv)
      (MS (mkR y1 (Z_to_bv 64 (ac_sp F - 352)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7
               (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 2) x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 rw) (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 SU8_JOIN) fc None mj (seg_rom psegsUS)).

  

  Definition su8_R_stmt : Prop :=
    forall (F : actxSU) (d dC : DS) (m mC : mem) (st : PState) (cC : vmc) (sv : list word) (LA0 pre : list block) (b : DS)
      (slot : N) (hnv : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rw pv : Z) (hb : block) (FR : bvmap 5 word) (fc : bv 32)
      (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    suactx_ok F -> arm_room d ->
    su8K F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    su8_struct mC (blk_addr hb) 0 0 0 0 0 0 0 0 0 -> frm0 fc ->
    implM psegsUS (HT8.hdr_fields8 raw_malloc ps_so set_so_ps slot hnv ds1 z1 hn1 rw dC) st (ARMPOST F d m sv)
      (su8_ms F hb rw pv FR fc SU8_FLAG mC (Z_to_bv 64 SU8_RET_FL1) x5 x6 x7 (Z_to_bv 64 2) (Z_to_bv 64 (ac_sp F + SU_V_OFF))
              x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).

  

  Definition su8_E_stmt : Prop :=
    forall (F : actxSU) (d dC : DS) (m mC : mem) (st : PState) (cC : vmc) (sv : list word) (LA0 pre : list block) (b : DS)
      (slot : N) (hnv : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rw pv : Z)
      (text : bool) (time : Z) (os xf : N) (hcrc : bool) (hb : block) (FR : bvmap 5 word) (fc : bv 32)
      (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    suactx_ok F -> arm_room d ->
    su8K F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    su8_struct mC (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) 0 (if hcrc then 1 else 0) 0 0 0 ->
    0 <= time < 2^32 -> (os < 256)%N -> (xf < 256)%N -> frm0 fc ->
    implM psegsUS (HT8.hdr_extra8 raw_malloc ps_so set_so_ps slot hnv ds1 z1 hn1 rw text time os xf hcrc dC) st (ARMPOST F d m sv)
      (su8_ms F hb rw pv FR fc SU8_FLAG mC (Z_to_bv 64 SU8_RET_FL3) x5 x6 x7 (Z_to_bv 64 2) (Z_to_bv 64 (ac_sp F + SU_V_OFF))
              x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).

   
  Definition su8_N_stmt : Prop :=
    forall (F : actxSU) (d dC : DS) (m mC : mem) (st : PState) (cC : vmc) (sv : list word) (LA0 pre : list block) (b : DS)
      (slot : N) (hnv : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rw pv : Z)
      (text : bool) (time : Z) (os xf : N) (hcrc : bool) (ex : option (list Z))
      (hb eb : block) (pe : Z) (FR : bvmap 5 word) (fc : bv 32)
      (y1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    suactx_ok F -> arm_room d ->
    su8K F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    su8_struct mC (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) (xlen8 ex) (if hcrc then 1 else 0) pe 0 0 ->
    0 <= time < 2^32 -> (os < 256)%N -> (xf < 256)%N ->
    hbufO mC pre ex eb pe -> (ex <> None -> eb <> hb) -> frm0 fc ->
    implM psegsUS (HT8.hdr_name8 raw_malloc ps_so set_so_ps slot hnv ds1 z1 hn1 rw text time os xf hcrc ex dC) st (ARMPOST F d m sv)
      (su8_ms F hb rw pv FR fc SU8_NAME mC y1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).

   
  Definition su8_C_stmt : Prop :=
    forall (F : actxSU) (d dC : DS) (m mC : mem) (st : PState) (cC : vmc) (sv : list word) (LA0 pre : list block) (b : DS)
      (slot : N) (hnv : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rw pv : Z)
      (text : bool) (time : Z) (os xf : N) (hcrc : bool) (ex nm : option (list Z))
      (hb eb nb : block) (pe pn : Z) (FR : bvmap 5 word) (fc : bv 32)
      (y1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    suactx_ok F -> arm_room d ->
    su8K F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    su8_struct mC (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) (xlen8 ex) (if hcrc then 1 else 0) pe pn 0 ->
    0 <= time < 2^32 -> (os < 256)%N -> (xf < 256)%N ->
    hbufO mC pre ex eb pe -> hbufO mC pre nm nb pn ->
    (ex <> None -> eb <> hb) -> (nm <> None -> nb <> hb /\ (ex <> None -> nb <> eb)) ->
    (forall l, nm = Some l -> In 0 l) -> frm0 fc ->
    implM psegsUS (HT8.hdr_comm8 raw_malloc ps_so set_so_ps slot hnv ds1 z1 hn1 rw text time os xf hcrc ex nm dC) st
      (ARMPOST F d m sv)
      (su8_ms F hb rw pv FR fc SU8_COMM mC y1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).

  

  Definition su8_T_stmt : Prop :=
    forall (F : actxSU) (d dT : DS) (m mT : mem) (st : PState) (cT : vmc) (sv : list word) (LA0 pre : list block) (b : DS)
      (slot : N) (hnv : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rw pv : Z)
      (g : gz_header) (hb eb nb cb : block) (pe pn pcm : Z) (FR : bvmap 5 word) (fc : bv 32)
      (y1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    suactx_ok F -> arm_room d ->
    su8K F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dT st mT cT ->
    hdr_cellsO mT (blk_addr hb + 16) g pe pn pcm -> hdr_fitsO g ->
    gzh_extra_max g = 0 -> gzh_name_max g = 0 -> gzh_comm_max g = 0 -> gzh_done g = 0 ->
    0 <= gzh_extra_len g < 2^31 -> 0 <= gzh_hcrc g < 2^31 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.hdr_nul g ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.hdr_xlen g ->
    hbufO mT pre (gzh_extra g) eb pe -> hbufO mT pre (gzh_name g) nb pn -> hbufO mT pre (gzh_comment g) cb pcm ->
    (gzh_extra g <> None -> eb <> hb) ->
    (gzh_name g <> None -> nb <> hb /\ (gzh_extra g <> None -> nb <> eb)) ->
    (gzh_comment g <> None -> cb <> hb /\ (gzh_extra g <> None -> cb <> eb) /\ (gzh_name g <> None -> cb <> nb)) ->
    frm0 fc ->
    implM psegsUS (HT8.hdr_hset8 ps_so set_so_ps slot hnv ds1 z1 hn1 rw g dT) st (ARMPOST F d m sv)
      (su8_ms F hb rw pv FR fc SU8_SETH mT y1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).
End SU8Stages.
