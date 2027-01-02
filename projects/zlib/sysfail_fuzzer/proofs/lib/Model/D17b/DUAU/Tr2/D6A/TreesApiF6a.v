(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate TreesApiF6a to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6U/TrApi6u.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout BitsLib BuildTreeLib TreesRod.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel GenBitlenModel
  CompressModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require RefSendTree4.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Import TrInitApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Import FrameA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Import BtFrameFk6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Import TreesRodA6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require FakeOkA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.



Definition trees_tab_shz (m : word -> option byte) : Prop :=
  shz0 s6a_segs m AddrAU.d_static_ltree 1152 /\ shz0 s6a_segs m AddrAU.d_static_dtree 120
  /\ shz0 s6a_segs m AddrAU.d__dist_code 512 /\ shz0 s6a_segs m AddrAU.d__length_code 256
  /\ shz s6a_segs m AddrAU.d_base_length 116 /\ shz0 s6a_segs m AddrAU.d_base_dist 120
  /\ shz s6a_segs m AddrAU.d_extra_lbits 116 /\ shz0 s6a_segs m AddrAU.d_extra_dbits 120
  /\ shz s6a_segs m AddrAU.d_extra_blbits 76 /\ shz s6a_segs m AddrAU.d_bl_order 19
   
  /\ shz0 s6a_segs m AddrAU.d_static_l_desc 32 /\ shz0 s6a_segs m AddrAU.d_static_d_desc 32
  /\ shz0 s6a_segs m AddrAU.d_static_bl_desc 32.
 
Definition TAB_SH_LO : Z := shadow_of AddrAU.d__dist_code.
Definition TAB_SH_HI : Z := shadow_of (AddrAU.d_base_dist + 160) + 1.
Definition DESC_SH_LO : Z := shadow_of AddrAU.d_static_l_desc.
Definition DESC_SH_HI : Z := shadow_of (AddrAU.d_static_bl_desc + 64) + 1.

 
Definition IB_CLOB6a : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.

Definition init_block_run6aF : Prop :=
  forall (RNG : footprint) (F : franges) (mem0 mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
         (ds : deflate_state) (ra : word) (regs : bvmap 5 word) (sp : Z),
    asan_memset_run6aFk ->
    BRH F S p PBL -> sub_franges F S dsl_SIZE -> ret_ok ra -> BR6a F mem0 S p PBL mem ds -> UBT S p ->
    shbase_ok s6a_segs mem -> shz0 s6a_segs mem S dsl_SIZE -> amem_rng S dsl_SIZE -> rwin mem S dsl_SIZE ->
    (forall x, S <= x < S + dsl_SIZE -> ~ (IMG6A_LO <= x < IMG6A_HI)) ->
    call_frame F mem S (p_pending_buf p) PBL sp IB_FRAME6a -> HIGHMEM_LO + IB_FRAME6a <= sp ->
    sp <= 2 ^ 47 ->
    rt_cellsA mem -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv s6a_segs mem ->
    stk_shz0 s6a_segs mem (sp - 16) AM_STK ->
    getr regs 10 = zw S -> getr regs 1 = ra -> getr regs 2 = zw sp ->
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG (sp - IB_FRAME6a) IB_FRAME6a ->
    rng RNG S dsl_SIZE -> rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)) -> win_shad_rng RNG S dsl_SIZE ->
    exists R m',
      mstepsF s6a_segs RNG (mkst regs (zw A6A_INIT_BLOCK) mem s6a_rom) (mkst R ra m' s6a_rom)
      /\ BR6a F mem0 S p PBL m' (init_block ds)
      /\ stk_shz0 s6a_segs m' (sp - 16) AM_STK
      /\ (forall r : reg, reg_in r IB_CLOB6a = false -> getr R r = getr regs r).

 
Definition tr_init_run6aF : Prop :=
  forall (RNG : footprint) (F : franges) (mem0 mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
         (ds : deflate_state) (ra : word) (regs : bvmap 5 word) (sp : Z),
    asan_memset_run6aFk ->
    BRH F S p PBL -> sub_franges F S dsl_SIZE -> ret_ok ra -> BRi6a F mem0 S p PBL mem ds -> UBT S p ->
    shbase_ok s6a_segs mem -> shz0 s6a_segs mem S dsl_SIZE -> amem_rng S dsl_SIZE -> rwin mem S dsl_SIZE ->
    (forall x, S <= x < S + dsl_SIZE -> ~ (IMG6A_LO <= x < IMG6A_HI)) ->
    call_frame F mem S (p_pending_buf p) PBL sp IB_FRAME6a -> HIGHMEM_LO + IB_FRAME6a <= sp ->
    sp <= 2 ^ 47 ->
    rt_cellsA mem -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv s6a_segs mem ->
    stk_shz0 s6a_segs mem (sp - 16) AM_STK ->
    getr regs 10 = zw S -> getr regs 1 = ra -> getr regs 2 = zw sp ->
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG (sp - IB_FRAME6a) IB_FRAME6a ->
    rng RNG S dsl_SIZE -> rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)) -> win_shad_rng RNG S dsl_SIZE ->
    exists R m',
      mstepsF s6a_segs RNG (mkst regs (zw A6A_TR_INIT) mem s6a_rom) (mkst R ra m' s6a_rom)
      /\ BR6a F mem0 S p PBL m' (tr_init ds)
      /\ stk_shz0 s6a_segs m' (sp - 16) AM_STK
      /\ (forall r : reg, reg_in r IB_CLOB6a = false -> getr R r = getr regs r).

 
Definition CB_CLOB6a : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.
Definition CB_FRAME6a : Z := 144.
Definition A6A_COMPRESS_BLOCK : Z := AddrAU.f_compress_block.

Definition compress_block_run6aF : Prop :=
  forall (RNG : footprint) (F : franges) (mem0 mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
         (ds : deflate_state) (ra : word) (sp LT DT : Z) (lfc ldl dfc ddl : arr) (regs : bvmap 5 word),
     
    ret_ok ra -> BRH F S p PBL -> call_frame F mem S (p_pending_buf p) PBL sp CB_FRAME6a ->
    BR6a F mem0 S p PBL mem ds -> trees_rod_clearA mem -> compress_block_ok PBL ds lfc ldl dfc ddl ->
    (forall m s', BR6a F mem0 S p PBL m s' ->
       (forall t, tree_fc s' t = tree_fc ds t) -> (forall t, tree_dl s' t = tree_dl ds t) -> trees_rod_clearA m ->
       cells s6a_segs m LT 4 2 286 (arr_get lfc) /\ cells s6a_segs m (LT + 2) 4 2 286 (arr_get ldl)
       /\ cells s6a_segs m DT 4 2 30 (arr_get dfc) /\ cells s6a_segs m (DT + 2) 4 2 30 (arr_get ddl)) ->
    0 <= LT /\ LT + 1144 <= 2 ^ 63 -> 0 <= DT /\ DT + 120 <= 2 ^ 63 ->
    0 <= ds_sym_next ds /\ ds_sym_next ds + 3 < 2 ^ 31 -> 0 <= ds_lit_bufsize ds < 2 ^ 32 -> 0 < PBL ->
    S mod 8 = 0 -> 0 < p_pending_buf p -> 0 < LT /\ LT mod 2 = 0 -> 0 < DT /\ DT mod 2 = 0 ->
    (forall i, 0 <= i < 286 -> 0 <= arr_get lfc i < 2 ^ 15) -> (forall i, 0 <= i < 30 -> 0 <= arr_get dfc i < 2 ^ 15) ->
     
    shbase_ok s6a_segs mem -> shz0 s6a_segs mem S dsl_SIZE -> shz0 s6a_segs mem (p_pending_buf p) PBL ->
    amem_rng S dsl_SIZE -> amem_rng (p_pending_buf p) PBL -> trees_tab_shz mem ->
    shz0 s6a_segs mem LT 1144 -> shz0 s6a_segs mem DT 120 ->
    

    amem_rng LT 1144 -> amem_rng DT 120 ->
    HIGHMEM_LO + CB_FRAME6a <= sp -> sp <= 2 ^ 47 ->
    getr regs 10 = zw S -> getr regs 11 = zw LT -> getr regs 12 = zw DT -> getr regs 2 = zw sp -> getr regs 1 = ra ->
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG (sp - CB_FRAME6a) CB_FRAME6a ->
    rng RNG S dsl_SIZE -> rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)) ->
    rng RNG (p_pending_buf p) PBL -> rng RNG (shadow_of (p_pending_buf p)) (Z.of_nat (nshz (p_pending_buf p) PBL)) ->
    rng RNG TAB_SH_LO (TAB_SH_HI - TAB_SH_LO) ->
    rng RNG (shadow_of LT) (Z.of_nat (nshz LT 1144)) -> rng RNG (shadow_of DT) (Z.of_nat (nshz DT 120)) ->
     
    rng RNG LT 1144 -> rng RNG DT 120 ->
    exists R m',
      mstepsF s6a_segs RNG (mkst regs (zw A6A_COMPRESS_BLOCK) mem s6a_rom) (mkst R ra m' s6a_rom)
      /\ BR6a F mem0 S p PBL m' (compress_block ds lfc ldl dfc ddl)
      /\ trees_rod_clearA m'
      /\ getr R 2 = getr regs 2
      /\ (forall r : reg, reg_in r CB_CLOB6a = false -> getr R r = getr regs r).

 
Definition ST_CLOB6a : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.
 
Definition ST_FRAME6a : Z := 192.
Definition A6A_SEND_TREE : Z := AddrAU.f_send_tree.

Definition send_tree_run6aF : Prop :=
  forall (RNG : footprint) (F : franges) (mem0 mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
         (ds : deflate_state) (ra : word) (sp : Z) (t : tree_id) (mc : Z) (regs : bvmap 5 word),
     
    ret_ok ra -> BRH F S p PBL -> call_frame F mem S (p_pending_buf p) PBL sp ST_FRAME6a ->
    BR6a F mem0 S p PBL mem ds -> (t = TL \/ t = TD) -> 0 <= mc /\ mc + 1 < tsize t ->
    (forall i, 0 <= i <= mc -> 0 <= Len ds t i <= 15) ->
    (forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl ds t) i < 65536) ->
    (forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_fc ds) c < 2 ^ 15) ->
    (forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_dl ds) c < 16) ->
    BINV PBL ds -> 0 < PBL -> UBT S p -> RefSendTree4.send_tree_safe PBL ds t mc ->
     
    shbase_ok s6a_segs mem -> shz0 s6a_segs mem S dsl_SIZE -> shz0 s6a_segs mem (p_pending_buf p) PBL ->
    amem_rng S dsl_SIZE -> amem_rng (p_pending_buf p) PBL ->
    HIGHMEM_LO + ST_FRAME6a <= sp -> sp <= 2 ^ 47 ->
    getr regs 10 = zw S -> getr regs 11 = zw (S + toff t) -> getr regs 12 = zw mc -> getr regs 2 = zw sp ->
    getr regs 1 = ra ->
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG (sp - ST_FRAME6a) ST_FRAME6a ->
    rng RNG S dsl_SIZE -> rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)) ->
    rng RNG (p_pending_buf p) PBL -> rng RNG (shadow_of (p_pending_buf p)) (Z.of_nat (nshz (p_pending_buf p) PBL)) ->
    exists R m',
      mstepsF s6a_segs RNG (mkst regs (zw A6A_SEND_TREE) mem s6a_rom) (mkst R ra m' s6a_rom)
      /\ BR6a F mem0 S p PBL m' (send_tree ds t mc)
      /\ getr R 2 = getr regs 2
      /\ (forall r : reg, reg_in r ST_CLOB6a = false -> getr R r = getr regs r).

 
Section BT.
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.

Definition BT_CLOB6a : list reg := [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.


Definition BT_FRAME6a : Z := 4608.
Definition A6A_BUILD_TREE : Z := AddrAU.f_build_tree.

Definition build_tree_run6aF (SAFE : deflate_state -> tree_id -> Prop) : Prop :=
  forall (RNG : footprint) (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock)
         (F : franges) (mem0 mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
         (ds : deflate_state) (ra : word) (sp : Z) (t : tree_id) (regs : bvmap 5 word),
    

    stack_malloc_run6aPFk AHEAPa 1 -> fake_release_a AHEAPa -> asan_memset_run6aFk ->
     
    BRH F S p PBL -> sub_franges F S dsl_SIZE -> ret_ok ra -> S mod 8 = 0 ->
    BR6a F mem0 S p PBL mem ds -> trees_rod_clearA mem -> SAFE ds t ->
    call_frame F mem S (p_pending_buf p) PBL sp BT_FRAME6a ->
    getr regs 10 = zw S -> getr regs 11 = zw (S + dsc_off t) -> getr regs 2 = zw sp -> getr regs 1 = ra ->
    

    AHEAPa L RNG st LB mem -> (forall x, in_franges (fake_out L) x -> in_franges F x) ->
    (S + dsl_SIZE <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= S) ->
    (p_pending_buf p + PBL <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= p_pending_buf p) ->
     
    ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ) ->
    getr regs 4 = zw RATP_A ->
    

    (exists b, In b LB /\ ABase.ab_addr b <= S /\ S + dsl_SIZE <= ABase.ab_addr b + ABase.ab_size b) ->
    

    (forall b, In b LB -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b)) ->
     
    rt_cellsA mem -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv s6a_segs mem -> shbase_ok s6a_segs mem ->
    shz0 s6a_segs mem S dsl_SIZE -> amem_rng S dsl_SIZE -> rwin mem S dsl_SIZE -> trees_tab_shz mem ->
    stk_shz0 s6a_segs mem sp BT_FRAME6a -> stk_shw s6a_segs mem sp BT_FRAME6a ->
    

    (forall x, in_franges F x -> ~ (IMG6A_LO <= x < IMG6A_HI)) ->
    

    amem_rng (p_pending_buf p) PBL -> amem_rng (sp - BT_FRAME6a) BT_FRAME6a ->
    ATOP + 4096 + BT_FRAME6a <= sp -> sp <= ABase.al_top L ->
     
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG (sp - BT_FRAME6a) BT_FRAME6a ->
    rng RNG (shadow_of (sp - BT_FRAME6a)) (Z.of_nat (nshz (sp - BT_FRAME6a) BT_FRAME6a)) ->
    rng RNG S dsl_SIZE -> rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)) -> win_shad_rng RNG S dsl_SIZE ->
    

    AFake_iface.afake_rng L RNG ->
    rng RNG TAB_SH_LO (TAB_SH_HI - TAB_SH_LO) -> rng RNG DESC_SH_LO (DESC_SH_HI - DESC_SH_LO) ->
    exists R m',
      mstepsF s6a_segs RNG (mkst regs (zw A6A_BUILD_TREE) mem s6a_rom) (mkst R ra m' s6a_rom)
      /\ BR6a F mem0 S p PBL m' (build_tree ds t)
      /\ trees_rod_clearA m' /\ AHEAPa L RNG st LB m'
       
      /\ FrameA.fk_keep_out [(S, dsl_SIZE)] LB mem m'
      /\ stk_shz0 s6a_segs m' sp BT_FRAME6a
      /\ getr R 2 = getr regs 2
      /\ (forall r : reg, reg_in r BT_CLOB6a = false -> getr R r = getr regs r).

 
Definition TFB_CLOB6a : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.


Definition TFB_FRAME6a : Z := 128 + BT_FRAME6a.
Definition A6A_TR_FLUSH_BLOCK : Z := AddrAU.f__tr_flush_block.



Definition fb_src6a (F : franges) (mem : word -> option byte) (p : ds_ptrs) (ds : deflate_state)
           (buf : option Z) (bufp stored_len : Z) : Prop :=
  match buf with
  | None => bufp = 0
  | Some off =>
      bufp = p_window p + off /\ 0 < bufp < 2 ^ 64
      /\ (stored_len <> 0 ->
          0 <= off /\ off + stored_len <= arr_len (ds_window ds)
          /\ cells s6a_segs mem (p_window p) 1 1 (arr_len (ds_window ds)) (arr_get (ds_window ds))
          /\ (forall j, off <= j < off + stored_len -> 0 <= arr_get (ds_window ds) j < 256)
          /\ 0 <= p_window p /\ p_window p + arr_len (ds_window ds) <= 2 ^ 63
          /\ disj_franges F (p_window p) (arr_len (ds_window ds))
          /\ shz0 s6a_segs mem (p_window p) (arr_len (ds_window ds)) /\ rwin mem (p_window p) (arr_len (ds_window ds)))
  end.

 
Definition fb_strm6a (F : franges) (mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL sp : Z)
           (ds : deflate_state) : Prop :=
  cell s6a_segs mem (p_strm p + 88) 4 (cs_data_type (ds_strm ds))
  /\ 0 <= p_strm p /\ p_strm p + 112 <= 2 ^ 63
  /\ sub_franges F (p_strm p + 88) 4 /\ mapped mem (p_strm p + 88) 4
  /\ (S + dsl_SIZE <= p_strm p + 88 \/ p_strm p + 92 <= S)
  /\ (p_pending_buf p + PBL <= p_strm p + 88 \/ p_strm p + 92 <= p_pending_buf p)
  /\ (sp <= p_strm p + 88 \/ p_strm p + 92 <= sp - TFB_FRAME6a)
  /\ shz0 s6a_segs mem (p_strm p + 88) 4 /\ amem_rng (p_strm p + 88) 4.

Definition tr_flush_block_run6aF (SAFE : deflate_state -> option Z -> Z -> Z -> Prop) : Prop :=
  forall (RNG : footprint) (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock)
         (F : franges) (mem0 mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
         (ds : deflate_state) (ra : word) (regs : bvmap 5 word)
         (sp : Z) (buf : option Z) (bufp stored_len last : Z),
     
    asan_memset_run6aFk -> asan_memcpy_run6aFk -> stack_malloc_run6aPFk AHEAPa 1 -> fake_release_a AHEAPa ->
     
    BRH F S p PBL -> sub_franges F S dsl_SIZE -> ret_ok ra ->
    BR6a F mem0 S p PBL mem ds -> BINV PBL ds -> trees_rod_clearA mem ->
    SAFE ds buf stored_len last ->
    0 <= last <= 1 -> 0 <= stored_len < 2 ^ 32 -> 0 < PBL ->
    call_frame F mem S (p_pending_buf p) PBL sp TFB_FRAME6a ->
    fb_src6a F mem p ds buf bufp stored_len -> fb_strm6a F mem S p PBL sp ds -> UBT S p ->
    getr regs 10 = zw S -> getr regs 11 = zw bufp -> getr regs 12 = zw stored_len ->
    getr regs 13 = zw last -> getr regs 2 = zw sp -> getr regs 1 = ra ->
     
    AHEAPa L RNG st LB mem -> (forall x, in_franges (fake_out L) x -> in_franges F x) ->
    (S + dsl_SIZE <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= S) ->
    (p_pending_buf p + PBL <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= p_pending_buf p) ->
    

    FakeOkA.fake_okA L LB (p_strm p + 88, 4) ->
                             
    ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ) ->
    getr regs 4 = zw RATP_A ->
     
    (exists b, In b LB /\ ABase.ab_addr b <= S /\ S + dsl_SIZE <= ABase.ab_addr b + ABase.ab_size b) ->
    (exists b, In b LB /\ ABase.ab_addr b <= p_pending_buf p /\ p_pending_buf p + PBL <= ABase.ab_addr b + ABase.ab_size b) ->
    (exists b, In b LB /\ ABase.ab_addr b <= p_strm p + 88 /\ p_strm p + 92 <= ABase.ab_addr b + ABase.ab_size b) ->
    

    (forall b, In b LB -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b)) ->
     
    rt_cellsA mem -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv s6a_segs mem -> shbase_ok s6a_segs mem ->
    shz0 s6a_segs mem S dsl_SIZE -> shz0 s6a_segs mem (p_pending_buf p) PBL ->
    amem_rng S dsl_SIZE -> amem_rng (p_pending_buf p) PBL ->
    rwin mem S dsl_SIZE -> rwin mem (p_pending_buf p) PBL -> trees_tab_shz mem ->
    (forall x, in_franges F x -> ~ (IMG6A_LO <= x < IMG6A_HI)) ->
    stk_shz0 s6a_segs mem sp TFB_FRAME6a -> stk_shw s6a_segs mem sp TFB_FRAME6a ->
     
    amem_rng (sp - TFB_FRAME6a) TFB_FRAME6a ->
    ATOP + 4096 + TFB_FRAME6a <= sp -> sp <= ABase.al_top L ->
     
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG (sp - TFB_FRAME6a) TFB_FRAME6a ->
    rng RNG (shadow_of (sp - TFB_FRAME6a)) (Z.of_nat (nshz (sp - TFB_FRAME6a) TFB_FRAME6a)) ->
    rng RNG S dsl_SIZE -> rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)) -> win_shad_rng RNG S dsl_SIZE ->
    rng RNG (p_pending_buf p) PBL -> win_shad_rng RNG (p_pending_buf p) PBL ->
    rng RNG (shadow_of (p_pending_buf p)) (Z.of_nat (nshz (p_pending_buf p) PBL)) ->
    AFake_iface.afake_rng L RNG ->
    rng RNG TAB_SH_LO (TAB_SH_HI - TAB_SH_LO) -> rng RNG DESC_SH_LO (DESC_SH_HI - DESC_SH_LO) ->
    rng RNG (p_strm p + 88) 4 -> rng RNG (shadow_of (p_strm p + 88)) 1 ->
    

    match buf with None => True | Some _ => (stored_len <> 0 -> rng RNG bufp stored_len /\ win_shad_rng RNG bufp stored_len) end ->
    exists R m',
      mstepsF s6a_segs RNG (mkst regs (zw A6A_TR_FLUSH_BLOCK) mem s6a_rom) (mkst R ra m' s6a_rom)
      /\ BR6a F mem0 S p PBL m' (tr_flush_block ds buf stored_len last)
      /\ cell s6a_segs m' (p_strm p + 88) 4 (cs_data_type (ds_strm (tr_flush_block ds buf stored_len last)))
      /\ trees_rod_clearA m' /\ AHEAPa L RNG st LB m'
      /\ stk_shz0 s6a_segs m' sp TFB_FRAME6a
      /\ (forall r : reg, reg_in r TFB_CLOB6a = false -> getr R r = getr regs r)
      

      /\ FrameA.fk_keep_out [(S, dsl_SIZE); (p_pending_buf p, PBL); (sp - TFB_FRAME6a, TFB_FRAME6a);
                             (p_strm p + 88, 4)] LB mem m'.
End BT.

End FXG.
