(* RETARGET     (                             ): 6 place(s) where the 11-15 image range [       ,         ) or its shadow stood in DECIMAL (rng RNG 65536         / rng RNG                  , or the IMG6A_* Definitions) -> the AU image by name: rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) and rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo), as       ArmStmtA / SpineStmtA. *)
(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(* b4 DRAFT, UNBUILT (          , seat of             ): the both twin of this text. READ from both-patched.dis: CB_FRAME6a 144 (compress_block's frame, l.133536), ST_FRAME6a 192 (send_tree's, l.135378), TFB_FRAME6a = 128 + BT_FRAME6a (_tr_flush_block's frame, l.129891). BT_FRAME6a stays 4608: the both need is 4592 (frame 480, realign 16, the 4096-byte      ; l.131441-      ). The clobber lists are unchanged. *)
(* reloc14 af07ce4ccf81e0f58f48f6a40be6310a *)
(* unit-d            (ASan trees.c,           /       ;          's form       ): the trees.c contracts on the dsl ASan
   image in the footprint form of TrSmallApiF6a / TrStoredApi6a: RNG first, the run as mstepsF over RNG, one rng fact
   per object the run touches, shz0 for the state, BR6a in and out. Batch 1: init_block, _tr_init (unit-d proves them)
   and build_tree (        proves it). compress_block, send_tree and _tr_flush_block follow in batch 2.
   - init_block calls __asan_memset(S + 5912, 0, 20): its frame (and _tr_init's, which tail-calls it) is 16 bytes plus
     __asan_memset's AM_STK window, and it takes memset's runtime premises as an explicit list (                 (A)).
   - build_tree has a fake frame (FrameA r11): it takes stack_malloc_run6aP 1 and fake_release_a over the heap predicate
     AHEAPa, and its frame fact covers the 288-byte frame, the 32-byte realignment and the 4 KiB        / stack_malloc
     window. The static tables' shadow is the premise trees_tab_shz (                 (B)).
   - F4 (       ,          ; unit-d's DeflCallFbF6a.tfb_run9 text): strm->data_type may lie inside a live fake frame
     (FakeOkA.fake_okA, tr_flush_block_run6aF r10), so _tr_flush_block and build_tree (r8) state what they keep of the
     live blocks (FrameA.fk_keep_out) and take the live blocks' place in the client windows (itable_run6a's r3 row). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout BitsLib BuildTreeLib TreesRod.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel GenBitlenModel
  CompressModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require RefSendTree4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrInitApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtFrameFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRodA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FakeOkA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

(* the static tables' bodies have clear shadow (the redzones after them do not): shz where the size is not a multiple
   of 8 *)
Definition trees_tab_shz (m : word -> option byte) : Prop :=
  shz0 s6a_segs m AddrAU.d_static_ltree 1152 /\ shz0 s6a_segs m AddrAU.d_static_dtree 120
  /\ shz0 s6a_segs m AddrAU.d__dist_code 512 /\ shz0 s6a_segs m AddrAU.d__length_code 256
  /\ shz s6a_segs m AddrAU.d_base_length 116 /\ shz0 s6a_segs m AddrAU.d_base_dist 120
  /\ shz s6a_segs m AddrAU.d_extra_lbits 116 /\ shz0 s6a_segs m AddrAU.d_extra_dbits 120
  /\ shz s6a_segs m AddrAU.d_extra_blbits 76 /\ shz s6a_segs m AddrAU.d_bl_order 19
  (* the three static_tree_desc records (32 bytes each), read through stat_desc *)
  /\ shz0 s6a_segs m AddrAU.d_static_l_desc 32 /\ shz0 s6a_segs m AddrAU.d_static_d_desc 32
  /\ shz0 s6a_segs m AddrAU.d_static_bl_desc 32.
(* the shadow of the image's static data, where those checks read: the tables, and the descriptors *)
Definition TAB_SH_LO : Z := shadow_of AddrAU.d__dist_code.
Definition TAB_SH_HI : Z := shadow_of (AddrAU.d_base_dist + 160) + 1.
Definition DESC_SH_LO : Z := shadow_of AddrAU.d_static_l_desc.
Definition DESC_SH_HI : Z := shadow_of (AddrAU.d_static_bl_desc + 64) + 1.

(* ---------------- init_block ---------------- *)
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
    rt_cellsA mem -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs mem ->
    stk_shz0 s6a_segs mem (sp - 16) AM_STK ->
    getr regs 10 = zw S -> getr regs 1 = ra -> getr regs 2 = zw sp ->
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG (sp - IB_FRAME6a) IB_FRAME6a ->
    rng RNG S dsl_SIZE -> rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)) -> win_shad_rng RNG S dsl_SIZE ->
    exists R m',
      mstepsF s6a_segs RNG (mkst regs (zw A6A_INIT_BLOCK) mem s6a_rom) (mkst R ra m' s6a_rom)
      /\ BR6a F mem0 S p PBL m' (init_block ds)
      /\ stk_shz0 s6a_segs m' (sp - 16) AM_STK
      /\ (forall r : reg, reg_in r IB_CLOB6a = false -> getr R r = getr regs r).

(* ---------------- _tr_init: the state as deflateReset hands it over (BRi6a), then init_block ---------------- *)
Definition tr_init_run6aF : Prop :=
  forall (RNG : footprint) (F : franges) (mem0 mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
         (ds : deflate_state) (ra : word) (regs : bvmap 5 word) (sp : Z),
    asan_memset_run6aFk ->
    BRH F S p PBL -> sub_franges F S dsl_SIZE -> ret_ok ra -> BRi6a F mem0 S p PBL mem ds -> UBT S p ->
    shbase_ok s6a_segs mem -> shz0 s6a_segs mem S dsl_SIZE -> amem_rng S dsl_SIZE -> rwin mem S dsl_SIZE ->
    (forall x, S <= x < S + dsl_SIZE -> ~ (IMG6A_LO <= x < IMG6A_HI)) ->
    call_frame F mem S (p_pending_buf p) PBL sp IB_FRAME6a -> HIGHMEM_LO + IB_FRAME6a <= sp ->
    sp <= 2 ^ 47 ->
    rt_cellsA mem -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs mem ->
    stk_shz0 s6a_segs mem (sp - 16) AM_STK ->
    getr regs 10 = zw S -> getr regs 1 = ra -> getr regs 2 = zw sp ->
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG (sp - IB_FRAME6a) IB_FRAME6a ->
    rng RNG S dsl_SIZE -> rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)) -> win_shad_rng RNG S dsl_SIZE ->
    exists R m',
      mstepsF s6a_segs RNG (mkst regs (zw A6A_TR_INIT) mem s6a_rom) (mkst R ra m' s6a_rom)
      /\ BR6a F mem0 S p PBL m' (tr_init ds)
      /\ stk_shz0 s6a_segs m' (sp - 16) AM_STK
      /\ (forall r : reg, reg_in r IB_CLOB6a = false -> getr R r = getr regs r).

(* ---------------- compress_block (unit-d): D6U/CompressBlk6u's CBHu, as a contract ---------------- *)
Definition CB_CLOB6a : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.
Definition CB_FRAME6a : Z := 144.
Definition A6A_COMPRESS_BLOCK : Z := AddrAU.f_compress_block.

Definition compress_block_run6aF : Prop :=
  forall (RNG : footprint) (F : franges) (mem0 mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
         (ds : deflate_state) (ra : word) (sp LT DT : Z) (lfc ldl dfc ddl : arr) (regs : bvmap 5 word),
    (* U's CBHu *)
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
    (* ASan: the state, the pending buffer (the symbol buffer and the output), the tables and the two trees read *)
    shbase_ok s6a_segs mem -> shz0 s6a_segs mem S dsl_SIZE -> shz0 s6a_segs mem (p_pending_buf p) PBL ->
    amem_rng S dsl_SIZE -> amem_rng (p_pending_buf p) PBL -> trees_tab_shz mem ->
    shz0 s6a_segs mem LT 1144 -> shz0 s6a_segs mem DT 120 ->
    (* r4 (unit-d       ): the two trees in application memory, so their shadow bytes miss the state, the pending
       buffer and the frame, which the walk writes *)
    amem_rng LT 1144 -> amem_rng DT 120 ->
    HIGHMEM_LO + CB_FRAME6a <= sp -> sp <= 2 ^ 47 ->
    getr regs 10 = zw S -> getr regs 11 = zw LT -> getr regs 12 = zw DT -> getr regs 2 = zw sp -> getr regs 1 = ra ->
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG (sp - CB_FRAME6a) CB_FRAME6a ->
    rng RNG S dsl_SIZE -> rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)) ->
    rng RNG (p_pending_buf p) PBL -> rng RNG (shadow_of (p_pending_buf p)) (Z.of_nat (nshz (p_pending_buf p) PBL)) ->
    rng RNG TAB_SH_LO (TAB_SH_HI - TAB_SH_LO) ->
    rng RNG (shadow_of LT) (Z.of_nat (nshz LT 1144)) -> rng RNG (shadow_of DT) (Z.of_nat (nshz DT 120)) ->
    (* r4 (unit-d       ): the walk reads both trees *)
    rng RNG LT 1144 -> rng RNG DT 120 ->
    exists R m',
      mstepsF s6a_segs RNG (mkst regs (zw A6A_COMPRESS_BLOCK) mem s6a_rom) (mkst R ra m' s6a_rom)
      /\ BR6a F mem0 S p PBL m' (compress_block ds lfc ldl dfc ddl)
      /\ trees_rod_clearA m'
      /\ getr R 2 = getr regs 2
      /\ (forall r : reg, reg_in r CB_CLOB6a = false -> getr R r = getr regs r).

(* ---------------- send_tree (unit-d): D6U/SendTree6u's STH, as a contract ---------------- *)
Definition ST_CLOB6a : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.
(* r3 (                 item 4): the prologue is add sp,sp,-160 *)
Definition ST_FRAME6a : Z := 192.
Definition A6A_SEND_TREE : Z := AddrAU.f_send_tree.

Definition send_tree_run6aF : Prop :=
  forall (RNG : footprint) (F : franges) (mem0 mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
         (ds : deflate_state) (ra : word) (sp : Z) (t : tree_id) (mc : Z) (regs : bvmap 5 word),
    (* U's STH *)
    ret_ok ra -> BRH F S p PBL -> call_frame F mem S (p_pending_buf p) PBL sp ST_FRAME6a ->
    BR6a F mem0 S p PBL mem ds -> (t = TL \/ t = TD) -> 0 <= mc /\ mc + 1 < tsize t ->
    (forall i, 0 <= i <= mc -> 0 <= Len ds t i <= 15) ->
    (forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl ds t) i < 65536) ->
    (forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_fc ds) c < 2 ^ 15) ->
    (forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_dl ds) c < 16) ->
    BINV PBL ds -> 0 < PBL -> UBT S p -> RefSendTree4.send_tree_safe PBL ds t mc ->
    (* ASan *)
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

(* ---------------- build_tree (       ) ---------------- *)
Section BT.
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.

Definition BT_CLOB6a : list reg := [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.
(* r2 (               item 3): on the real-stack path sp becomes ((sp - 288) & -32) - 96 >= sp - 400, and
   __asan_memset's AM_STK window then reaches sp - 4496: 4608 covers it (and the 4 KiB stack_malloc /       window) *)
Definition BT_FRAME6a : Z := 4608.
Definition A6A_BUILD_TREE : Z := AddrAU.f_build_tree.

Definition build_tree_run6aF (SAFE : deflate_state -> tree_id -> Prop) : Prop :=
  forall (RNG : footprint) (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock)
         (F : franges) (mem0 mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
         (ds : deflate_state) (ra : word) (sp : Z) (t : tree_id) (regs : bvmap 5 word),
    (* r2 (               items 1, 2, 4): the footprint stack_malloc (BtFrameFk6a), __asan_memset(&bl_count, 0, 32),
       and trees_rod_clearA (all three descriptors) *)
    stack_malloc_run6aPFk AHEAPa 1 -> fake_release_a AHEAPa -> asan_memset_run6aFk ->
    (* U's build_tree_run6u *)
    BRH F S p PBL -> sub_franges F S dsl_SIZE -> ret_ok ra -> S mod 8 = 0 ->
    BR6a F mem0 S p PBL mem ds -> trees_rod_clearA mem -> SAFE ds t ->
    call_frame F mem S (p_pending_buf p) PBL sp BT_FRAME6a ->
    getr regs 10 = zw S -> getr regs 11 = zw (S + dsc_off t) -> getr regs 2 = zw sp -> getr regs 1 = ra ->
    (* the fake stack: the heap predicate, the fake region inside F (stack_malloc and the epilogue change it) and
       apart from the state and the pending buffer, tp for the runtime *)
    AHEAPa L RNG st LB mem -> (forall x, in_franges (fake_out L) x -> in_franges F x) ->
    (S + dsl_SIZE <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= S) ->
    (p_pending_buf p + PBL <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= p_pending_buf p) ->
    (* r7 (              , itable_run6a's r3 premise): the fake region in the client windows, out of the shadow gap *)
    ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ) ->
    getr regs 4 = zw RATP_A ->
    (* r3 (                 item 3): the state lies in a live block, so its stores are client writes for the heap
       predicate (FrameHeapA.aheap_frame_a) *)
    (exists b, In b LB /\ ABase.ab_addr b <= S /\ S + dsl_SIZE <= ABase.ab_addr b + ABase.ab_size b) ->
    (* r8 (       ,           F4; itable_run6a's r3 row): every live block in the client windows, for the post's
       fk_keep_out (the fresh frame, its shadow and its flag miss them) *)
    (forall b, In b LB -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b)) ->
    (* ASan *)
    rt_cellsA mem -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs mem -> shbase_ok s6a_segs mem ->
    shz0 s6a_segs mem S dsl_SIZE -> amem_rng S dsl_SIZE -> rwin mem S dsl_SIZE -> trees_tab_shz mem ->
    stk_shz0 s6a_segs mem sp BT_FRAME6a -> stk_shw s6a_segs mem sp BT_FRAME6a ->
    (* r5 (              ): F apart from the image, so rt_cellsA survives the walk's writes up to __asan_memset (the
       premise tr_flush_block_run6aF has) *)
    (forall x, in_franges F x -> ~ (IMG6A_LO <= x < IMG6A_HI)) ->
    (* r6 (               /       ): the pending buffer and the frame in application memory, so no shadow byte the
       walk writes lies in them (the premise compress_block_run6aF and tr_flush_block_run6aF have for the buffer) *)
    amem_rng (p_pending_buf p) PBL -> amem_rng (sp - BT_FRAME6a) BT_FRAME6a ->
    ATOP + 4096 + BT_FRAME6a <= sp -> sp <= ABase.al_top L ->
    (* the footprint *)
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG (sp - BT_FRAME6a) BT_FRAME6a ->
    rng RNG (shadow_of (sp - BT_FRAME6a)) (Z.of_nat (nshz (sp - BT_FRAME6a) BT_FRAME6a)) ->
    rng RNG S dsl_SIZE -> rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)) -> win_shad_rng RNG S dsl_SIZE ->
    (* r3 (                 item 2): stack_malloc_run6aPFk's footprint fact (the fake region, its shadow, the dynamic
       TLS page) *)
    AFake_iface.afake_rng L RNG ->
    rng RNG TAB_SH_LO (TAB_SH_HI - TAB_SH_LO) -> rng RNG DESC_SH_LO (DESC_SH_HI - DESC_SH_LO) ->
    exists R m',
      mstepsF s6a_segs RNG (mkst regs (zw A6A_BUILD_TREE) mem s6a_rom) (mkst R ra m' s6a_rom)
      /\ BR6a F mem0 S p PBL m' (build_tree ds t)
      /\ trees_rod_clearA m' /\ AHEAPa L RNG st LB m'
      (* r8: the live blocks and the live fake frames' shadow keep their bytes outside the state *)
      /\ FrameA.fk_keep_out [(S, dsl_SIZE)] LB mem m'
      /\ stk_shz0 s6a_segs m' sp BT_FRAME6a
      /\ getr R 2 = getr regs 2
      /\ (forall r : reg, reg_in r BT_CLOB6a = false -> getr R r = getr regs r).

(* ---------------- _tr_flush_block (       ) ---------------- *)
Definition TFB_CLOB6a : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.
(* r3 (                 item 4): its 112-byte frame (add sp,sp,-112) and, below it, the largest callee frame:
   build_tree's *)
Definition TFB_FRAME6a : Z := 128 + BT_FRAME6a.
Definition A6A_TR_FLUSH_BLOCK : Z := AddrAU.f__tr_flush_block.

(* the stored block's source (U's fb_src6u), plus its shadow and window for _tr_stored_block's __asan_memcpy
   (TrStoredApi6a.tsb_src6a) *)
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

(* strm->data_type (U's fb_strm6u), plus its shadow: _tr_flush_block stores it behind a check *)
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
    (* the runtime contracts its callees take *)
    asan_memset_run6aFk -> asan_memcpy_run6aFk -> stack_malloc_run6aPFk AHEAPa 1 -> fake_release_a AHEAPa ->
    (* U's tr_flush_block_run6u *)
    BRH F S p PBL -> sub_franges F S dsl_SIZE -> ret_ok ra ->
    BR6a F mem0 S p PBL mem ds -> BINV PBL ds -> trees_rod_clearA mem ->
    SAFE ds buf stored_len last ->
    0 <= last <= 1 -> 0 <= stored_len < 2 ^ 32 -> 0 < PBL ->
    call_frame F mem S (p_pending_buf p) PBL sp TFB_FRAME6a ->
    fb_src6a F mem p ds buf bufp stored_len -> fb_strm6a F mem S p PBL sp ds -> UBT S p ->
    getr regs 10 = zw S -> getr regs 11 = zw bufp -> getr regs 12 = zw stored_len ->
    getr regs 13 = zw last -> getr regs 2 = zw sp -> getr regs 1 = ra ->
    (* build_tree's fake stack *)
    AHEAPa L RNG st LB mem -> (forall x, in_franges (fake_out L) x -> in_franges F x) ->
    (S + dsl_SIZE <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= S) ->
    (p_pending_buf p + PBL <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= p_pending_buf p) ->
    (* r10 (F4: unit-d,          ;         proves it): strm->data_type apart, or inside a live fake frame of LB
       (r8 had it apart from the fake region, which build_tree may write) *)
    FakeOkA.fake_okA L LB (p_strm p + 88, 4) ->
                             
    ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ) ->
    getr regs 4 = zw RATP_A ->
    (* r3 (                 item 3): what it stores lies in live blocks: the state, the pending buffer, strm->data_type *)
    (exists b, In b LB /\ ABase.ab_addr b <= S /\ S + dsl_SIZE <= ABase.ab_addr b + ABase.ab_size b) ->
    (exists b, In b LB /\ ABase.ab_addr b <= p_pending_buf p /\ p_pending_buf p + PBL <= ABase.ab_addr b + ABase.ab_size b) ->
    (exists b, In b LB /\ ABase.ab_addr b <= p_strm p + 88 /\ p_strm p + 92 <= ABase.ab_addr b + ABase.ab_size b) ->
    (* r10 (unit-d's YES       ): every live block in the client windows (itable_run6a's r3 row), for the post's
       fk_keep_out *)
    (forall b, In b LB -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b)) ->
    (* ASan *)
    rt_cellsA mem -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs mem -> shbase_ok s6a_segs mem ->
    shz0 s6a_segs mem S dsl_SIZE -> shz0 s6a_segs mem (p_pending_buf p) PBL ->
    amem_rng S dsl_SIZE -> amem_rng (p_pending_buf p) PBL ->
    rwin mem S dsl_SIZE -> rwin mem (p_pending_buf p) PBL -> trees_tab_shz mem ->
    (forall x, in_franges F x -> ~ (IMG6A_LO <= x < IMG6A_HI)) ->
    stk_shz0 s6a_segs mem sp TFB_FRAME6a -> stk_shw s6a_segs mem sp TFB_FRAME6a ->
    (* r6 (              ): the frame in application memory (nothing else bounds sp above by 2 ^ 47) *)
    amem_rng (sp - TFB_FRAME6a) TFB_FRAME6a ->
    ATOP + 4096 + TFB_FRAME6a <= sp -> sp <= ABase.al_top L ->
    (* the footprint *)
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG (sp - TFB_FRAME6a) TFB_FRAME6a ->
    rng RNG (shadow_of (sp - TFB_FRAME6a)) (Z.of_nat (nshz (sp - TFB_FRAME6a) TFB_FRAME6a)) ->
    rng RNG S dsl_SIZE -> rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)) -> win_shad_rng RNG S dsl_SIZE ->
    rng RNG (p_pending_buf p) PBL -> win_shad_rng RNG (p_pending_buf p) PBL ->
    rng RNG (shadow_of (p_pending_buf p)) (Z.of_nat (nshz (p_pending_buf p) PBL)) ->
    AFake_iface.afake_rng L RNG ->
    rng RNG TAB_SH_LO (TAB_SH_HI - TAB_SH_LO) -> rng RNG DESC_SH_LO (DESC_SH_HI - DESC_SH_LO) ->
    rng RNG (p_strm p + 88) 4 -> rng RNG (shadow_of (p_strm p + 88)) 1 ->
    (* r9 (              ,          's        FIT): only when buf is not Z_NULL (FLUSH_BLOCK_ONLY passes Z_NULL with
       stored_len > 0 when block_start < 0; the stored path, the one reader of buf, needs buf <> NULL) *)
    match buf with None => True | Some _ => (stored_len <> 0 -> rng RNG bufp stored_len /\ win_shad_rng RNG bufp stored_len) end ->
    exists R m',
      mstepsF s6a_segs RNG (mkst regs (zw A6A_TR_FLUSH_BLOCK) mem s6a_rom) (mkst R ra m' s6a_rom)
      /\ BR6a F mem0 S p PBL m' (tr_flush_block ds buf stored_len last)
      /\ cell s6a_segs m' (p_strm p + 88) 4 (cs_data_type (ds_strm (tr_flush_block ds buf stored_len last)))
      /\ trees_rod_clearA m' /\ AHEAPa L RNG st LB m'
      /\ stk_shz0 s6a_segs m' sp TFB_FRAME6a
      /\ (forall r : reg, reg_in r TFB_CLOB6a = false -> getr R r = getr regs r)
      (* r10 (unit-d's item (f),       ): the live blocks and the live fake frames' shadow keep their bytes outside
         the call's non-fake writes (the state, the pending buffer, the frame, strm->data_type) *)
      /\ FrameA.fk_keep_out [(S, dsl_SIZE); (p_pending_buf p, PBL); (sp - TFB_FRAME6a, TFB_FRAME6a);
                             (p_strm p + 88, 4)] LB mem m'.
End BT.

End FXG.
