(*                      (                         ;                    start,        order,            ed.2 MINE): the AU edition of
   the 11-15 Both D17b/Both/D6A/DeflBlkApiF6a.v (      unreplayed copy, 0 replay lines), names kept (   ), by the Both route:
   port_r4 +            , retarget_r5 +             (                         ).
   The route holds because the AU r2 deflate, deflate_stored, deflate_fast and deflate_slow are EQUAL up to addresses
   to the 11-15 Both asan-ubsan build's (14740 / 5228 / 6020 / 7300 bytes, the same instruction counts; their 14
   differing instructions are low halves of PC-relative pairs that name the same symbol + offset on both: the shadow
   .got slot, z_errmsg's .got slot, configuration_table, _length_code, _dist_code, and one .rodata constant whose
   loaded value is equal), and the data they read is equal (_length_code / _dist_code byte-equal;
   configuration_table / z_errmsg: every pointer word names the same symbol + offset).
   Retarget: no image literal (retarget_r5 made no change). Statements and proofs as the 11-15 text. *)
(*            (shared C5               , rules                ):                                  ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    (ASan deflate kit, footprint form;                  item 3, question A): the block functions'
   contract on the dsl ASan image, D6U/DeflBlkApi6u.lz_contract6u carried to ASan: DeflKitA6a's DKHA with no frame of
   the caller's own (FR = 0), the kit's footprint DeflKitF6a.DKF, the run as mstepsF over the caller's footprint RNG,
   and AF6a (over the starting ds: the output region's length plus avail_out does not change) in the post.
   r2 (                 and        items 3-5): deflate_huff / rle / fast / slow reach build_tree's
   __asan_stack_malloc_1 through _tr_flush_block, so the contract carries the heap as TreesApiF6a.tr_flush_block_run6aF
   does: AHEAPa a parameter, the runtime's stack_malloc / fake_release contracts, AHEAPa before and after, the fake
   frame region fake_out L in the write frame, the regions an lz function writes apart from the fake stack and inside
   live blocks (what a frame argument over the write set, FrameHeapA.aheap_frame_a, needs), tp = RATP_A, the stack
   window a client range under al_top; and stk_shw (the stack's shadow is writable), trees_tab_shz and relro_noneA
   (       's _tr_tally reads). gp / tp stay outside LZ_CLOB in the post, as in r1.
   r3 (              ,                  FIT): two premises LAST, both from the caller: (a) the state's own window
   `rwin mem S dsl_SIZE` (_tr_flush_block's memcpy / memset slices of it); (b) the fake frame's place, DflA6a_9.FAKEA's
   form at the callee's stack window [sp - K, sp).
   r4 (       's FINAL list       ,                  FIT; the ONE revision): r2's text with        's five premises
   W1-W5 after lz_live, word for word as his DSlA6a_Y.lz_contract6aF_W: W1 the state's window (r3's (a)), W2 the input
   apart from the fake region, W3 the stack window's shadow in the footprint, W4 TreesRodA6a.trees_rod_clearA, W5
   AFake_iface.afake_geom (r3's (b) follows from W5 and the stack bound, so it is dropped); and unit-d's item (f) LAST
   in the post: the call keeps every live block and live fake frame outside its own non-fake writes (the ZRFo list of
   agree_out, without fake_out L).
   r5 (unit-d, F4:                  /        FIT,          ; the NARROW form): [lz_apart_fake] takes LB; the
   z_stream's row may lie inside a live fake frame of LB ([fake_okA], defined in the new D6A/FakeOkA below
   TreesApiF6a, whose strm->data_type row takes the same form), every other region stays apart: compress2 /
   compress keep their z_stream in their own class-2 frame. Sound because the run's only fake writes are
   build_tree's __asan_stack_malloc_1 frame, from a FREE class-1 slot (FrameOccA), and its release, so no live frame
   of LB is written. [lz_live] gains a LAST conjunct, every live block in the client windows (       's TreesApiF6a
   r10 row,         TFB's (f) needs it). REPLACE on           *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout ZSLayout FillWinMem RomRead TreesRod.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel DeflateLz DeflateBlk FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtFrameFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesRodA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DS6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FakeOkA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* r5: a region apart from the fake stack, or inside a live fake frame of LB (the z_stream's row); defined in FakeOkA,
   below TreesApiF6a, whose strm->data_type row takes the same form *)
Abbreviation fake_okA := FakeOkA.fake_okA (only parsing).

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

(* the regions an lz function writes, (address, length): the state, window, prev, head, pending buffer, strm and the
   output range (what has been written and what avail_out still allows) *)
Definition lz_wregions (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) : list (Z * Z) :=
  [(S, dsl_SIZE); (p_window p, 2 * ds_w_size ds); (p_prev p, 2 * ds_w_size ds); (p_head p, 2 * ds_hash_size ds);
   (p_pending_buf p, ds_lit_bufsize ds * 4); (p_strm p, zsl_SIZE);
   (zp_out zp, Z.of_nat (length (cs_out_rev (ds_strm ds))) + cs_avail_out (ds_strm ds))].

(* r5: lz_wregions without the z_stream's row *)
Definition lz_wregions_ns (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) : list (Z * Z) :=
  [(S, dsl_SIZE); (p_window p, 2 * ds_w_size ds); (p_prev p, 2 * ds_w_size ds); (p_head p, 2 * ds_hash_size ds);
   (p_pending_buf p, ds_lit_bufsize ds * 4);
   (zp_out zp, Z.of_nat (length (cs_out_rev (ds_strm ds))) + cs_avail_out (ds_strm ds))].

(* each apart from the fake stack; r5: the z_stream's row apart or inside a live fake frame of LB *)
Definition lz_apart_fake (L : ABase.alayout) (LB : list ABase.ablock) (S : Z) (p : ds_ptrs) (zp : zs_ptrs)
    (ds : deflate_state) : Prop :=
  Forall (fun r => fst r + snd r <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= fst r) (lz_wregions_ns S p zp ds)
  /\ fake_okA L LB (p_strm p, zsl_SIZE).

(* r5: zr_regions without the z_stream's row (DeflApiF6a's fakeA) *)
Definition zr_regions_ns (K S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) : list (Z * Z) :=
  [(sp - K, K); (S, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE); (p_window p, 2 * ds_w_size ds);
   (p_prev p, 2 * ds_w_size ds);
   (p_head p, 2 * ds_hash_size ds); (p_pending_buf p, ds_lit_bufsize ds * 4);
   (zp_out zp, Z.of_nat (length (cs_out_rev (ds_strm ds))) + cs_avail_out (ds_strm ds));
   (zp_in zp, arr_len (cs_input (ds_strm ds)))].

(* each (when not empty) inside one live block; r5: and every live block in the client windows (TreesApiF6a r10's
   row, which its (f) needs: build_tree's fresh fake frame, its shadow and its flag then miss every live block) *)
Definition lz_live (LB : list ABase.ablock) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) : Prop :=
  Forall (fun r => snd r = 0 \/ exists b, In b LB /\ ABase.ab_addr b <= fst r /\ fst r + snd r <= ABase.ab_addr b + ABase.ab_size b)
         (lz_wregions S p zp ds)
  /\ (forall b, In b LB -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b)).

Definition lz_contract6aF
           (AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop)
           (ROM : (word -> option byte) -> Prop) (entry K : Z)
           (f : deflate_state -> Z -> deflate_state * block_state)
           (SAFE : deflate_state -> Z -> Prop) : Prop :=
  forall (RNG : footprint) (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock)
         (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state)
         (flush : Z) (ra : word) (sp : Z) (regs : bvmap 5 word),
    (* the runtime contracts the block functions' callees take *)
    BtFrameFk6a.stack_malloc_run6aPFk AHEAPa 1 -> FrameA.fake_release_a AHEAPa ->
    (* r1 *)
    DKHA ROM mem S p zp ds flush ra sp K 0 -> DKF RNG K S sp p zp ds -> SAFE ds flush ->
    (* r2: the tables' shadow and the .got cells (_tr_tally), the stack's writable shadow *)
    TreesApiF6a.trees_tab_shz mem -> DeflPremA.relro_noneA mem -> ShadowWrA.stk_shw s6a_segs mem sp K ->
    (* r2: the heap (build_tree's fake frame) *)
    AHEAPa L RNG st LB mem -> AFake_iface.afake_rng L RNG -> getr regs 4 = zw RTlsA.RATP_A ->
    RunConst.ATOP + 4096 + K <= sp -> sp <= ABase.al_top L ->
    lz_apart_fake L LB S p zp ds -> lz_live LB S p zp ds ->
    (* r4 W1: the state's region and its shadow are writable (_tr_flush_block r8 / r9's rwin) *)
    DeflKitA6a.rwin mem S dsl_SIZE ->
    (* r4 W2: the input range apart from the fake region (the re-anchor after _tr_flush_block keeps the input) *)
    (zp_in zp + arr_len (cs_input (ds_strm ds)) <= ABase.al_fake L
     \/ ABase.al_fake L + AFake_iface.FAKESZ <= zp_in zp) ->
    (* r4 W3: the stack window's shadow in the footprint (_tr_flush_block's frame shadow) *)
    rng RNG (ShadowA.shadow_of (sp - K)) (Z.of_nat (ShadowA.nshz (sp - K) K)) ->
    (* r4 W4: the memory leaves the trees tables and the three descriptors (160 bytes) to the image *)
    TreesRodA6a.trees_rod_clearA mem ->
    (* r4 W5: the fake region's geometry (its ablk for _tr_flush_block, its alignment and its top for the re-anchor) *)
    AFake_iface.afake_geom L ->
    getr regs 10 = zw S -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
    exists R m',
      mstepsF s6a_segs RNG (mkst regs (zw entry) mem s6a_rom) (mkst R ra m' s6a_rom)
      /\ ZR6a m' S p zp (fst (f ds flush)) /\ AF6a S p zp ds sp K 0 m'
      /\ getr R 10 = zw (bs_code (snd (f ds flush)))
      /\ getr R 2 = zw sp
      /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
      /\ agree_out (ZRFo K S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (f ds flush)))))) ++ FrameA.fake_out L)
                   mem m'
      /\ rod6a m'
      /\ ROM m'
      /\ (forall x, mem x <> None -> m' x <> None)
      /\ lzk ds (fst (f ds flush))
      /\ AHEAPa L RNG st LB m'
      (* r4 (f) (unit-d       ): the live blocks and live fake frames kept outside the call's non-fake writes *)
      /\ FrameA.fk_keep_out (ZRFo K S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (f ds flush)))))))
                            LB mem m'.

End FXG.
