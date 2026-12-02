(*            (shared C5               , rules                ):                               ,                 11-15 text                                (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(* RETARGET (         ,              ,            's        rules;                found no image literal here):
   - G1: struct offsets AddrA.o_inflate_state__<f> -> D17b/DUAU/Tr2/AddrAUo.o_inflate_state__<f> (AddrAU has no o_ rows);
     the struct size AddrA.osz_inflate_state -> AddrAUo.osz_inflate_state (the row             adds to AddrAUo: 7176, the
     same in r2 DUA AddrA l.14630 and DU AddrU l.1148).
   - infback.c's fixed tables: 11-15 AddrA's d_infback__fixedtables__lenfix / __distfix were ALIASES of d_lenfix / d_distfix
     (11-15 AddrA l.14780: zlib 1.4 keeps ONE pair, LOCAL inftrees.c); the AU table names the pair d_lenfix / d_distfix
     (LOCAL inftrees.c), so IB_LENFIX_A / IB_DISTFIX_A name them directly.
   - the 11-15 absolute pcs in the comments of the entry table below are removed (symbol names only). *)
(* BOTH-image text Both/DUA/Zi/ZiBackStmtA.v (b5 (                ), seat of             ,           ), handed in in
                      NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a contract text's twin, NOT built, NOT a delivery
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(* reloc14 3c677d5c71d0cfaa689f677c883a81a7 *)
(*            (ZIB_A, r0 STATEMENT DRAFT,           , for          's fit;          ): inflateBack on the set-16 dsl
   ASan image (AddrAU.f_inflateBack, 2,972 instructions) as ONE call, form (i) (                ): the ASan twin of
   DU/Zi/ZiBackStmtDU.inflateBack_stmtU and DP/Zi/ZiBackStmtDP.inflateBack_stmtP, over a concrete representation
   [brep_infA] of the state inflateBackInit_ leaves (the twin of                           ). The model is U's and P's,
   word for word: [InfBack.inflateBack_m ib_in ib_out ist win in_null bytes ic oc (ib_in_nA bytes ic)], PURE. Its proof
   composes g-residue's J6BA arms (every arm proved,         ) with the entry, the loop over the arms and the leave /
   epilogue walks, as J6BP's top (IbFinal9p.inf_back_P_ok) does on P.
   What differs from U / P:
   - the footprint form: evtF over RNG. inflateBack makes no model heap call and no syscall (its callees are
     inflate_table, inflate_fast, __asan_memcpy, dsl.c's ib_in / ib_out, and __asan_stack_malloc_0), so the
     footprint does not grow;
   - the heap: AHEAP over the caller's blocks LB (the state's grant, the window, the input buffers among them) and the
     live fake frames FK (dsl_step's, which holds the z_stream and the ctx), the same list before and after. The entry
     takes a class-0 fake frame for the one addressable local `next` (use-after-return is on, as everywhere on this
     image: uar_on, FrameOccA's stack_malloc with a free class-0 slot); the epilogue releases it in line
     (FrameA.fake_release_a's shape: magic, f5 shadow, flag word 0);
   - the shadow: zero over the z_stream, the ctx and the state's 7176 bytes; addressable (shz) over the window and the
     input bytes, with asan_win for __asan_memcpy; infback.c's fixed tables and code-length order through their
     shadow; the stack's below sp zero (stk_shz0) and again in the post;
   - the frame rule: every client address of the heap interface at the caller's sp (AMalloc_iface.aclient_addr) but
     the z_stream, the ctx, the window and the state's block is kept (A_i2wStmt's form);
   - the stack: the save area realigned to 32 (576 bytes in the ASan image, 608 in the both image), then the
     callees' 16 KiB below it (IB_STACK_A).
   Statement only.
   r1: win_shA (the window's and the inputs' 64-aligned shadow hull in the footprint, for __asan_memcpy).
   r2 (the entry's proof): the stack's shadow below sp writable (stk_shw: the callees poison it), inp / nin in client
   memory even when their buffer is empty (amem_rng: ibctx's bx_am), inftrees.c's four tables through their shadow
   (TABLE's inflate_table reads them: J6A/ItRec6a.itb_mem), the fake region in client memory (ablk, itb_cst's ic_fk:
   so __asan_stack_malloc_0 keeps every shadow byte outside the fake stack's own).
   r2.1: the state's 7176 bytes apart from the fake region (itb_cst's ic_Sf, for TABLE).
   r3: for TABLE's bridge (J6BA/IbA_TabBra's ib_liveA / ib_fkapart,               ): the z_stream and the ctx inside
   fake frames of FK; the window and the two input buffers apart from the fake region. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState InfBack.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AddrAUo.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Stdio.   (* to_bytes *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(** entry pcs, from the table *)
Definition A_INFLATEBACK : Z := AddrAU.f_inflateBack.
Definition A_IB_IN : Z := AddrAU.f_ib_in.                           (** dsl.c's in() *)
Definition A_IB_OUT : Z := AddrAU.f_ib_out.                         (** dsl.c's out() *)
(** the window dsl.c hands inflateBackInit_ (sc_win, 32 KiB), sizeof(struct inflate_state), sizeof(z_stream), dsl.c's
    ib_ctx (48 bytes) *)
Definition WIN_A : Z := 32768.
Definition ISTATE_SIZE_A : Z := AddrAUo.osz_inflate_state.         (** 7176 (zlib 1.4) *)
Definition ZSTRM_SIZE_BA : Z := 112.
Definition IBC_SIZE_A : Z := 48.
(** the stack inflateBack uses below its sp: the save area realigned to 32 (the both image: 608 bytes, both listing
    l.122539 and l.122555; from a 16-aligned sp at most 624, under the 640 KEPT here as the bound; the ASan image:
    576), then the callees' 16 KiB
    (J6BA/IbCtx6a.IB_CSTK: inflate_table, inflate_fast, __asan_memcpy, in() / out(), __asan_stack_malloc_0) *)
Definition IB_STACK_A : Z := 640 + 16384.
(** infback.c's tables, read through their shadow *)
Definition IB_LENFIX_A : Z := AddrAU.d_lenfix.     (** 11-15: d_infback__fixedtables__lenfix, an alias of d_lenfix *)
Definition IB_DISTFIX_A : Z := AddrAU.d_distfix.   (** 11-15: d_infback__fixedtables__distfix, an alias of d_distfix *)
Definition IB_ORDER_A : Z := AddrAU.d_inflateBack__order.

(** the z_stream between the three calls: state = [S], the hooks, opaque = 0; the rest as the calls and dsl.c left it *)
Definition zstrm_back_cellsA (j1 : list byte) (S : Z) (j2 : list byte) : list cell :=
  [CB 56 j1; C8 (wz S); C8 (wz AddrAU.f_fa_zalloc_hook); C8 (wz AddrAU.f_fa_zfree_hook); C8 (wz 0); CB 24 j2].
(** the same with next_in = [nin] and avail_in = [ain] as dsl.c sets them before inflateBack *)
Definition zstrm_back_in_cellsA (nin ain : Z) (j1 : list byte) (S : Z) (j2 : list byte) : list cell :=
  [C8 (wz nin); C4 (wz ain); CB 44 j1; C8 (wz S); C8 (wz AddrAU.f_fa_zalloc_hook); C8 (wz AddrAU.f_fa_zfree_hook);
   C8 (wz 0); CB 24 j2].

(** dsl.c's ib_ctx (U's ibctx_cells, word for word): in @0, in_n @8, served @12, total @16, calls @24, stopped @32,
    pad @36, h @40 *)
Definition ibctx_cellsA (inp : Z) (ic : ZArmsGen.ib_inst) (oc : ZArmsGen.ib_outst) (pad : word) : list cell :=
  [C8 (wz inp); C4 (wz (zlength (snd ic))); C4 (wz (if fst ic then 1 else 0));
   C8 (wz (ZArmsGen.ibo_total oc)); C8 (wz (ZArmsGen.ibo_calls oc)); C4 (wz (ZArmsGen.ibo_stopped oc));
   C4 pad; C8 (wz (ZArmsGen.ibo_h oc))].
Definition ibctx_okA (ic : ZArmsGen.ib_inst) (oc : ZArmsGen.ib_outst) : Prop :=
  zlength (snd ic) < 2^32 /\ Forall (fun b => 0 <= b < 256) (snd ic)
  /\ 0 <= ZArmsGen.ibo_total oc <= IB_OUT_MAX /\ 0 <= ZArmsGen.ibo_calls oc < 2^62
  /\ (ZArmsGen.ibo_stopped oc = 0 \/ ZArmsGen.ibo_stopped oc = 1) /\ 0 <= ZArmsGen.ibo_h oc < 2^64.
Definition ibout_rngA (oc : ZArmsGen.ib_outst) : Prop :=
  0 <= ZArmsGen.ibo_total oc <= IB_OUT_MAX + WIN_A /\ 0 <= ZArmsGen.ibo_calls oc < 2^63
  /\ (ZArmsGen.ibo_stopped oc = 0 \/ ZArmsGen.ibo_stopped oc = 1) /\ 0 <= ZArmsGen.ibo_h oc < 2^64.
(** the input bytes the whole call can see (the model's loop bound) *)
Definition ib_in_nA (bytes : list Z) (ic : ZArmsGen.ib_inst) : Z :=
  zlength bytes + (if fst ic then 0 else zlength (snd ic)).

(** ** The state's representation (ZiBackRepP's, on the ASan segments): the grant of is_self_blk (the zalloc hook's
    32-byte header), no window block, and the 7160 bytes as cells with dmax / wbits / wsize / whave / wnext / window /
    sane holding the model's values (the struct layout: AddrA's o_inflate_state__ offsets), its shadow zero, in client memory
    above the image *)
(* zlib 1.4 (                 , STATEMENT EDIT; the     's        (c) of       , as DP/Zi/ZiBackRepP and
   DU/Zi/ZiBackRepU): the 1.4 layout, 7176 bytes: dmax @32, wbits @68, wsize @72, whave @76, wnext @80, 4 bytes of
   padding @84 (the new cell jp), window @88, sane @7160 (1.3.1: 7160 bytes, dmax @28, wbits @56 .. window @72, sane
   @7144, no padding). Its citers (ZIBA/IbE3dA, s4's DUA/Sp/A24A, ..) take one more junk argument. *)
Definition bstate_cellsA (j0 j1 jp j3 j3' j4 : list byte) (w : Z) (ist : inflate_state) : list cell :=
  [CB 32 j0; C4 (wz (is_dmax ist)); CB 32 j1; C4 (wz (is_wbits ist)); C4 (wz (is_wsize ist));
   C4 (wz (is_whave ist)); C4 (wz (is_wnext ist)); CB 4 jp; C8 (wz w); CB 4000 j3; CB 3064 j3';
   C4 (wz (is_sane ist)); CB 12 j4].

Lemma brep_layoutA :
  32 = AddrAUo.o_inflate_state__dmax /\ 32 + 4 + 32 = AddrAUo.o_inflate_state__wbits /\ 72 = AddrAUo.o_inflate_state__wsize
  /\ 76 = AddrAUo.o_inflate_state__whave /\ 80 = AddrAUo.o_inflate_state__wnext /\ 84 + 4 = AddrAUo.o_inflate_state__window
  /\ 96 + 4000 + 3064 = AddrAUo.o_inflate_state__sane /\ 7160 + 4 + 12 = ISTATE_SIZE_A.
Proof. repeat split. Qed.

Definition brep_infA (m : mem) (BM : N -> option ablk3) (S w : Z) (ist : inflate_state) : Prop :=
  ZRepA.grant_atA A_hookStmt.HOOK_HDR_A BM (is_self_blk ist) S ISTATE_SIZE_A /\ is_window_blk ist = None
  /\ (exists j0 j1 jp j3 j3' j4, rw_cells psegs m S (bstate_cellsA j0 j1 jp j3 j3' j4 w ist))
  /\ arr_len (is_lens ist) = 320 /\ arr_len (is_work ist) = 288 /\ arr_len (is_codes ist) = 1444
  /\ shz0 psegs m S ISTATE_SIZE_A /\ amem_rng S ISTATE_SIZE_A /\ AddrAU.img_hi <= S /\ S mod 16 = 0.

(** [P, P + n) inside one live block of the heap list (a heap block or a fake frame): so apart from the fake frame the
    entry takes for `next` (AMalloc_iface.AI_blocks_disjoint, once it joins the list) *)
Definition in_heap_listA (LBk : list ablock) (P n : Z) : Prop :=
  exists b, In b LBk /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= P
            /\ P + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b.

(** r3: [P, P + n) inside one fake frame of the callers' fake-frame list *)
Definition in_fake_listA (FK : list ablock) (P n : Z) : Prop :=
  exists c A k, In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake c) A k) FK
                /\ A <= P /\ P + n <= A + k.

(** the shadow of the 64-byte-aligned hull of [P, P + n) (__asan_memcpy's shadow loads around a buffer; J6BA/IbFp6a's
    win_sh): a heap block's footprint (AMalloc_iface.AI_block: 64 bytes of room on each side) covers it *)
Definition win_shA (RNG : footprint) (P n : Z) : Prop :=
  rng RNG (shadow_of (64 * (P / 64))) (shadow_of (64 * ((P + n + 63) / 64)) - shadow_of (64 * (P / 64))).

(** what inflateBack may write among the caller's client addresses: the z_stream, the ctx, the window, the state *)
Definition zbXA (BM : N -> option ablk3) (pv cp w : Z) (ist : inflate_state) (a : Z) : Prop :=
  LibRepA.fp_strmA pv a \/ (cp <= a < cp + IBC_SIZE_A) \/ (w <= a < w + WIN_A)
  \/ LibRepA.fp_blksA BM (LibRepA.inf_blksA ist) a.

Section ZiBackStmtA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).

  (** the post: back at ra, a0 = the model's rc, every callee-saved register kept; the heap picture and the stack kept;
      the frame rule; the z_stream's state / hooks / opaque, the window's bytes = ibr_win, the ctx = (ibr_ins, ibr_outs) *)
  Definition ib_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (L : alayout) (RNG : footprint)
      (ms : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate) (LB : list ablk3) (FK : list ablock)
      (BM : N -> option ablk3) (lo pv S w cp inp : Z) (pad : word) (ist : inflate_state) (m : mem)
      (res : @InfBack.ib_result ZArmsGen.ib_inst ZArmsGen.ib_outst) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
           (j1' j2' : list byte),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (InfBack.ibr_rc res)) a1 a2 a3 a4 a5 a6 a7
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ -2^31 <= InfBack.ibr_rc res < 2^31
      (* the heap, the machine, the stack *)
      /\ AHEAPa L RNG ms (map to_ablock LB ++ FK) m'
      /\ mem_inv psegs m' /\ RtCellsA.rt_cellsA m' /\ stk psegs m' lo (bv_unsigned sp)
      /\ stk_shz0 psegs m' (bv_unsigned sp) IB_STACK_A
      (* the frame rule *)
      /\ (forall a, 0 <= a < 2^64 ->
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock LB ++ FK)
              (bv_unsigned sp) a -> ~ zbXA BM pv cp w ist a ->
            m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None))
      (* the result *)
      /\ rw_cells psegs m' pv (zstrm_back_cellsA j1' S j2')
      /\ rw_cells psegs m' w [CB (Z.to_nat WIN_A) (to_bytes (arr_slice (InfBack.ibr_win res) 0 WIN_A))]
      /\ rw_cells psegs m' cp (ibctx_cellsA inp (InfBack.ibr_ins res) (InfBack.ibr_outs res) pad)
      /\ ibout_rngA (InfBack.ibr_outs res)
      /\ arr_len (InfBack.ibr_win res) = WIN_A /\ (forall j, 0 <= arr_get (InfBack.ibr_win res) j < 256).

  (** inflateBack(strm = pv, in = ib_in, in_desc = cp, out = ib_out, out_desc = cp) on a state [ist] from
      inflateBackInit_ (represented at S with window pointer w), as dsl_step's OP_INF_BACK calls it *)
  Definition inflateBack_stmtA : Prop :=
    forall (L : alayout) (RNG : footprint) (ms : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
           (LB : list ablk3) (FK : list ablock) (BM : N -> option ablk3) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv S w cp inp nin : Z) (j1 j2 : list byte) (pad : word) (ist : inflate_state) (win : arr)
           (in_null : bool) (bytes : list Z) (ic : ZArmsGen.ib_inst) (oc : ZArmsGen.ib_outst),
      (* the state, inside the caller's heap picture *)
      brep_infA m BM S w ist ->
      (forall b blk, In b (LibRepA.inf_blksA ist) -> BM b = Some blk -> In blk LB) ->
      AHEAPa L RNG ms (map to_ablock LB ++ FK) m ->
      (* `next`'s fake frame: use-after-return on, a free class-0 slot *)
      uar_on psegs m -> shbase_ok psegs m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free L (map to_ablock LB ++ FK) 0 ->
      (* the machine, the stack *)
      mem_inv psegs m -> RtCellsA.rt_cellsA m ->
      (forall x : word, AddrAU.seg0_lo <= bv_unsigned x < AddrAU.seg1_hi -> m x = None) ->   (* the rom, as IBMEM's bm_rod *)
      stk psegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> HIGHMEM_LO <= lo -> lo + IB_STACK_A <= bv_unsigned sp ->
      bv_unsigned sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L -> bv_unsigned sp mod 16 = 0 ->
      stk_shz0 psegs m (bv_unsigned sp) IB_STACK_A -> stk_shw psegs m (bv_unsigned sp) IB_STACK_A ->
      tp = wz RATP_A -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      (* the z_stream: next_in / avail_in as dsl.c set them, state = S, the hooks; zero shadow; in client memory *)
      rw_cells psegs m pv (zstrm_back_in_cellsA nin (zlength bytes) j1 S j2) -> 0 < pv -> pv mod 8 = 0 ->
      shz0 psegs m pv ZSTRM_SIZE_BA -> amem_rng pv ZSTRM_SIZE_BA -> AddrAU.img_hi <= pv ->
      (pv + ZSTRM_SIZE_BA <= lo \/ bv_unsigned sp <= pv) ->
      in_heap_listA (map to_ablock LB ++ FK) pv ZSTRM_SIZE_BA ->   (* dsl_step's fake frame: apart from `next`'s *)
      (* the input: next_in's bytes or in()'s, never both *)
      (in_null = true <-> nin = 0) -> (in_null = true -> bytes = []) -> (in_null = false -> fst ic = true) ->
      (in_null = false -> bytes_at psegs m nin (to_bytes bytes) /\ 0 < nin) ->
      (in_null = false -> 0 < zlength bytes ->
         shz psegs m nin (zlength bytes) /\ Callee6a.asan_win m nin (zlength bytes) /\ amem_rng nin (zlength bytes)
         /\ AddrAU.img_hi <= nin /\ in_heap_listA (map to_ablock LB ++ FK) nin (zlength bytes)) ->
      zlength bytes < 2^31 -> Forall (fun b => 0 <= b < 256) bytes ->
      ib_in_nA bytes ic < 2^31 -> zlength (snd ic) < 2^31 ->
      (* the window: the caller's WIN_A bytes at w, a client heap block, addressable *)
      rw_cells psegs m w [CB (Z.to_nat WIN_A) (to_bytes (arr_slice win 0 WIN_A))] -> 0 < w -> w mod 8 = 0 ->
      (exists b, In b LB /\ ab3_addr b <= w /\ w + WIN_A <= ab3_addr b + ab3_size b) ->
      shz psegs m w WIN_A -> Callee6a.asan_win m w WIN_A -> amem_rng w WIN_A -> AddrAU.img_hi <= w ->
      0 < is_wsize ist <= WIN_A ->
      arr_len win = WIN_A -> (forall j, 0 <= arr_get win j < 256) ->
      is_wnext ist = 0 -> is_sane ist = 1 ->
      (* the ctx: in() serves (snd ic) from inp once; zero shadow *)
      rw_cells psegs m cp (ibctx_cellsA inp ic oc pad) -> 0 < cp -> cp mod 8 = 0 ->
      shz0 psegs m cp IBC_SIZE_A -> amem_rng cp IBC_SIZE_A -> AddrAU.img_hi <= cp ->
      (cp + IBC_SIZE_A <= lo \/ bv_unsigned sp <= cp) -> in_heap_listA (map to_ablock LB ++ FK) cp IBC_SIZE_A ->
      ibctx_okA ic oc -> bytes_at psegs m inp (to_bytes (snd ic)) -> 0 < inp ->
      (0 < zlength (snd ic) ->
         shz psegs m inp (zlength (snd ic)) /\ Callee6a.asan_win m inp (zlength (snd ic)) /\ amem_rng inp (zlength (snd ic))
         /\ AddrAU.img_hi <= inp /\ in_heap_listA (map to_ablock LB ++ FK) inp (zlength (snd ic))) ->
      (bv_unsigned sp <= inp \/ inp + zlength (snd ic) <= lo) -> inp + zlength (snd ic) < 2^47 ->
      amem_rng inp (zlength (snd ic)) -> amem_rng nin (zlength bytes) ->   (* r2: client memory, even when empty *)
      (in_null = false -> (bv_unsigned sp <= nin \/ nin + zlength bytes <= lo) /\ nin + zlength bytes < 2^47) ->
      ZArmsGen.ibo_calls oc <= ZArmsGen.ibo_total oc ->
      (* what the call writes (z_stream, ctx, window, state) is pairwise apart, and apart from both inputs *)
      (pv + ZSTRM_SIZE_BA <= cp \/ cp + IBC_SIZE_A <= pv) -> (pv + ZSTRM_SIZE_BA <= w \/ w + WIN_A <= pv) ->
      (cp + IBC_SIZE_A <= w \/ w + WIN_A <= cp) ->
      (forall a, LibRepA.fp_blksA BM (LibRepA.inf_blksA ist) a ->
         ~ LibRepA.fp_strmA pv a /\ ~ (cp <= a < cp + IBC_SIZE_A) /\ ~ (w <= a < w + WIN_A)) ->
      (forall a, inp <= a < inp + zlength (snd ic) -> ~ zbXA BM pv cp w ist a) ->
      (in_null = false -> forall a, nin <= a < nin + zlength bytes -> ~ zbXA BM pv cp w ist a) ->
      (zlength (snd ic) = 0 -> ~ zbXA BM pv cp w ist inp) ->
      (in_null = false -> bytes = [] -> ~ zbXA BM pv cp w ist nin) ->
      (* infback.c's tables through their shadow (image globals: the caller's glob_shzA law gives them) *)
      shz0 psegs m IB_LENFIX_A 2048 -> shz0 psegs m IB_DISTFIX_A 128 -> shz psegs m IB_ORDER_A 38 ->
      (* r2: inftrees.c's four tables, which TABLE's inflate_table reads (J6A/ItRec6a.itb_mem) *)
      shz psegs m AddrAU.d_inflate_table__lbase 62 -> shz psegs m AddrAU.d_inflate_table__lext 62 ->
      shz0 psegs m AddrAU.d_inflate_table__dbase 64 -> shz0 psegs m AddrAU.d_inflate_table__dext 64 ->
      (* the footprint: the stack to the run's top and its shadow, the image and its shadow, the fake stack, every
         object the call reads or writes and its shadow *)
      rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo) ->
      rng RNG (shadow_of lo) (shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L) - shadow_of lo) ->
      rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
      rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.afake_rng L RNG ->
      (* r2: the fake region is client memory (J6A/ItRec6a.itb_cst's ic_fk), apart from every shadow byte *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ) ->
      (* r2.1: the state apart from the fake region (itb_cst's ic_Sf: TABLE's inflate_table takes a fake frame) *)
      (S + ISTATE_SIZE_A <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L
       \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ <= S) ->
      rng RNG pv ZSTRM_SIZE_BA -> rng RNG (shadow_of pv) (Z.of_nat (nshz pv ZSTRM_SIZE_BA)) ->
      rng RNG cp IBC_SIZE_A -> rng RNG (shadow_of cp) (Z.of_nat (nshz cp IBC_SIZE_A)) ->
      rng RNG S ISTATE_SIZE_A -> rng RNG (shadow_of S) (Z.of_nat (nshz S ISTATE_SIZE_A)) ->
      rng RNG w WIN_A -> rng RNG (shadow_of w) (Z.of_nat (nshz w WIN_A)) -> win_shA RNG w WIN_A ->
      (0 < zlength (snd ic) ->
         rng RNG inp (zlength (snd ic)) /\ rng RNG (shadow_of inp) (Z.of_nat (nshz inp (zlength (snd ic))))
         /\ win_shA RNG inp (zlength (snd ic))) ->
      (in_null = false -> 0 < zlength bytes ->
         rng RNG nin (zlength bytes) /\ rng RNG (shadow_of nin) (Z.of_nat (nshz nin (zlength bytes)))
         /\ win_shA RNG nin (zlength bytes)) ->
      (* r3: what TABLE's inflate_table keeps of the call (J6BA/IbA_TabBra's ib_liveA / ib_fkapart): the z_stream and
         the ctx are dsl_step's locals, so in a fake frame of FK (use-after-return is on); the window and the two
         input buffers lie apart from the fake region *)
      in_fake_listA FK pv ZSTRM_SIZE_BA -> in_fake_listA FK cp IBC_SIZE_A ->
      (w + WIN_A <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L
       \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ <= w) ->
      (0 < zlength (snd ic) ->
         inp + zlength (snd ic) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L
         \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ <= inp) ->
      (in_null = false -> 0 < zlength bytes ->
         nin + zlength bytes <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L
         \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ <= nin) ->
      evtF psegs RNG
        (ib_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG ms LB FK BM lo pv S w cp inp pad ist m
           (InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist win in_null bytes ic oc (ib_in_nA bytes ic)))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz A_IB_IN) (wz cp) (wz A_IB_OUT) (wz cp)
                 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz A_INFLATEBACK) fc None m (seg_rom psegs)).
End ZiBackStmtA.
