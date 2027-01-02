(*                              SITE zib_libDP_r2, UBSan (DU) twin (        R3,    ,    ,    ,    ; owner of the proof:       , its
          answer: keep the 11-15 UBSan names) of          's                              (md5         ): the statements of
   infback.c's three entry points for arm 24 (OP_INF_BACK) and the concrete inflateBack state representation, carried to r2
   UBSan. Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.zib_libDP_r2.
   11-15 sources: D17b/DU/Zi/ZiBackStmtDU.v (the whole text below the From lines, word for word; no replay lines in it) and
   D17b/DU/Zi/ZiBackRepU.v l.34-66 (bstate_cells, brep_layout, bstate_cells_size, brep_infU, inf_blks_back; that file holds
   stored replay lines and was NOT read: the definitions are written in the plain r2 twin's replay-free form with the UBSan
   names, the proofs [repeat split] / [reflexivity] / unfold, as there). The 11-15 UBSan arm took
   ZIB : ZiBackStmtDU.zib_libDU ZiBackRepU.brep_infU (D17b/DU/Sp/A24.v l.136): [zib_libDP_r2_stmt] is exactly that.
   r2 changes (nothing stronger): the From lines only: HookU / ZiStmtDU / ZRepU are       's r2 UBSan ports at
   D17b/DU/Tr2/Sp/ (HookU c9b49e2d, ZiStmtDU 82695fd5, ZRepU d6baf815); lbl_rel / bmap / fp_blks / fp_strm come from          's
   D17b/DU/Tr2/LibRepP (fae5162c); the relro premise ArmStmtU.urelro_cells0 is the r2 UBSan ArmStmtP.prelro_cells0 (same
   body: the relro page reads as the image); every address from the r2 UBSan AddrU (f7662c1c).
   r2 UBSan facts checked against the pin (                                      , rc 0): target_run passes the version string
   AddrU.d_lit_zlib_version (= AddrU.a_target_run_24, ".rodata 1.4"), the z_stream at SPF+264, the ib_ctx at SPF+1152 (sp = SPF
   at the calls), ra = target_run+0xbc0 / +0x27b0 / +0x27bc; ib_in / ib_out = AddrU.f_ib_in / f_ib_out.
   USE: [Hypothesis zib_libDP_r2 : zib_libDP_r2_stmt.] (in a Section with Context {rc : runConstT}); its fields are
   zib_laws / zib_init / zib_back / zib_end as in 11-15. *)
(* ADDRESS-TABLE FORM (Part D, unit C,                  ): DRAFT r1 of the statements of infback.c's three entry points
   on U -- inflateBackInit_, inflateBack, inflateBackEnd -- in ZiStmtDU's shape, for arm 24 (OP_INF_BACK). Fit check:
   pc-inflate (owner of Zi) and               Every address comes from the per-build table AddrU.

   How dsl.c drives them (dsl_step + 0x71c .. on the {02, 13, 14} UBSan build, dsl.c 1494-1525): the z_stream is on
   dsl_step's STACK (memset to 0, zalloc / zfree = dsl.c's hooks, opaque = 0: the cells of a fresh new_stream stream);
   inflateBackInit_(&st, wb, sc_win, "1.3.1", 112) with wb in 8..15; next_in / avail_in = (sc_in, in_n) (prefeed) or
   (NULL, 0); inflateBack(&st, ib_in, &c, ib_out, &c) with ONE ib_ctx c (also on the stack) as both descriptors;
   inflateBackEnd(&st). The stream never enters the handle table, so no statement here mentions librep.

   The three models (spec/zmodel/InfBack.v, gs ZArmsGen.op_inf_back):
   - inflateBackInit_: [zliftD raw_malloc raw_free req_fa G0 (fun hk => inflateBackInit_m hk zstrm0 wb false) d]
     (UNBALANCED like inflateInit2_: on Z_OK the state's grant stays);
   - inflateBack: [inflateBack_m ib_in ib_out st win in_null bytes ic oc in_n], PURE (no D-state change, no tick);
   - inflateBackEnd: [zliftD .. (fun hk => inflateBackEnd_m hk st z) d] (the state's block freed, no tick).

   The state's CONTENTS between inflateBackInit_ and inflateBack are an opaque representation [brep_inf] (as srep_inf is
   for inflate.c's streams); its concrete definition comes with the infback.c walks. The window is the caller's buffer
   (sc_win, 32 KiB): the statements give its bytes explicitly (the model's [win] in, [ibr_win] out). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 InfBack.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU.   (* grant_at: a grant of the hook allocator *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require HookU ZiStmtDU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.   (* ib_in / ib_out / ib_inst / ib_outst: dsl.c's callbacks *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require ArmStmtP.   (* urelro_cells0 (      ); qualified, after LAST: LibRepU's closure has it *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** entry pcs on U, from the table *)
Definition U_INFLATEBACKINIT_ : Z := AddrU.f_inflateBackInit_.
Definition U_INFLATEBACK : Z := AddrU.f_inflateBack.
Definition U_INFLATEBACKEND : Z := AddrU.f_inflateBackEnd.
(** dsl.c's two inflateBack callbacks (static functions of dsl.c) *)
Definition U_IB_IN : Z := AddrU.f_ib_in.
Definition U_IB_OUT : Z := AddrU.f_ib_out.
(** the window buffer dsl.c hands inflateBackInit_: sc_win, SC_WIN = 32 KiB (any wsize = 1 << wb, wb <= 15, fits) *)
Definition WIN_U : Z := Z.of_N SC_WIN.
(** sizeof(struct inflate_state) (the table's DWARF layout agrees: AddrU.osz_inflate_state) *)
Definition ISTATE_SIZE : Z := SIZEOF_inflate_state.

(** the z_stream between the three calls: state = [S], the hooks, opaque = 0 (offsets 56 / 64 / 72 / 80 =
    AddrU.o_z_stream__state / zalloc / zfree / opaque); the other 80 bytes are whatever the calls and dsl.c left *)
Definition zstrm_back_cells (j1 : list byte) (S : Z) (j2 : list byte) : list cell :=
  [CB 56 j1; C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 ZiStmtDU.U_FA_ZALLOC_HOOK''); C8 (Z_to_bv 64 ZiStmtDU.U_FA_ZFREE_HOOK'');
   C8 (Z_to_bv 64 0); CB 24 j2].
(** the same with next_in = [nin] and avail_in = [ain] (offsets 0 / 8) as dsl.c sets them before inflateBack *)
Definition zstrm_back_in_cells (nin ain : Z) (j1 : list byte) (S : Z) (j2 : list byte) : list cell :=
  [C8 (Z_to_bv 64 nin); C4 (Z_to_bv 64 ain); CB 44 j1; C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 ZiStmtDU.U_FA_ZALLOC_HOOK'');
   C8 (Z_to_bv 64 ZiStmtDU.U_FA_ZFREE_HOOK''); C8 (Z_to_bv 64 0); CB 24 j2].

(** dsl.c's ib_ctx (dsl.c 742-750; 48 bytes): in @0 (unsigned char * ), in_n @8 (unsigned), served @12 (int),
    total @16 (unsigned long), calls @24 (unsigned long), stopped @32 (int), 4 pad bytes @36, h @40 (uint64_t). The table
    has no layout for it (a typedef local to dsl.c; ask: pc-inflate's addrtab could add o_ib_ctx__<field>). The model's
    descriptors: [ib_inst] = (served, the bytes in() serves) and [ib_outst] = (calls, total, stopped, h). *)
Definition IBC_SIZE : Z := 48.
Definition ibctx_cells (inp : Z) (ic : ZArmsGen.ib_inst) (oc : ZArmsGen.ib_outst) (pad : word) : list cell :=
  [C8 (Z_to_bv 64 inp); C4 (Z_to_bv 64 (zlength (snd ic))); C4 (Z_to_bv 64 (if fst ic then 1 else 0));
   C8 (Z_to_bv 64 (ZArmsGen.ibo_total oc)); C8 (Z_to_bv 64 (ZArmsGen.ibo_calls oc)); C4 (Z_to_bv 64 (ZArmsGen.ibo_stopped oc));
   C4 pad; C8 (Z_to_bv 64 (ZArmsGen.ibo_h oc))].
(** the descriptor's range invariant: the counters as the C's unsigned long / int / uint64_t hold them *)
Definition ibctx_ok (ic : ZArmsGen.ib_inst) (oc : ZArmsGen.ib_outst) : Prop :=
  zlength (snd ic) < 2^32 /\ Forall (fun b => 0 <= b < 256) (snd ic)
  /\ 0 <= ZArmsGen.ibo_total oc <= IB_OUT_MAX /\ 0 <= ZArmsGen.ibo_calls oc < 2^62
  /\ (ZArmsGen.ibo_stopped oc = 0 \/ ZArmsGen.ibo_stopped oc = 1) /\ 0 <= ZArmsGen.ibo_h oc < 2^64.
(** the out descriptor after the call: out() is entered only while every earlier call answered 0 (total <= IB_OUT_MAX),
    with at most one window (WIN_U) a call; so the C's unsigned long / int / uint64_t cells hold the model's values *)
Definition ibout_rng (oc : ZArmsGen.ib_outst) : Prop :=
  0 <= ZArmsGen.ibo_total oc <= IB_OUT_MAX + WIN_U /\ 0 <= ZArmsGen.ibo_calls oc < 2^63
  /\ (ZArmsGen.ibo_stopped oc = 0 \/ ZArmsGen.ibo_stopped oc = 1) /\ 0 <= ZArmsGen.ibo_h oc < 2^64.

(** the number of input bytes the whole call can see: the prefed ones and, if not served yet, in()'s (the model's loop
    bound; dsl.c's two cases both give in_n) *)
Definition ib_in_n (bytes : list Z) (ic : ZArmsGen.ib_inst) : Z :=
  zlength bytes + (if fst ic then 0 else zlength (snd ic)).

Section ZiBackStmtDU.
  Context {rc : runConstT}.
  (** the inflate_state at [S] (inside the block the state's id names in [L]) as inflateBack reads it, with window pointer
      [w]; its footprint is the state's blocks ([brep_laws]) *)
  Variable brep_inf : mem -> (N -> option block) -> Z -> Z -> inflate_state -> Prop.

  (** its laws (the arm takes them with the statements): the footprint, the id map *)
  Definition brep_laws : Prop :=
    (forall m m' L S w ist, brep_inf m L S w ist ->
       (forall a, fp_blks L (inf_blks ist) a -> m' (wa a) = m (wa a)) -> brep_inf m' L S w ist)
    /\ (forall m L L' S w ist, brep_inf m L S w ist ->
       (forall b, In b (inf_blks ist) -> L' b = L b) -> brep_inf m L' S w ist).

  (** what inflateBackInit_ may write among the caller-visible addresses: the z_stream (msg, state) and the hook's
      [HookU.hook_X]; the state lives in a FRESH grant (no client address) *)
  Definition zbiX (pv : Z) (a : Z) : Prop := ZiStmtDU.ziiX pv a.

  (** inflateBackInit_(strm = pv, windowBits = wb, window = w, "1.3.1", 112): the model is
      [zliftD raw_malloc raw_free req_fa G0 (fun hk => InfBack.inflateBackInit_m hk zstrm0 wb false) d] (window_null =
      false: w is not NULL). UNBALANCED: on Z_OK the state's grant stays (its block joins the table at the front, its
      heap block the library's list), the z_stream's state cell points at the grant's payload [S], and the state is
      represented there; otherwise nothing is granted net and the z_stream is back to fresh. *)
  Definition inflateBackInit_stmtU : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab pv w wb : Z) (errv : word),
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZiStmtDU.ZI_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZiStmtDU.ZI_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
      (* the z_stream: fresh (dsl.c's memset + hooks), on the caller's stack (dsl_step's frame) *)
      rw_cells psegs m pv ZiStmtDU.fresh_zstream_cells' -> pv mod 8 = 0 -> 0 < pv -> pv + ZiStmtDU.ZSTRM_SIZE' <= 2^64 ->
      bv_unsigned sp <= pv -> pv + ZiStmtDU.ZSTRM_SIZE' <= ab ->
      (* the window pointer (only stored) and windowBits: dsl.c passes 8 + (dsl_u8 & 7) *)
      0 < w < 2^64 -> 8 <= wb <= 15 ->
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => InfBack.inflateBackInit_m hk zstrm0 wb false) d) st
        (fun r st' ms' => let '(res, d') := r in let '(os, z1, rcv) := res in
           exists (t0' t1' t2' a1 a2 a3 a4 a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word)
                  (nb : list (N * (bptr * Z))) (NL : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegs)
             /\ frm0 fc'
             (* the D-state: the replay's grant prepended, the counter advanced, nothing else *)
             /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZiStmtDU.ZI_TICKS
             /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
             (* the heap: the grant's block joins, in table order *)
             /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st
             /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
             /\ rpres (LB ++ LBL) (bv_unsigned sp) (zbiX pv) m m'
             /\ -2^31 <= rcv < 2^31
             /\ match os with
                | Some ist => rcv = Z_OK /\ Permutation (map fst nb) (inf_blks ist) /\ 0 < is_wsize ist <= WIN_U
                              /\ is_wnext ist = 0 /\ is_sane ist = 1   (* inflateBack's entry facts (      ) *)
                              /\ exists (S : Z) (j1 j2 : list byte),
                                   ZRepU.grant_at (bmap (nb ++ d_blocks d) (NL ++ LBL)) (is_self_blk ist) S ISTATE_SIZE
                                   /\ rw_cells psegs m' pv (zstrm_back_cells j1 S j2)
                                   /\ brep_inf m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) S w ist
                | None => rcv <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegs m' pv ZiStmtDU.fresh_zstream_cells'
                end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 wb) (Z_to_bv 64 w) (Z_to_bv 64 ZiStmtDU.U_ZLIB_VERSION_STR')
                 (Z_to_bv 64 ZiStmtDU.ZSTRM_SIZE') a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 U_INFLATEBACKINIT_) fc None m (seg_rom psegs)).

  (** what inflateBack may write among the caller-visible addresses: the z_stream (next_in / avail_in / msg, and
      next_out / avail_out on the inflate_fast path), the ctx (in()'s served, out()'s counters), the window, the state *)
  Definition zbX (L : N -> option block) (pv cp w : Z) (ist : inflate_state) (a : Z) : Prop :=
    fp_strm pv a \/ (cp <= a < cp + IBC_SIZE) \/ (w <= a < w + WIN_U) \/ fp_blks L (inf_blks ist) a.

  (** inflateBack(strm = pv, in = ib_in, in_desc = cp, out = ib_out, out_desc = cp) on a state [ist] from
      inflateBackInit_ (represented at S with window pointer w): the model is
      [InfBack.inflateBack_m ib_in ib_out ist win in_null bytes ic oc (ib_in_n bytes ic)], PURE. [in_null] is
      next_in == NULL; [bytes] the avail_in bytes at next_in; [win] the window's 32 KiB as the call finds them; ic / oc
      the one ctx at cp read as in() / out() descriptors. POST: a0 = the model's rc, the window's bytes = ibr_win, the
      ctx = (ibr_ins, ibr_outs) (in / in_n / pad untouched), the z_stream's state / hooks / opaque untouched, the heap
      picture intact, every other client address untouched. *)
  Definition inflateBack_stmtU : Prop :=
    forall (st : PState) (LB : list block) (L : N -> option block) (m : mem) (F : bvmap 5 word) (fc : bv 32) (errv : word)
           (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo ab pv S w cp inp nin : Z) (j1 j2 : list byte) (pad : word) (ist : inflate_state) (win : arr) (in_null : bool) (bytes : list Z)
           (ic : ZArmsGen.ib_inst) (oc : ZArmsGen.ib_outst),
      (* the state, inside the caller's heap picture *)
      brep_inf m L S w ist -> ZRepU.grant_at L (is_self_blk ist) S ISTATE_SIZE ->
      (forall b blk, In b (inf_blks ist) -> L b = Some blk -> In blk LB) ->
      RHEAP st LB m -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZiStmtDU.ZI_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      (* the z_stream: next_in / avail_in as dsl.c set them, state = S, the hooks *)
      0 < pv -> pv mod 8 = 0 -> pv + ZiStmtDU.ZSTRM_SIZE' <= 2^64 -> bv_unsigned sp <= pv -> pv + ZiStmtDU.ZSTRM_SIZE' <= ab ->
      rw_cells psegs m pv (zstrm_back_in_cells nin (zlength bytes) j1 S j2) ->
      (in_null = true <-> nin = 0) -> (in_null = true -> bytes = []) ->
      (in_null = false -> fst ic = true) ->   (* IN_ONE: in() and next_in never both hold input (      ) *)
      (in_null = false -> bytes_at psegs m nin (to_bytes bytes) /\ 0 < nin /\ nin + zlength bytes <= 2^64) ->
      zlength bytes < 2^32 -> Forall (fun b => 0 <= b < 256) bytes ->
      ib_in_n bytes ic < 2^31 -> zlength (snd ic) < 2^31 ->   (* the walk's signed have (      ,       ) *)
      (* the window: the caller's WIN_U bytes at w *)
      rw_cells psegs m w [CB (Z.to_nat WIN_U) (to_bytes (arr_slice win 0 WIN_U))] -> 0 < w -> w + WIN_U <= 2^64 ->
      (exists b, In b LB /\ blk_addr b <= w /\ w + WIN_U <= blk_addr b + blk_size b) ->
      0 < is_wsize ist <= WIN_U ->
      arr_len win = WIN_U -> (forall j, 0 <= arr_get win j < 256) ->   (* the caller's window model (      ,       ) *)
      is_wnext ist = 0 -> is_sane ist = 1 ->   (* inflateBackInit_m's, never written by inflateBack (      ) *)
      (* the ctx: in() serves (snd ic) from inp once *)
      rw_cells psegs m cp (ibctx_cells inp ic oc pad) -> 0 < cp -> cp mod 8 = 0 -> cp + IBC_SIZE <= 2^64 ->
      bv_unsigned sp <= cp -> cp + IBC_SIZE <= ab ->
      ibctx_ok ic oc -> bytes_at psegs m inp (to_bytes (snd ic)) -> 0 < inp -> inp + zlength (snd ic) <= 2^64 ->
      (bv_unsigned sp <= inp \/ inp + zlength (snd ic) <= lo) -> inp + zlength (snd ic) < 2^63 ->               
      (in_null = false -> (bv_unsigned sp <= nin \/ nin + zlength bytes <= lo) /\ nin + zlength bytes < 2^63) ->
      ZArmsGen.ibo_calls oc <= ZArmsGen.ibo_total oc ->   (* out()'s counters (       addendum 2) *)
      (* what the call writes (z_stream, ctx, window, state) is pairwise apart, and apart from both inputs *)
      (pv + ZiStmtDU.ZSTRM_SIZE' <= cp \/ cp + IBC_SIZE <= pv) -> (pv + ZiStmtDU.ZSTRM_SIZE' <= w \/ w + WIN_U <= pv) ->
      (cp + IBC_SIZE <= w \/ w + WIN_U <= cp) ->
      (forall a, fp_blks L (inf_blks ist) a -> ~ fp_strm pv a /\ ~ (cp <= a < cp + IBC_SIZE) /\ ~ (w <= a < w + WIN_U)) ->
      (forall a, inp <= a < inp + zlength (snd ic) -> ~ zbX L pv cp w ist a) ->
      (in_null = false -> forall a, nin <= a < nin + zlength bytes -> ~ zbX L pv cp w ist a) ->
      (zlength (snd ic) = 0 -> ~ zbX L pv cp w ist inp) ->   (* the empty buffers' pointers (       ,       ) *)
      (in_null = false -> bytes = [] -> ~ zbX L pv cp w ist nin) ->
      ArmStmtP.prelro_cells0 m ->   (* the relro gap rod6_clear needs (       ,       ) *)
      evt psegs
        (fun ms' => let res := InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist win in_null bytes ic oc (ib_in_n bytes ic) in
           exists (t0' t1' t2' a1 a2 a3 a4 a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem) (errv' : word) (j1' j2' : list byte),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (InfBack.ibr_rc res)) a1 a2 a3 a4 a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      F (ret_pc ra) fc' None m' (seg_rom psegs)
             /\ frm0 fc' /\ -2^31 <= InfBack.ibr_rc res < 2^31
             /\ RHEAP st LB m' /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
             /\ rpres LB (bv_unsigned sp) (zbX L pv cp w ist) m m'
             /\ rw_cells psegs m' pv (zstrm_back_cells j1' S j2')
             /\ rw_cells psegs m' w [CB (Z.to_nat WIN_U) (to_bytes (arr_slice (InfBack.ibr_win res) 0 WIN_U))]
             /\ rw_cells psegs m' cp (ibctx_cells inp (InfBack.ibr_ins res) (InfBack.ibr_outs res) pad)
             /\ ibout_rng (InfBack.ibr_outs res)
             /\ arr_len (InfBack.ibr_win res) = WIN_U /\ (forall j, 0 <= arr_get (InfBack.ibr_win res) j < 256))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 U_IB_IN) (Z_to_bv 64 cp) (Z_to_bv 64 U_IB_OUT) (Z_to_bv 64 cp)
                 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 U_INFLATEBACK) fc None m (seg_rom psegs)).

  (** inflateBackEnd(strm = pv) for a state whose block [is_self_blk is_reqwrap is_reqbits ist] is in the D-state's table with its payload at
      [S] (the z_stream's state cell): the model is [zliftD .. (fun hk => InfBack.inflateBackEnd_m hk ist z) d] = ONE zfree
      of that block. POST: a0 = Z_OK; the block leaves the table and the library's list; the z_stream's state cell is
      NULL (the struct stays writable cells); every other client address untouched. *)
  Definition inflateBackEnd_stmtU : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab pv S : Z) (errv : word) (j1 j2 : list byte) (ist : inflate_state) (z : zstrm) (blk : block),
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZiStmtDU.ZI_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      (* the state's block: a library block of the table; S its payload (the z_stream's state cell) *)
      bmap (d_blocks d) LBL (is_self_blk ist) = Some blk -> S = blk_addr blk + HookU.HOOK_HDR ->
      (* the z_stream: state = S, the hooks; on the caller's stack (dsl_step's frame) *)
      rw_cells psegs m pv (zstrm_back_cells j1 S j2) -> pv mod 8 = 0 -> 0 < pv -> pv + ZiStmtDU.ZSTRM_SIZE' <= 2^64 ->
      bv_unsigned sp <= pv -> pv + ZiStmtDU.ZSTRM_SIZE' <= ab ->
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => InfBack.inflateBackEnd_m hk ist z) d) st
        (fun r st' ms' => let '(res, d') := r in let '(z', rcv) := res in
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR (ret_pc ra) fc' None m' (seg_rom psegs)
             /\ frm0 fc' /\ rcv = Z_OK
             /\ d' = sd_blocks d (blk_remove (is_self_blk ist) (d_blocks d))
             (* the freed block leaves the library's list, which keeps its order otherwise *)
             /\ lbl_rel (blk_remove (is_self_blk ist) (d_blocks d)) (lb_remove (blk_id blk) LBL)
             /\ RHEAP st' (LB ++ lb_remove (blk_id blk) LBL) m' /\ ps_so st' = ps_so st
             /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv] /\ rauxv_ok m' ab
             /\ rw_cells psegs m' pv (zstrm_back_cells j1 0 j2)
             /\ rpres (LB ++ lb_remove (blk_id blk) LBL) (bv_unsigned sp) (fp_strm pv) m m')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 U_INFLATEBACKEND) fc None m (seg_rom psegs)).

  (** the record arm 24 takes as ONE hypothesis *)
  Record zib_libDU : Prop := mkZibLibDU {
    zib_laws : brep_laws;
    zib_init : inflateBackInit_stmtU;
    zib_back : inflateBack_stmtU;
    zib_end : inflateBackEnd_stmtU
  }.
End ZiBackStmtDU.

(* ===================================================================== *)
(** ** ZiBackRepU (11-15 l.34-66, replay-free form): the concrete inflateBack state *)
(* ===================================================================== *)
(** the zlib 1.4 layout of the 7176 bytes at S: dmax @0x20, wbits @0x44, wsize @0x48, whave @0x4c, wnext @0x50, 4 bytes of
    padding @0x54, window @0x58, sane @0x1bf8 *)
Definition bstate_cells (j0 j1 jp j3 j3' j4 : list byte) (w : Z) (ist : inflate_state) : list cell :=
  [CB 32 j0; C4 (Z_to_bv 64 (is_dmax ist)); CB 32 j1; C4 (Z_to_bv 64 (is_wbits ist)); C4 (Z_to_bv 64 (is_wsize ist));
   C4 (Z_to_bv 64 (is_whave ist)); C4 (Z_to_bv 64 (is_wnext ist)); CB 4 jp; C8 (Z_to_bv 64 w); CB 4000 j3; CB 3064 j3';
   C4 (Z_to_bv 64 (is_sane ist)); CB 12 j4].
Lemma brep_layout :
  32 = AddrU.o_inflate_state__dmax /\ 32 + 4 + 32 = AddrU.o_inflate_state__wbits /\ 72 = AddrU.o_inflate_state__wsize
  /\ 76 = AddrU.o_inflate_state__whave /\ 80 = AddrU.o_inflate_state__wnext /\ 84 + 4 = AddrU.o_inflate_state__window
  /\ 96 + 4000 + 3064 = AddrU.o_inflate_state__sane /\ 7160 + 4 + 12 = AddrU.osz_inflate_state
  /\ AddrU.osz_inflate_state = ISTATE_SIZE.
Proof. repeat split. Qed.
Lemma bstate_cells_size : forall j0 j1 jp j3 j3' j4 w ist, Z.of_nat (cells_size (bstate_cells j0 j1 jp j3 j3' j4 w ist)) = 7176.
Proof. reflexivity. Qed.

Section Rep.
  Context {rc : runConstT}.
  Definition brep_infU (m : mem) (L : N -> option block) (S w : Z) (ist : inflate_state) : Prop :=
    ZRepU.grant_at L (is_self_blk ist) S ISTATE_SIZE /\ is_window_blk ist = None
    /\ exists j0 j1 jp j3 j3' j4, rw_cells psegs m S (bstate_cells j0 j1 jp j3 j3' j4 w ist)
    /\ arr_len (is_lens ist) = 320 /\ arr_len (is_work ist) = 288 /\ arr_len (is_codes ist) = 1444.
  Lemma inf_blks_back : forall ist, is_window_blk ist = None -> inf_blks ist = [is_self_blk ist].
  Proof. intros ist H. unfold inf_blks. rewrite H. reflexivity. Qed.
End Rep.

(** THE SITE STATEMENT: the 11-15 UBSan arm's ZIB, carried to r2 *)
Definition zib_libDP_r2_stmt {rc : runConstT} : Prop := zib_libDU brep_infU.
