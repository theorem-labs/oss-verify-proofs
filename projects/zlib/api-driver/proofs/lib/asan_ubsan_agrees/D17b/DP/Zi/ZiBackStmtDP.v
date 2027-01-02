(* unit-d            (ARM24_P,          ): the P twin of                    (      's text as of its inflateBack
   window, env17         ), word for word except the build's names: AddrP for AddrU, ZiStmtDP / ZRepP / HookP / PSpPres /
   LibRepP / DPImg for their U twins, P_ / _P for U_ / _U. The statements of infback.c's three entry points on P --
   inflateBackInit_, inflateBack, inflateBackEnd -- for arm 24 (OP_INF_BACK). Every address comes from the per-build
   table AddrP.

         's U header, kept: how dsl.c drives them (dsl.c 1494-1525): the z_stream is on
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
(*                           (           ;               asked): l.42 From ...D17b.DslSpec Require ArmStmtP -> From ...D17b.DP.Tr2 Require ArmStmtP (prelro_cells0 of the Tr2/Sp statements); qualified DP.Tr2.ArmStmtP.x names unchanged; nothing else. SUPERSEDES          *)
(*                      names only (     /    ,                ): qualified uses ArmStmtP.x (and LibRepP.x where listed in                     ) written DP.Tr2.ArmStmtP.x / DP.Tr2.LibRepP.x, because the short names also match the DU Tr2 modules once a D17b.DU text is loaded (                ); Require lines and statements otherwise unchanged *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 InfBack.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the P build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ZRepP.   (* grant_at: a grant of the hook allocator *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require HookP ZiStmtDP.   (*      HookP ZiStmtDP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.   (* ib_in / ib_out / ib_inst / ib_outst: dsl.c's callbacks *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require ArmStmtP.   (*      ArmStmtP -> Tr2 *)   (* prelro_cells0 (      ); qualified, after LAST: LibRepP's closure has it *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** entry pcs on P, from the table *)
Definition P_INFLATEBACKINIT_ : Z := AddrP.f_inflateBackInit_.
Definition P_INFLATEBACK : Z := AddrP.f_inflateBack.
Definition P_INFLATEBACKEND : Z := AddrP.f_inflateBackEnd.
(** dsl.c's two inflateBack callbacks (static functions of dsl.c) *)
Definition P_IB_IN : Z := AddrP.f_ib_in.
Definition P_IB_OUT : Z := AddrP.f_ib_out.
(** the window buffer dsl.c hands inflateBackInit_: sc_win, SC_WIN = 32 KiB (any wsize = 1 << wb, wb <= 15, fits) *)
Definition WIN_P : Z := Z.of_N SC_WIN.
(** sizeof(struct inflate_state) (the table's DWARF layout agrees: AddrP.osz_inflate_state) *)
Definition ISTATE_SIZE : Z := SIZEOF_inflate_state.

(** the z_stream between the three calls: state = [S], the hooks, opaque = 0 (offsets 56 / 64 / 72 / 80 =
    AddrP.o_z_stream__state / zalloc / zfree / opaque); the other 80 bytes are whatever the calls and dsl.c left *)
Definition zstrm_back_cells (j1 : list byte) (S : Z) (j2 : list byte) : list cell :=
  [CB 56 j1; C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 ZiStmtDP.P_FA_ZALLOC_HOOK''); C8 (Z_to_bv 64 ZiStmtDP.P_FA_ZFREE_HOOK'');
   C8 (Z_to_bv 64 0); CB 24 j2].
(** the same with next_in = [nin] and avail_in = [ain] (offsets 0 / 8) as dsl.c sets them before inflateBack *)
Definition zstrm_back_in_cells (nin ain : Z) (j1 : list byte) (S : Z) (j2 : list byte) : list cell :=
  [C8 (Z_to_bv 64 nin); C4 (Z_to_bv 64 ain); CB 44 j1; C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 ZiStmtDP.P_FA_ZALLOC_HOOK'');
   C8 (Z_to_bv 64 ZiStmtDP.P_FA_ZFREE_HOOK''); C8 (Z_to_bv 64 0); CB 24 j2].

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
    with at most one window (WIN_P) a call; so the C's unsigned long / int / uint64_t cells hold the model's values *)
Definition ibout_rng (oc : ZArmsGen.ib_outst) : Prop :=
  0 <= ZArmsGen.ibo_total oc <= IB_OUT_MAX + WIN_P /\ 0 <= ZArmsGen.ibo_calls oc < 2^63
  /\ (ZArmsGen.ibo_stopped oc = 0 \/ ZArmsGen.ibo_stopped oc = 1) /\ 0 <= ZArmsGen.ibo_h oc < 2^64.

(** the number of input bytes the whole call can see: the prefed ones and, if not served yet, in()'s (the model's loop
    bound; dsl.c's two cases both give in_n) *)
Definition ib_in_n (bytes : list Z) (ic : ZArmsGen.ib_inst) : Z :=
  zlength bytes + (if fst ic then 0 else zlength (snd ic)).

Section ZiBackStmtDP.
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
      [ZdStmtDP.hook_XP]; the state lives in a FRESH grant (no client address) *)
  Definition zbiX (pv : Z) (a : Z) : Prop := ZiStmtDP.ziiX pv a.

  (** inflateBackInit_(strm = pv, windowBits = wb, window = w, "1.3.1", 112): the model is
      [zliftD raw_malloc raw_free req_fa G0 (fun hk => InfBack.inflateBackInit_m hk zstrm0 wb false) d] (window_null =
      false: w is not NULL). UNBALANCED: on Z_OK the state's grant stays (its block joins the table at the front, its
      heap block the library's list), the z_stream's state cell points at the grant's payload [S], and the state is
      represented there; otherwise nothing is granted net and the z_stream is back to fresh. *)
  Definition inflateBackInit_stmtP : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab pv w wb : Z) (errv : word),
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> aef_cells psegs PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZiStmtDP.ZI_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZiStmtDP.ZI_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
      (* the z_stream: fresh (dsl.c's memset + hooks), on the caller's stack (dsl_step's frame) *)
      rw_cells psegs m pv ZiStmtDP.fresh_zstream_cells' -> pv mod 8 = 0 -> 0 < pv -> pv + ZiStmtDP.ZSTRM_SIZE' <= 2^64 ->
      bv_unsigned sp <= pv -> pv + ZiStmtDP.ZSTRM_SIZE' <= ab ->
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
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZiStmtDP.ZI_TICKS
             /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
             (* the heap: the grant's block joins, in table order *)
             /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st
             /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
             /\ rpres (LB ++ LBL) (bv_unsigned sp) (zbiX pv) m m'
             /\ -2^31 <= rcv < 2^31
             /\ match os with
                | Some ist => rcv = Z_OK /\ Permutation (map fst nb) (inf_blks ist) /\ 0 < is_wsize ist <= WIN_P
                              /\ is_wnext ist = 0 /\ is_sane ist = 1   (* inflateBack's entry facts (      ) *)
                              /\ exists (S : Z) (j1 j2 : list byte),
                                   ZRepP.grant_at (bmap (nb ++ d_blocks d) (NL ++ LBL)) (is_self_blk ist) S ISTATE_SIZE
                                   /\ rw_cells psegs m' pv (zstrm_back_cells j1 S j2)
                                   /\ brep_inf m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) S w ist
                | None => rcv <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegs m' pv ZiStmtDP.fresh_zstream_cells'
                end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 wb) (Z_to_bv 64 w) (Z_to_bv 64 ZiStmtDP.P_ZLIB_VERSION_STR')
                 (Z_to_bv 64 ZiStmtDP.ZSTRM_SIZE') a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATEBACKINIT_) fc None m (seg_rom psegs)).

  (** what inflateBack may write among the caller-visible addresses: the z_stream (next_in / avail_in / msg, and
      next_out / avail_out on the inflate_fast path), the ctx (in()'s served, out()'s counters), the window, the state *)
  Definition zbX (L : N -> option block) (pv cp w : Z) (ist : inflate_state) (a : Z) : Prop :=
    fp_strm pv a \/ (cp <= a < cp + IBC_SIZE) \/ (w <= a < w + WIN_P) \/ fp_blks L (inf_blks ist) a.

  (** inflateBack(strm = pv, in = ib_in, in_desc = cp, out = ib_out, out_desc = cp) on a state [ist] from
      inflateBackInit_ (represented at S with window pointer w): the model is
      [InfBack.inflateBack_m ib_in ib_out ist win in_null bytes ic oc (ib_in_n bytes ic)], PURE. [in_null] is
      next_in == NULL; [bytes] the avail_in bytes at next_in; [win] the window's 32 KiB as the call finds them; ic / oc
      the one ctx at cp read as in() / out() descriptors. POST: a0 = the model's rc, the window's bytes = ibr_win, the
      ctx = (ibr_ins, ibr_outs) (in / in_n / pad untouched), the z_stream's state / hooks / opaque untouched, the heap
      picture intact, every other client address untouched. *)
  Definition inflateBack_stmtP : Prop :=
    forall (st : PState) (LB : list block) (L : N -> option block) (m : mem) (F : bvmap 5 word) (fc : bv 32) (errv : word)
           (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo ab pv S w cp inp nin : Z) (j1 j2 : list byte) (pad : word) (ist : inflate_state) (win : arr) (in_null : bool) (bytes : list Z)
           (ic : ZArmsGen.ib_inst) (oc : ZArmsGen.ib_outst),
      (* the state, inside the caller's heap picture *)
      brep_inf m L S w ist -> ZRepP.grant_at L (is_self_blk ist) S ISTATE_SIZE ->
      (forall b blk, In b (inf_blks ist) -> L b = Some blk -> In blk LB) ->
      RHEAP st LB m -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZiStmtDP.ZI_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      (* the z_stream: next_in / avail_in as dsl.c set them, state = S, the hooks *)
      0 < pv -> pv mod 8 = 0 -> pv + ZiStmtDP.ZSTRM_SIZE' <= 2^64 -> bv_unsigned sp <= pv -> pv + ZiStmtDP.ZSTRM_SIZE' <= ab ->
      rw_cells psegs m pv (zstrm_back_in_cells nin (zlength bytes) j1 S j2) ->
      (in_null = true <-> nin = 0) -> (in_null = true -> bytes = []) ->
      (in_null = false -> fst ic = true) ->   (* IN_ONE: in() and next_in never both hold input (      ) *)
      (in_null = false -> bytes_at psegs m nin (to_bytes bytes) /\ 0 < nin /\ nin + zlength bytes <= 2^64) ->
      zlength bytes < 2^32 -> Forall (fun b => 0 <= b < 256) bytes ->
      ib_in_n bytes ic < 2^31 -> zlength (snd ic) < 2^31 ->   (* the walk's signed have (      ,       ) *)
      (* the window: the caller's WIN_P bytes at w *)
      rw_cells psegs m w [CB (Z.to_nat WIN_P) (to_bytes (arr_slice win 0 WIN_P))] -> 0 < w -> w + WIN_P <= 2^64 ->
      (exists b, In b LB /\ blk_addr b <= w /\ w + WIN_P <= blk_addr b + blk_size b) ->
      0 < is_wsize ist <= WIN_P ->
      arr_len win = WIN_P -> (forall j, 0 <= arr_get win j < 256) ->   (* the caller's window model (      ,       ) *)
      is_wnext ist = 0 -> is_sane ist = 1 ->   (* inflateBackInit_m's, never written by inflateBack (      ) *)
      (* the ctx: in() serves (snd ic) from inp once *)
      rw_cells psegs m cp (ibctx_cells inp ic oc pad) -> 0 < cp -> cp mod 8 = 0 -> cp + IBC_SIZE <= 2^64 ->
      bv_unsigned sp <= cp -> cp + IBC_SIZE <= ab ->
      ibctx_ok ic oc -> bytes_at psegs m inp (to_bytes (snd ic)) -> 0 < inp -> inp + zlength (snd ic) <= 2^64 ->
      (bv_unsigned sp <= inp \/ inp + zlength (snd ic) <= lo) -> inp + zlength (snd ic) < 2^63 ->               
      (in_null = false -> (bv_unsigned sp <= nin \/ nin + zlength bytes <= lo) /\ nin + zlength bytes < 2^63) ->
      ZArmsGen.ibo_calls oc <= ZArmsGen.ibo_total oc ->   (* out()'s counters (       addendum 2) *)
      (* what the call writes (z_stream, ctx, window, state) is pairwise apart, and apart from both inputs *)
      (pv + ZiStmtDP.ZSTRM_SIZE' <= cp \/ cp + IBC_SIZE <= pv) -> (pv + ZiStmtDP.ZSTRM_SIZE' <= w \/ w + WIN_P <= pv) ->
      (cp + IBC_SIZE <= w \/ w + WIN_P <= cp) ->
      (forall a, fp_blks L (inf_blks ist) a -> ~ fp_strm pv a /\ ~ (cp <= a < cp + IBC_SIZE) /\ ~ (w <= a < w + WIN_P)) ->
      (forall a, inp <= a < inp + zlength (snd ic) -> ~ zbX L pv cp w ist a) ->
      (in_null = false -> forall a, nin <= a < nin + zlength bytes -> ~ zbX L pv cp w ist a) ->
      (zlength (snd ic) = 0 -> ~ zbX L pv cp w ist inp) ->   (* the empty buffers' pointers (       ,       ) *)
      (in_null = false -> bytes = [] -> ~ zbX L pv cp w ist nin) ->
      DP.Tr2.ArmStmtP.prelro_cells0 m ->   (* the relro gap rod6_clear needs (       ,       ;               P's twin of urelro_cells0) *)
      evt psegs
        (fun ms' => let res := InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist win in_null bytes ic oc (ib_in_n bytes ic) in
           exists (t0' t1' t2' a1 a2 a3 a4 a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem) (errv' : word) (j1' j2' : list byte),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (InfBack.ibr_rc res)) a1 a2 a3 a4 a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      F (ret_pc ra) fc' None m' (seg_rom psegs)
             /\ frm0 fc' /\ -2^31 <= InfBack.ibr_rc res < 2^31
             /\ RHEAP st LB m' /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
             /\ rpres LB (bv_unsigned sp) (zbX L pv cp w ist) m m'
             /\ rw_cells psegs m' pv (zstrm_back_cells j1' S j2')
             /\ rw_cells psegs m' w [CB (Z.to_nat WIN_P) (to_bytes (arr_slice (InfBack.ibr_win res) 0 WIN_P))]
             /\ rw_cells psegs m' cp (ibctx_cells inp (InfBack.ibr_ins res) (InfBack.ibr_outs res) pad)
             /\ ibout_rng (InfBack.ibr_outs res)
             /\ arr_len (InfBack.ibr_win res) = WIN_P /\ (forall j, 0 <= arr_get (InfBack.ibr_win res) j < 256))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 P_IB_IN) (Z_to_bv 64 cp) (Z_to_bv 64 P_IB_OUT) (Z_to_bv 64 cp)
                 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 P_INFLATEBACK) fc None m (seg_rom psegs)).

  (** inflateBackEnd(strm = pv) for a state whose block [is_self_blk is_reqwrap is_reqbits ist] is in the D-state's table with its payload at
      [S] (the z_stream's state cell): the model is [zliftD .. (fun hk => InfBack.inflateBackEnd_m hk ist z) d] = ONE zfree
      of that block. POST: a0 = Z_OK; the block leaves the table and the library's list; the z_stream's state cell is
      NULL (the struct stays writable cells); every other client address untouched. *)
  Definition inflateBackEnd_stmtP : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab pv S : Z) (errv : word) (j1 j2 : list byte) (ist : inflate_state) (z : zstrm) (blk : block),
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> aef_cells psegs PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZiStmtDP.ZI_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      (* the state's block: a library block of the table; S its payload (the z_stream's state cell) *)
      bmap (d_blocks d) LBL (is_self_blk ist) = Some blk -> S = blk_addr blk + HookP.HOOK_HDR ->
      (* the z_stream: state = S, the hooks; on the caller's stack (dsl_step's frame) *)
      rw_cells psegs m pv (zstrm_back_cells j1 S j2) -> pv mod 8 = 0 -> 0 < pv -> pv + ZiStmtDP.ZSTRM_SIZE' <= 2^64 ->
      bv_unsigned sp <= pv -> pv + ZiStmtDP.ZSTRM_SIZE' <= ab ->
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
             /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv] /\ rauxv_ok m' ab
             /\ rw_cells psegs m' pv (zstrm_back_cells j1 0 j2)
             /\ rpres (LB ++ lb_remove (blk_id blk) LBL) (bv_unsigned sp) (fp_strm pv) m m')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATEBACKEND) fc None m (seg_rom psegs)).

  (** the record arm 24 takes as ONE hypothesis *)
  Record zib_libDP : Prop := mkZibLibDP {
    zib_laws : brep_laws;
    zib_init : inflateBackInit_stmtP;
    zib_back : inflateBack_stmtP;
    zib_end : inflateBackEnd_stmtP
  }.
End ZiBackStmtDP.
