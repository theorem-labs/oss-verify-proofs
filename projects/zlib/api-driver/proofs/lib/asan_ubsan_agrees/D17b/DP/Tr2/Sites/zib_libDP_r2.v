(*                              SITE zib_libDP_r2 (        R3,    ,    ; owner of the proof:       , its        answer), the
   statements of infback.c's three entry points for arm 24 (OP_INF_BACK) and the concrete inflateBack state representation,
   carried to r2. Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.zib_libDP_r2.
   11-15 sources (w2 texts, already at the zlib 1.4 layout): D17b/DP/Zi/ZiBackStmtDP.v l.51-275 (P_INFLATEBACK*, P_IB_IN/OUT,
   WIN_P, ISTATE_SIZE, zstrm_back_cells, zstrm_back_in_cells, IBC_SIZE, ibctx_cells, ibctx_ok, ibout_rng, ib_in_n, brep_laws,
   zbiX, inflateBackInit_stmtP, zbX, inflateBack_stmtP, inflateBackEnd_stmtP, zib_libDP) and D17b/DP/Zi/ZiBackRepP.v l.29-62
   (bstate_cells, brep_layout, bstate_cells_size, brep_infP, inf_blks_back). Same names; the 11-15 arm took
   ZIB : ZiBackStmtDP.zib_libDP ZiBackRepP.brep_infP (P_ibackO.v l.144): here [zib_libDP_r2_stmt] is exactly that.
   r2 changes (nothing stronger): the imports only. ZiStmtDP / ZdStmtDP / HookP are       's r2 ports at D17b/DP/Tr2/Sp/
   (same module and lemma names,    ); ZRepP stays D17b/DP/ZRepP (no 11-15 vocabulary); lbl_rel / bmap / fp_blks / fp_strm
   come from D17b/DP/Tr2/LibRepP (70232a51); prelro_cells0 from D17b/DP/Tr2/ArmStmtP; every address from w2's r2 AddrP.
   r2 facts checked against the plain pin (                                      , rc 0): target_run passes the version
   string AddrP.d_lit_zlib_version (".rodata 1.4"), the z_stream at SPF+280 and the ib_ctx at SPF+1168 (sp = SPF at the
   calls), ra = target_run+0x1714 / +0x2bcc / +0x2bd8; ib_in / ib_out are AddrP.f_ib_in / f_ib_out; the inflate_state layout
   of w2's AddrP (osz_inflate_state 7176, dmax 0x20, wbits 0x44, wsize 0x48, whave 0x4c, wnext 0x50, window 0x58,
   sane 0x1bf8) is the 1.4 layout of bstate_cells (brep_layout checks it).
   USE: [Hypothesis zib_libDP_r2 : zib_libDP_r2_stmt.] (in a Section with Context {rc : runConstT}); its fields are
   zib_laws / zib_init / zib_back / zib_end as in 11-15. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require HookP ZiStmtDP ZdStmtDP.   (*       's r2 ports *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.   (* ib_in / ib_out / ib_inst / ib_outst: dsl.c's callbacks *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ZHooksD DslMonad DslPrimD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require ArmStmtP.   (* LAST; qualified: ArmStmtP.prelro_cells0 *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** ZiBackStmtDP (11-15 l.51-275)                                      *)
(* ===================================================================== *)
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

(** dsl.c's ib_ctx (48 bytes): in @0, in_n @8, served @12, total @16, calls @24, stopped @32, 4 pad bytes @36, h @40 *)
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
(** the out descriptor after the call *)
Definition ibout_rng (oc : ZArmsGen.ib_outst) : Prop :=
  0 <= ZArmsGen.ibo_total oc <= IB_OUT_MAX + WIN_P /\ 0 <= ZArmsGen.ibo_calls oc < 2^63
  /\ (ZArmsGen.ibo_stopped oc = 0 \/ ZArmsGen.ibo_stopped oc = 1) /\ 0 <= ZArmsGen.ibo_h oc < 2^64.

(** the number of input bytes the whole call can see *)
Definition ib_in_n (bytes : list Z) (ic : ZArmsGen.ib_inst) : Z :=
  zlength bytes + (if fst ic then 0 else zlength (snd ic)).

Section ZiBackStmtDP.
  Context {rc : runConstT}.
  (** the inflate_state at [S] as inflateBack reads it, with window pointer [w] *)
  Variable brep_inf : mem -> (N -> option block) -> Z -> Z -> inflate_state -> Prop.

  (** its laws: the footprint, the id map *)
  Definition brep_laws : Prop :=
    (forall m m' L S w ist, brep_inf m L S w ist ->
       (forall a, fp_blks L (inf_blks ist) a -> m' (wa a) = m (wa a)) -> brep_inf m' L S w ist)
    /\ (forall m L L' S w ist, brep_inf m L S w ist ->
       (forall b, In b (inf_blks ist) -> L' b = L b) -> brep_inf m L' S w ist).

  (** what inflateBackInit_ may write among the caller-visible addresses: the z_stream and the hook's [ZdStmtDP.hook_XP] *)
  Definition zbiX (pv : Z) (a : Z) : Prop := ZiStmtDP.ziiX pv a.

  (** inflateBackInit_(strm = pv, windowBits = wb, window = w, version, 112) *)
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
      rw_cells psegs m pv ZiStmtDP.fresh_zstream_cells' -> pv mod 8 = 0 -> 0 < pv -> pv + ZiStmtDP.ZSTRM_SIZE' <= 2^64 ->
      bv_unsigned sp <= pv -> pv + ZiStmtDP.ZSTRM_SIZE' <= ab ->
      0 < w < 2^64 -> 8 <= wb <= 15 ->
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => InfBack.inflateBackInit_m hk zstrm0 wb false) d) st
        (fun r st' ms' => let '(res, d') := r in let '(os, z1, rcv) := res in
           exists (t0' t1' t2' a1 a2 a3 a4 a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word)
                  (nb : list (N * (bptr * Z))) (NL : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegs)
             /\ frm0 fc'
             /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZiStmtDP.ZI_TICKS
             /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
             /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st
             /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
             /\ rpres (LB ++ LBL) (bv_unsigned sp) (zbiX pv) m m'
             /\ -2^31 <= rcv < 2^31
             /\ match os with
                | Some ist => rcv = Z_OK /\ Permutation (map fst nb) (inf_blks ist) /\ 0 < is_wsize ist <= WIN_P
                              /\ is_wnext ist = 0 /\ is_sane ist = 1
                              /\ exists (S : Z) (j1 j2 : list byte),
                                   ZRepP.grant_at (bmap (nb ++ d_blocks d) (NL ++ LBL)) (is_self_blk ist) S ISTATE_SIZE
                                   /\ rw_cells psegs m' pv (zstrm_back_cells j1 S j2)
                                   /\ brep_inf m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) S w ist
                | None => rcv <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegs m' pv ZiStmtDP.fresh_zstream_cells'
                end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 wb) (Z_to_bv 64 w) (Z_to_bv 64 ZiStmtDP.P_ZLIB_VERSION_STR')
                 (Z_to_bv 64 ZiStmtDP.ZSTRM_SIZE') a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATEBACKINIT_) fc None m (seg_rom psegs)).

  (** what inflateBack may write among the caller-visible addresses *)
  Definition zbX (L : N -> option block) (pv cp w : Z) (ist : inflate_state) (a : Z) : Prop :=
    fp_strm pv a \/ (cp <= a < cp + IBC_SIZE) \/ (w <= a < w + WIN_P) \/ fp_blks L (inf_blks ist) a.

  (** inflateBack(strm = pv, in = ib_in, in_desc = cp, out = ib_out, out_desc = cp) *)
  Definition inflateBack_stmtP : Prop :=
    forall (st : PState) (LB : list block) (L : N -> option block) (m : mem) (F : bvmap 5 word) (fc : bv 32) (errv : word)
           (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo ab pv S w cp inp nin : Z) (j1 j2 : list byte) (pad : word) (ist : inflate_state) (win : arr) (in_null : bool) (bytes : list Z)
           (ic : ZArmsGen.ib_inst) (oc : ZArmsGen.ib_outst),
      brep_inf m L S w ist -> ZRepP.grant_at L (is_self_blk ist) S ISTATE_SIZE ->
      (forall b blk, In b (inf_blks ist) -> L b = Some blk -> In blk LB) ->
      RHEAP st LB m -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZiStmtDP.ZI_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 < pv -> pv mod 8 = 0 -> pv + ZiStmtDP.ZSTRM_SIZE' <= 2^64 -> bv_unsigned sp <= pv -> pv + ZiStmtDP.ZSTRM_SIZE' <= ab ->
      rw_cells psegs m pv (zstrm_back_in_cells nin (zlength bytes) j1 S j2) ->
      (in_null = true <-> nin = 0) -> (in_null = true -> bytes = []) ->
      (in_null = false -> fst ic = true) ->
      (in_null = false -> bytes_at psegs m nin (to_bytes bytes) /\ 0 < nin /\ nin + zlength bytes <= 2^64) ->
      zlength bytes < 2^32 -> Forall (fun b => 0 <= b < 256) bytes ->
      ib_in_n bytes ic < 2^31 -> zlength (snd ic) < 2^31 ->
      rw_cells psegs m w [CB (Z.to_nat WIN_P) (to_bytes (arr_slice win 0 WIN_P))] -> 0 < w -> w + WIN_P <= 2^64 ->
      (exists b, In b LB /\ blk_addr b <= w /\ w + WIN_P <= blk_addr b + blk_size b) ->
      0 < is_wsize ist <= WIN_P ->
      arr_len win = WIN_P -> (forall j, 0 <= arr_get win j < 256) ->
      is_wnext ist = 0 -> is_sane ist = 1 ->
      rw_cells psegs m cp (ibctx_cells inp ic oc pad) -> 0 < cp -> cp mod 8 = 0 -> cp + IBC_SIZE <= 2^64 ->
      bv_unsigned sp <= cp -> cp + IBC_SIZE <= ab ->
      ibctx_ok ic oc -> bytes_at psegs m inp (to_bytes (snd ic)) -> 0 < inp -> inp + zlength (snd ic) <= 2^64 ->
      (bv_unsigned sp <= inp \/ inp + zlength (snd ic) <= lo) -> inp + zlength (snd ic) < 2^63 ->
      (in_null = false -> (bv_unsigned sp <= nin \/ nin + zlength bytes <= lo) /\ nin + zlength bytes < 2^63) ->
      ZArmsGen.ibo_calls oc <= ZArmsGen.ibo_total oc ->
      (pv + ZiStmtDP.ZSTRM_SIZE' <= cp \/ cp + IBC_SIZE <= pv) -> (pv + ZiStmtDP.ZSTRM_SIZE' <= w \/ w + WIN_P <= pv) ->
      (cp + IBC_SIZE <= w \/ w + WIN_P <= cp) ->
      (forall a, fp_blks L (inf_blks ist) a -> ~ fp_strm pv a /\ ~ (cp <= a < cp + IBC_SIZE) /\ ~ (w <= a < w + WIN_P)) ->
      (forall a, inp <= a < inp + zlength (snd ic) -> ~ zbX L pv cp w ist a) ->
      (in_null = false -> forall a, nin <= a < nin + zlength bytes -> ~ zbX L pv cp w ist a) ->
      (zlength (snd ic) = 0 -> ~ zbX L pv cp w ist inp) ->
      (in_null = false -> bytes = [] -> ~ zbX L pv cp w ist nin) ->
      ArmStmtP.prelro_cells0 m ->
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

  (** inflateBackEnd(strm = pv) *)
  Definition inflateBackEnd_stmtP : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab pv S : Z) (errv : word) (j1 j2 : list byte) (ist : inflate_state) (z : zstrm) (blk : block),
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> aef_cells psegs PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZiStmtDP.ZI_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      bmap (d_blocks d) LBL (is_self_blk ist) = Some blk -> S = blk_addr blk + HookP.HOOK_HDR ->
      rw_cells psegs m pv (zstrm_back_cells j1 S j2) -> pv mod 8 = 0 -> 0 < pv -> pv + ZiStmtDP.ZSTRM_SIZE' <= 2^64 ->
      bv_unsigned sp <= pv -> pv + ZiStmtDP.ZSTRM_SIZE' <= ab ->
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => InfBack.inflateBackEnd_m hk ist z) d) st
        (fun r st' ms' => let '(res, d') := r in let '(z', rcv) := res in
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR (ret_pc ra) fc' None m' (seg_rom psegs)
             /\ frm0 fc' /\ rcv = Z_OK
             /\ d' = sd_blocks d (blk_remove (is_self_blk ist) (d_blocks d))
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

(* ===================================================================== *)
(** ** ZiBackRepP (11-15 l.29-56): the concrete inflateBack state         *)
(* ===================================================================== *)
(** the zlib 1.4 layout of the 7176 bytes at S: dmax @0x20, wbits @0x44, wsize @0x48, whave @0x4c, wnext @0x50, 4 bytes of
    padding @0x54, window @0x58, sane @0x1bf8 *)
Definition bstate_cells (j0 j1 jp j3 j3' j4 : list byte) (w : Z) (ist : inflate_state) : list cell :=
  [CB 32 j0; C4 (Z_to_bv 64 (is_dmax ist)); CB 32 j1; C4 (Z_to_bv 64 (is_wbits ist)); C4 (Z_to_bv 64 (is_wsize ist));
   C4 (Z_to_bv 64 (is_whave ist)); C4 (Z_to_bv 64 (is_wnext ist)); CB 4 jp; C8 (Z_to_bv 64 w); CB 4000 j3; CB 3064 j3';
   C4 (Z_to_bv 64 (is_sane ist)); CB 12 j4].
Lemma brep_layout :
  32 = AddrP.o_inflate_state__dmax /\ 32 + 4 + 32 = AddrP.o_inflate_state__wbits /\ 72 = AddrP.o_inflate_state__wsize
  /\ 76 = AddrP.o_inflate_state__whave /\ 80 = AddrP.o_inflate_state__wnext /\ 84 + 4 = AddrP.o_inflate_state__window
  /\ 96 + 4000 + 3064 = AddrP.o_inflate_state__sane /\ 7160 + 4 + 12 = AddrP.osz_inflate_state
  /\ AddrP.osz_inflate_state = ISTATE_SIZE.
Proof. repeat split. Qed.
Lemma bstate_cells_size : forall j0 j1 jp j3 j3' j4 w ist, Z.of_nat (cells_size (bstate_cells j0 j1 jp j3 j3' j4 w ist)) = 7176.
Proof. reflexivity. Qed.

Section Rep.
  Context {rc : runConstT}.
  Definition brep_infP (m : mem) (L : N -> option block) (S w : Z) (ist : inflate_state) : Prop :=
    ZRepP.grant_at L (is_self_blk ist) S ISTATE_SIZE /\ is_window_blk ist = None
    /\ exists j0 j1 jp j3 j3' j4, rw_cells psegs m S (bstate_cells j0 j1 jp j3 j3' j4 w ist)
    /\ arr_len (is_lens ist) = 320 /\ arr_len (is_work ist) = 288 /\ arr_len (is_codes ist) = 1444.
  Lemma inf_blks_back : forall ist, is_window_blk ist = None -> inf_blks ist = [is_self_blk ist].
  Proof. intros ist H. unfold inf_blks. rewrite H. reflexivity. Qed.
End Rep.

(** THE SITE STATEMENT: the 11-15 arm's ZIB, carried to r2 *)
Definition zib_libDP_r2_stmt {rc : runConstT} : Prop := zib_libDP brep_infP.
