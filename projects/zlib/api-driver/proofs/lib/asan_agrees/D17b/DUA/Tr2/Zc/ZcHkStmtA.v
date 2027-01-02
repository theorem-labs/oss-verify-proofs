(*                          (            ,        row 33): r2 port of         D17b/DUA/Zc/ZcHkStmtA.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc.ZcHkStmtA. *)
(* unit-d            (ZC on ASan,          ; the cut's W2 / W3): the two library calls compress2 makes besides deflate,
   as compress2 states them, on the set-16 dsl ASan image: the twins of DU/Zc/ZcHkStmtU's deflateInit2_zcU /
   deflateEnd_hkU, in the form of        's DUA/Zd/A_d2wStmt (deflateInit2_stmtA) and             's ZdEndA4.dend_walkA.
   What differs from the dsl hook world (req_fa) those take:
   - the hooks: compress2 leaves zalloc = zfree = opaque = 0, so deflateInit2_ installs zcalloc / zcfree ([HKA_ZC]:
     no header, the payload at the block's start). zcalloc is `mul; slli; srli; j           `;            calls
                    and on a denial stores ENOMEM to errno (RTlsA.RERRNO_A) and returns NULL, else tail-calls malloc;
     zcfree is `mv a0,a1; j free`. Both reach the allocator with the CALLER's ra and s0, so the unwinder's traces are
     the call sites' own: deflateInit2_'s five ZALLOC sites (ZcStmtA.ZC_DMALLOCS) and deflateEnd's five ZFREE sites
     (A_d2wStmt.D2W_FREE_RAS), two entries each when s0 (strm + 48 / + 56 / + 80 there) is off the thread stack, which
     the z_stream's place below [lo] gives;
   - the z_stream sits in compress2's class-2 fake frame (a block of FK), not in a dsl block of LB;
   - the version string is the caller's own ([vp]: compress.c's ZcStmtA.ZC_VER_C for compress2 / compress);
   - errno is a client address the call may write (          's denial), so it is in [d2zX] and its cell is in the pre
     and the post.
   [deflateEnd_hkA] is stated at any hook kind and request size, from the stream's representation (ZdRepA.srep_defA_hz),
   as U's deflateEnd_hkU is: compress2 takes it at HKA_ZC / req_zc. Statements only. NEW.
   r-note (                       , unit-d's YES       ): deflateInit2_zcA takes the z_stream's slice
   (ZdStmtA.slice_okA RNG m pv 112): deflateReset's walk at the tail needs its ASan window, which a fake frame's
   z_stream does not get from the heap.
   r3-note (                       ): deflateInit2_zcA's vp lies in the image (as ZcHkStmtIA r3's inflateInit__zcA,
          's (b)): deflateInit2_ reads version[0] and its shadow byte, which the footprint holds only inside the
   image's ranges. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA TreesApiF6a DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookStmt A_i2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA A_d2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(** the zc hook kind: zcalloc / zcfree, the payload at the block's start *)
Definition HKA_ZC : ZRepA.hook_kindA := ZRepA.mkHKA AddrA.f_zcalloc AddrA.f_zcfree 0.

(** what deflateInit2_ may write among the caller's client addresses at compress2's call: the z_stream,          's
    tick, errno (a denial) *)
Definition d2zX (pv a : Z) : Prop :=
  LibRepA.fp_strmA pv a \/ (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12) \/ (RERRNO_A <= a < RERRNO_A + 4).

(** the ids deflateEnd frees, in issue order:             's ZdEndA1.de_freesA, restated so this statement file
    does not import the walk's kit *)
Definition zc_de_freesA (ds : deflate_state) : list N :=
  LibRepA.oblkA (ds_pending_buf_blk ds) ++ LibRepA.oblkA (ds_head_blk ds) ++ LibRepA.oblkA (ds_prev_blk ds)
  ++ LibRepA.oblkA (ds_window_blk ds) ++ [ds_self_blk ds].

(** the z_stream as compress2 leaves it for deflateInit_: zalloc = zfree = opaque = 0 (its __asan_memset), the rest
    the fake frame's junk *)
Definition zc_strm0A (j0 j1 : list byte) : list cell :=
  [CB 64 j0; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 j1].

Section ZcHkStmtA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).

  (** deflateInit2_'s post at the zc hooks: A_d2wStmt.d2w_postA with the zc write set, errno's cell, the stream's
      112 bytes still writable, and on Z_OK the representation at HKA_ZC; no msg / DEF facts (compress2 reads
      neither) *)
  Definition d2z_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (L : alayout) (RNG : footprint)
      (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (lo pv : Z) (m : mem)
      (r : (option deflate_state * ZRet) * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    let '(res, d') := r in let '(os, zr) := res in
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk L RNG RNG' /\   (* release path: the failure path frees *)
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
           (nb : list (N * (aptrA * Z))) (NL : list ablk3),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc'
      (* the D-state *)
      /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
      /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + A_d2wStmt.D2W_TICKS
      /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
      (* the heap *)
      /\ LibRepA.lbl_relA nb NL
      /\ AHEAPa L RNG' (psa_m s') (map to_ablock (LB ++ NL ++ LBL) ++ FK) m' /\ psa_so s' = psa_so s
      /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d'
      (* the machine *)
      /\ mem_inv psegs m' /\ RtCellsA.rt_cellsA m' /\ (exists errv', rw_cells psegs m' RERRNO_A [C4 errv'])
      /\ stk psegs m' lo (bv_unsigned sp) /\ stk_shz0 psegs m' (bv_unsigned sp) A_d2wStmt.D2W_STACK_A
      /\ (forall a, 0 <= a < 2^64 ->
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK)
              (bv_unsigned sp) a -> ~ d2zX pv a ->
            m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None))
      /\ wr_at psegs m' pv A_i2wStmt.ZSTRM_SIZE_A
      (* r1 (W1): the image's tables the deflate chain reads, kept (deflateInit2_ writes no image shadow) *)
      /\ TreesApiF6a.trees_tab_shz m' /\ DeflPremA.dcfg_okA m' /\ Ck6aStmt.ck_tabs_shz0 m'
      (* the result *)
      /\ -2^31 <= zr_rc zr < 2^31
      /\ match os with
         | Some ds => zr_rc zr = Z_OK /\ Permutation (map fst nb) (LibRepA.def_blksA ds)
                      /\ (forall HA, ZdRepA.srep_defA_hz (ZRepA.hka_za HKA_ZC) (ZRepA.hka_zf HKA_ZC) (ZRepA.hka_hdr HKA_ZC)
                                       m' (LibRepA.bmapA (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ds)
                      /\ ds_gzhead ds = 0
         | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = []
         end.

  (** W2: deflateInit2_(strm = pv, level, Z_DEFLATED, windowBits = wb, memLevel = ml, strategy = st, vp, 112) with
      the stream as compress2 leaves it (deflateInit_'s seven instructions are compress2's walk). THE MODEL is
      [zliftD (amallocD RESV) afreeD req_zc G0 (fun hk => Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) level
      Z_DEFLATED wb ml st) d] *)
  Definition deflateInit2_zcA : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo pv level wb ml st vp : Z) (j0 j1 : list byte),
      (* the heap,          's statics, the D-state the hooks read and bump *)
      AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_ciA CI ->
      LibRepA.lbl_relA (d_blocks d) LBL -> aef_cells psegs PAEF_BLOCK PAEF_EXT m d ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + A_d2wStmt.D2W_TICKS < 2^31 ->
      Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
      (* the machine, the stack, errno *)
      mem_inv psegs m -> RtCellsA.rt_cellsA m -> (exists errv, rw_cells psegs m RERRNO_A [C4 errv]) ->
      stk psegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> HIGHMEM_LO <= lo ->
      lo + A_d2wStmt.D2W_LO_A <= bv_unsigned sp ->   (* AFREE_STACK 8192: deflateEnd's free chain *)
      bv_unsigned sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L -> bv_unsigned sp mod 16 = 0 ->
      stk_shz0 psegs m (bv_unsigned sp) A_d2wStmt.D2W_STACK_A ->
      tp = wz RATP_A -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      TreesApiF6a.trees_tab_shz m -> DeflPremA.dcfg_okA m -> Ck6aStmt.ck_tabs_shz0 m ->
      (* the unwinder's traces: the five ZALLOC sites' mallocs (zcalloc and            tail-call), free's from
         deflateEnd's ZFREE sites on the failure tail *)
      Forall (fun r => In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; r]
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L)) ZcStmtA.ZC_DMALLOCS ->
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L) ->
      Forall (fun r => In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; r]
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L)) A_d2wStmt.D2W_FREE_RAS ->
      (* the caller's version string's first byte, read through its shadow check *)
      AddrA.img_lo <= vp < AddrA.img_hi ->
      bytes_at psegs m vp [Z_to_bv 8 49] ->
      (exists vk, u8ro psegs m (shadow_of vp) [Z_to_bv 8 vk] /\ addr_ok vp vk /\ 0 <= vk < 256) ->
      (* the z_stream: compress2's, inside a client block (its fake frame), below the thread stack, zero shadow *)
      rw_cells psegs m pv (zc_strm0A j0 j1) -> pv mod 8 = 0 -> 0 < pv -> shz0 psegs m pv A_i2wStmt.ZSTRM_SIZE_A ->
      amem_rng pv A_i2wStmt.ZSTRM_SIZE_A -> AddrA.img_hi <= pv -> pv + A_i2wStmt.ZSTRM_SIZE_A <= lo ->
      (exists b, In b (map to_ablock LB ++ FK) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b <= pv
                 /\ pv + A_i2wStmt.ZSTRM_SIZE_A <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b
                                                   + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b) ->
      (* the footprint: the stack to the run's top, the image, the z_stream, their shadow *)
      rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L - lo) ->
      rng RNG (shadow_of lo) (shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L) - shadow_of lo) ->
      rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
      rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) ->
      rng RNG pv A_i2wStmt.ZSTRM_SIZE_A -> rng RNG (shadow_of pv) (Z.of_nat (nshz pv A_i2wStmt.ZSTRM_SIZE_A)) ->
      ZdStmtA.slice_okA RNG m pv A_i2wStmt.ZSTRM_SIZE_A ->
      (* the scalar arguments (sign-extended ints) *)
      -2^31 <= level < 2^31 -> -2^31 <= wb < 2^31 -> -2^31 <= ml < 2^31 -> -2^31 <= st < 2^31 ->
      implMDA RNG
        (zliftD (amallocD RESV) afreeD req_zc G0
           (fun hk => Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml st) d) s
        (d2z_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK lo pv m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz level) (wz 8) (wz wb) (wz ml) (wz st) (wz vp)
                 (wz A_i2wStmt.ZSTRM_SIZE_A) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz A_d2wStmt.A_DEFLATEINIT2_) fc None m (seg_rom psegs)).

  (** W3: deflateEnd(strm = pv) at hook kind [hk] with request size [req], from the stream's representation over the
      D-state's table (U's deflateEnd_hkU): the five frees leave the table and the heap list, strm->state = Z_NULL,
      every other client address kept; the result is the model's. compress2 takes it at HKA_ZC / req_zc *)
  Definition deflateEnd_hkA (hk : ZRepA.hook_kindA) (req : Z -> Z -> Z) : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo : Z) (HA : Z -> option Z) (ds : deflate_state) (z : zstrm) (pv : Z),
      ZdRepA.srep_defA_hz (ZRepA.hka_za hk) (ZRepA.hka_zf hk) (ZRepA.hka_hdr hk) m (LibRepA.bmapA (d_blocks d) LBL) HA
        pv z ds ->
      AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m -> LibRepA.lbl_relA (d_blocks d) LBL ->
      List.NoDup (map fst (d_blocks d)) ->
      (* r2 (W1): errno's cell, kept (U's deflateEnd_hkU carries it the same way) *)
      mem_inv psegs m -> RtCellsA.rt_cellsA m -> (exists errv, rw_cells psegs m RERRNO_A [C4 errv]) ->
      stk psegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> HIGHMEM_LO <= lo ->
      lo + A_d2wStmt.D2W_LO_A <= bv_unsigned sp ->   (* AFREE_STACK 8192: deflateEnd's free chain *)
      bv_unsigned sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L -> bv_unsigned sp mod 16 = 0 ->
      stk_shz0 psegs m (bv_unsigned sp) A_d2wStmt.D2W_STACK_A ->
      tp = wz RATP_A -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      (* free's traces from deflateEnd's ZFREE sites (the hook tail-calls free; s0 = strm + 56, below the stack) *)
      Forall (fun r => In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; r]
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L)) A_d2wStmt.D2W_FREE_RAS ->
      (* the z_stream inside a client block, below the thread stack *)
      pv mod 8 = 0 -> AddrA.img_hi <= pv -> pv + A_i2wStmt.ZSTRM_SIZE_A <= lo ->
      (exists b, In b (map to_ablock LB ++ FK) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b <= pv
                 /\ pv + A_i2wStmt.ZSTRM_SIZE_A <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b
                                                   + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b) ->
      (* the footprint *)
      rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L - lo) ->
      rng RNG (shadow_of lo) (shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L) - shadow_of lo) ->
      rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
      rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) ->
      rng RNG pv A_i2wStmt.ZSTRM_SIZE_A -> rng RNG (shadow_of pv) (Z.of_nat (nshz pv A_i2wStmt.ZSTRM_SIZE_A)) ->
      implMDA RNG (zliftD (amallocD RESV) afreeD req G0 (fun hk' => Deflate.deflateEnd_m hk' ds (mkZCall [] 0 z)) d) s
        (fun r s' RNG' ms' => let '(zr, d') := r in
           OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk L RNG RNG' /\   (* release path: deflateEnd frees *)
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32)
                  (m' : mem),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (zr_rc zr)) a1' a2' a3' a4' a5' a6' a7'
                           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegs)
             /\ frm0 fc'
             /\ zr = zret0 z (if ds_status ds =? BUSY_STATE then Z_DATA_ERROR else Z_OK)
             /\ d' = sd_blocks d (LibRepA.bremsA (zc_de_freesA ds) (d_blocks d))
             /\ AHEAPa L RNG' (psa_m s')
                  (map to_ablock (LB ++ LibRepA.lremsA (zc_de_freesA ds) (d_blocks d) LBL) ++ FK) m'
             /\ psa_so s' = psa_so s
             /\ mem_inv psegs m' /\ RtCellsA.rt_cellsA m' /\ (exists errv', rw_cells psegs m' RERRNO_A [C4 errv'])
             /\ stk psegs m' lo (bv_unsigned sp)
             /\ stk_shz0 psegs m' (bv_unsigned sp) A_d2wStmt.D2W_STACK_A
             /\ rw_cells psegs m' (pv + AddrA.o_z_stream__state) [C8 (wz 0)]
             /\ (forall a, 0 <= a < 2^64 ->
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI
                     (map to_ablock (LB ++ LibRepA.lremsA (zc_de_freesA ds) (d_blocks d) LBL) ++ FK)
                     (bv_unsigned sp) a ->
                   ~ (pv + AddrA.o_z_stream__state <= a < pv + AddrA.o_z_stream__state + 8) ->
                   m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None)))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz AddrA.f_deflateEnd) fc None m (seg_rom psegs)).

  (** the two as compress2 takes them *)
  Record zc_hk_libA : Prop := mkZcHkLibA {
    zch_init : deflateInit2_zcA;
    zch_end : deflateEnd_hkA HKA_ZC req_zc
  }.
End ZcHkStmtA.
