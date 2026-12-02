(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(* BOTH-image text Both/DUA/Zd/A_dbStmt.v (b5 (                ), seat of             ,           ), handed in in
                         NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a contract text's twin, NOT built, NOT a delivery
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(*         (ASan arm 11's deflateBound, claimed       ; r0 STATEMENT           , for          's fit): the whole call
   deflateBound(strm = pv, sourceLen = slen) on the set-16 dsl ASan image, the twin of U's
   ZdStmtDU.deflateBound_stmtU, in ZdStmt2A's form (ZdStmtA's preamble: srep_defA, zd_preA, stk_apartA, zd_fpA, evtF
   over the caller's RNG). What differs from U, and from ZdStmt2A's posts:
   - the result is a uLong, so the post names it directly: a0 = deflateBound_gm (the header record the state's gzhead id
     names) ds slen, in [0, 2^64) (zd_retA's rc is an int);
   - the call is a leaf with ASan's inline checks (its only calls are __asan_report_load*, off every path the post
     covers): its 16-byte frame is the only write;
   - the header (U's trep and NUL premises): ZtRepA.trepA at the library's arena LA, the gzhead id a header id of the
     table and its two strings NUL-terminated (pc-inflate's ZtGzA.TREP_GZ_r2A then gives the struct's cells and the
     strings), and every arena block's slice facts (ZdStmtA.slice_okA), since the struct and the strings lie in
     in_lib_arenaA blocks and are read behind ASan's checks.
   Statement only.
   r1 (       ,           , contract 11; FIT                 ): + the library arena's blocks apart from the free
   stack [lo, sp), right after their slice facts. ASan's deflateBound stores ra in its frame before it reads the
   header; U's has an empty frame. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst FP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.

Definition A_DEFLATEBOUND : Z := AddrAU.f_deflateBound.

(** the stack deflateBound uses below its sp: its own frame (no calls on the paths the post covers) *)
Definition BOUND_STACK_A : Z := 16.

(** the bound deflateBound returns: the model's, under the header record the state's gzhead id names *)
Definition dboundA (t : DslZlib.zt) (ds : deflate_state) (slen : Z) : Z :=
  DeflateApi2.deflateBound_gm (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds slen.

Section DbStmtA.
Context {rc : runConstT}.

(** deflateBound(strm = pv, sourceLen = slen), OP_DEF_QUERY: THE MODEL deflateBound_gm *)
Definition deflateBound_stmtA : Prop :=
  forall (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z) (LA : list ablk3) (t : DslZlib.zt) (m : mem)
         (F : bvmap 5 word) (fc : bv 32)
         (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (lo pv slen : Z) (z : zstrm) (ds : deflate_state),
    ZdRepA.srep_defA m L HA pv z ds -> ZtRepA.trepA m t LA HA ->
    (* U's NUL premise (TREP_GZ_r2), with route 1's header-id premise *)
    (ds_gzhead ds <> 0 ->
       In (ds_gzhead ds) (map fst (DslZlib.zt_heads t))
       /\ (forall l, gzh_name (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
       /\ (forall l, gzh_comment (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)) ->
    ZdStmtA.zd_preA m lo sp ra fc BOUND_STACK_A ->
    ZdStmtA.stk_apartA L pv ds lo sp -> ZdStmtA.zd_fpA RNG m L pv ds sp BOUND_STACK_A ->
    (* the library arena's blocks (the header struct and its strings), as the call reads them *)
    (forall blk, In blk LA -> ZdStmtA.slice_okA RNG m (snd (fst blk)) (snd blk)) ->
    (* r1 (       ,          's FIT       ): those blocks lie apart from the free stack, stk_apartA's twin for LA;
       the ASan code stores ra at sp - 8 before it reads the header struct and its strings *)
    (forall blk, In blk LA -> snd (fst blk) + snd blk <= lo \/ bv_unsigned sp <= snd (fst blk)) ->
    0 <= slen < 2^32 ->
    evtF psegs RNG
      (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem),
         ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (dboundA t ds slen)) a1' a2' a3' a4' a5' a6' a7'
                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                  F (ret_pc ra) fc' None m' (seg_rom psegs)
         /\ frm0 fc' /\ 0 <= dboundA t ds slen < 2^64
         /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m'
         /\ stk psegs m' lo (bv_unsigned sp) /\ stk_shz0 psegs m' (bv_unsigned sp) BOUND_STACK_A)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 slen) a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_DEFLATEBOUND) fc None m (seg_rom psegs)).

End DbStmtA.
