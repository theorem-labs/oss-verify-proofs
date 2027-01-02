(*           for        (claim                 ;    ,    ;       's word       )             D17b/DU/Tr2/Sp/ZiStmt2DU.v = the 11-15 D17b/DU/Zi/ZiStmt2DU.v (package        , 501 lines, 0 replay lines: statements only) retargeted by       's                                         with the DU LibRep module D17b.DU.Tr2.LibRepP (                  ); its log follows. Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.ZiStmt2DU; names unchanged (inflateCopy_stmtU, zi_lib2DU, ...). *)
(*                        port of the 11-15 DU module to the r2 DU vocabulary (D17b/DU/Tr2/ArmStmtP for ArmStmtU, D17b.DU.Tr2.LibRepP for LibRepU,
   Tr2.Sp for the sibling zlib statement modules); urelro_cells0 -> prelro_cells0 (same body); statements and names otherwise
   unchanged. Edits: 1 x DslSpec Require ArmStmtU; 1 x DslSpec Require Import LibRepU; 1 x Zi Require Import ZiStmtDU; 1 x Zi Require HookU; 1 x DU Require ZtRepU; 1 x DU Require ZRepU; 2 x ArmStmtU.urelro_cells0; 2 x LibRepU. qualified. *)
(* pc-inflate (Part D B-lib,           ). r3 amends the frozen r2 (        ): inflateCopy's destination is any 112
   writable bytes (arm 23 passes dsl_zalloc's zeroed block;               ), inflate returns its output buffer as whole
   cells (                   ), and inflateInit_ gets its own statement (a whole function on b021314;               ).
   r4: inflateReset2_stmtU also says which ids the stream keeps, Permutation (inf_blks ist) (fr ++ inf_blks ist'), as
   the grant calls do (              ).
   r5 (          ,        's ask for arm 14): ADDITIVE, inflateInit__stmtU's failure branch also names strm->msg
   (the model's msg by ZRepU.zmsgU, in its cell at pv + 48), as ZiStmtDU r3's inflateInit2_stmtU does.
   r6 (          ,        's 2a for arm 20): inflate_stmtU's write set names the OUTPUT record's footprint (zi2X ..
   hd', hd' bound in the post), not the input's: a buffer inflate clears is never written. A strengthening of the post.
   r7 (          ,        's        fit point for arm 20;             's              ): inflate_stmtU takes an empty
   output buffer, `0 <= out_cap < 2^32` (dsl.c calls inflate with avail_out = 0), plus `0 < outp` and the buffer apart
   from the image, which the cap no longer implies (            's r6e form).
   r8 (          ,             's        /        rulings): ADDITIVE premises. inflateSetDictionary_stmtU (       
         , for its UBSan trap paths and the new window's apartness): the z_stream is a client range, and the
   dictionary lies inside one block of LB ++ LBL; its length is below 2^31 (                updatewindow's 32-bit
   subw). inflate_stmtU (PRIME_UNDERFLOW,                    ): the 4 bytes below inp are zero, and the output buffer
   misses them too (after an inflatePrime, inflate_fast may hand back up to 3 bytes below next_in and the slow path
   re-reads them;       's call layer pads with 4). inflate_stmtU's post also says the output list is bytes (       
           arm 20's dsl_report digests it), as deflate_stmtU's does.
   r9 (          ,             's                   create-path        for unit-d's rev3): the two create calls name
   the new stream's header, appended last in the Some branch: inflateCopy_stmtU `is_head dd = is_head ist` (a copy
   duplicates the state), inflateInit__stmtU `is_head ist = 0` (as ZiStmtDU r5's inflateInit2_stmtU). And every call
   that WRITES a z_stream takes it below ab (`pv + ZSTRM_SIZE' <= ab`; inflateCopy: `pd + ZSTRM_SIZE' <= ab`): inflate,
   inflateReset2, inflateSync, inflateCopy, inflateInit_. Their posts keep rauxv_ok m' ab, and rclient_range allows a
   z_stream at or above sp, where the auxv data lies (found proving zi_resetkeep; ZiStmtDU r5 does the same).
   And (       's                   ask) the z_stream a call reads after a zalloc through the hook lies IN A BLOCK, so
   off HookU.hook_X (image statics): inflateSetDictionary_stmtU's rclient_range premise on pv becomes
   `exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b`, and
   inflateCopy_stmtU takes the same for the SOURCE pv (after the pd below-ab premise), and inflateReset2_stmtU for its
   pv (after its below-ab premise;        's        ask: the zfree hook keeps only client addresses).
   r10 (pc-inflate           ,        's        ask): inflateReset2's z_stream block is in LB, not LB ++ LBL: the window
   it frees is a block of LBL, so a z_stream in LBL could share the window's block and go with it.
   r11 (            's ZI_GH       ,                  ): inflateGetHeader_stmtU takes (a) the header struct in one block of
   LB (the store head->done = 0 lands in a client block) and (b) ZtRepU.ranges_apart of the header's ranges (its
   buffers lie off the done field), after its disjointness premise (mmap-port's stmtP2 order).
   r12 (            's inflateInit_       ,                  ): inflateInit__stmtU's z_stream lies in a block of
   LB ++ LBL (it replaces the rclient_range premise; the adler store must miss dsl's statics).
   r13 (pc-inflate,           , the carrier window): inflateSync_stmtU takes InflateInvW.WCL ist and is_bits ist < 40
   (set-16); inflate_stmtU takes InflateCarDef.CAR ist (                   ); inflateCopy_stmtU's dest lies outside
   the image (ZI_COPY G3,                    ), as inflate_stmtU's outp. inflate_stmtU also takes the pristine
   relro (ArmStmtP.prelro_cells0), the z_stream's and the padded input's placement, and J6U's 2^31 bounds
   (                    /        /       ,       's fit points 3-5).
   r14 (       ,           ;             's              ): inflateSync_stmtU takes the input as client memory
   (rclient_range, stmt-s16's line, as ZiStmt2DP's inflateSync_stmtP) and below the auxv data (`inp + zlength inb <= ab`,
   inflate_stmtU's INFL_IN_AB), after its footprint premise: UBSan's overflow test on next_in += n traps when
   next_in + n = 2^64, and the drain's stack buffer must miss the input.
   The STATEMENTS of the six inflate calls
   the inflate arms make that ZiStmtDU does not cover: inflate, inflateReset2, inflateSetDictionary, inflateGetHeader,
   inflateSync, inflateCopy (team             item 5). Statements only; the arm walkers take them as Section hypotheses.
   Conventions, as ZiStmtDU and             's ZdStmt2DU:
   - entries from the table (AddrU.f_<fn>), arguments in a0 .. a7 as dsl.c passes them;
   - the model call is the one ZArmsGen's arm makes, verbatim (InflateHead.inflate_hm ivar_16, Inflate.inflateSetDictionary_m,
     InflateApi2.inflateReset2_m / inflateGetHeader_m / inflateCopy_m, InflateSync.inflateSync_m ivar_16);
   - srep_inf is LibRepU's Variable; the gz_header record a call reads or writes is a second Variable [hrep] with its
     footprint [hfp], both over HA and the header id (HA files the record's struct AND its three buffers, as trep's
     header table does: ZtRepU's hkey); M4 instantiates both from trep (r2,             's        fit check);
   - the four cursors dsl.c stores before inflate / inflateSync are explicit cells on both sides (ZdStmt2DU.zs_cursors's
     shape, restated here so this file does not depend on the deflate side);
   - the calls that may allocate or free through the hooks are implM's over zliftD in inflateInit2_stmtU's shape:
     inflate and inflateSetDictionary (updatewindow's lazy window: at most one grant), inflateReset2 (it frees the window
     when the window size changes), inflateCopy (two grants and a free on failure; layer 1 in ZiCopyWalkU). Their
     caller-visible write set is cited as [zi2X] (+ HookU.hook_X through the hooks).
   - the pure ones (inflateGetHeader, inflateSync) use ZiStmtDU.zi_pure_pre / zi_pure_post, with their footprint. *)
(*        (seat of             , on loan to             ),             AN EDITION BY             's RULING (A) OF
          (driver patch 02 dropped: the ORIGINAL zlib 1.4 inflateCopy).              text at          (            's
   trial tree tv1). UNREAD. ONE change: [inflateCopy_stmtU] takes ONE more premise, `InflateCarReq.CARw ist ->`,
   after its srep_inf line, placed as in [inflateSync_stmtU]. Who supplies it: arm 23's UBSan top, from the source
   slot's table invariant, through A_copyT.copy_tail_gen's MK_PRE (U_copyT: A_copyT.mk_pre_inf =
   LibRepP.zt_slot_ok_carw). Who proves the statement: ZiCopyL2U.zi_copy_U_ok. Every other statement here is
   byte for byte the source's. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateHead InflateSync GzHeader InflateInvW InflateCarDef Api14 InflateCarReq.
Import -(notations) ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU.   (* zmsgU: strm->msg by name (the init's failure branch) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZtRepU.   (* r11: ranges_apart / head_ranges, ZI_GH (b) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require HookU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.   (* INFL_HP_FITS H1: hfit *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require ArmStmtP.   (* r13: urelro_cells0, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZiStmtDU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** entry pcs on U, from the table *)
Definition U_INFLATE : Z := AddrU.f_inflate.
Definition U_INFLATERESET2 : Z := AddrU.f_inflateReset2.
Definition U_INFLATESETDICTIONARY : Z := AddrU.f_inflateSetDictionary.
Definition U_INFLATEGETHEADER : Z := AddrU.f_inflateGetHeader.
Definition U_INFLATESYNC : Z := AddrU.f_inflateSync.
Definition U_INFLATECOPY : Z := AddrU.f_inflateCopy.
Definition U_INFLATEINIT_ : Z := AddrU.f_inflateInit_.

(** schedule ticks a call may consume: inflate / inflateSetDictionary allocate at most the window; inflateCopy the state
    and the window *)
Definition ZI2_TICKS : Z := 2.

(** the four cursors of the z_stream at [pv] (ZdStmt2DU.zs_cursors's shape) *)
Definition zi_cursors (m : mem) (pv ni ai no ao : Z) : Prop :=
  rw_cells psegs m (pv + AddrU.o_z_stream__next_in) [C8 (Z_to_bv 64 ni)]
  /\ rw_cells psegs m (pv + AddrU.o_z_stream__avail_in) [C4 (Z_to_bv 64 ai)]
  /\ rw_cells psegs m (pv + AddrU.o_z_stream__next_out) [C8 (Z_to_bv 64 no)]
  /\ rw_cells psegs m (pv + AddrU.o_z_stream__avail_out) [C4 (Z_to_bv 64 ao)].

Section ZiStmt2DU.
  Context {rc : runConstT}.
  (** M2's representation predicate (LibRepU's Variable), as ZiStmtDU *)
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  (** the gz_header record at address [hp] (the struct and its extra / name / comment buffers), and its footprint *)
  Variable hrep : mem -> (Z -> option Z) -> Z -> gz_header -> Prop.
  Variable hfp : (Z -> option Z) -> Z -> gz_header -> Z -> Prop.

  (** ZiStmtDU.zi_pure_post with one more fact [P] about the final memory *)
  Definition zi_pure_postP (X : Z -> Prop) (st : PState) (LB : list block) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (F : bvmap 5 word) (L : N -> option block) (HA : Z -> option Z) (pv lo ab : Z) (m : mem)
      (rv : Z) (z' : zstrm) (ist' : inflate_state) (P : mem -> Prop) : machine_state -> Prop :=
    fun ms' => exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem) (errv' : word),
      ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               F (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc'
      /\ RHEAP st LB m' /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
      /\ rpres LB (bv_unsigned sp) X m m'
      /\ srep_inf m' L HA pv z' ist' /\ P m'.

  (** the header a call sees: id [is_head ist] filed at [hp] (none when the id is 0) *)
  Definition head_at (HA : Z -> option Z) (ist : inflate_state) (hp : Z) : Prop :=
    if is_head ist =? 0 then hp = 0 else HA (is_head ist) = Some hp.

  (** what an allocating inflate call may write among the caller-visible addresses: the z_stream, the stream's blocks,
      the output buffer [outp, outp + ocap), the header record, and the hooks' cells *)
  Definition zi2X (L : N -> option block) (HA : Z -> option Z) (pv : Z) (ist : inflate_state) (outp ocap hp : Z)
      (hd : gz_header) (a : Z) : Prop :=
    fp_strm pv a \/ fp_blks L (inf_blks ist) a \/ (outp <= a < outp + ocap) \/ (hp <> 0 /\ hfp HA (is_head ist) hd a)
    \/ HookU.hook_X a.

  (** the heap / hook PRE every allocating call shares (inflateInit2_stmtU's, with ZI_STACK_U and ZI2_TICKS) *)
  Definition zi_hook_pre (d : DS) (st : PState) (LB LBL : list block) (m : mem) (errv ra sp tp : word) (fc : bv 32)
      (lo ab : Z) : Prop :=
    RHEAP st (LB ++ LBL) m /\ lbl_rel (d_blocks d) LBL /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m d
    /\ rw_cells psegs m RERRNO [C4 errv] /\ rauxv_ok m ab /\ mem_inv psegs m
    /\ stk psegs m lo (bv_unsigned sp) /\ ATOP <= lo /\ lo + ZI_STACK_U <= bv_unsigned sp /\ bv_unsigned sp <= ab
    /\ ab <= 2^47 /\ bv_unsigned sp mod 16 = 0 /\ tp = Z_to_bv 64 RATP /\ bv_unsigned ra mod 2 = 0 /\ frm0 fc
    /\ 0 <= d_sched32 d < 2^32 /\ 0 <= d_alloc_n d /\ d_alloc_n d + ZI2_TICKS < 2^31 /\ Forall (fun b => 0 <= b < 256) (d_cfg d)
    /\ ids_ok (d_blocks d) (d_alloc_n d).

  (** the common POST of an allocating call over zliftD: back at ra with a0 = [rcv], callee-saved kept; the D-state's
      table gains the grants [nb] in front (their heap blocks [NL] join the library's list) and loses the ids [fr] the
      call freed (their heap blocks leave); the counter advances by at most ZI2_TICKS; the invariants hold; every client
      address outside [X] is untouched *)
  Definition zi_hook_post (X : Z -> Prop) (d : DS) (st : PState) (LB LBL : list block) (m : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo ab rcv : Z) (d' : DS) (st' : PState)
      (P : mem -> (N -> option block) -> list (N * (bptr * Z)) -> list N -> Prop) (ms' : machine_state) : Prop :=
    exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
           (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block) (fr : list N) (LBL' : list block),
      ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               FR' (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ -2^31 <= rcv < 2^31
      /\ d' = sd_alloc_n (sd_blocks d (nb ++ fold_right blk_remove (d_blocks d) fr)) (d_alloc_n d')
      /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI2_TICKS
      /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
      /\ lbl_rel nb NL /\ lbl_rel (fold_right blk_remove (d_blocks d) fr) LBL'
      /\ match fr with
         | [] => LBL' = LBL
         | [b] => exists blk, bmap (d_blocks d) LBL b = Some blk /\ LBL' = lb_remove (blk_id blk) LBL
         | _ => False
         end
      /\ RHEAP st' (LB ++ NL ++ LBL') m' /\ ps_so st' = ps_so st
      /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d'
      /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
      /\ rpres (LB ++ LBL') (bv_unsigned sp) X m m'
      /\ P m' (bmap (d_blocks d') (NL ++ LBL')) nb fr.

  (** inflate(strm = pv, flush), dsl.c's OP_INF_PUSH: next_in = inp holding [inb], next_out = outp with room for
      out_cap bytes; [hd] the record the state's head id names (hd_get (is_head st)). THE MODEL
      [zliftD .. (fun hk => inflate_hm ivar_16 hk ist (mkZCall inb out_cap z) flush hd) d] = ((ist', zr), hd'). POST:
      the output at outp, the cursors advanced, the representation at (zr_strm zr, ist') over the new block map (the
      window, if this call allocated it, is the grant), the record at hp now hd' *)
  Definition inflate_stmtU : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv flush inp outp out_cap hp : Z) (errv : word)
           (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : gz_header) (junk : list byte),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      srep_inf m (bmap (d_blocks d) LBL) HA pv z ist -> head_at HA ist hp -> (hp <> 0 -> hrep m HA (is_head ist) hd) ->
      (* INFL_HP_FITS (                   ; H2               FINAL, ruled       ): the header's fit, placement and apartness *)
      (is_head ist <> 0 -> ZiHdKept.hfit hd) ->
      (is_head ist <> 0 -> forall r, In r (ZtRepU.head_ranges HA (is_head ist, hd)) ->
           rclient_range LB (bv_unsigned sp) (fst r) (snd r) /\ wr_at psegs m (fst r) (snd r)
           /\ (fst r + snd r <= AddrU.img_lo \/ AddrU.img_hi <= fst r) /\ fst r + snd r <= ab) ->
      (is_head ist <> 0 -> ZtRepU.ranges_apart (ZtRepU.head_ranges HA (is_head ist, hd))) ->
      (is_head ist <> 0 -> forall a, hfp HA (is_head ist) hd a ->
           ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      InflateCarDef.CAR ist ->   (* the carrier (                   ): J6U's FL_ISAFE gets UIc from it *)
      (* r13 (                    /        /       ,       's fit points 3-5): the pristine relro, as the deflate
         statements; the z_stream placed as deflate_stmtU's; the bounds are J6U's (2^31) *)
      ArmStmtP.prelro_cells0 m ->
      0 < pv -> (pv + ZSTRM_SIZE' <= AddrU.img_lo \/ AddrU.img_hi <= pv) ->
      rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab ->
      zi_cursors m pv inp (zlength inb) outp out_cap ->
      bytes_at psegs m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      (* after an inflatePrime, inflate_fast may hand back up to 3 bytes below next_in and the slow path re-reads them
         (PRIME_UNDERFLOW);       's call layer pads with 4: they are zero (dsl: sc_in's arena header) *)
      bytes_at psegs m (inp - 4) (to_bytes [0; 0; 0; 0]) ->
      (* r13: the input with its 4 pad bytes: off the image, in a client block or the caller's stack, apart from
         the z_stream and the stream's blocks *)
      (inp + zlength inb <= AddrU.img_lo \/ AddrU.img_hi <= inp - 4) ->
      rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      inp + zlength inb <= ab ->   (* INFL_IN_AB (                   ): the input ends below the auxv data, as the output *)
      (forall a, inp - 4 <= a < inp + zlength inb ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      rw_cells psegs m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 ->
      0 < outp /\ (outp + out_cap <= AddrU.img_lo \/ AddrU.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
      outp + out_cap <= ab ->   (* INFL_OUT_AB (                   ): the output ends below the auxv data, as r9's z_stream *)
      Z_NO_FLUSH <= flush <= Z_TREES ->
      (* the buffers lie apart from the stream, from each other (the input with its 4 bytes below) and from the header
         record *)
      (forall a, outp <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)
         /\ (hp <> 0 -> ~ hfp HA (is_head ist) hd a) /\ ~ HookU.hook_X a) ->
      (out_cap = 0 -> ~ (pv < outp < pv + ZSTRM_SIZE') /\ ~ (inp - 4 < outp < inp + zlength inb)
        /\ ~ (exists b blk, In b (inf_blks ist) /\ bmap (d_blocks d) LBL b = Some blk
                            /\ blk_addr blk < outp < blk_addr blk + blk_size blk)) ->   (* INFL_OUT_EMPTY (                   ): the empty output, strictly outside *)
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => InflateHead.inflate_hm ivar_16 hk ist (mkZCall inb out_cap z) flush hd) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ir, hd') := res in let '(ist', zr) := ir in
           zi_hook_post (zi2X (bmap (d_blocks d) LBL) HA pv ist outp out_cap hp hd') d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'
             (fun m' L' nb fr => fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
                /\ srep_inf m' L' HA pv (zr_strm zr) ist'
                /\ zi_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                                 (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
                /\ (exists junk', rw_cells psegs m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                                       CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
                /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
                /\ (hp <> 0 -> hrep m' HA (is_head ist) hd')
                /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 U_INFLATE) fc None m (seg_rom psegs)).

  (** inflateReset2(strm = pv, windowBits = wb), OP_INF_RESET's third choice. THE MODEL
      [zliftD .. (fun hk => inflateReset2_m hk ist z wb) d] = (ist', z', rc). It frees the window when the window size
      changes ([fr] = the window's id then, else []); it allocates nothing. *)
  Definition inflateReset2_stmtU : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv wb : Z) (errv : word) (z : zstrm) (ist : inflate_state),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      srep_inf m (bmap (d_blocks d) LBL) HA pv z ist ->
      pv + ZSTRM_SIZE' <= ab ->
      (exists b, In b LB /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b) ->   (* r10: LB (       ) *)
      -2^31 <= wb < 2^31 ->
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => InflateApi2.inflateReset2_m hk ist z wb) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist_z, rcv) := res in let '(ist', z') := ist_z in
           zi_hook_post (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st'
             (fun m' L' nb fr => nb = []
                /\ fr = match is_window_blk ist, is_window_blk ist' with Some bw, None => [bw] | _, _ => [] end
                /\ Permutation (inf_blks ist) (fr ++ inf_blks ist')
                /\ srep_inf m' L' HA pv z' ist')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 wb) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 U_INFLATERESET2) fc None m (seg_rom psegs)).

  (** inflateReset(strm = pv), OP_INF_RESET's first choice (which = 0), AT ZLIB 1.4 (                 , board
            ; it was ZiStmtDU's pure inflateReset_stmtU over InflateApi2.inflateReset_m). THE MODEL
      [zliftD .. (fun hk => InflateSync.inflateResetH_m hk ist z) d] = (ist', z', rc): zlib 1.4's inflateReset frees
      the window when wbits differs from the requested reqbits (and restores wbits and wrap), then resets as 1.3.1
      did. The shape is inflateReset2_stmtU's without windowBits: [fr] = the window's id when it is freed, else [];
      nothing is allocated. *)
  Definition inflateReset_stmtU : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv : Z) (errv : word) (z : zstrm) (ist : inflate_state),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      srep_inf m (bmap (d_blocks d) LBL) HA pv z ist ->
      InflateCarReq.CARq ist ->   (* board        /         the requested pair's carrier (wbits / wrap come back from it) *)
      InflateCarReq.CARw ist ->   (* board                    0 <= reqwrap < 8. The code does wrap := reqwrap; the
                                     representation needs the result's wrap inside int and the walk needs
                                     0 <= reqwrap < 2^31, and CARq leaves reqwrap unbounded above *)
      pv + ZSTRM_SIZE' <= ab ->
      (exists b, In b LB /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b) ->
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => InflateSync.inflateResetH_m hk ist z) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist_z, rcv) := res in let '(ist', z') := ist_z in
           zi_hook_post (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st'
             (fun m' L' nb fr => nb = []
                /\ fr = match is_window_blk ist, is_window_blk ist' with Some bw, None => [bw] | _, _ => [] end
                /\ Permutation (inf_blks ist) (fr ++ inf_blks ist')
                /\ srep_inf m' L' HA pv z' ist'
                /\ InflateCarReq.CARq ist')   (* the reset does not write reqwrap / reqbits *)
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 U_INFLATERESET) fc None m (seg_rom psegs)).

  (** inflateSetDictionary(strm = pv, dictionary = dp holding [dc], dictLength = |dc|), OP_INF_SETDICT (the staged
      sc_dict). THE MODEL [zliftD .. (fun hk => Inflate.inflateSetDictionary_m hk ist (mkZCall [] 0 z) dc) d] = (ist', zr);
      updatewindow may allocate the window (one grant) *)
  Definition inflateSetDictionary_stmtU : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv dp : Z) (errv : word) (dc : list Z) (z : zstrm) (ist : inflate_state),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      srep_inf m (bmap (d_blocks d) LBL) HA pv z ist ->
      bytes_at psegs m dp (to_bytes dc) -> Forall (fun b => 0 <= b < 256) dc -> zlength dc < 2^31 ->
      (exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b) ->
      (exists b, In b (LB ++ LBL) /\ blk_addr b <= dp /\ dp + zlength dc <= blk_addr b + blk_size b) ->
      (forall a, dp <= a < dp + zlength dc -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => Inflate.inflateSetDictionary_m hk ist (mkZCall [] 0 z) dc) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist', zr) := res in
           zi_hook_post (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a \/ HookU.hook_X a) d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'
             (fun m' L' nb fr => fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
                /\ srep_inf m' L' HA pv (zr_strm zr) ist')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 (zlength dc)) a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 U_INFLATESETDICTIONARY) fc None m (seg_rom psegs)).

  (** inflateGetHeader(strm = pv, head = hp), OP_INF_HEADER: hp is the struct the driver filed under the new id [hid]
      (HA hid = Some hp), its record [h]. THE MODEL inflateGetHeader_m ist hid h = (ist', rcv, h'): the state keeps the
      id (srep_inf reads it as HA's address), the record gets done = 0. Pure (no hook) *)
  Definition inflateGetHeader_stmtU : Prop :=
    forall (st : PState) (LB : list block) (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32) (errv : word)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo ab pv hp hid : Z) (z : zstrm) (ist : inflate_state) (h : gz_header),
      zi_pure_pre srep_inf st LB L HA pv lo ab z ist m errv ra sp tp fc ->
      hid <> 0 -> HA hid = Some hp -> 0 < hp < 2^64 -> hrep m HA hid h ->
      (forall a, hfp HA hid h a -> ~ fp_strm pv a /\ ~ fp_blks L (inf_blks ist) a) ->
      (exists b, In b LB /\ blk_addr b <= hp /\ hp + 80 <= blk_addr b + blk_size b) ->
      ZtRepU.ranges_apart (ZtRepU.head_ranges HA (hid, h)) ->
      evt psegs
        (fun ms' => let '(ist_r, h') := InflateApi2.inflateGetHeader_m ist hid h in let '(ist', rcv) := ist_r in
           -2^31 <= rcv < 2^31
           /\ zi_pure_postP (fun a => X_state L ist a \/ hfp HA hid h a) st LB ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F
                L HA pv lo ab m rcv z ist' (fun m' => hrep m' HA hid h') ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 hp) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 U_INFLATEGETHEADER) fc None m (seg_rom psegs)).

  (** inflateSync(strm = pv), OP_INF_SYNC: next_in = inp holding [inb]; next_out / avail_out whatever [no] / [ao] the
      stream holds (inflateSync reads neither;               ). AT ZLIB 1.4 (                 , board       ) THE
      MODEL is HOOKED: [zliftD .. (fun hk => InflateSync.V14.inflateSync_m ivar_16 hk ist (mkZCall inb 0 z)) d]
      = (ist', zr): when the sync point is found, 1.4 runs its inflateReset (which frees the window when wbits
      differs from reqbits) and frees the window when wbits = 0; so the statement is over zliftD, in
      inflateReset_stmtU's shape ([fr] = the window's id when it is freed, nothing allocated), with the 1.3.1
      statement's premises (WCL, the drain's slot, the input as client memory) and its facts on the consumed count
      and the cursors. (1.3.1: pure, over InflateSync.inflateSync_m.) *)
  Definition inflateSync_stmtU : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv inp no ao : Z) (errv : word) (inb : list Z) (z : zstrm)
           (ist : inflate_state),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      srep_inf m (bmap (d_blocks d) LBL) HA pv z ist ->
      InflateCarReq.CARq ist ->   (* board        /         the requested pair's carrier (the found path resets) *)
      InflateCarReq.CARw ist ->   (* board                    0 <= reqwrap < 8 (the found path does wrap := reqwrap) *)
      InflateInvW.WCL ist -> is_bits ist < 40 ->   (* set-16's premises, kept: the carrier window; the drain's slot *)
      pv + ZSTRM_SIZE' <= ab ->
      (exists b, In b LB /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b) ->
      zi_cursors m pv inp (zlength inb) no ao ->
      bytes_at psegs m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^32 ->
      (forall a, inp <= a < inp + zlength inb ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      rclient_range LB (bv_unsigned sp) inp (zlength inb) ->   (* r14: stmt-s16's line *)
      inp + zlength inb <= ab ->   (* r14: INFL_IN_AB's twin (UBSan's next_in += n overflow test) *)
      implM psegs (zliftD raw_malloc raw_free req_fa G0
                     (fun hk => InflateSync.V14.inflateSync_m ivar_16 hk ist (mkZCall inb 0 z)) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist', zr) := res in
           zi_hook_post (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'
             (fun m' L' nb fr => nb = []
                /\ fr = match is_window_blk ist, is_window_blk ist' with Some bw, None => [bw] | _, _ => [] end
                /\ Permutation (inf_blks ist) (fr ++ inf_blks ist')
                /\ srep_inf m' L' HA pv (zr_strm zr) ist'
                /\ 0 <= zr_consumed zr <= zlength inb
                /\ zi_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr) no ao
                /\ InflateCarReq.CARq ist')   (* the sync does not write reqwrap / reqbits *)
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 U_INFLATESYNC) fc None m (seg_rom psegs)).

  (** inflateCopy(dest = pd, source = pv), OP_INF_COPY: pd is a fresh z_stream from new_stream, in a client block. THE
      MODEL [zliftD .. (fun hk => inflateCopy_m hk ist) d] = (od, rcv). UNBALANCED like inflateInit2_stmtU: on Z_OK the
      grants stay (the copy's state, and its window when the source has one), the copy is represented at pd with the
      SOURCE's z_stream scalars (dsl.c files it as ZO_inf z dd), the source keeps its representation; otherwise the net
      grant is empty (a window refusal frees the state block) and pd is untouched. The machine side is layer 1
      (DU/Zi/ZiCopyWalkU.copy_walkU, the walk in bytes; patch 02's rebase in ZiCopyU) *)
  Definition inflateCopy_stmtU : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv pd : Z) (errv : word) (z : zstrm) (ist : inflate_state) (pdj : list byte),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      srep_inf m (bmap (d_blocks d) LBL) HA pv z ist ->
      InflateCarReq.CARw ist ->   (*                   (            's        (A)): the ORIGINAL inflateCopy (driver patch 02
                                     dropped) rebases distcode under LENCODE's range test; that is the model's copy row
                                     only when lencode is dynamic exactly when distcode is: InflateTabSame.tab_same, the
                                     first half of CARw's fourth conjunct (InflateCarTabs.carw_tabs). The arm reads CARw
                                     from the slot (LibRepP.zt_slot_ok_carw), as for inflateSync and inflateReset2 *)
      rw_cells psegs m pd [CB (Z.to_nat ZSTRM_SIZE') pdj] -> pd mod 8 = 0 -> 0 < pd -> rclient_range (LB ++ LBL) (bv_unsigned sp) pd ZSTRM_SIZE' ->
      (pd + ZSTRM_SIZE' <= AddrU.img_lo \/ AddrU.img_hi <= pd) ->   (* r13, ZI_COPY G3: dest outside the image *)
      pd + ZSTRM_SIZE' <= ab ->
      (exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b) ->
      (forall a, pd <= a < pd + ZSTRM_SIZE' -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      (* zlib 1.4 (                 , board       ): the row is Api14.inflateCopy14_m (1.3.1: InflateApi2.inflateCopy_m) *)
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => Api14.inflateCopy14_m hk ist) d) st
        (fun r st' ms' => let '(res, d') := r in let '(od, rcv) := res in
           zi_hook_post (fun a => (pd <= a < pd + ZSTRM_SIZE') \/ HookU.hook_X a) d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st'
             (fun m' L' nb fr => fr = []
                /\ srep_inf m' L' HA pv z ist
                /\ match od with
                   | Some dd => rcv = Z_OK /\ Permutation (map fst nb) (inf_blks dd) /\ srep_inf m' L' HA pd z dd /\ is_head dd = is_head ist
                   (* zlib 1.4 (                 ; `sd s0,56(a0)` at inflateCopy + 0x10c on every failure path with
                      dest <> NULL): a failed copy stores dest->state = NULL, so dest keeps 112 writable bytes, not
                      its old ones (1.3.1: `rw_cells .. pdj`) *)
                   | None => rcv <> Z_OK /\ nb = [] /\ exists pdj', rw_cells psegs m' pd [CB (Z.to_nat ZSTRM_SIZE') pdj']
                   end)
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pd) (Z_to_bv 64 pv) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 U_INFLATECOPY) fc None m (seg_rom psegs)).

  (** inflateInit_(strm = pv, "1.3.1", 112), OP_INF_NEW's plain path (              ): on b021314 a whole function (the
      version / size checks, then inflateInit2_'s body inlined), not a tail call. THE MODEL is op_inf_new's with plain set:
      [zliftD .. (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) DEF_WBITS) d]; the shape is
      ZiStmtDU.inflateInit2_stmtU's with windowBits = DEF_WBITS. *)
  Definition inflateInit__stmtU : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab pv : Z) (errv : word),
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> aef_cells psegs PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZI_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZI_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
      rw_cells psegs m pv fresh_zstream_cells' -> pv mod 8 = 0 -> 0 < pv ->
      ((exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b)
       \/ (bv_unsigned sp <= pv /\ pv + ZSTRM_SIZE' <= ab)) ->
      pv + ZSTRM_SIZE' <= ab ->
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) DEF_WBITS) d) st
        (fun r st' ms' => let '(res, d') := r in let '(os, zr) := res in
           exists (t0' t1' t2' a1 a2 a3 a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word)
                  (nb : list (N * (bptr * Z))) (NL : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegs)
             /\ frm0 fc'
             /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS
             /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
             /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st
             /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
             /\ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m'
             /\ -2^31 <= zr_rc zr < 2^31
             /\ match os with
                | Some ist => zr_rc zr = Z_OK /\ Permutation (map fst nb) (inf_blks ist)
                              /\ srep_inf m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0
                | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegs m' pv fresh_zstream_cells'
                          /\ exists ma, ZRepU.zmsgU (zs_msg (zr_strm zr)) = Some ma
                                       /\ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)]
                end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 U_ZLIB_VERSION_STR') (Z_to_bv 64 ZSTRM_SIZE') a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 U_INFLATEINIT_) fc None m (seg_rom psegs)).

  (** the record the inflate arms take as ONE hypothesis, next to ZiStmtDU.zi_libDU *)
  Record zi_lib2DU : Prop := mkZiLib2DU {
    zi2_inflate : inflate_stmtU;
    zi2_reset2 : inflateReset2_stmtU;
    zi2_setdict : inflateSetDictionary_stmtU;
    zi2_getheader : inflateGetHeader_stmtU;
    zi2_sync : inflateSync_stmtU;
    zi2_copy : inflateCopy_stmtU;
    zi2_init_ : inflateInit__stmtU;
    zi2_reset : inflateReset_stmtU   (* zlib 1.4: inflateReset is hooked; was ZiStmtDU.zi_libDU's zi_reset *)
  }.
End ZiStmt2DU.
