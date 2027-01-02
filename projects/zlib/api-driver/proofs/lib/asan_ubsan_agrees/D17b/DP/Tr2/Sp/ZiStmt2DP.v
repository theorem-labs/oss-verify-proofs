(*                              r2 port (          ) of 11-15 D17b/DP/Zi/ZiStmt2DP.v (w2 md5         ): ONLY the
   From lines of the 11-15 vocabulary retargeted to Tr2 (D17b/DP/Tr2/{ArmStmtP, PSpFrame, LibRepP}, D17b/DP/Tr2/Sp/<Z module>);
   statements and names unchanged. Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZiStmt2DP. *)
(* pc-inflate (Part D,           ): THE P TWIN of                 r9 (team     's                  , registry row
   "P twins of the library call statements", inflate side): the same statements (inflate, inflateReset2,
   inflateSetDictionary, inflateGetHeader, inflateSync, inflateCopy, inflateInit_) and the record zi_lib2DP, on the
   graded {02, 13, 14} PLAIN build, made by                   from ZiStmt2DU r9, with the renames of
   ZiStmtDP's header (ZiStmtDU -> ZiStmtDP, zi_lib2DU -> zi_lib2DP).
   r3: regenerated from ZiStmt2DU r7 (out_cap = 0). r4: from r8 (the setdict premises, PRIME_UNDERFLOW, the output
   bytes). r5: from r9 (the create calls' header conjuncts; every z_stream-writing call takes the z_stream below ab;
   inflateSetDictionary's, inflateReset2's and inflateCopy's source z_stream lie in a block).
   Each earlier revision was exactly the generator's output.
   r6 (pc-inflate           ): ZiStmt2DU r10's edit by hand: inflateReset2's z_stream block is in LB (       ).
   r7: ZiStmt2DU r11's edit by hand: inflateGetHeader_stmtP's two ZI_GH premises, with ZtRepP's ranges_apart.
   r8: ZiStmt2DU r12's edit by hand: inflateInit__stmtP's z_stream in a block of LB ++ LBL.
   r9 (mmap-port           , ZI_COPY G3 ruled (A) by                    ): inflateCopy_stmtP's dest outside the image
   (inflate_stmtP's form for outp); without it pd may lie on dsl.c's statics (       ) and the post's           fails.
   r10 (pc-inflate           , the carrier window; ZiStmt2DU r13's edits by hand): inflateSync_stmtP takes
   InflateInvW.WCL ist and is_bits ist < 40 (set-16); inflate_stmtP takes InflateCarDef.CAR ist (            
           the P slot carries CAR as the U one does), the pristine relro (ArmStmtP.prelro_cells0), the z_stream's
   and the padded input's placement, and J6U's 2^31 bounds (                    /        /       ).
   STATEMENTS ONLY (no proof). The P walkers cite them as Section hypotheses, as the U arms cite ZiStmt2DU. *)
(*        (seat of             , on loan to             )             AN EDITION BY             's RULING (A) (driver
   patch 02 dropped: the ORIGINAL zlib 1.4 inflateCopy), the plain mirror of       's ZiStmt2DU edition          
               original-program tree's                                  NOT THE ROW OWNER's EDITION; UNREAD. ONE
   change: [inflateCopy_stmtP] takes ONE more premise, `InflateCarReq.CARw ist ->`, after its srep_inf line, placed
   as in [inflateSync_stmtP]. Who supplies it: arm 23's plain top, from the source slot's table invariant
   (LibRepP.zt_slot_ok_carw), through the plain generic copy tail's MK_PRE (form 2). Who proves the statement:
   ZiCopyL2P.zi_copy_P_ok (my edition). Every other statement here is byte for byte the source's. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtRepP.   (* r7: ranges_apart / head_ranges, ZI_GH (b) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.   (* INFL_HP_FITS H1: hfit *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the P build's address table: qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require ArmStmtP.   (* r10: prelro_cells0, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP.   (* hook_XP / zmsgP: ZdStmtDP.hook_XP / ZdStmtDP.zmsgP over AddrP *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZiStmtDP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** entry pcs on U, from the table *)
Definition P_INFLATE : Z := AddrP.f_inflate.
Definition P_INFLATERESET2 : Z := AddrP.f_inflateReset2.
Definition P_INFLATESETDICTIONARY : Z := AddrP.f_inflateSetDictionary.
Definition P_INFLATEGETHEADER : Z := AddrP.f_inflateGetHeader.
Definition P_INFLATESYNC : Z := AddrP.f_inflateSync.
Definition P_INFLATECOPY : Z := AddrP.f_inflateCopy.
Definition P_INFLATEINIT_ : Z := AddrP.f_inflateInit_.

(** schedule ticks a call may consume: inflate / inflateSetDictionary allocate at most the window; inflateCopy the state
    and the window *)
Definition ZI2_TICKS : Z := 2.

(** the four cursors of the z_stream at [pv] (ZdStmt2DU.zs_cursors's shape) *)
Definition zi_cursors (m : mem) (pv ni ai no ao : Z) : Prop :=
  rw_cells psegs m (pv + AddrP.o_z_stream__next_in) [C8 (Z_to_bv 64 ni)]
  /\ rw_cells psegs m (pv + AddrP.o_z_stream__avail_in) [C4 (Z_to_bv 64 ai)]
  /\ rw_cells psegs m (pv + AddrP.o_z_stream__next_out) [C8 (Z_to_bv 64 no)]
  /\ rw_cells psegs m (pv + AddrP.o_z_stream__avail_out) [C4 (Z_to_bv 64 ao)].

Section ZiStmt2DP.
  Context {rc : runConstT}.
  (** M2's representation predicate (LibRepP's Variable), as ZiStmtDP *)
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  (** the gz_header record at address [hp] (the struct and its extra / name / comment buffers), and its footprint *)
  Variable hrep : mem -> (Z -> option Z) -> Z -> gz_header -> Prop.
  Variable hfp : (Z -> option Z) -> Z -> gz_header -> Z -> Prop.

  (** ZiStmtDP.zi_pure_post with one more fact [P] about the final memory *)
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
    \/ ZdStmtDP.hook_XP a.

  (** the heap / hook PRE every allocating call shares (inflateInit2_stmtP's, with ZI_STACK_P and ZI2_TICKS) *)
  Definition zi_hook_pre (d : DS) (st : PState) (LB LBL : list block) (m : mem) (errv ra sp tp : word) (fc : bv 32)
      (lo ab : Z) : Prop :=
    RHEAP st (LB ++ LBL) m /\ lbl_rel (d_blocks d) LBL /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m d
    /\ rw_cells psegs m RERRNO [C4 errv] /\ rauxv_ok m ab /\ mem_inv psegs m
    /\ stk psegs m lo (bv_unsigned sp) /\ ATOP <= lo /\ lo + ZI_STACK_P <= bv_unsigned sp /\ bv_unsigned sp <= ab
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
  Definition inflate_stmtP : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv flush inp outp out_cap hp : Z) (errv : word)
           (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : gz_header) (junk : list byte),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      srep_inf m (bmap (d_blocks d) LBL) HA pv z ist -> head_at HA ist hp -> (hp <> 0 -> hrep m HA (is_head ist) hd) ->
      (* INFL_HP_FITS (                   ; H2               FINAL, ruled       ): the header's fit, placement and apartness *)
      (is_head ist <> 0 -> ZiHdKept.hfit hd) ->
      (is_head ist <> 0 -> forall r, In r (ZtRepP.head_ranges HA (is_head ist, hd)) ->
           rclient_range LB (bv_unsigned sp) (fst r) (snd r) /\ wr_at psegs m (fst r) (snd r)
           /\ (fst r + snd r <= AddrP.img_lo \/ AddrP.img_hi <= fst r) /\ fst r + snd r <= ab) ->
      (is_head ist <> 0 -> ZtRepP.ranges_apart (ZtRepP.head_ranges HA (is_head ist, hd))) ->
      (is_head ist <> 0 -> forall a, hfp HA (is_head ist) hd a ->
           ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      InflateCarDef.CAR ist ->   (* the carrier (                   ): J6U's FL_ISAFE gets UIc from it *)
      (* r13 (                    /        /       ,       's fit points 3-5): the pristine relro, as the deflate
         statements; the z_stream placed as deflate_stmtU's; the bounds are J6U's (2^31) *)
      ArmStmtP.prelro_cells0 m ->
      0 < pv -> (pv + ZSTRM_SIZE' <= AddrP.img_lo \/ AddrP.img_hi <= pv) ->
      rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab ->
      zi_cursors m pv inp (zlength inb) outp out_cap ->
      bytes_at psegs m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      (* after an inflatePrime, inflate_fast may hand back up to 3 bytes below next_in and the slow path re-reads them
         (PRIME_UNDERFLOW);       's call layer pads with 4: they are zero (dsl: sc_in's arena header) *)
      bytes_at psegs m (inp - 4) (to_bytes [0; 0; 0; 0]) ->
      (* r13: the input with its 4 pad bytes: off the image, in a client block or the caller's stack, apart from
         the z_stream and the stream's blocks *)
      (inp + zlength inb <= AddrP.img_lo \/ AddrP.img_hi <= inp - 4) ->
      rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      inp + zlength inb <= ab ->   (* INFL_IN_AB (                   ): the input ends below the auxv data, as the output *)
      (forall a, inp - 4 <= a < inp + zlength inb ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      rw_cells psegs m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 ->
      0 < outp /\ (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
      outp + out_cap <= ab ->   (* INFL_OUT_AB (                   ): the output ends below the auxv data, as r9's z_stream *)
      Z_NO_FLUSH <= flush <= Z_TREES ->
      (* the buffers lie apart from the stream, from each other (the input with its 4 bytes below) and from the header
         record *)
      (forall a, outp <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)
         /\ (hp <> 0 -> ~ hfp HA (is_head ist) hd a) /\ ~ ZdStmtDP.hook_XP a) ->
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
            FR (Z_to_bv 64 P_INFLATE) fc None m (seg_rom psegs)).

  (** inflateReset2(strm = pv, windowBits = wb), OP_INF_RESET's third choice. THE MODEL
      [zliftD .. (fun hk => inflateReset2_m hk ist z wb) d] = (ist', z', rc). It frees the window when the window size
      changes ([fr] = the window's id then, else []); it allocates nothing. *)
  Definition inflateReset2_stmtP : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv wb : Z) (errv : word) (z : zstrm) (ist : inflate_state),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      srep_inf m (bmap (d_blocks d) LBL) HA pv z ist ->
      pv + ZSTRM_SIZE' <= ab ->
      (exists b, In b LB /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b) ->   (* r6: LB (       ) *)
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
            FR (Z_to_bv 64 P_INFLATERESET2) fc None m (seg_rom psegs)).

  (** inflateReset(strm = pv), OP_INF_RESET's first choice (which = 0), AT ZLIB 1.4 (                 , board
            ; it was ZiStmtDP's pure inflateReset_stmtP over InflateApi2.inflateReset_m). THE MODEL
      [zliftD .. (fun hk => InflateSync.inflateResetH_m hk ist z) d] = (ist', z', rc): zlib 1.4's inflateReset frees
      the window when wbits differs from the requested reqbits (and restores wbits and wrap), then resets as 1.3.1
      did. The shape is inflateReset2_stmtP's without windowBits: [fr] = the window's id when it is freed, else [];
      nothing is allocated. *)
  Definition inflateReset_stmtP : Prop :=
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
            FR (Z_to_bv 64 P_INFLATERESET) fc None m (seg_rom psegs)).

  (** inflateSetDictionary(strm = pv, dictionary = dp holding [dc], dictLength = |dc|), OP_INF_SETDICT (the staged
      sc_dict). THE MODEL [zliftD .. (fun hk => Inflate.inflateSetDictionary_m hk ist (mkZCall [] 0 z) dc) d] = (ist', zr);
      updatewindow may allocate the window (one grant) *)
  Definition inflateSetDictionary_stmtP : Prop :=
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
           zi_hook_post (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a \/ ZdStmtDP.hook_XP a) d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'
             (fun m' L' nb fr => fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
                /\ srep_inf m' L' HA pv (zr_strm zr) ist')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 (zlength dc)) a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATESETDICTIONARY) fc None m (seg_rom psegs)).

  (** inflateGetHeader(strm = pv, head = hp), OP_INF_HEADER: hp is the struct the driver filed under the new id [hid]
      (HA hid = Some hp), its record [h]. THE MODEL inflateGetHeader_m ist hid h = (ist', rcv, h'): the state keeps the
      id (srep_inf reads it as HA's address), the record gets done = 0. Pure (no hook) *)
  Definition inflateGetHeader_stmtP : Prop :=
    forall (st : PState) (LB : list block) (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32) (errv : word)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo ab pv hp hid : Z) (z : zstrm) (ist : inflate_state) (h : gz_header),
      zi_pure_pre srep_inf st LB L HA pv lo ab z ist m errv ra sp tp fc ->
      hid <> 0 -> HA hid = Some hp -> 0 < hp < 2^64 -> hrep m HA hid h ->
      (forall a, hfp HA hid h a -> ~ fp_strm pv a /\ ~ fp_blks L (inf_blks ist) a) ->
      (exists b, In b LB /\ blk_addr b <= hp /\ hp + 80 <= blk_addr b + blk_size b) ->
      ZtRepP.ranges_apart (ZtRepP.head_ranges HA (hid, h)) ->
      evt psegs
        (fun ms' => let '(ist_r, h') := InflateApi2.inflateGetHeader_m ist hid h in let '(ist', rcv) := ist_r in
           -2^31 <= rcv < 2^31
           /\ zi_pure_postP (fun a => X_state L ist a \/ hfp HA hid h a) st LB ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F
                L HA pv lo ab m rcv z ist' (fun m' => hrep m' HA hid h') ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 hp) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 P_INFLATEGETHEADER) fc None m (seg_rom psegs)).

  (** inflateSync(strm = pv), OP_INF_SYNC: next_in = inp holding [inb]; next_out / avail_out whatever [no] / [ao] the
      stream holds (inflateSync reads neither;               ). AT ZLIB 1.4 (                 , board       ; as
      DU/Zi/ZiStmt2DU) THE MODEL is HOOKED: [zliftD .. (fun hk => InflateSync.V14.inflateSync_m ivar_16 hk ist
      (mkZCall inb 0 z)) d] = (ist', zr): when the sync point is found, 1.4 runs its inflateReset (which frees the
      window when wbits differs from reqbits) and frees the window when wbits = 0; so the statement is over
      zliftD, in inflateReset_stmtP's shape ([fr] = the window's id when it is freed, nothing allocated), with the
      1.3.1 statement's premises and its facts on the consumed count and the cursors. (1.3.1: pure, over
      InflateSync.inflateSync_m.) *)
  Definition inflateSync_stmtP : Prop :=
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
      rclient_range LB (bv_unsigned sp) inp (zlength inb) ->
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
            FR (Z_to_bv 64 P_INFLATESYNC) fc None m (seg_rom psegs)).

  (** inflateCopy(dest = pd, source = pv), OP_INF_COPY: pd is a fresh z_stream from new_stream, in a client block. THE
      MODEL [zliftD .. (fun hk => inflateCopy_m hk ist) d] = (od, rcv). UNBALANCED like inflateInit2_stmtP: on Z_OK the
      grants stay (the copy's state, and its window when the source has one), the copy is represented at pd with the
      SOURCE's z_stream scalars (dsl.c files it as ZO_inf z dd), the source keeps its representation; otherwise the net
      grant is empty (a window refusal frees the state block) and pd is untouched. The machine side is layer 1
      (DU/Zi/ZiCopyWalkU.copy_walkU, the walk in bytes; patch 02's rebase in ZiCopyU) *)
  Definition inflateCopy_stmtP : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv pd : Z) (errv : word) (z : zstrm) (ist : inflate_state) (pdj : list byte),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      srep_inf m (bmap (d_blocks d) LBL) HA pv z ist ->
      InflateCarReq.CARw ist ->   (*                   (            's        (A), mirrored from       's ZiStmt2DU edition):
                                     the ORIGINAL inflateCopy (driver patch 02 dropped) rebases distcode under LENCODE's
                                     range test; that is the model's copy row only when lencode is dynamic exactly when
                                     distcode is (InflateTabSame.tab_same), which the carrier's table conjunct of CARw is
                                     to give. The arm reads CARw from the slot (LibRepP.zt_slot_ok_carw), as for
                                     inflateSync and inflateReset2 *)
      rw_cells psegs m pd [CB (Z.to_nat ZSTRM_SIZE') pdj] -> pd mod 8 = 0 -> 0 < pd -> rclient_range (LB ++ LBL) (bv_unsigned sp) pd ZSTRM_SIZE' ->
      (pd + ZSTRM_SIZE' <= AddrP.img_lo \/ AddrP.img_hi <= pd) ->
      pd + ZSTRM_SIZE' <= ab ->
      (exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b) ->
      (forall a, pd <= a < pd + ZSTRM_SIZE' -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      (* zlib 1.4 (                 , board       ): the row is Api14.inflateCopy14_m (1.3.1: InflateApi2.inflateCopy_m) *)
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => Api14.inflateCopy14_m hk ist) d) st
        (fun r st' ms' => let '(res, d') := r in let '(od, rcv) := res in
           zi_hook_post (fun a => (pd <= a < pd + ZSTRM_SIZE') \/ ZdStmtDP.hook_XP a) d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st'
             (fun m' L' nb fr => fr = []
                /\ srep_inf m' L' HA pv z ist
                /\ match od with
                   | Some dd => rcv = Z_OK /\ Permutation (map fst nb) (inf_blks dd) /\ srep_inf m' L' HA pd z dd /\ is_head dd = is_head ist
                   (* zlib 1.4 (                 ; `sd s0,56(a2)` at inflateCopy + 0xf8 on every failure path with
                      dest <> NULL): a failed copy stores dest->state = NULL, so dest keeps 112 writable bytes, not
                      its old ones (1.3.1: `rw_cells .. pdj`) *)
                   | None => rcv <> Z_OK /\ nb = [] /\ exists pdj', rw_cells psegs m' pd [CB (Z.to_nat ZSTRM_SIZE') pdj']
                   end)
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pd) (Z_to_bv 64 pv) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATECOPY) fc None m (seg_rom psegs)).

  (** inflateInit_(strm = pv, "1.3.1", 112), OP_INF_NEW's plain path (              ): on b021314 a whole function (the
      version / size checks, then inflateInit2_'s body inlined), not a tail call. THE MODEL is op_inf_new's with plain set:
      [zliftD .. (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) DEF_WBITS) d]; the shape is
      ZiStmtDP.inflateInit2_stmtP's with windowBits = DEF_WBITS. *)
  Definition inflateInit__stmtP : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab pv : Z) (errv : word),
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> aef_cells psegs PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZI_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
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
                          /\ exists ma, ZdStmtDP.zmsgP (zs_msg (zr_strm zr)) = Some ma
                                       /\ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)]
                end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 P_ZLIB_VERSION_STR') (Z_to_bv 64 ZSTRM_SIZE') a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATEINIT_) fc None m (seg_rom psegs)).

  (** the record the inflate arms take as ONE hypothesis, next to ZiStmtDP.zi_libDP *)
  Record zi_lib2DP : Prop := mkZiLib2DP {
    zi2_inflate : inflate_stmtP;
    zi2_reset2 : inflateReset2_stmtP;
    zi2_setdict : inflateSetDictionary_stmtP;
    zi2_getheader : inflateGetHeader_stmtP;
    zi2_sync : inflateSync_stmtP;
    zi2_copy : inflateCopy_stmtP;
    zi2_init_ : inflateInit__stmtP;
    zi2_reset : inflateReset_stmtP   (* zlib 1.4: inflateReset is hooked; was ZiStmtDP.zi_libDP's zi_reset *)
  }.
End ZiStmt2DP.
