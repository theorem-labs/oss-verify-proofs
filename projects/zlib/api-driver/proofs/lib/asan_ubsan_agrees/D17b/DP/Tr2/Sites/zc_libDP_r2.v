(*                            ; 11-15                                     (Record zc_libDP at :256; the 11-15 arm 1 hypothesis ZC,
   D17b/DP/Sp/P_compressO.v:99). *)
(* SITE zc_libDP_r2 (              ): the 11-15 ZcStmtDP text carried to r2. The ONLY change: prelro_cells0 is taken from
   D17b/DP/Tr2/ArmStmtP (r2 vocabulary; the same definition body as the 11-15 D17b/DslSpec/ArmStmtP). The entry pcs come from
   the r2 address table D17b/DP/AddrP (f_compress2, f_compress, f_uncompress2, f_uncompress), the image is r2's DPImg. Statements
   only. Use as a Section hypothesis  zc_libDP_r2 : zc_libDP  (Import this module). Proof owner:         *)
(* unit-d            (            's               on unit-d's ZC fit points,                             ): the P twins
   of ZcStmtDU's three premises. compress2_stmtP / compress_stmtP: ArmStmtP.prelro_cells0 m and the destination outside
   the image; uncompress2_stmtP: the destination outside the image and the 4 zero bytes below the source. Also the
   write windows below ab (dst + dlen, dlc + 8, slc + 8) and, for the compress statements, src + |inb| <= ab and the
   byte below the             client range from src - 1, dst apart from [src - 1, src + |inb|) (                   ,
         ; E7.0c's input clause). P_a1 / P_a2 discharge them.
   r2 (mmap-port           , ZC_P; unit-d's ZcStmtDU r2 lines, ruled by                     /        /       ): the
   length cells and the source outside the image (compress2 writes *destLen in its prologue, uncompress2 both cells
   at its end, and the init calls bump          's tick counter), and for the compress statements dest's client
   range from dst - 1 and the source's end apart from dst - 1 (E7.0e: deflate's output clause takes the byte below
   next_out, which is dest on the first call).
   r3 (mmap-port           , unit-d's ZcStmtDU r3 lines, ruled by                     /        /       ): uncompress2_stmtP
   only. zlength inb + 4 < 2^31 and 0 <= dlen < 2^31 (car_inflate / INF_STUCK need the padded input bound, and the inflate
   statements narrow to 2^31; uncompress2's first call gets the whole source and room), and the source's client range,
   its apartness from dst and dlc and its image clause all start at src - 4 (the first inflate call takes
   PRIME_UNDERFLOW's zeros case, so the 4 bytes below the source must survive the prologue, inflateInit_ and the call's
   output). And ArmStmtP.prelro_cells0 m, where compress2_stmtP has it (                     inflate r13 takes it at
   every call).
   compress2_stmtP / compress_stmtP stay at r2.
   r4 (mmap-port           , INFL_IN_AB,                    ): uncompress2_stmtP gains src + |inb| <= ab beside
   slc + 8 <= ab, as compress2_stmtP has it; the inflate calls take inp + |inb| <= ab from it.
   r5 (mmap-port           , DEFL_BUF_2P31,                    ): compress2_stmtP / compress_stmtP narrow to
   zlength inb < 2^31 and 0 <= dlen < 2^31, uncompress2's bounds, so every deflate call they make is inside the narrowed
   deflate statement (avail_in = min(sourceLen, UINT_MAX), avail_out = min(left, UINT_MAX)). *)
(* mmap-port            r2: zc_libDP gains compress_stmtP (appended last): plain compress is a separate copy of compress2's body,
   which plain arm 1 calls on its flag-clear branch (r1 = laid 6f4f039a had only compress2 / uncompress2). Plain uncompress is a
   16-byte wrapper over uncompress2 (slc = its frame word), walked by the arm over uncompress2_stmtP: no statement for it.
   r1 header follows.
   mmap-port             the PLAIN twin of the UBSan compress statements (zc_libDP: compress2_stmtP, uncompress2_stmtP),
   STATEMENTS ONLY (            's              ; ledger row ZC_P_STMT). Made by             's                   (the UBSan
   address table, image and frame modules and names replaced by their plain twins) plus the stack constant, the record and the
   section renamed; script                       The statements are build-independent apart from the entry pcs: the same
   stack allowance, ticks, footprint zcX and post. The proofs stay with the UBSan owners (B3 / unit E). *)
(* [comment removed for export]
















 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate InflateHead.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the P build's address table: qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require ArmStmtP.   (* prelro_cells0: qualified only (r2: Tr2/ArmStmtP, the same body) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ZHooksD DslMonad DslPrimD DslZlibD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** entry pcs on plain, from the table *)
Definition P_COMPRESS2 : Z := AddrP.f_compress2.
Definition P_COMPRESS : Z := AddrP.f_compress.
Definition P_UNCOMPRESS2 : Z := AddrP.f_uncompress2.
Definition P_UNCOMPRESS : Z := AddrP.f_uncompress.
(** stack the one-shot entry points may use below their entry sp (generous: deflate's chain is < 3 KiB) *)
Definition ZC_STACK_P : Z := 32768.
(** schedule ticks one call consumes at most (deflateInit2_: state, window, prev, head, pending_buf; inflateInit2_ + window: 2) *)
Definition ZC_TICKS : Z := 5.

Section ZcStmtDP.
  Context {rc : runConstT}.

  (** what the call may write among the caller-visible addresses: the destination bytes, the length cell(s),          's tick counter *)
  Definition zcX (dst dcap dlc slc : Z) (a : Z) : Prop :=
    (dst <= a < dst + dcap) \/ (dlc <= a < dlc + 8) \/ (slc <> 0 /\ slc <= a < slc + 8) \/ (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12).

  (** the common return shape: ABI return to [ra] with the callee-saved registers, a0 = rc; the caller's heap list intact; stdout
      untouched; the D-state moved in the tick counter only; the destination holds [out] then junk; the length cell(s) rewritten *)
  Definition zc_post (d : DS) (st : PState) (LB : list block) (m : mem) (lo ab dst dcap dlc slc : Z)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (rcv : Z) (out : list Z) (dlen' slen' : Z) (d' : DS) (st' : PState) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (junk' : list byte),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc'
      /\ RHEAP st' LB m' /\ ps_so st' = ps_so st
      /\ d' = sd_alloc_n d (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZC_TICKS
      /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d'
      /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
      /\ zlength out <= dcap /\ Forall (fun b => 0 <= b < 256) out
      /\ rw_cells psegs m' dst [CB (length out) (to_bytes out); CB (Z.to_nat (dcap - zlength out)) junk']
      /\ rw_cells psegs m' dlc [C8 (Z_to_bv 64 dlen')]
      /\ (slc <> 0 -> rw_cells psegs m' slc [C8 (Z_to_bv 64 slen')])
      /\ rpres LB (bv_unsigned sp) (zcX dst dcap dlc slc) m m'
      (* the scalars the arm prints / copies by: C's int return, *destLen = the bytes written, *sourceLen consumed *)
      /\ -2^31 <= rcv < 2^31 /\ dlen' = zlength out /\ 0 <= slen' < 2^64.

  (** zlib 1.4 (model move M3,                  ): uncompress2's return shape. It is [zc_post] but for the line on
      *destLen: 1.4's uncompress2_z leaves *destLen alone when inflateInit fails (rc <> 0, no output, *destLen =
      dlen; the 1.3.1 code had zeroed it), so [dlen' = zlength out] holds under rc = 0 only, which is the one path
      on which the arm reads *destLen; beside it the range the arm's frame cell needs. compress2 / compress keep
      [zc_post]. (                        is the UBSan twin.) *)
  Definition zc_postu (d : DS) (st : PState) (LB : list block) (m : mem) (lo ab dst dcap dlc slc : Z)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (rcv : Z) (out : list Z) (dlen' slen' : Z) (d' : DS) (st' : PState) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (junk' : list byte),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc'
      /\ RHEAP st' LB m' /\ ps_so st' = ps_so st
      /\ d' = sd_alloc_n d (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZC_TICKS
      /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d'
      /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
      /\ zlength out <= dcap /\ Forall (fun b => 0 <= b < 256) out
      /\ rw_cells psegs m' dst [CB (length out) (to_bytes out); CB (Z.to_nat (dcap - zlength out)) junk']
      /\ rw_cells psegs m' dlc [C8 (Z_to_bv 64 dlen')]
      /\ (slc <> 0 -> rw_cells psegs m' slc [C8 (Z_to_bv 64 slen')])
      /\ rpres LB (bv_unsigned sp) (zcX dst dcap dlc slc) m m'
      /\ -2^31 <= rcv < 2^31 /\ (rcv = 0 -> dlen' = zlength out) /\ 0 <= dlen' <= dcap /\ 0 <= slen' < 2^64.

  (** compress2(dest = dst, destLen = dlc, source = src, sourceLen = |inb|, level): THE MODEL is
      [zliftD raw_malloc raw_free req_zc G0 (fun hk => compress2_m hk dlen inb level) d] (gs DslSpec/ZArmsD.opD_compress) *)
  Definition compress2_stmtP : Prop :=
    forall (d : DS) (st : PState) (LB : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab dst dlc src dlen level : Z) (inb : list Z) (junk : list byte) (errv : word),
      (* the heap, the allocator's statics,          's statics, the stack *)
      RHEAP st LB m -> aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZC_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      (* the D-state fields the hooks read / bump *)
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZC_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      (* the arguments *)
      bytes_at psegs m src (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 < src ->
      rw_cells psegs m dst [CB (Z.to_nat dlen) junk] -> 0 <= dlen < 2^31 -> 0 < dst ->
      rw_cells psegs m dlc [C8 (Z_to_bv 64 dlen)] -> dlc mod 8 = 0 ->
      -1 <= level <= 9 ->
      (* all three are the caller's (so the allocator inside leaves them alone), pairwise apart *)
      rclient_range LB (bv_unsigned sp) (src - 1) (zlength inb + 1) -> rclient_range LB (bv_unsigned sp) (dst - 1) (dlen + 1) ->
      rclient_range LB (bv_unsigned sp) dlc 8 ->
      (src + zlength inb <= dst - 1 \/ dst + dlen <= src - 1) -> (dlc + 8 <= dst \/ dst + dlen <= dlc) -> (dlc + 8 <= src \/ src + zlength inb <= dlc) ->
      ArmStmtP.prelro_cells0 m -> (dst + dlen <= AddrP.img_lo \/ AddrP.img_hi <= dst) ->
      (dlc + 8 <= AddrP.img_lo \/ AddrP.img_hi <= dlc) -> (src + zlength inb <= AddrP.img_lo \/ AddrP.img_hi <= src) ->
      dst + dlen <= ab -> dlc + 8 <= ab -> src + zlength inb <= ab ->
      implM psegs (zliftD raw_malloc raw_free req_zc G0 (fun hk => Deflate.compress2_m hk dlen inb level) d) st
        (fun r st' ms' => let '(res, d') := r in let '(rcv, out, dlen') := res in
                          zc_post d st LB m lo ab dst dlen dlc 0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rcv out dlen' 0 d' st' ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 dlc) (Z_to_bv 64 src) (Z_to_bv 64 (zlength inb)) (Z_to_bv 64 level) a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 P_COMPRESS2) fc None m (seg_rom psegs)).

  (** uncompress2(dest = dst, destLen = dlc, source = src, sourceLen = slc): THE MODEL is
      [zliftD raw_malloc raw_free req_zc G0 (fun hk => uncompress2_hm ivar_16 hk dlen inb |inb|) d] (gs DslSpec/ZArmsD.opD_uncompress);
      [slc] may sit AT the entry sp (the uncompress wrapper's own frame word) *)
  Definition uncompress2_stmtP : Prop :=
    forall (d : DS) (st : PState) (LB : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab dst dlc src slc dlen : Z) (inb : list Z) (junk : list byte) (errv : word),
      RHEAP st LB m -> aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZC_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZC_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      bytes_at psegs m src (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 -> 0 < src ->
      rw_cells psegs m dst [CB (Z.to_nat dlen) junk] -> 0 <= dlen < 2^31 -> 0 < dst ->
      rw_cells psegs m dlc [C8 (Z_to_bv 64 dlen)] -> dlc mod 8 = 0 ->
      rw_cells psegs m slc [C8 (Z_to_bv 64 (zlength inb))] -> slc mod 8 = 0 -> 0 < slc ->
      rclient_range LB (bv_unsigned sp) (src - 4) (zlength inb + 4) -> rclient_range LB (bv_unsigned sp) dst dlen ->
      rclient_range LB (bv_unsigned sp) dlc 8 -> rclient_range LB (bv_unsigned sp) slc 8 ->
      (src + zlength inb <= dst \/ dst + dlen <= src - 4) -> (dlc + 8 <= dst \/ dst + dlen <= dlc) -> (dlc + 8 <= src - 4 \/ src + zlength inb <= dlc) ->
      (slc + 8 <= dst \/ dst + dlen <= slc) -> (slc + 8 <= src \/ src + zlength inb <= slc) -> (slc + 8 <= dlc \/ dlc + 8 <= slc) ->
      ArmStmtP.prelro_cells0 m -> (dst + dlen <= AddrP.img_lo \/ AddrP.img_hi <= dst) -> bytes_at psegs m (src - 4) (to_bytes [0; 0; 0; 0]) ->
      (dlc + 8 <= AddrP.img_lo \/ AddrP.img_hi <= dlc) -> (slc + 8 <= AddrP.img_lo \/ AddrP.img_hi <= slc) ->
      (src + zlength inb <= AddrP.img_lo \/ AddrP.img_hi <= src - 4) ->
      dst + dlen <= ab -> dlc + 8 <= ab -> slc + 8 <= ab -> src + zlength inb <= ab ->
      implM psegs (zliftD raw_malloc raw_free req_zc G0 (fun hk => InflateHead.uncompress2_hm ivar_16 hk dlen inb (zlength inb)) d) st
        (fun r st' ms' => let '(res, d') := r in let '(res3, slen') := res in let '(rcv, out, dlen') := res3 in
                          zc_postu d st LB m lo ab dst dlen dlc slc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rcv out dlen' slen' d' st' ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 dlc) (Z_to_bv 64 src) (Z_to_bv 64 slc) a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 P_UNCOMPRESS2) fc None m (seg_rom psegs)).

  (** compress(dest = dst, destLen = dlc, source = src, sourceLen = |inb|) (r2,           ): on plain a SEPARATE function, a copy
      of compress2's body at level Z_DEFAULT_COMPRESSION (the ubsan build tail-calls compress2 with a4 = -1, so its arm 1 needs no
      such statement); THE MODEL is [zliftD raw_malloc raw_free req_zc G0 (fun hk => compress_m hk dlen inb) d], gs's flag-clear
      branch of DslSpec/ZArmsD.opD_compress (compress_m = compress2_m at Z_DEFAULT_COMPRESSION by definition). The premises
      and the post are compress2_stmtP's without the level. *)
  Definition compress_stmtP : Prop :=
    forall (d : DS) (st : PState) (LB : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab dst dlc src dlen : Z) (inb : list Z) (junk : list byte) (errv : word),
      RHEAP st LB m -> aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZC_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZC_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      bytes_at psegs m src (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 < src ->
      rw_cells psegs m dst [CB (Z.to_nat dlen) junk] -> 0 <= dlen < 2^31 -> 0 < dst ->
      rw_cells psegs m dlc [C8 (Z_to_bv 64 dlen)] -> dlc mod 8 = 0 ->
      rclient_range LB (bv_unsigned sp) (src - 1) (zlength inb + 1) -> rclient_range LB (bv_unsigned sp) (dst - 1) (dlen + 1) ->
      rclient_range LB (bv_unsigned sp) dlc 8 ->
      (src + zlength inb <= dst - 1 \/ dst + dlen <= src - 1) -> (dlc + 8 <= dst \/ dst + dlen <= dlc) -> (dlc + 8 <= src \/ src + zlength inb <= dlc) ->
      ArmStmtP.prelro_cells0 m -> (dst + dlen <= AddrP.img_lo \/ AddrP.img_hi <= dst) ->
      (dlc + 8 <= AddrP.img_lo \/ AddrP.img_hi <= dlc) -> (src + zlength inb <= AddrP.img_lo \/ AddrP.img_hi <= src) ->
      dst + dlen <= ab -> dlc + 8 <= ab -> src + zlength inb <= ab ->
      implM psegs (zliftD raw_malloc raw_free req_zc G0 (fun hk => Deflate.compress_m hk dlen inb) d) st
        (fun r st' ms' => let '(res, d') := r in let '(rcv, out, dlen') := res in
                          zc_post d st LB m lo ab dst dlen dlc 0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rcv out dlen' 0 d' st' ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 dlc) (Z_to_bv 64 src) (Z_to_bv 64 (zlength inb)) a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 P_COMPRESS) fc None m (seg_rom psegs)).

  (** zlib 1.4 (      ,           ): uncompress(dest = dst, destLen = dlc, source = src, sourceLen = |inb| BY VALUE in
      a3). At 1.3.1 the driver image inlined uncompress's 16-byte wrapper into arm 2, and the arm's flag-clear branch
      took uncompress2_stmtP with [slc] at the wrapper's frame word; in the 1.4 image uncompress (AddrP.f_uncompress)
      is its own function over uncompress2_z with a 32-byte frame, so the arm calls it and there is no sourceLen cell
      of the caller's ([zc_post] at slc = 0). THE MODEL is the same uncompress2_hm at sourceLen = |inb|. Everything
      else is uncompress2_stmtP's text without its slc lines (                                is the UBSan twin). *)
  Definition uncompress_stmtP : Prop :=
    forall (d : DS) (st : PState) (LB : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab dst dlc src dlen : Z) (inb : list Z) (junk : list byte) (errv : word),
      RHEAP st LB m -> aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZC_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZC_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      bytes_at psegs m src (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 -> 0 < src ->
      rw_cells psegs m dst [CB (Z.to_nat dlen) junk] -> 0 <= dlen < 2^31 -> 0 < dst ->
      rw_cells psegs m dlc [C8 (Z_to_bv 64 dlen)] -> dlc mod 8 = 0 ->
      rclient_range LB (bv_unsigned sp) (src - 4) (zlength inb + 4) -> rclient_range LB (bv_unsigned sp) dst dlen ->
      rclient_range LB (bv_unsigned sp) dlc 8 ->
      (src + zlength inb <= dst \/ dst + dlen <= src - 4) -> (dlc + 8 <= dst \/ dst + dlen <= dlc) -> (dlc + 8 <= src - 4 \/ src + zlength inb <= dlc) ->
      ArmStmtP.prelro_cells0 m -> (dst + dlen <= AddrP.img_lo \/ AddrP.img_hi <= dst) -> bytes_at psegs m (src - 4) (to_bytes [0; 0; 0; 0]) ->
      (dlc + 8 <= AddrP.img_lo \/ AddrP.img_hi <= dlc) ->
      (src + zlength inb <= AddrP.img_lo \/ AddrP.img_hi <= src - 4) ->
      dst + dlen <= ab -> dlc + 8 <= ab -> src + zlength inb <= ab ->
      implM psegs (zliftD raw_malloc raw_free req_zc G0 (fun hk => InflateHead.uncompress2_hm ivar_16 hk dlen inb (zlength inb)) d) st
        (fun r st' ms' => let '(res, d') := r in let '(res3, slen') := res in let '(rcv, out, dlen') := res3 in
                          zc_postu d st LB m lo ab dst dlen dlc 0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rcv out dlen' slen' d' st' ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 dlc) (Z_to_bv 64 src) (Z_to_bv 64 (zlength inb)) a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 P_UNCOMPRESS) fc None m (seg_rom psegs)).

  (** the record the arms take as ONE hypothesis (r2: zc_compress appended; zlib 1.4: zc_uncompress appended last) *)
  Record zc_libDP : Prop := mkZcLibDP {
    zc_compress2 : compress2_stmtP;
    zc_uncompress2 : uncompress2_stmtP;
    zc_compress : compress_stmtP;
    zc_uncompress : uncompress_stmtP
  }.
End ZcStmtDP.
