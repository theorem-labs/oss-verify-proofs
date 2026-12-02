(*                            ; 11-15 source:                                                                        (Record
   zc_libDU; the 11-15 UBSan arm 1 hypothesis ZC, D17b/DU/Sp/A1.v:81). *)
(* SITE zc_libDP_r2, UBSan (DU) twin (        R3,    ,    ,    ;        asked for it       ; tree path
   D17b/DU/Tr2/Sites/zc_libDP_r2.v, module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.zc_libDP_r2). The 11-15
   ZcStmtDU text carried to r2. The ONLY change, as in the plain twin                             (         ,         ):
   the relro clause is taken from the r2 UBSan vocabulary D17b/DU/Tr2/ArmStmtP (prelro_cells0: forall a, PRELRO_LO <= a <
   PRELRO_HI -> m (wz a) = None with PRELRO_LO = AddrU.seg2_lo, PRELRO_HI = AddrU.a___init_ssp_1 (D17b/DU/RDriver_iface.v:51-52),
   the same body and the same bounds as the 11-15 ArmStmtU.urelro_cells0 (D17b/DslSpec/ArmStmtU.v:83-85)). The entry pcs come
   from the r2 UBSan address table D17b/DU/AddrU (f_compress2, f_compress, f_uncompress2, f_uncompress), the image is r2's
   DUImg. The record and statement names are the 11-15 ones (zc_libDU, compress2_stmtU, compress_stmtU, uncompress2_stmtU,
   uncompress_stmtU, zc_post, zc_postu, zcX). Statements only. Proof owner:        
   r2 code check (symbol + offset,           dis/compress.dis): compress+0x0..+0x48 is the 1.4 wrapper this text describes
   (frame 32, the UBSan NULL / alignment guards on destLen -> unimp at +0x48, *destLen copied to a frame word, li a4,-1,
   jal compress2_z, the word copied back). The other three entry points are       's to check (BYTECMP,    ).
   Use as a Section hypothesis  ZC : zc_libDU  (Import this module). *)
(* unit-d            (            's               on unit-d's ZC fit points,                             ): three
   premises the callee contracts take at compress2's / uncompress2's calls. compress2: ArmStmtP.prelro_cells0 m
   (deflateInit2_ / deflate read configuration_table in .data.rel.ro). Both: the destination outside the image
   (deflate_stmtU / inflate_stmtU take it for next_out). uncompress2: the 4 bytes below the source are zero (inflate_stmtU's
   PRIME_UNDERFLOW pad; dsl.c's sc_in payload sits on its arena chain header, whose size cell is below 2^32). Also
   (                   ): every write window below ab (dst + dlen, dlc + 8, uncompress2's slc + 8), for the post's
   rauxv_ok; and for compress2, src + |inb| <= ab and the byte below the source (                     E7.0c's input
   clause reads [next_in - 1, next_in + avail_in); compress2's first call has next_in = src, its last ones the last
   source byte below next_in): the client range from src - 1, and dst apart from [src - 1, src + |inb|).
   The arms (A1 / A2) discharge them from facts they hold.
   r2 (unit-d       ,                               ): the length cells outside the image, as dest already is
   (compress2 writes *destLen in its prologue, uncompress2 writes both cells at its end; an image static there could
   be .data.rel.ro or          's statics). The arms pass stack locals. And (                   , E7.0e's output byte
   below,                            ): compress2's dest client range from dst - 1, and the source's end apart from
   dst - 1 (compress2's first deflate call has next_out = dest). And (unit-d       ,                           ): the
   source outside the image too (the init calls bump          's tick counter, an image client static).
   r3 (                   ,                           ; uncompress2 only): the 4 zero bytes below the source must reach
   the first inflate call (PRIME_UNDERFLOW's zero case), so the source's client range, its apartness from dst and dlc,
   and its image clause start at src - 4; and |inb| + 4 < 2^31, dlen < 2^31 (                     the inflate
   statements' 2^31 bounds, J6U's call layer, since the first call gets the whole source and room); and
   ArmStmtP.prelro_cells0 m (                     inflate r13 takes it at every call), in compress2's place.
   r4 (mmap-port            for unit-d, INFL_IN_AB,                     /          ; uncompress2 only): src + |inb| <= ab
   beside slc + 8 <= ab, as compress2_stmtU has it; the inflate calls take inp + |inb| <= ab from it.
   r5 (mmap-port            for the   's        change, DEFL_BUF_2P31,                    ): compress2_stmtU narrows to
   zlength inb < 2^31 and 0 <= dlen < 2^31, uncompress2's bounds, so every deflate call it makes is inside the narrowed
   deflate statement (ZcStmtDP r5's lines on U). *)
(* ADDRESS-TABLE FORM (Part D M2,                        ): every address comes from the per-build table AddrU (M0), so a
   rebuild means regenerating AddrU, not editing this file. Converted from the kit's relocated text (md5         ); the
   statements are unchanged but for their entry pcs. The kit's relocation law put U_UNCOMPRESS2 / U_UNCOMPRESS 0x64 past
   uncompress2 / uncompress on the issued image (uncompress2+0x64, zError+0x30); the table gives the entries. *)
(* [comment removed for export]
















 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate InflateHead.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require ArmStmtP.   (* prelro_cells0: qualified only (r2 UBSan vocabulary) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ZHooksD DslMonad DslPrimD DslZlibD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** entry pcs on U, from the table *)
Definition U_COMPRESS2 : Z := AddrU.f_compress2.
Definition U_COMPRESS : Z := AddrU.f_compress.
Definition U_UNCOMPRESS2 : Z := AddrU.f_uncompress2.
Definition U_UNCOMPRESS : Z := AddrU.f_uncompress.
(** stack the one-shot entry points may use below their entry sp (generous: deflate's chain is < 3 KiB) *)
Definition ZC_STACK_U : Z := 32768.
(** schedule ticks one call consumes at most (deflateInit2_: state, window, prev, head, pending_buf; inflateInit2_ + window: 2) *)
Definition ZC_TICKS : Z := 5.

Section ZcStmtDU.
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
      /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d'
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
      [zc_post]. *)
  Definition zc_postu (d : DS) (st : PState) (LB : list block) (m : mem) (lo ab dst dcap dlc slc : Z)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (rcv : Z) (out : list Z) (dlen' slen' : Z) (d' : DS) (st' : PState) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (junk' : list byte),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc'
      /\ RHEAP st' LB m' /\ ps_so st' = ps_so st
      /\ d' = sd_alloc_n d (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZC_TICKS
      /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d'
      /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
      /\ zlength out <= dcap /\ Forall (fun b => 0 <= b < 256) out
      /\ rw_cells psegs m' dst [CB (length out) (to_bytes out); CB (Z.to_nat (dcap - zlength out)) junk']
      /\ rw_cells psegs m' dlc [C8 (Z_to_bv 64 dlen')]
      /\ (slc <> 0 -> rw_cells psegs m' slc [C8 (Z_to_bv 64 slen')])
      /\ rpres LB (bv_unsigned sp) (zcX dst dcap dlc slc) m m'
      /\ -2^31 <= rcv < 2^31 /\ (rcv = 0 -> dlen' = zlength out) /\ 0 <= dlen' <= dcap /\ 0 <= slen' < 2^64.

  (** compress2(dest = dst, destLen = dlc, source = src, sourceLen = |inb|, level): THE MODEL is
      [zliftD raw_malloc raw_free req_zc G0 (fun hk => compress2_m hk dlen inb level) d] (gs DslSpec/ZArmsD.opD_compress) *)
  Definition compress2_stmtU : Prop :=
    forall (d : DS) (st : PState) (LB : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab dst dlc src dlen level : Z) (inb : list Z) (junk : list byte) (errv : word),
      (* the heap, the allocator's statics,          's statics, the stack *)
      RHEAP st LB m -> allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZC_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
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
      ArmStmtP.prelro_cells0 m -> (dst + dlen <= AddrU.img_lo \/ AddrU.img_hi <= dst) ->
      (dlc + 8 <= AddrU.img_lo \/ AddrU.img_hi <= dlc) -> (src + zlength inb <= AddrU.img_lo \/ AddrU.img_hi <= src) ->
      dst + dlen <= ab -> dlc + 8 <= ab -> src + zlength inb <= ab ->
      implM psegs (zliftD raw_malloc raw_free req_zc G0 (fun hk => Deflate.compress2_m hk dlen inb level) d) st
        (fun r st' ms' => let '(res, d') := r in let '(rcv, out, dlen') := res in
                          zc_post d st LB m lo ab dst dlen dlc 0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rcv out dlen' 0 d' st' ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 dlc) (Z_to_bv 64 src) (Z_to_bv 64 (zlength inb)) (Z_to_bv 64 level) a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 U_COMPRESS2) fc None m (seg_rom psegs)).

  (** uncompress2(dest = dst, destLen = dlc, source = src, sourceLen = slc): THE MODEL is
      [zliftD raw_malloc raw_free req_zc G0 (fun hk => uncompress2_hm ivar_16 hk dlen inb |inb|) d] (gs DslSpec/ZArmsD.opD_uncompress);
      [slc] may sit AT the entry sp (the uncompress wrapper's own frame word) *)
  Definition uncompress2_stmtU : Prop :=
    forall (d : DS) (st : PState) (LB : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab dst dlc src slc dlen : Z) (inb : list Z) (junk : list byte) (errv : word),
      RHEAP st LB m -> allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZC_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZC_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      bytes_at psegs m src (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 -> 0 < src ->
      rw_cells psegs m dst [CB (Z.to_nat dlen) junk] -> 0 <= dlen < 2^31 -> 0 < dst ->
      rw_cells psegs m dlc [C8 (Z_to_bv 64 dlen)] -> dlc mod 8 = 0 ->
      rw_cells psegs m slc [C8 (Z_to_bv 64 (zlength inb))] -> slc mod 8 = 0 -> 0 < slc ->
      rclient_range LB (bv_unsigned sp) (src - 4) (zlength inb + 4) -> rclient_range LB (bv_unsigned sp) dst dlen ->
      rclient_range LB (bv_unsigned sp) dlc 8 -> rclient_range LB (bv_unsigned sp) slc 8 ->
      (src + zlength inb <= dst \/ dst + dlen <= src - 4) -> (dlc + 8 <= dst \/ dst + dlen <= dlc) ->
      (dlc + 8 <= src - 4 \/ src + zlength inb <= dlc) ->
      (slc + 8 <= dst \/ dst + dlen <= slc) -> (slc + 8 <= src \/ src + zlength inb <= slc) -> (slc + 8 <= dlc \/ dlc + 8 <= slc) ->
      ArmStmtP.prelro_cells0 m ->
      (dst + dlen <= AddrU.img_lo \/ AddrU.img_hi <= dst) -> bytes_at psegs m (src - 4) (to_bytes [0; 0; 0; 0]) ->
      (dlc + 8 <= AddrU.img_lo \/ AddrU.img_hi <= dlc) -> (slc + 8 <= AddrU.img_lo \/ AddrU.img_hi <= slc) ->
      (src + zlength inb <= AddrU.img_lo \/ AddrU.img_hi <= src - 4) ->
      dst + dlen <= ab -> dlc + 8 <= ab -> slc + 8 <= ab -> src + zlength inb <= ab ->
      implM psegs (zliftD raw_malloc raw_free req_zc G0 (fun hk => InflateHead.uncompress2_hm ivar_16 hk dlen inb (zlength inb)) d) st
        (fun r st' ms' => let '(res, d') := r in let '(res3, slen') := res in let '(rcv, out, dlen') := res3 in
                          zc_postu d st LB m lo ab dst dlen dlc slc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rcv out dlen' slen' d' st' ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 dlc) (Z_to_bv 64 src) (Z_to_bv 64 slc) a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 U_UNCOMPRESS2) fc None m (seg_rom psegs)).

  (** zlib 1.4 (      ,           ): compress(dest = dst, destLen = dlc, source = src, sourceLen = |inb|). At 1.3.1
      compress was an entry into compress2 with a4 = -1 (arm 1's flag-clear branch took compress2_stmtU at level -1); in
      the 1.4 image compress (AddrU.f_compress) is its own wrapper over compress2_z that sets the level itself, so a4 is
      no argument. THE MODEL is Deflate.compress_m (= compress2_m at Z_DEFAULT_COMPRESSION = -1 by definition), as P's
      ZcStmtDP.compress_stmtP. Everything else is compress2_stmtU's text. *)
  Definition compress_stmtU : Prop :=
    forall (d : DS) (st : PState) (LB : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab dst dlc src dlen : Z) (inb : list Z) (junk : list byte) (errv : word),
      RHEAP st LB m -> allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZC_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZC_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      bytes_at psegs m src (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 < src ->
      rw_cells psegs m dst [CB (Z.to_nat dlen) junk] -> 0 <= dlen < 2^31 -> 0 < dst ->
      rw_cells psegs m dlc [C8 (Z_to_bv 64 dlen)] -> dlc mod 8 = 0 ->
      rclient_range LB (bv_unsigned sp) (src - 1) (zlength inb + 1) -> rclient_range LB (bv_unsigned sp) (dst - 1) (dlen + 1) ->
      rclient_range LB (bv_unsigned sp) dlc 8 ->
      (src + zlength inb <= dst - 1 \/ dst + dlen <= src - 1) -> (dlc + 8 <= dst \/ dst + dlen <= dlc) -> (dlc + 8 <= src \/ src + zlength inb <= dlc) ->
      ArmStmtP.prelro_cells0 m -> (dst + dlen <= AddrU.img_lo \/ AddrU.img_hi <= dst) ->
      (dlc + 8 <= AddrU.img_lo \/ AddrU.img_hi <= dlc) -> (src + zlength inb <= AddrU.img_lo \/ AddrU.img_hi <= src) ->
      dst + dlen <= ab -> dlc + 8 <= ab -> src + zlength inb <= ab ->
      implM psegs (zliftD raw_malloc raw_free req_zc G0 (fun hk => Deflate.compress_m hk dlen inb) d) st
        (fun r st' ms' => let '(res, d') := r in let '(rcv, out, dlen') := res in
                          zc_post d st LB m lo ab dst dlen dlc 0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rcv out dlen' 0 d' st' ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 dlc) (Z_to_bv 64 src) (Z_to_bv 64 (zlength inb)) a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 U_COMPRESS) fc None m (seg_rom psegs)).

  (** zlib 1.4 (      ,           ): uncompress(dest = dst, destLen = dlc, source = src, sourceLen = |inb| BY VALUE in
      a3). At 1.3.1 the driver image inlined uncompress's 16-byte wrapper into arm 2, and the arm's flag-clear branch
      took uncompress2_stmtU with [slc] at the wrapper's frame word; in the 1.4 image uncompress (AddrU.f_uncompress)
      is its own function over uncompress2_z with a 32-byte frame, so the arm calls it and there is no sourceLen cell
      of the caller's ([zc_post] at slc = 0: no cell clause, no slc range in [zcX]). THE MODEL is the same
      uncompress2_hm at sourceLen = |inb| (ZArmsD.opD_uncompress has it on both branches; the consumed count [slen']
      is the model's, the code drops it). Everything else is uncompress2_stmtU's text without its slc lines. *)
  Definition uncompress_stmtU : Prop :=
    forall (d : DS) (st : PState) (LB : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab dst dlc src dlen : Z) (inb : list Z) (junk : list byte) (errv : word),
      RHEAP st LB m -> allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZC_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZC_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      bytes_at psegs m src (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 -> 0 < src ->
      rw_cells psegs m dst [CB (Z.to_nat dlen) junk] -> 0 <= dlen < 2^31 -> 0 < dst ->
      rw_cells psegs m dlc [C8 (Z_to_bv 64 dlen)] -> dlc mod 8 = 0 ->
      rclient_range LB (bv_unsigned sp) (src - 4) (zlength inb + 4) -> rclient_range LB (bv_unsigned sp) dst dlen ->
      rclient_range LB (bv_unsigned sp) dlc 8 ->
      (src + zlength inb <= dst \/ dst + dlen <= src - 4) -> (dlc + 8 <= dst \/ dst + dlen <= dlc) ->
      (dlc + 8 <= src - 4 \/ src + zlength inb <= dlc) ->
      ArmStmtP.prelro_cells0 m ->
      (dst + dlen <= AddrU.img_lo \/ AddrU.img_hi <= dst) -> bytes_at psegs m (src - 4) (to_bytes [0; 0; 0; 0]) ->
      (dlc + 8 <= AddrU.img_lo \/ AddrU.img_hi <= dlc) ->
      (src + zlength inb <= AddrU.img_lo \/ AddrU.img_hi <= src - 4) ->
      dst + dlen <= ab -> dlc + 8 <= ab -> src + zlength inb <= ab ->
      implM psegs (zliftD raw_malloc raw_free req_zc G0 (fun hk => InflateHead.uncompress2_hm ivar_16 hk dlen inb (zlength inb)) d) st
        (fun r st' ms' => let '(res, d') := r in let '(res3, slen') := res in let '(rcv, out, dlen') := res3 in
                          zc_postu d st LB m lo ab dst dlen dlc 0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rcv out dlen' slen' d' st' ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 dlc) (Z_to_bv 64 src) (Z_to_bv 64 (zlength inb)) a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 U_UNCOMPRESS) fc None m (seg_rom psegs)).

  (** the record the arms take as ONE hypothesis (zlib 1.4: + zc_compress, + zc_uncompress, LAST) *)
  Record zc_libDU : Prop := mkZcLibDU {
    zc_compress2 : compress2_stmtU;
    zc_uncompress2 : uncompress2_stmtU;
    zc_compress : compress_stmtU;
    zc_uncompress : uncompress_stmtU
  }.
End ZcStmtDU.
