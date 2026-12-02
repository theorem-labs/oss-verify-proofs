(*                        port of the 11-15 DU module to the r2 DU vocabulary (D17b/DU/Tr2/ArmStmtP for ArmStmtU, D17b.DU.Tr2.LibRepP for LibRepU,
   Tr2.Sp for the sibling zlib statement modules); urelro_cells0 -> prelro_cells0 (same body); statements and names otherwise
   unchanged. Edits: 1 x DslSpec Require ArmStmtU; 1 x DslSpec Require Import LibRepU; 1 x Zd Require Import ZdStmtDU; 1 x Zi Require HookU; 4 x ArmStmtU.urelro_cells0; 1 x LibRepU. qualified. *)
(*              (Part D A-lib,           ): DRAFT for             's fit check. The STATEMENTS of the nine deflate
   calls the deflate arms make that ZdStmtDU (deflateInit2_ / deflatePending / deflateBound) does not cover: deflate,
   deflateParams, deflateTune, deflateSetDictionary, deflateGetDictionary, deflateReset, deflateResetKeep,
   deflateSetHeader, deflatePrime, deflateCopy (team             item 4). Statements only, no proofs; the arm walkers
   take them as Section hypotheses (as arms 1 / 2 / 19 / 25 do with theirs). Same conventions as ZdStmtDU:
   - entries from the table (AddrU.f_<fn>), arguments in a0 .. a7 as dsl.c passes them;
   - the model call is the one ZArmsGen's arm makes, verbatim (DeflateGz.deflate_gm / deflateParams_pm with the header
     record of ds_gzhead, DeflateApi2.*_m, Deflate.deflateSetDictionary_m);
   - srep_def / trep are LibRepU's Variables, so the statements do not depend on M4's choice;
   - every call leaves the callee-saved registers, sp / gp / tp, F, and memory outside its footprint (the z_stream, the
     state's five blocks, the stack below sp, the buffers it writes) as they were: munch / wmono, as ZdStmtDU;
   - the four cursors (next_in / avail_in / next_out / avail_out) that dsl.c stores before a call are explicit cells on
     both sides (srep_def leaves them existential).
   deflateCopy allocates through the hooks, so it is an implM over zliftD, in deflateInit2_stmtU's shape.
   r3 fit-checked    (                   ). r4: deflateSetHeader's 0 < hid (ZRepU.gzh_addr r2); deflateCopy's
   destination is any 112 bytes (              ). r5 (              , section 4): deflateTune, deflateSetHeader and
   deflatePrime write only the state's blocks, so their write set is [blk_ivls L (def_blks ds)], without the z_stream
   (the arms then re-file the slot without a distinct-words fact). r6: deflate, deflateParams and deflateReset take
   ArmStmtP.prelro_cells0 m: they read deflate.c's configuration_table, which is in .data.rel.ro, through the overlay
   (deflate: the row's compress function; deflateParams: its function and sizes; deflateReset: lm_init's sizes).
   The table is read after the call's first stores, so the stores must miss .data.rel.ro: the same three calls take
   ATOP <= lo (the stack, as deflateInit2_stmtU) and the z_stream outside the image, in RHEAP's rblock_range form
   (pv + 112 <= AddrU.img_lo \/ AddrU.img_hi <= pv;                 a heap block may lie below the image).
   r6 also (              ): deflate and deflateParams take 0 <= out_cap (the driver may pass avail_out = 0; zlib then
   returns Z_BUF_ERROR, as deflate_gm does), the output buffer outside the image in the same form, and 0 < outp
   (deflate.c line 955 rejects a NULL next_out with Z_STREAM_ERROR, which the model does not see). r6 also: deflatePrime
   takes ds_pending ds = 0 when the state check passes (                     the guarded form; a rejected state
   returns before any write). Its bits go in at pending_buf[pending] (_tr_flush_bits, up to 4 bytes) while its room
   check looks at pending_out only, so with pending near the buffer's end the code writes past the buffer; dsl.c's
   OP_DEF_PRIME resets the stream whenever pending <> 0 before the call (ZArmsGen.op_def_prime). And
   deflateGetDictionary takes 0 < dp: the code skips the copy for a NULL dictionary, the model always returns the
   bytes, and the output cells alone do not exclude address 0 (wview reads the overlay first).
   r6g (            's               on unit-d's create-path fit point): deflateCopy's success branch also gives
   `ds_gzhead dd = ds_gzhead ds` (the copy duplicates the state), appended last, so the copy tails can file the new
   stream (rev3).
   r7 (E7.0,             's        yes): deflate and deflateParams take the patch-14x guard's no, in the arms' own words
   (arm 10: `dslp_deflate_bad gzh ds n_in cap flush = false`; arm 4: `dslp_params_flush .. = false \/ dslp_deflate_bad
   gzh ds 0 oc Z_BLOCK = false`): the whole-call contracts' compressor then sees a good window.
   r8 (E7.0c,                    ,                     /       ): deflate and deflateParams take the stack, the stream
   and the buffers below 2^63 (D6U's ZRH6u; the input strictly, its zrh_in), and deflate's input apartness covers the
   byte below inp (an empty input keeps its base out of every other region).
   r9 (E7.0d,                    ): deflateParams takes that trep does not read the free stack [lo, sp).
   r10 (E7.0e,                     +       ): r9's premise in the munch form (       's        find: its `forall a`
   over Z wraps), and the output apartness of deflate and deflateParams covers the byte below outp (an empty output
   keeps its base out of every other region, as r8's input).
   r11 (                   ): deflateCopy takes inflateCopy's four dest lines (G3, below ab, the source stream in a
   heap block, dest apart from the source stream and its blocks).
   r12 (E7.0f, E15 M4,                    ): deflate and deflateParams take HDRP of the stream's record
   (spec/zmodel/DeflateHdrpDef) and, for a non-NULL gzhead, the record's NUL / extra_len facts, and give HDRP of the
   result; deflateCopy's success branch also gives the copy's status / wrap / gzindex (option (a)).
   r13 (E7.0f r12b, E15 M1's call facts,                    ,               ): deflate takes that trep reads nothing
   deflate writes (r9's munch form over the stream and its blocks, the output with the byte below it, the free
   stack); deflateParams' r9 / r10 line is widened to the same list.
   r14 (               /       ,                    ): deflateSetDictionary takes 0 < dp (the code returns
   Z_STREAM_ERROR for a NULL dictionary before any read; the model never looks at the pointer) and
   dp + zlength d <= lo (the call's frames, adler32's 128 bytes and fill_window's, lie in the free stack, and
   DU_adler32_stmt reads its payload below its frame; the driver's sc_dict is an arena block).
   r15 (               /       ,                     /       ): deflateSetDictionary calls fill_window, an E1 callee,
   so it takes deflateParams' four E1 environment lines (ATOP <= lo, the stream off the image, sp and the stream below
   2^63), and its dictionary clause starts at dp - 1 (fill_window keeps (next_in, 0) apart even for an empty
   dictionary), as E7.0c did for deflate's input.
   r16 (                   ,                    , ledger DEFL_BUF_2P31): deflate's input length and out_cap, and
   deflateParams' out_cap, are below 2^31 (the run instance's SAFE, Defl6h_M.dliveh, needs avail_in / avail_out below
   2^31; the driver's buffers are far smaller), as the inflate statements at         *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate InflateHead.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require HookU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require ArmStmtP.   (* urelro_cells0 (r6): qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.   (* patch C1 (       ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.   (* r7: the patch-14x guards (qualified only) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateApi2 GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateHdrpDef.   (* r12 (E7.0f): HDRP, qualified only *)
(* zlib 1.4 (                 ; STATEMENT CHANGES on the lead's 1.4 model rows, board        /       ): deflateReset,
   deflateResetKeep, deflateSetDictionary and deflatePrime are stated over spec/zmodel/Api14's rows
   (deflateReset14_m, deflateResetKeep14_m, deflateSetDictionary14_m, deflatePrime14_m), which is what the 1.4
   binary computes; the 1.3.1 rows (DeflateApi2 / Deflate) are false at 1.4. Qualified only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Api14.
Import -(notations) DeflateApi2 GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZdStmtDU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** entry pcs on U, from the table *)
Definition U_DEFLATE : Z := AddrU.f_deflate.
Definition U_DEFLATEPARAMS : Z := AddrU.f_deflateParams.
Definition U_DEFLATETUNE : Z := AddrU.f_deflateTune.
Definition U_DEFLATESETDICTIONARY : Z := AddrU.f_deflateSetDictionary.
Definition U_DEFLATEGETDICTIONARY : Z := AddrU.f_deflateGetDictionary.
Definition U_DEFLATERESET : Z := AddrU.f_deflateReset.
Definition U_DEFLATERESETKEEP : Z := AddrU.f_deflateResetKeep.
Definition U_DEFLATESETHEADER : Z := AddrU.f_deflateSetHeader.
Definition U_DEFLATEPRIME : Z := AddrU.f_deflatePrime.
Definition U_DEFLATECOPY : Z := AddrU.f_deflateCopy.

(** the memory a deflate stream occupies: its z_stream and the five blocks its ids name (LibRepP.fp_strm / fp_blks as a
    list of intervals, for munch) *)
Definition blk_ivls (L : N -> option block) (ids : list N) : list (Z * Z) :=
  flat_map (fun b => match L b with Some blk => [(blk_addr blk, blk_addr blk + blk_size blk)] | None => [] end) ids.
Definition strm_ivls (L : N -> option block) (pv : Z) (ds : deflate_state) : list (Z * Z) :=
  (pv, pv + ZSTRM_SIZE) :: blk_ivls L (def_blks ds).

(** the common PRE of a library call: memory invariant, the stack below sp (ZdStmtDU.ZD_STACK_U), alignment, ra *)
Definition zd_pre (m : mem) (lo : Z) (sp ra : word) (fc : bv 32) : Prop :=
  mem_inv psegs m /\ stk psegs m lo (bv_unsigned sp) /\ lo + ZD_STACK_U <= bv_unsigned sp /\ bv_unsigned sp mod 16 = 0
  /\ bv_unsigned ra mod 2 = 0 /\ frm0 fc.

(** r2: the stream lies apart from the free stack [lo, sp) (heap and arena blocks are below ATOP <= lo); the calls that
    store into the stream keep `stk` across those stores by it *)
Definition stk_apart (L : N -> option block) (pv : Z) (ds : deflate_state) (lo : Z) (sp : word) : Prop :=
  Forall (fun iv => fst iv >= bv_unsigned sp \/ snd iv <= lo) (strm_ivls L pv ds).

(** the common POST: back at ra with a0 = [rcv], the callee-saved registers / sp / gp / tp / F kept, frm0; memory changed
    only inside [W] and the stack below sp *)
Definition zd_ret (F : bvmap 5 word) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z) (W : list (Z * Z))
    (m : mem) (rcv : Z) (P : mem -> Prop) (ms' : machine_state) : Prop :=
  exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ frm0 fc' /\ -2^31 <= rcv < 2^31
    /\ munch (W ++ [(lo, bv_unsigned sp)]) m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
    /\ P m'.

(** the four cursors of the z_stream at [pv] *)
Definition zs_cursors (m : mem) (pv ni ai no ao : Z) : Prop :=
  rw_cells psegs m (pv + AddrU.o_z_stream__next_in) [C8 (Z_to_bv 64 ni)]
  /\ rw_cells psegs m (pv + AddrU.o_z_stream__avail_in) [C4 (Z_to_bv 64 ai)]
  /\ rw_cells psegs m (pv + AddrU.o_z_stream__next_out) [C8 (Z_to_bv 64 no)]
  /\ rw_cells psegs m (pv + AddrU.o_z_stream__avail_out) [C4 (Z_to_bv 64 ao)].

Section ZdStmt2DU.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.

  (** the header record a call reads: the one the state's gzhead id names in the driver's table *)
  #[local] Notation gzh_of t ds := (hd_lookup (zt_heads t) (ds_gzhead ds)).

  (** deflate(strm = pv, flush), dsl.c's OP_DEF_PUSH: next_in = inp holding [inb] (in_n = |inb| bytes), next_out = outp
      with room for out_cap bytes. THE MODEL: (ds', zr) = deflate_gm (header record) ds (mkZCall inb out_cap z) flush.
      POST: the output zr_output at outp, the cursors advanced by zr_consumed / |zr_output|, the representation at
      (zr_strm zr, ds'). *)
  Definition deflate_stmtU : Prop :=
    forall (L : N -> option block) (HA : Z -> option Z) (LA : list block) (t : DslZlib.zt) (m : mem) (F : bvmap 5 word)
           (fc : bv 32) (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv flush inp outp out_cap : Z) (inb : list Z) (z : zstrm) (ds : deflate_state) (junk : list byte),
      srep_def m L HA pv z ds -> trep m t LA HA -> zd_pre m lo sp ra fc -> stk_apart L pv ds lo sp ->
      ArmStmtP.prelro_cells0 m -> ATOP <= lo -> (pv + 112 <= AddrU.img_lo \/ AddrU.img_hi <= pv) ->
      zs_cursors m pv inp (zlength inb) outp out_cap ->
      bytes_at psegs m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 ->
      rw_cells psegs m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 ->
      (outp + out_cap <= AddrU.img_lo \/ AddrU.img_hi <= outp) -> 0 < outp -> (bv_unsigned sp <= outp \/ outp + out_cap <= lo) ->
      Z_NO_FLUSH <= flush <= Z_TREES ->
      (* r7 (E7.0): the patch-14x guard said no at the call (arm 10 holds it); the compressor then sees a good window *)
      ZArmsD.dslp_deflate_bad (gzh_of t ds) ds (zlength inb) out_cap flush = false ->
      (* r7 (E7.0b): the input buffer, a nonzero arena block apart from the stack, the stream and its blocks.
         r8 (E7.0c): and the byte below it, so an empty input keeps its base apart (D6U's region list holds (inp, 0)) *)
      0 < inp -> (bv_unsigned sp <= inp \/ inp + zlength inb <= lo) ->
      (forall a, inp - 1 <= a < inp + zlength inb -> ~ fp_strm pv a /\ ~ fp_blks L (def_blks ds) a) ->
      (* the buffers are apart from the stream and from each other (dsl.c's sc_in / sc_out are arena blocks) *)
      (* r10 (E7.0e): and the byte below outp, so an empty output keeps its base apart (D6U's region list holds
         (outp, 0);                    ) *)
      (forall a, outp - 1 <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks L (def_blks ds) a /\ ~ (inp - 1 <= a < inp + zlength inb)) ->
      (* r8 (E7.0c): the stack, the stream and both buffers below 2^63 (D6U's ZRH6u; zrh_in is strict) *)
      bv_unsigned sp <= 2^63 -> pv + ZSTRM_SIZE <= 2^63 -> inp + zlength inb < 2^63 -> outp + out_cap <= 2^63 ->
      (* r12 (E7.0f, E15 M4): the header progress lies inside the current record (ztinv's DEF conjunct holds it),
         and a non-NULL gzhead names a header whose name / comment carry their NUL and whose extra_len fits its
         extra buffer (ztinv's DEF_GZHEAD_NUL / DEF_GZHEAD_XLEN, inline as deflateBound_stmtU) *)
      DeflateHdrpDef.HDRP (gzh_of t ds) ds ->
      (ds_gzhead ds <> 0 ->
         (forall l, gzh_name (gzh_of t ds) = Some l -> In 0 l) /\ (forall l, gzh_comment (gzh_of t ds) = Some l -> In 0 l)
         /\ (forall l, gzh_extra (gzh_of t ds) = Some l -> Z.land (gzh_extra_len (gzh_of t ds)) 65535 <= ZIface.zlength l)) ->
      (* r12b (E15 M1's call facts,                    ): the table's representation reads nothing deflate writes:
         the stream and its blocks, the output with the byte below it, the free stack (r9's munch form) *)
      (forall m' : mem, munch (strm_ivls L pv ds ++ [(outp - 1, outp + out_cap); (lo, bv_unsigned sp)]) m m' ->
         trep m' t LA HA) ->
      evt psegs
        (fun ms' => let '(ds', zr) := deflate_gm (gzh_of t ds) ds (mkZCall inb out_cap z) flush in
           zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (strm_ivls L pv ds ++ [(outp, outp + out_cap)]) m
             (zr_rc zr)
             (fun m' => srep_def m' L HA pv (zr_strm zr) ds'
                        /\ zs_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                                         (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
                        /\ (exists junk', rw_cells psegs m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr)); CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
                        /\ 0 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
                        /\ Forall (fun b => 0 <= b < 256) (zr_output zr)
                        /\ DeflateHdrpDef.HDRP (gzh_of t ds) ds')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 U_DEFLATE) fc None m (seg_rom psegs)).

  (** deflateParams(strm = pv, level, strategy), OP_DEF_PARAMS: next_in = NULL, avail_in = 0, next_out = outp, avail_out
      = out_cap. THE MODEL (the patched driver calls it only when patch 14's guard lets it): deflateParams_pm (header
      record) ds (mkZCall [] out_cap z) level strategy; its flush may write output, as deflate's *)
  Definition deflateParams_stmtU : Prop :=
    forall (L : N -> option block) (HA : Z -> option Z) (LA : list block) (t : DslZlib.zt) (m : mem) (F : bvmap 5 word)
           (fc : bv 32) (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv level strategy outp out_cap : Z) (z : zstrm) (ds : deflate_state) (junk : list byte),
      srep_def m L HA pv z ds -> trep m t LA HA -> zd_pre m lo sp ra fc -> stk_apart L pv ds lo sp ->
      ArmStmtP.prelro_cells0 m -> ATOP <= lo -> (pv + 112 <= AddrU.img_lo \/ AddrU.img_hi <= pv) ->
      zs_cursors m pv 0 0 outp out_cap ->
      rw_cells psegs m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 ->
      (outp + out_cap <= AddrU.img_lo \/ AddrU.img_hi <= outp) -> 0 < outp -> (bv_unsigned sp <= outp \/ outp + out_cap <= lo) ->
      -2^31 <= level < 2^31 -> -2^31 <= strategy < 2^31 ->
      (* r7 (E7.0): no flush, or the guard said no to the flush's deflate(Z_BLOCK) (arm 4 holds it) *)
      (ZArmsD.dslp_params_flush ds level strategy = false
       \/ ZArmsD.dslp_deflate_bad (gzh_of t ds) ds 0 out_cap Z_BLOCK = false) ->
      (* r17e (              ,              YES       ; for RDI_PARAMS_SWITCH's class-change premise): driver patch D2 said no (arm 4's
         ED2 branch), so a switch without a flush never meets a window holding data *)
      ZArmsD.dslp_params_d2 ds level strategy = false ->
      (* patch C1 (       , set 18): driver check C1 said no (arm 4's refusal branch) *)
      ZArmsD.dslp_params_c1 ds level strategy = false ->
      (* r10 (E7.0e): with the byte below outp, as deflate_stmtU *)
      (forall a, outp - 1 <= a < outp + out_cap -> ~ fp_strm pv a /\ ~ fp_blks L (def_blks ds) a) ->
      (* r8 (E7.0c): the stack, the stream and the output below 2^63, as deflate_stmtU *)
      bv_unsigned sp <= 2^63 -> pv + ZSTRM_SIZE <= 2^63 -> outp + out_cap <= 2^63 ->
      (* r9 (E7.0d) / r10 (E7.0e): the table's representation does not read the free stack (deflateParams stores
         into its frame before the inner deflate(Z_BLOCK), which takes trep); r13 (E7.0f r12b,                    ):
         widened to every region deflate writes (the stream and its blocks, the output with the byte below it,
         the free stack), as deflate_stmtU's r12b line, in place of the stack-only line *)
      (forall m' : mem, munch (strm_ivls L pv ds ++ [(outp - 1, outp + out_cap); (lo, bv_unsigned sp)]) m m' ->
         trep m' t LA HA) ->
      (* r12 (E7.0f, E15 M4): the header progress lies inside the current record (ztinv's DEF conjunct holds it),
         and a non-NULL gzhead names a header whose name / comment carry their NUL and whose extra_len fits its
         extra buffer (ztinv's DEF_GZHEAD_NUL / DEF_GZHEAD_XLEN, inline as deflateBound_stmtU) *)
      DeflateHdrpDef.HDRP (gzh_of t ds) ds ->
      (ds_gzhead ds <> 0 ->
         (forall l, gzh_name (gzh_of t ds) = Some l -> In 0 l) /\ (forall l, gzh_comment (gzh_of t ds) = Some l -> In 0 l)
         /\ (forall l, gzh_extra (gzh_of t ds) = Some l -> Z.land (gzh_extra_len (gzh_of t ds)) 65535 <= ZIface.zlength l)) ->
      evt psegs
        (fun ms' => let '(ds', zr) := deflateParams_pm (gzh_of t ds) ds (mkZCall [] out_cap z) level strategy in
           zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (strm_ivls L pv ds ++ [(outp, outp + out_cap)]) m
             (zr_rc zr)
             (fun m' => srep_def m' L HA pv (zr_strm zr) ds'
                        /\ zs_cursors m' pv 0 0 (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
                        /\ (exists junk', rw_cells psegs m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr)); CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
                        /\ zlength (zr_output zr) <= out_cap /\ Forall (fun b => 0 <= b < 256) (zr_output zr)
                        /\ DeflateHdrpDef.HDRP (gzh_of t ds) ds')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 level) (Z_to_bv 64 strategy) a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 U_DEFLATEPARAMS) fc None m (seg_rom psegs)).

  (** deflateTune(strm = pv, good, lazy, nice, chain), OP_DEF_TUNE (four int arguments): four stores into the state *)
  Definition deflateTune_stmtU : Prop :=
    forall (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv good lazy nice chain : Z) (z : zstrm) (ds : deflate_state),
      srep_def m L HA pv z ds -> zd_pre m lo sp ra fc -> stk_apart L pv ds lo sp ->
      -2^31 <= good < 2^31 -> -2^31 <= lazy < 2^31 -> -2^31 <= nice < 2^31 -> -2^31 <= chain < 2^31 ->
      (* r17 (            ,               ): the tuning ranges DeflateInv.cfg_ok asks *)
      (0 <= good <= 258 /\ 0 <= lazy <= 258 /\ 0 <= nice <= 258 /\ 0 <= chain <= 4096 /\ (ds_level ds <> 0 -> 1 <= chain)) ->
      evt psegs
        (fun ms' => let '(ds', rcv) := deflateTune_m ds good lazy nice chain in
           zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (blk_ivls L (def_blks ds)) m rcv
             (fun m' => srep_def m' L HA pv z ds') ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 good) (Z_to_bv 64 lazy) (Z_to_bv 64 nice)
                 (Z_to_bv 64 chain) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 U_DEFLATETUNE) fc None m (seg_rom psegs)).

  (** deflateSetDictionary(strm = pv, dictionary = dp holding [d], dictLength = |d|), OP_DEF_SETDICT (the dictionary
      is the staged sc_dict) *)
  Definition deflateSetDictionary_stmtU : Prop :=
    forall (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv dp : Z) (d : list Z) (z : zstrm) (ds : deflate_state),
      srep_def m L HA pv z ds -> zd_pre m lo sp ra fc -> stk_apart L pv ds lo sp ->
      (* r15: fill_window's E1 environment, deflateParams_stmtU's lines *)
      ATOP <= lo -> (pv + 112 <= AddrU.img_lo \/ AddrU.img_hi <= pv) ->
      bv_unsigned sp <= 2^63 -> pv + ZSTRM_SIZE <= 2^63 ->
      bytes_at psegs m dp (to_bytes d) -> Forall (fun b => 0 <= b < 256) d -> zlength d < 2^32 -> 0 < dp ->
      (* r14: the dictionary lies below the free stack (the call's frames and adler32's overwrite [lo, sp)) *)
      dp + zlength d <= lo ->
      (* r15: with the byte below dp, as deflate_stmtU's input *)
      (forall a, dp - 1 <= a < dp + zlength d -> ~ fp_strm pv a /\ ~ fp_blks L (def_blks ds) a) ->
      evt psegs
        (fun ms' => let '(ds', zr) := Api14.deflateSetDictionary14_m ds (mkZCall [] 0 z) d in
           zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (strm_ivls L pv ds) m (zr_rc zr)
             (fun m' => srep_def m' L HA pv (zr_strm zr) ds') ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 (zlength d)) a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 U_DEFLATESETDICTIONARY) fc None m (seg_rom psegs)).

  (** deflateGetDictionary(strm = pv, dictionary = dp, dictLength = lp), OP_DEF_GETDICT (dp = sc_dict, room for
      SC_DICT = 32768 >= w_size bytes; lp = a uInt of the driver's frame). Only the driver's patch-13 guard decides
      whether it is called; the call itself is the model's: dp receives d, *lp = |d|, the state is unchanged *)
  Definition deflateGetDictionary_stmtU : Prop :=
    forall (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv dp lp dcap : Z) (z : zstrm) (ds : deflate_state) (junk : list byte) (jl : word),
      srep_def m L HA pv z ds -> zd_pre m lo sp ra fc -> stk_apart L pv ds lo sp ->
      rw_cells psegs m dp [CB (Z.to_nat dcap) junk] -> 32768 <= dcap < 2^32 -> 0 < dp ->
      rw_cells psegs m lp [C4 jl] -> lp mod 4 = 0 -> (bv_unsigned sp <= dp \/ dp + dcap <= lo) -> bv_unsigned sp <= lp ->
      (forall a, (dp <= a < dp + dcap \/ lp <= a < lp + 4) -> ~ fp_strm pv a /\ ~ fp_blks L (def_blks ds) a) ->
      (lp + 4 <= dp \/ dp + dcap <= lp) ->
      ds_strstart ds + ds_lookahead ds <= ds_high_water ds ->   (* DEQs r3: patch 13x's guard, false at the call *)
      evt psegs
        (fun ms' => let '(rcv, d) := deflateGetDictionary_m ds in
           zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo [(dp, dp + dcap); (lp, lp + 4)] m rcv
             (fun m' => srep_def m' L HA pv z ds
                        /\ rw_cells psegs m' lp [C4 (if rcv =? Z_OK then Z_to_bv 64 (zlength d) else jl)]
                        /\ zlength d <= dcap /\ Forall (fun b => 0 <= b < 256) d
                        /\ exists junk', rw_cells psegs m' dp [CB (length d) (to_bytes d); CB (Z.to_nat (dcap - zlength d)) junk'])
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 lp) a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 U_DEFLATEGETDICTIONARY) fc None m (seg_rom psegs)).

  (** deflateReset(strm = pv), OP_DEF_HEADER / PRIME / RESET: THE MODEL deflateReset_m ds (mkZCall [] 0 z) *)
  Definition deflateReset_stmtU : Prop :=
    forall (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv : Z) (z : zstrm) (ds : deflate_state),
      srep_def m L HA pv z ds -> zd_pre m lo sp ra fc -> stk_apart L pv ds lo sp ->
      ArmStmtP.prelro_cells0 m -> ATOP <= lo -> (pv + 112 <= AddrU.img_lo \/ AddrU.img_hi <= pv) ->
      evt psegs
        (fun ms' => let '(ds', zr) := Api14.deflateReset14_m ds (mkZCall [] 0 z) in
           zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (strm_ivls L pv ds) m (zr_rc zr)
             (fun m' => srep_def m' L HA pv (zr_strm zr) ds') ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 U_DEFLATERESET) fc None m (seg_rom psegs)).

  (** deflateResetKeep(strm = pv), OP_DEF_RESET with full = 0: THE MODEL deflateResetKeep_m ds (mkZCall [] 0 z) *)
  Definition deflateResetKeep_stmtU : Prop :=
    forall (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv : Z) (z : zstrm) (ds : deflate_state),
      srep_def m L HA pv z ds -> zd_pre m lo sp ra fc -> stk_apart L pv ds lo sp ->
      ds_strstart ds - ds_block_start ds <= 2 ^ 30 ->   (* r17c: part A's ghost bound (              ), from the arm budget *)
      (* zlib 1.4 (s2b           ; the guard's form decided       ): no buffered input at a keep-reset. The driver
         refuses the call when `!full && lookahead != 0 && lit_bufsize != 0`, so its keep branch has this fact. It IS
         DU/Zd/ZdHzNewU.KEEP_NOBUF ds (by definition); written out here because this text must not load the DEQ layer.
         The old guard's premise `(ds_level ds = 0 -> ds_matches ds = 0)` is GONE (the     's              ): no
         lemma under this statement reads it at 1.4, and the decided guard does not give it. *)
      ds_lookahead ds = 0 ->
      evt psegs
        (fun ms' => let '(ds', zr) := Api14.deflateResetKeep14_m ds (mkZCall [] 0 z) in
           zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (strm_ivls L pv ds) m (zr_rc zr)
             (fun m' => srep_def m' L HA pv (zr_strm zr) ds') ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 U_DEFLATERESETKEEP) fc None m (seg_rom psegs)).

  (** deflateSetHeader(strm = pv, head = hp), OP_DEF_HEADER: hp is the struct the driver filed under the new id [hid]
      (HA hid = Some hp). THE MODEL deflateSetHeader_m ds hid: the state keeps the id; srep_def then reads the field as
      HA's address. r4: 0 < hid (ZRepU.gzh_addr r2; model ids come from zt_next_hid, from 1) *)
  Definition deflateSetHeader_stmtU : Prop :=
    forall (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv hp hid : Z) (z : zstrm) (ds : deflate_state),
      srep_def m L HA pv z ds -> zd_pre m lo sp ra fc -> stk_apart L pv ds lo sp ->
      0 < hid -> HA hid = Some hp -> 0 < hp < 2^64 ->
      evt psegs
        (fun ms' => let '(ds', rcv) := deflateSetHeader_m ds hid in
           zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (blk_ivls L (def_blks ds)) m rcv
             (fun m' => srep_def m' L HA pv z ds') ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 hp) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 U_DEFLATESETHEADER) fc None m (seg_rom psegs)).

  (** deflatePrime(strm = pv, bits, value), OP_DEF_PRIME (ints: bits = choice(18), value = u16) *)
  Definition deflatePrime_stmtU : Prop :=
    forall (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv bits value : Z) (z : zstrm) (ds : deflate_state),
      srep_def m L HA pv z ds -> zd_pre m lo sp ra fc -> stk_apart L pv ds lo sp ->
      -2^31 <= bits < 2^31 -> -2^31 <= value < 2^31 -> (Deflate.deflateStateCheck ds = false -> ds_pending ds = 0) ->
      (* r17 (            ,                       ): a checked state is at INIT or GZIP *)
      (Deflate.deflateStateCheck ds = false -> ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE) ->
      evt psegs
        (fun ms' => let '(ds', rcv) := Api14.deflatePrime14_m ds bits value in
           zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (blk_ivls L (def_blks ds)) m rcv
             (fun m' => srep_def m' L HA pv z ds') ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 U_DEFLATEPRIME) fc None m (seg_rom psegs)).

  (** deflateCopy(dest = pd, source = pv), OP_DEF_COPY: pd is 112 bytes of a client block, ANY content (r4,        
              arms 12 / 23 pass dsl_zalloc's zeroed block straight on, and deflateCopy reads nothing of the destination
      before zmemcpy(dest, source, sizeof(z_stream))). THE MODEL [zliftD raw_malloc raw_free req_fa G0 (fun hk => Api14.deflateCopy14_m hk ds) d]
      (zlib 1.4,             's draft           , s2 to review: Api14's row, which is what the 1.4 binary computes:
      the five grants through the SOURCE's hooks, a failed grant freeing what was granted in the reverse order
      and setting dest->state := NULL, dest written only at the end; DeflateApi2.deflateCopy_m is false at 1.4) (the oracle
      moves to memory with the team     's              , as deflateInit2_stmtU's will). UNBALANCED like
      deflateInit2_stmtU: the grants stay, the copy is represented at pd with the SOURCE's z_stream scalars (zmemcpy
      of the struct), the source keeps its representation. Write set among caller-visible addresses: the dest z_stream
      and what the hook writes (HookU.hook_X). *)
  Definition deflateCopy_stmtU : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem) (HA : Z -> option Z)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv pd : Z) (errv : word) (z : zstrm) (ds : deflate_state) (pdj : list byte),
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> aef_cells psegs PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZD_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZD_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
      srep_def m (bmap (d_blocks d) LBL) HA pv z ds ->
      rw_cells psegs m pd [CB (Z.to_nat ZSTRM_SIZE) pdj] -> pd mod 8 = 0 -> 0 < pd -> rclient_range (LB ++ LBL) (bv_unsigned sp) pd ZSTRM_SIZE ->
      (* r11 (                   , mmap-port's item 4): inflateCopy's dest lines. The copy writes dest's 112 bytes,
         then reads the              lies outside the image (G3) and below ab, the source stream inside a heap
         block, and dest apart from the source stream and its blocks *)
      (pd + ZSTRM_SIZE <= AddrU.img_lo \/ AddrU.img_hi <= pd) ->
      pd + ZSTRM_SIZE <= ab ->
      (exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE <= blk_addr b + blk_size b) ->
      (forall a, pd <= a < pd + ZSTRM_SIZE -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (def_blks ds) a) ->
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => Api14.deflateCopy14_m hk ds) d) st
        (fun r st' ms' => let '(res, d') := r in let '(od, rcv) := res in
           exists (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
                  (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1 a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegs)
             /\ frm0 fc' /\ -2^31 <= rcv < 2^31
             /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZD_TICKS
             /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
             /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st
             /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
             /\ rpres (LB ++ LBL) (bv_unsigned sp) (zdiX pd) m m'
             /\ srep_def m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv z ds
             /\ match od with
                | Some dd => rcv = Z_OK /\ Permutation (map fst nb) (def_blks dd)
                             /\ srep_def m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pd z dd
                             /\ ds_gzhead dd = ds_gzhead ds   (* r6g: the copy keeps the header id *)
                             (* r12 (E7.0f,                     option (a)): and the header progress, so the copy tail
                                re-files the DEF slot conjunct (ZdHdrpApiU.DEFF_hpk) without unfolding the model *)
                             /\ ds_status dd = ds_status ds /\ ds_wrap dd = ds_wrap ds /\ ds_gzindex dd = ds_gzindex ds
                | None => rcv <> Z_OK /\ nb = [] /\ NL = []
                end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pd) (Z_to_bv 64 pv) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 U_DEFLATECOPY) fc None m (seg_rom psegs)).

  (** the record the deflate arms take as ONE hypothesis, with ZdStmtDU's three *)
  Record zd_lib2DU : Prop := mkZdLib2DU {
    zd2_deflate : deflate_stmtU;
    zd2_params : deflateParams_stmtU;
    zd2_tune : deflateTune_stmtU;
    zd2_setdict : deflateSetDictionary_stmtU;
    zd2_getdict : deflateGetDictionary_stmtU;
    zd2_reset : deflateReset_stmtU;
    zd2_resetkeep : deflateResetKeep_stmtU;
    zd2_setheader : deflateSetHeader_stmtU;
    zd2_prime : deflatePrime_stmtU;
    zd2_copy : deflateCopy_stmtU
  }.
End ZdStmt2DU.
