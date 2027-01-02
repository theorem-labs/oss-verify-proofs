(*                        port of the 11-15 DU module to the r2 DU vocabulary (D17b/DU/Tr2/ArmStmtP for ArmStmtU, D17b.DU.Tr2.LibRepP for LibRepU,
   Tr2.Sp for the sibling zlib statement modules); urelro_cells0 -> prelro_cells0 (same body); statements and names otherwise
   unchanged; the five inflate entry points r2 does not link are DROPPED. Edits: 1 x DslSpec Require Import LibRepU; 1 x Zi Require HookU; 1 x DU Require ZRepU; 0 x LibRepU. qualified; drop5. *)
(* r5 (pc-inflate           ,             's                   create-path        for unit-d's rev3): inflateInit2_stmtU's
   Some branch also says `is_head ist = 0` (inflateReset2 heads into inflateResetKeep's head = Z_NULL), appended last.
   Also (found proving zi_resetkeep): the three calls that WRITE the z_stream (inflateInit2_, inflateReset,
   inflateResetKeep) take `pv + ZSTRM_SIZE' <= ab`: their posts keep rauxv_ok m' ab, and rclient_range allows a
   z_stream at or above sp, where the auxv data lies. dsl's z_stream is an arena block, below ATOP.
   And (       's                   ask, dsl_serialize's K_INF call into dsl.c's static ser_win): inflateGetDictionary_stmtU's
   "dict apart from the image" becomes dict apart from exactly the two image cells its post keeps, RERRNO (4 bytes) and
   RAUXV_CELL (8 bytes); r4's image premise implied both.
   r4 (pc-inflate           , the out_cap = 0 class of ZiStmt2DU r7): inflateGetDictionary_stmtU takes five placement
   facts the cells premises alone do not give: `0 < dict` (the code copies the window only when dictionary !=
   Z_NULL, but writes *dictLength and returns Z_OK either way); dict apart from the image (the post keeps errno and
   the auxv cell); `dict + 32768 <= lo` (memcpy must not overwrite the call's saved registers, nor the auxv data
   above ab); `dlp + 4 <= ab` (the length store must not reach the auxv data); dlp apart from the z_stream (the post
   keeps srep_inf). dsl passes a heap block and a slot of the arm's frame.
   r3 (pc-inflate           ,        's ask for arm 14): ADDITIVE, inflateInit2_stmtU's failure branch also names
   strm->msg (the model's msg by ZRepU.zmsgU, in its cell at pv + 48), as        's ZD_INIT2_MSG does for deflate.
   ADDRESS-TABLE FORM (Part D M2, pc-inflate           ): every address comes from the per-build table AddrU (M0),
   so a rebuild means regenerating AddrU, not editing this file. Converted from the kit's relocated text
   (md5         ); the statements are unchanged but for their entry pcs. The kit's relocation law put all ten
   inflate entries 0x24 / 0x2c / 0x64 past the entry on the issued image (the kit build's patched deflateParams,
   inflate and inflateCopy); the table gives the entries. The "1.3.1" string is M0's d_lit_zlib_version. *)
(* [comment removed for export]














 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarReq.   (* CARw: the requested wrap's range *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU.   (* zmsgU: strm->msg by name (the init's failure branch) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require HookU.   (* hook_X: what a zalloc through dsl.c's hook writes *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** entry pcs on U, from the table *)
Definition U_INFLATEINIT2_ : Z := AddrU.f_inflateInit2_.
Definition U_INFLATEPRIME_ : Z := AddrU.f_inflatePrime.
Definition U_INFLATEGETDICTIONARY : Z := AddrU.f_inflateGetDictionary.
Definition U_INFLATEMARK_ : Z := AddrU.f_inflateMark.
Definition U_INFLATERESET : Z := AddrU.f_inflateReset.
(** rodata the callers pass *)
Definition U_ZLIB_VERSION_STR' : Z := AddrU.d_lit_zlib_version.   (** "1.3.1" *)
(** dsl.c's fault-injection hooks (what new_stream stores into every z_stream) *)
Definition U_FA_ZALLOC_HOOK'' : Z := AddrU.f_fa_zalloc_hook.
Definition U_FA_ZFREE_HOOK'' : Z := AddrU.f_fa_zfree_hook.
(** stack the inflate entry points may use below their entry sp (inflateInit2_ -> inflateReset2 -> inflateReset -> inflateResetKeep,
    the hook ->           -> malloc: well under 1 KiB; generous) *)
Definition ZI_STACK_U : Z := 16384.
(** schedule ticks inflateInit2_ consumes at most (the state; the window is allocated lazily by inflate()) *)
Definition ZI_TICKS : Z := 1.
(** sizeof(z_stream) *)
Definition ZSTRM_SIZE' : Z := 112.

(** a fresh z_stream as dsl.c's new_stream leaves it: zeroed but for zalloc / zfree = the hooks, opaque = 0 (su U_tr_W.tr_W2) *)
Definition fresh_zstream_cells' : list cell :=
  [CB 64 (repeat (Z_to_bv 8 0) 64); C8 (Z_to_bv 64 U_FA_ZALLOC_HOOK''); C8 (Z_to_bv 64 U_FA_ZFREE_HOOK''); C8 (Z_to_bv 64 0); CB 24 (repeat (Z_to_bv 8 0) 24)].

Section ZiStmtDU.
  Context {rc : runConstT}.
  (** M2's representation predicate (LibRepU's Variable) *)
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.

  (** what inflateInit2_ may write among the caller-visible addresses: the z_stream struct, and what its zalloc through
      dsl.c's hook writes, [HookU.hook_X] =          's tick counter and dsl.c's fa_n (its grant is a FRESH block: no
      client address). r2: + fa_n through hook_X (r1 named the tick cell only; fa_n is a client address of rpres) *)
  Definition ziiX (pv : Z) (a : Z) : Prop := (pv <= a < pv + ZSTRM_SIZE') \/ HookU.hook_X a.

  (** inflateInit2_(strm = pv, windowBits = wb, "1.3.1", 112): THE MODEL is
      [zliftD raw_malloc raw_free req_fa G0 (fun hk => inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) wb) d] (gs ZArmsGen.want_inf /
      op_inf_new).  UNBALANCED: on Z_OK the grant stays ([nb] = the state's block, prepended to the block table; its heap block [NL]
      joins the library's list) and the stream's representation holds for the new state; otherwise the net grant is empty (a state
      allocated then freed still ticks) and the z_stream is back to fresh (state = NULL, msg = NULL: what note_msg reads). *)
  Definition inflateInit2_stmtU : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab pv wb : Z) (errv : word),
      (* the heap (LB = every block but the library's; LBL = the library's, in table order),          's statics, the stack *)
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> aef_cells psegs PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZI_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      (* the D-state fields the hooks read / bump; the block ids so far are past ticks (freshness of the grant) *)
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZI_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
      (* the z_stream: fresh from new_stream, inside a client block *)
      rw_cells psegs m pv fresh_zstream_cells' -> pv mod 8 = 0 -> 0 < pv ->
      ((exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b)
       \/ (bv_unsigned sp <= pv /\ pv + ZSTRM_SIZE' <= ab)) ->
      pv + ZSTRM_SIZE' <= ab ->
      (* windowBits as want_inf / op_inf_new pass it (a sign-extended int) *)
      -2^31 <= wb < 2^31 ->
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) wb) d) st
        (fun r st' ms' => let '(res, d') := r in let '(os, zr) := res in
           exists (t0' t1' t2' a1 a2 a3 a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word)
                  (nb : list (N * (bptr * Z))) (NL : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegs)
             /\ frm0 fc'
             (* the D-state: the replay's grant prepended, the counter advanced, nothing else *)
             /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS
             /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
             (* the heap: the grant's block joins, in table order *)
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
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 wb) (Z_to_bv 64 U_ZLIB_VERSION_STR') (Z_to_bv 64 ZSTRM_SIZE') a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 U_INFLATEINIT2_) fc None m (seg_rom psegs)).

  (** the common shape of the NON-ALLOCATING entry points inflateXxx(strm = pv, int args): PRE the stream represented at m inside
      the caller's heap picture (RHEAP over the full block list [LB], the stream's blocks among them, the z_stream a client range),
      POST a0 = the model's rc / value, the model's new stream state represented at m', the heap picture intact, and every client
      address outside the footprint [X] untouched ([USpPres.rpres]: X = the stream's own blocks [fp_blks], plus the z_stream struct
      [fp_strm] for the entries that write it) — pf's deflateInit2_ shape without the grants (su m0093) *)
  Definition zi_pure_pre (st : PState) (LB : list block) (L : N -> option block) (HA : Z -> option Z) (pv lo ab : Z) (z : zstrm) (ist : inflate_state)
      (m : mem) (errv ra sp tp : word) (fc : bv 32) : Prop :=
    srep_inf m L HA pv z ist /\ RHEAP st LB m /\ rw_cells psegs m RERRNO [C4 errv] /\ rauxv_ok m ab /\ mem_inv psegs m
    /\ stk psegs m lo (bv_unsigned sp) /\ ATOP <= lo /\ lo + ZI_STACK_U <= bv_unsigned sp /\ bv_unsigned sp <= ab /\ ab <= 2^47
    /\ bv_unsigned sp mod 16 = 0 /\ tp = Z_to_bv 64 RATP /\ bv_unsigned ra mod 2 = 0 /\ frm0 fc
    /\ 0 < pv /\ pv mod 8 = 0 /\ rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE'
    /\ (forall b blk, In b (inf_blks ist) -> L b = Some blk -> In blk LB).

  Definition zi_pure_post (X : Z -> Prop) (st : PState) (LB : list block) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
      (L : N -> option block) (HA : Z -> option Z) (pv lo ab : Z) (m : mem)
      (rv : Z) (z' : zstrm) (ist' : inflate_state) : machine_state -> Prop :=
    fun ms' => exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem) (errv' : word),
      ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               F (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc'
      /\ RHEAP st LB m' /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
      /\ rpres LB (bv_unsigned sp) X m m'
      /\ srep_inf m' L HA pv z' ist'.

  (** the footprints *)
  Definition X_none : Z -> Prop := fun _ => False.
  Definition X_state (L : N -> option block) (ist : inflate_state) : Z -> Prop := fun a => fp_blks L (inf_blks ist) a.
  Definition X_strm_state (L : N -> option block) (pv : Z) (ist : inflate_state) : Z -> Prop := fun a => fp_strm pv a \/ fp_blks L (inf_blks ist) a.

  (** inflatePrime(strm, bits, value) (zmodel InflateApi2.inflatePrime_m st bits value = (st', rc)); the z_stream is not written *)
  Definition inflatePrime_stmtU : Prop :=
    forall (st : PState) (LB : list block) (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32) (errv : word)
           (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo ab pv bits value : Z) (z : zstrm) (ist : inflate_state),
      zi_pure_pre st LB L HA pv lo ab z ist m errv ra sp tp fc -> -2^31 <= bits < 2^31 -> -2^31 <= value < 2^31 ->
      evt psegs
        (fun ms' => let '(ist', rcv) := InflateApi2.inflatePrime_m ist bits value in
           -2^31 <= rcv < 2^31 /\ zi_pure_post (X_state L ist) st LB ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F L HA pv lo ab m rcv z ist' ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 U_INFLATEPRIME_) fc None m (seg_rom psegs)).

  (** inflateGetDictionary(strm, dictionary = sc_dict (32 KiB), &dictLength = dlp): the window contents copied out, the length written
      iff the state check passes (zmodel InflateApi2.inflateGetDictionary_m st = (rc, d)); the state is untouched *)
  Definition inflateGetDictionary_stmtU : Prop :=
    forall (st : PState) (LB : list block) (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32) (errv : word)
           (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo ab pv dict dlp : Z) (z : zstrm) (ist : inflate_state) (junk : list byte) (jl : word),
      zi_pure_pre st LB L HA pv lo ab z ist m errv ra sp tp fc ->
      rw_cells psegs m dict [CB (Z.to_nat 32768) junk] ->
      0 < dict -> (dict + 32768 <= RERRNO \/ RERRNO + 4 <= dict) -> (dict + 32768 <= RAUXV_CELL \/ RAUXV_CELL + 8 <= dict) ->
      dict + 32768 <= lo ->
      rw_cells psegs m dlp [C4 jl] -> dlp mod 4 = 0 -> dlp + 4 <= ab ->
      bv_unsigned sp <= dlp -> (dlp + 4 <= dict \/ dict + 32768 <= dlp) -> (dict + 32768 <= pv \/ pv + ZSTRM_SIZE' <= dict) ->
      (dlp + 4 <= pv \/ pv + ZSTRM_SIZE' <= dlp) ->
      (forall a, fp_blks L (inf_blks ist) a -> ~ (dict <= a < dict + 32768)) ->
      (* GD_WHAVE32 (                   ): the window's live bytes fit the dsl's 32 KiB dictionary buffer; the caller
         has it from the inflate carrier (InflateCarrier.car_whave: set-16's header check and 15u keep wbits <= 15) *)
      is_whave ist <= 32768 ->
      evt psegs
        (fun ms' => let '(rcv, dd) := InflateApi2.inflateGetDictionary_m ist in
           exists (t0' t1' t2' a1 a2 a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1 a2 a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      F (ret_pc ra) fc' None m' (seg_rom psegs)
             /\ frm0 fc' /\ -2^31 <= rcv < 2^31 /\ Forall (fun b => 0 <= b < 256) dd /\ zlength dd <= 32768
             /\ munch [(dict, dict + 32768); (dlp, dlp + 4); (lo, bv_unsigned sp)] m m' /\ wmono psegs m m'
             /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv] /\ rauxv_ok m' ab
             /\ rw_cells psegs m' dict [CB (Z.to_nat 32768) (to_bytes dd ++ skipn (length dd) junk)]
             /\ rw_cells psegs m' dlp [C4 (if rcv =? Z_OK then Z_to_bv 64 (zlength dd) else jl)]
             /\ srep_inf m' L HA pv z ist)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 dict) (Z_to_bv 64 dlp) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 U_INFLATEGETDICTIONARY) fc None m (seg_rom psegs)).

  (** inflateMark(strm) (long), inflateCodesUsed(strm) (unsigned long), inflateSyncPoint(strm) (int): read-only *)
  Definition inflateMark_stmtU : Prop :=
    forall (st : PState) (LB : list block) (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32) (errv : word)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo ab pv : Z) (z : zstrm) (ist : inflate_state),
      zi_pure_pre st LB L HA pv lo ab z ist m errv ra sp tp fc ->
      evt psegs
        (fun ms' => -2^63 <= InflateApi2.inflateMark_m ist < 2^63
           /\ zi_pure_post X_none st LB ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F L HA pv lo ab m (InflateApi2.inflateMark_m ist) z ist ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 U_INFLATEMARK_) fc None m (seg_rom psegs)).

  (** inflateValidate(strm, check) / inflateUndermine(strm, subvert): the state's wrap / sane flags (S-UPD in place) *)
  (* zlib 1.4 (                 , board         the arm-facing statements name the model's 1.4 rows): inflateValidate
     is Api14.inflateValidate14_m (1.3.1's row, then the reqwrap update); OP_INF_RESET's first choice
     (inflateReset) is HOOKED at 1.4 (it may free the window) and its statement moved to ZiStmt2DU
     (inflateReset_stmtU there, field zi2_reset of zi_lib2DU): the 1.3.1 pure statement and the field zi_reset of
     zi_libDU are gone *)
  (** inflateResetKeep(strm): the state AND the z_stream's scalars (total_in/out, msg, adler)
      (zmodel InflateApi2.inflateResetKeep_m st z = (st', z', rc)). inflateReset(strm) is in ZiStmt2DU (hooked at
      zlib 1.4) *)
  (** the record the inflate arms take as ONE hypothesis (draft 1; grows by fields at the end) *)
  Record zi_libDU : Prop := mkZiLibDU {
    zi_init2 : inflateInit2_stmtU;
    zi_prime : inflatePrime_stmtU;
    zi_getdict : inflateGetDictionary_stmtU;
    zi_mark : inflateMark_stmtU
  }.
End ZiStmtDU.
