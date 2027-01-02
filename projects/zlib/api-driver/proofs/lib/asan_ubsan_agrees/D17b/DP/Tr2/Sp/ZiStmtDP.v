(*                              r2 port (          ) of 11-15 D17b/DP/Zi/ZiStmtDP.v (w2 md5         ): ONLY the
   From lines of the 11-15 vocabulary retargeted to Tr2 (D17b/DP/Tr2/{ArmStmtP, PSpFrame, LibRepP}, D17b/DP/Tr2/Sp/<Z module>);
   statements and names unchanged. Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZiStmtDP. *)
(* pc-inflate (Part D,           ): THE P TWIN of                r5 (team     's                  , registry row
   "P twins of the library call statements", inflate side): the same ten statements (inflateInit2_, inflatePrime,
   inflateGetDictionary, inflateMark, inflateCodesUsed, inflateSyncPoint, inflateValidate, inflateUndermine,
   inflateReset, inflateResetKeep) and the record zi_libDP, on the graded {02, 13, 14} PLAIN build, made by
                     (            's             with the inflate names) from ZiStmtDU r5:
   AddrU -> AddrP, DUImg / RMallocRep / RMallocTree / RMalloc_iface -> DP's, USpPres -> PSpPres, LibRepU -> LibRepP,
   U_* -> P_*, *_stmtU -> *_stmtP, ZI_STACK_U -> ZI_STACK_P (the same 16384; the plain build's frames are no larger,
   to be checked by the P proofs), zi_libDU -> zi_libDP. HookU.hook_X and ZRepU.zmsgU become ZdStmtDP.hook_XP /
   ZdStmtDP.zmsgP (their text over AddrP, laid with the deflate P twins) until their owners' P twins exist.
   r2: regenerated from ZiStmtDU r4 (inflateGetDictionary_stmtP's five placement facts). r3: regenerated from r5
   (inflateInit2_stmtP's `is_head ist = 0`; the z_stream below ab for inflateInit2_ / inflateReset / inflateResetKeep;
   inflateGetDictionary's dict apart from RERRNO and RAUXV_CELL in place of apart from the image).
   Each keeps r1's one hand edit (a comment naming PSpPres.rpres).
   STATEMENTS ONLY (no proof). The P walkers cite them as Section hypotheses, as the U arms cite ZiStmtDU. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the P build's address table: qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP.   (* hook_XP / zmsgP: ZdStmtDP.hook_XP / ZdStmtDP.zmsgP over AddrP *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** entry pcs on U, from the table *)
Definition P_INFLATEINIT2_ : Z := AddrP.f_inflateInit2_.
Definition P_INFLATEPRIME_ : Z := AddrP.f_inflatePrime.
Definition P_INFLATEGETDICTIONARY : Z := AddrP.f_inflateGetDictionary.
Definition P_INFLATEMARK_ : Z := AddrP.f_inflateMark.
Definition P_INFLATERESET : Z := AddrP.f_inflateReset.
(** rodata the callers pass *)
Definition P_ZLIB_VERSION_STR' : Z := AddrP.d_lit_zlib_version.   (** "1.3.1" *)
(** dsl.c's fault-injection hooks (what new_stream stores into every z_stream) *)
Definition P_FA_ZALLOC_HOOK'' : Z := AddrP.f_fa_zalloc_hook.
Definition P_FA_ZFREE_HOOK'' : Z := AddrP.f_fa_zfree_hook.
(** stack the inflate entry points may use below their entry sp (inflateInit2_ -> inflateReset2 -> inflateReset -> inflateResetKeep,
    the hook ->           -> malloc: well under 1 KiB; generous) *)
Definition ZI_STACK_P : Z := 16384.
(** schedule ticks inflateInit2_ consumes at most (the state; the window is allocated lazily by inflate()) *)
Definition ZI_TICKS : Z := 1.
(** sizeof(z_stream) *)
Definition ZSTRM_SIZE' : Z := 112.

(** a fresh z_stream as dsl.c's new_stream leaves it: zeroed but for zalloc / zfree = the hooks, opaque = 0 (su U_tr_W.tr_W2) *)
Definition fresh_zstream_cells' : list cell :=
  [CB 64 (repeat (Z_to_bv 8 0) 64); C8 (Z_to_bv 64 P_FA_ZALLOC_HOOK''); C8 (Z_to_bv 64 P_FA_ZFREE_HOOK''); C8 (Z_to_bv 64 0); CB 24 (repeat (Z_to_bv 8 0) 24)].

Section ZiStmtDP.
  Context {rc : runConstT}.
  (** M2's representation predicate (LibRepP's Variable) *)
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.

  (** what inflateInit2_ may write among the caller-visible addresses: the z_stream struct, and what its zalloc through
      dsl.c's hook writes, [ZdStmtDP.hook_XP] =          's tick counter and dsl.c's fa_n (its grant is a FRESH block: no
      client address). r2: + fa_n through hook_X (r1 named the tick cell only; fa_n is a client address of rpres) *)
  Definition ziiX (pv : Z) (a : Z) : Prop := (pv <= a < pv + ZSTRM_SIZE') \/ ZdStmtDP.hook_XP a.

  (** inflateInit2_(strm = pv, windowBits = wb, "1.3.1", 112): THE MODEL is
      [zliftD raw_malloc raw_free req_fa G0 (fun hk => inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) wb) d] (gs ZArmsGen.want_inf /
      op_inf_new).  UNBALANCED: on Z_OK the grant stays ([nb] = the state's block, prepended to the block table; its heap block [NL]
      joins the library's list) and the stream's representation holds for the new state; otherwise the net grant is empty (a state
      allocated then freed still ticks) and the z_stream is back to fresh (state = NULL, msg = NULL: what note_msg reads). *)
  Definition inflateInit2_stmtP : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab pv wb : Z) (errv : word),
      (* the heap (LB = every block but the library's; LBL = the library's, in table order),          's statics, the stack *)
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> aef_cells psegs PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZI_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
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
                          /\ exists ma, ZdStmtDP.zmsgP (zs_msg (zr_strm zr)) = Some ma
                                       /\ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)]
                end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 wb) (Z_to_bv 64 P_ZLIB_VERSION_STR') (Z_to_bv 64 ZSTRM_SIZE') a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATEINIT2_) fc None m (seg_rom psegs)).

  (** the common shape of the NON-ALLOCATING entry points inflateXxx(strm = pv, int args): PRE the stream represented at m inside
      the caller's heap picture (RHEAP over the full block list [LB], the stream's blocks among them, the z_stream a client range),
      POST a0 = the model's rc / value, the model's new stream state represented at m', the heap picture intact, and every client
      address outside the footprint [X] untouched ([PSpPres.rpres]: X = the stream's own blocks [fp_blks], plus the z_stream struct
      [fp_strm] for the entries that write it) — pf's deflateInit2_ shape without the grants (su m0093) *)
  Definition zi_pure_pre (st : PState) (LB : list block) (L : N -> option block) (HA : Z -> option Z) (pv lo ab : Z) (z : zstrm) (ist : inflate_state)
      (m : mem) (errv ra sp tp : word) (fc : bv 32) : Prop :=
    srep_inf m L HA pv z ist /\ RHEAP st LB m /\ rw_cells psegs m RERRNO [C4 errv] /\ rauxv_ok m ab /\ mem_inv psegs m
    /\ stk psegs m lo (bv_unsigned sp) /\ ATOP <= lo /\ lo + ZI_STACK_P <= bv_unsigned sp /\ bv_unsigned sp <= ab /\ ab <= 2^47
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
  Definition inflatePrime_stmtP : Prop :=
    forall (st : PState) (LB : list block) (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32) (errv : word)
           (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo ab pv bits value : Z) (z : zstrm) (ist : inflate_state),
      zi_pure_pre st LB L HA pv lo ab z ist m errv ra sp tp fc -> -2^31 <= bits < 2^31 -> -2^31 <= value < 2^31 ->
      evt psegs
        (fun ms' => let '(ist', rcv) := InflateApi2.inflatePrime_m ist bits value in
           -2^31 <= rcv < 2^31 /\ zi_pure_post (X_state L ist) st LB ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F L HA pv lo ab m rcv z ist' ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 P_INFLATEPRIME_) fc None m (seg_rom psegs)).

  (** inflateGetDictionary(strm, dictionary = sc_dict (32 KiB), &dictLength = dlp): the window contents copied out, the length written
      iff the state check passes (zmodel InflateApi2.inflateGetDictionary_m st = (rc, d)); the state is untouched *)
  Definition inflateGetDictionary_stmtP : Prop :=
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
            F (Z_to_bv 64 P_INFLATEGETDICTIONARY) fc None m (seg_rom psegs)).

  (** inflateMark(strm) (long), inflateCodesUsed(strm) (unsigned long), inflateSyncPoint(strm) (int): read-only *)
  Definition inflateMark_stmtP : Prop :=
    forall (st : PState) (LB : list block) (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32) (errv : word)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo ab pv : Z) (z : zstrm) (ist : inflate_state),
      zi_pure_pre st LB L HA pv lo ab z ist m errv ra sp tp fc ->
      evt psegs
        (fun ms' => -2^63 <= InflateApi2.inflateMark_m ist < 2^63
           /\ zi_pure_post X_none st LB ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F L HA pv lo ab m (InflateApi2.inflateMark_m ist) z ist ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 P_INFLATEMARK_) fc None m (seg_rom psegs)).

  (*        r2: inflateCodesUsed / inflateSyncPoint / inflateValidate / inflateUndermine / inflateResetKeep are not linked in the r2
     pins (no AddrP name;          removed the undocumented calls): their entry pcs, statements and record fields are dropped. *)

  (** the record the inflate arms take as ONE hypothesis (draft 1; grows by fields at the end) *)
  Record zi_libDP : Prop := mkZiLibDP {
    zi_init2 : inflateInit2_stmtP;
    zi_prime : inflatePrime_stmtP;
    zi_getdict : inflateGetDictionary_stmtP;
    zi_mark : inflateMark_stmtP
  }.
End ZiStmtDP.
