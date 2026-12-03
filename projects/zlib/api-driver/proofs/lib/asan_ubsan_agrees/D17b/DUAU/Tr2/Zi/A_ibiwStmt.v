(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(* BOTH-image text Both/DUA/Zi/A_ibiwStmt.v (b5 (                ), seat of             ,           ), handed in in
                         NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a contract text's twin, NOT built, NOT a delivery
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(*        (arm 24 on ASan; the   's        rule: the arm prover drafts the whole-call statement in A_i2wStmt's form, for
            's fit; r0 STATEMENT           ): inflateBackInit_ on the set-17 dsl ASan image as ONE call of the model, as
   dsl.c's OP_INF_BACK calls it (ZArmsGen.op_inf_back):
     zliftD (amallocD RESV) afreeD req_fa G0 (fun hk => InfBack.inflateBackInit_m hk zstrm0 wb false).
   Its proof composes A_ibiStmt's machine pieces (abiA_enter / abiA_za0 / abiA_zaS) with A_hookStmt.zalloc_hookA.
   What differs from A_i2wStmt.inflateInit2_stmtA:
   - the z_stream is dsl_step's local st, in a fake frame of FK (dsl_step's class-3 frame), as the arm leaves it:
     memset to zero, then the hooks (A_i2wStmt.fresh_zstreamA, word for word); not a heap block from new_stream;
   - windowBits is 8 + choice 8, so 8 .. 15, and the window (sc_win's payload) is not NULL: the only failure is the
     zalloc refusal (Z_MEM_ERROR, msg NULL, no grant), and no free trace is a premise;
   - on Z_OK the state is ZiBackStmtA.brep_infA at the grant S (the window pointer = the caller's window; no window
     block), and st holds state = S (ZiBackStmtA.zstrm_back_cellsA's shape), with its zero shadow kept;
   - the stack: inflateBackInit_'s 48-byte frame and the zalloc hook's chain below it (IBIW_STACK_A).
   r1 (             , found by A24A): the Z_OK case also gives the state's inflateBack entry facts, U's
   ZiBackStmtDU word for word (0 < wsize <= WIN_A, wnext = 0, sane = 1); inflateBack_stmtA asks for them and only the
   init's model knows them.
   Statement only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState InfBack.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2wStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_ibiStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiBackStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(** the stack an inflateBackInit_ call uses below its sp: its 48-byte frame, the zalloc hook's chain below it *)
Definition IBIW_STACK_A : Z := 48 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.HOOK_STACK_A.

(** what inflateBackInit_ may write among the caller's client addresses: the z_stream, and the zalloc hook's two
    counters (the grant itself joins the heap list) *)
Definition ibiwX (pv a : Z) : Prop := LibRepA.fp_strmA pv a \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a.

Section IbiwStmt.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).

  (** the post; [r] = ((the new state or None, the z_stream, the call's result), d'). Back at ra with a0 = rc and every
      callee-saved register kept; the D-state: the grant prepended to the table, the counter advanced, nothing else;
      the heap: the grant's blocks NL joined; the stack and its window's zero shadow; the frame rule; the result *)
  Definition ibiw_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (L : alayout) (RNG : footprint)
      (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (lo pv w : Z) (m : mem)
      (r : (option inflate_state * zstrm * Z) * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    let '(res, d') := r in let '(os, z1, rcv) := res in
    ITreeAU2.fp_le RNG RNG' /\
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
           (nb : list (N * (aptrA * Z))) (NL : list ablk3),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc'
      (* the D-state *)
      /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
      /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 1
      /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
      (* the heap *)
      /\ LibRepA.lbl_relA nb NL
      /\ AHEAPa L RNG' (psa_m s') (map to_ablock (LB ++ NL ++ LBL) ++ FK) m' /\ psa_so s' = psa_so s
      /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d'
      (* the machine *)
      /\ mem_inv psegs m' /\ RtCellsA.rt_cellsA m' /\ stk psegs m' lo (bv_unsigned sp)
      /\ stk_shz0 psegs m' (bv_unsigned sp) IBIW_STACK_A
      /\ (forall a, 0 <= a < 2^64 ->
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK)
              (bv_unsigned sp) a -> ~ ibiwX pv a ->
            m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None))
      /\ shz0 psegs m' pv ZiBackStmtA.ZSTRM_SIZE_BA
      (* the result *)
      /\ -2^31 <= rcv < 2^31
      /\ match os with
         | Some ist => rcv = Z_OK /\ Permutation (map fst nb) (LibRepA.inf_blksA ist)
                       /\ 0 < is_wsize ist <= ZiBackStmtA.WIN_A /\ is_wnext ist = 0 /\ is_sane ist = 1
                       /\ exists S j1 j2, ZiBackStmtA.brep_infA m' (LibRepA.bmapA (nb ++ d_blocks d) (NL ++ LBL)) S w ist
                          /\ rw_cells psegs m' pv (ZiBackStmtA.zstrm_back_cellsA j1 S j2)
                          /\ (S + ZiBackStmtA.ISTATE_SIZE_A <= pv \/ pv + ZiBackStmtA.ZSTRM_SIZE_BA <= S)
         | None => rcv <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegs m' pv A_i2wStmt.fresh_zstreamA
         end.

  (** inflateBackInit_(strm = pv, windowBits = wb, window = w, "1.3.1", 112). THE MODEL is
      [zliftD (amallocD RESV) afreeD req_fa G0 (fun hk => InfBack.inflateBackInit_m hk zstrm0 wb false) d]
      (ZArmsGen.op_inf_back) *)
  Definition inflateBackInit_stmtA : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo pv wb w : Z),
      (* the heap,          's statics, the D-state the hook reads and bumps *)
      AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA CI ->
      LibRepA.lbl_relA (d_blocks d) LBL -> aef_cells psegs PAEF_BLOCK PAEF_EXT m d ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + 1 < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
      (* the machine, the stack *)
      mem_inv psegs m -> RtCellsA.rt_cellsA m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> HIGHMEM_LO <= lo -> lo + IBIW_STACK_A <= bv_unsigned sp ->
      bv_unsigned sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L -> bv_unsigned sp mod 16 = 0 ->
      stk_shz0 psegs m (bv_unsigned sp) IBIW_STACK_A ->
      tp = wz RATP_A -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      (* the unwinder's traces: the hook's malloc *)
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.A_HOOK_MRA]
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
      (* the version string's first byte, read through its shadow check *)
      bytes_at psegs m A_i2wStmt.A_ZLIB_VERSION_A [Z_to_bv 8 49] ->
      (exists vk, u8ro psegs m (shadow_of A_i2wStmt.A_ZLIB_VERSION_A) [Z_to_bv 8 vk]
                  /\ addr_ok A_i2wStmt.A_ZLIB_VERSION_A vk /\ 0 <= vk < 256) ->
      (* the z_stream: dsl_step's st, zeroed and hooked, inside a fake frame of FK apart from the stack, zero shadow *)
      rw_cells psegs m pv A_i2wStmt.fresh_zstreamA -> pv mod 8 = 0 -> 0 < pv -> shz0 psegs m pv ZiBackStmtA.ZSTRM_SIZE_BA ->
      amem_rng pv ZiBackStmtA.ZSTRM_SIZE_BA -> AddrAU.img_hi <= pv ->
      (pv + ZiBackStmtA.ZSTRM_SIZE_BA <= lo \/ bv_unsigned sp <= pv) ->
      ZiBackStmtA.in_fake_listA FK pv ZiBackStmtA.ZSTRM_SIZE_BA ->
      (* the footprint: the stack to the run's top, the image, the z_stream, their shadow *)
      rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo) ->
      rng RNG (shadow_of lo) (shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L) - shadow_of lo) ->
      rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
      rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo) ->
      rng RNG pv ZiBackStmtA.ZSTRM_SIZE_BA -> rng RNG (shadow_of pv) (Z.of_nat (nshz pv ZiBackStmtA.ZSTRM_SIZE_BA)) ->
      (* windowBits as op_inf_back passes it (8 + choice 8); the window: sc_win's payload *)
      8 <= wb <= 15 -> 0 < w < 2^64 ->
      implMDA RNG
        (zliftD (amallocD RESV) afreeD req_fa G0 (fun hk => InfBack.inflateBackInit_m hk zstrm0 wb false) d) s
        (ibiw_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK lo pv w m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz wb) (wz w) (wz A_i2wStmt.A_ZLIB_VERSION_A)
                 (wz A_i2wStmt.ZSTRM_SIZE_A) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz A_ibiStmt.A_IBI) fc None m (seg_rom psegs)).
End IbiwStmt.
