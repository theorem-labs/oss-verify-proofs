(*                          (            ,        row 33): r2 port of         D17b/DUA/Zi/A_i2wStmt.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt. *)
(* pc-inflate (                        form (i): one whole-call statement per API function; r0 STATEMENT           , for
            's fit): inflateInit2_ on the set-16 dsl ASan image as ONE call of the model, the ASan twin of
   DU/Zi/ZiStmtDU.inflateInit2_stmtU. Its proof composes the machine pieces of A_i2Stmt (i2A-r1), the hooks of A_hookStmt
   (zalloc_hookA / zfree_hookA) and inflateReset's whole call. What differs from U:
   - the model runs over the ASan allocator: zliftD (amallocD RESV) afreeD, as A_hookStmt's hooks;
   - the heap is the ASan heap interface: AHEAP over the caller's blocks LB, the library's LBL (in table order, lbl_relA)
     and the fake frames FK; the grant's block joins in the post as on U;
   - the footprint form: implMDA over RNG, fp_le RNG RNG' in the post; the stack, the image, the z_stream and their
     shadow in RNG;
   - the stack: the call's frame (112 at zlib 1.4) and the hook chain below it with zero shadow (stk_shz0), kept in
     the post;
   - the unwinder: ASan's malloc records the trace [AMALLOC_PC; A_HOOK_MRA] (the hook calls malloc with s0 below sp,
     A_hookStmt), and when windowBits is refused the zfree hook tail-calls free with inflateInit2_'s sp, s0 = pv + 80 (a
     heap address, so the chain stops at once) and ra = A_I2_RA_ZF: those traces are premises (al_U), the second only
     for a refused windowBits;
   - the frame rule: every client address of the heap interface at the caller's sp but the z_stream and the hook's
     two counters (hook_XA) is kept, A_hookStmt.hpresA's form;
   - on Z_OK the stream's representation is ZiRepA.srep_infA over the grown block map; otherwise the z_stream is fresh
     again, as on U.
   r1 (      ): on Z_OK also the new state's carrier, InflateCarDef.CAR ist. U's want_inf tail gets it from
   InflateCarrier.car_init2 at the model's leaf; the ASan layer has no leaf lemma, so the whole call states it.
   PEND_INTRO_A's zt_slot_okA needs it.
   r2 (      ,        's ask       , ruled                 ): on failure also the model's msg is NULL,
   zs_msg (zr_strm zr) = MSG_NULL (inflateInit2_m clears msg first and every failure return carries that z). Arm 14's
   note_msg on the failed stream needs it (A_notemsgS's msg premise); the ASan layer has no leaf lemma for it either.
   Statement only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateCarDef.
Import -(notations) ZIface InflateState.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA A_ir2Stmt A_i2Stmt A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Definition A_INFLATEINIT2_ : Z := AddrA.f_inflateInit2_.          (** [a1115] at zlib 1.4 *)
Definition A_ZLIB_VERSION_A : Z := AddrA.d___str__42.             (** ZLIB_VERSION, [a1115]: a2 at both call sites *)
(** the stack an inflateInit2_ call uses below its sp: its frame and the deepest chain below it: inflateReset's
    frame with __asan_memset's window (A_i2Stmt.ai2A_geo), its own memset's window, the zalloc hook's chain
    (32 + AMALLOC_STACK); since AFREE_STACK = 8192 (         ) the zfree hook's free (AFREE_STACK, below
    inflateInit2_'s frame) is the deepest, and the others fit below it.
    zlib 1.4 (                 , STATEMENT EDIT; the 1.4 ASan image, inflateInit2_ [a1115]: `add sp,sp,-112`,
    thirteen saves; inflateReset [a1115]: `add sp,sp,-144`): the frame is 112 bytes (1.3.1: 96), inflateReset's 144
    (1.3.1: 64) *)
Definition I2W_STACK_A : Z := 112 + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK.
(** sizeof(z_stream) *)
Definition ZSTRM_SIZE_A : Z := 112.

(** a fresh z_stream as dsl.c's new_stream leaves it on ASan (A_wantinfWA.wi_hooksA): zeroed by dsl_zalloc, then
    zalloc / zfree = the hooks, opaque = 0 *)
Definition fresh_zstreamA : list cell :=
  [CB 64 (repeat (Z_to_bv 8 0) 64); C8 (wz AddrA.f_fa_zalloc_hook); C8 (wz AddrA.f_fa_zfree_hook); C8 (wz 0);
   CB 24 (repeat (Z_to_bv 8 0) 24)].

(** what inflateInit2_ may write among the caller's client addresses: the z_stream, and the zalloc hook's two counters *)
Definition i2wX (pv a : Z) : Prop := LibRepA.fp_strmA pv a \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA a.

Section I2wStmt.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).

  (** the post; [r] = ((the new state or None, the call's result), d'). Back at ra with a0 = rc and every callee-saved
      register kept; the D-state: the grant prepended to the table, the counter advanced, nothing else; the heap: the
      grant's blocks NL joined; the stack and its window's zero shadow; the frame rule; and the result *)
  Definition i2w_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (L : alayout) (RNG : footprint)
      (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (HA : Z -> option Z) (lo pv : Z) (m : mem)
      (r : (option inflate_state * ZRet) * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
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
      /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 1
      /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
      (* the heap *)
      /\ LibRepA.lbl_relA nb NL
      /\ AHEAPa L RNG' (psa_m s') (map to_ablock (LB ++ NL ++ LBL) ++ FK) m' /\ psa_so s' = psa_so s
      /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d'
      (* the machine *)
      /\ mem_inv psegs m' /\ RtCellsA.rt_cellsA m' /\ stk psegs m' lo (bv_unsigned sp)
      /\ stk_shz0 psegs m' (bv_unsigned sp) I2W_STACK_A
      /\ (forall a, 0 <= a < 2^64 ->
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK)
              (bv_unsigned sp) a -> ~ i2wX pv a ->
            m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None))
      (* the result *)
      /\ -2^31 <= zr_rc zr < 2^31
      /\ match os with
         | Some ist => zr_rc zr = Z_OK /\ Permutation (map fst nb) (LibRepA.inf_blksA ist)
                       /\ ZiRepA.srep_infA m' (LibRepA.bmapA (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist
                       /\ is_head ist = 0 /\ InflateCarDef.CAR ist
         | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegs m' pv fresh_zstreamA
                   /\ zs_msg (zr_strm zr) = MSG_NULL
         end.

  (** inflateInit2_(strm = pv, windowBits = wb, "1.3.1", 112). THE MODEL is
      [zliftD (amallocD RESV) afreeD req_fa G0 (fun hk => inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) wb) d]
      (ZArmsGen.want_inf / op_inf_new) *)
  Definition inflateInit2_stmtA : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock)
           (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo pv wb : Z),
      (* the heap,          's statics, the D-state the hooks read and bump *)
      AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_ciA CI ->
      LibRepA.lbl_relA (d_blocks d) LBL -> aef_cells psegs PAEF_BLOCK PAEF_EXT m d ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + 1 < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
      (* the machine, the stack *)
      mem_inv psegs m -> RtCellsA.rt_cellsA m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> HIGHMEM_LO <= lo -> lo + I2W_STACK_A <= bv_unsigned sp ->
      bv_unsigned sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L -> bv_unsigned sp mod 16 = 0 ->
      stk_shz0 psegs m (bv_unsigned sp) I2W_STACK_A ->
      tp = wz RATP_A -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      (* the unwinder's traces: the hook's malloc; free's at inflateInit2_'s zfree call, when windowBits is refused *)
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.A_HOOK_MRA]
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L) ->
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L) ->
      (~ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_ir2Stmt.ir2_ok wb ->
       In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2Stmt.A_I2_RA_ZF]
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L)) ->
      (* the version string's first byte, read through its shadow check *)
      bytes_at psegs m A_ZLIB_VERSION_A [Z_to_bv 8 49] ->
      (exists vk, u8ro psegs m (shadow_of A_ZLIB_VERSION_A) [Z_to_bv 8 vk] /\ addr_ok A_ZLIB_VERSION_A vk /\ 0 <= vk < 256) ->
      (* the z_stream: fresh from new_stream, inside a client block in a client window apart from the stack, zero shadow *)
      rw_cells psegs m pv fresh_zstreamA -> pv mod 8 = 0 -> 0 < pv -> shz0 psegs m pv ZSTRM_SIZE_A ->
      amem_rng pv ZSTRM_SIZE_A -> AddrA.img_hi <= pv -> (pv + ZSTRM_SIZE_A <= lo \/ bv_unsigned sp <= pv) ->
      (exists b, In b (LB ++ LBL) /\ ab3_addr b <= pv /\ pv + ZSTRM_SIZE_A <= ab3_addr b + ab3_size b) ->
      (* the footprint: the stack to the run's top, the image, the z_stream, their shadow *)
      rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L - lo) ->
      rng RNG (shadow_of lo) (shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L) - shadow_of lo) ->
      rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
      rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) ->
      rng RNG pv ZSTRM_SIZE_A -> rng RNG (shadow_of pv) (Z.of_nat (nshz pv ZSTRM_SIZE_A)) ->
      (* windowBits as want_inf / op_inf_new pass it (a sign-extended int) *)
      -2^31 <= wb < 2^31 ->
      implMDA RNG
        (zliftD (amallocD RESV) afreeD req_fa G0 (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) wb) d) s
        (i2w_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz wb) (wz A_ZLIB_VERSION_A) (wz ZSTRM_SIZE_A) a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz A_INFLATEINIT2_) fc None m (seg_rom psegs)).
End I2wStmt.
