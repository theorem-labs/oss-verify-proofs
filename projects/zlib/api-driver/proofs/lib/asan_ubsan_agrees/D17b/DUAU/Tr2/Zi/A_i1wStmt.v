(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(* BOTH-image text Both/DUA/Zi/A_i1wStmt.v (b5 (                ), seat of             ,           ), handed in in
                         NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a contract text's twin, NOT built, NOT a delivery
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(*         (           the arm prover who needs a whole-call statement drafts it, in A_i2wStmt's form, for          's
   fit; pc-inflate proves it; r0 STATEMENT           ): inflateInit_ on the set-16 dsl ASan image as ONE call of the
   model, the plain branch of dsl.c's OP_INF_NEW (ZArmsGen.op_inf_new, plain = 1). On ASan inflateInit_ (<11-15 addr>) is not a
   jump to inflateInit2_: it is its own 112-byte frame with inflateInit2_ (windowBits 15), inflateReset2, inflateReset and
   inflateResetKeep inlined, the machine pieces of A_iinitStmt (iinitA-r1). It is stated as A_i2wStmt r1's
   inflateInit2_stmtA with three differences:
   - the call: a0 = pv, a1 = "1.3.1", a2 = 112 (no windowBits), at A_INFLATEINIT_; the model is the same zliftD over
     inflateInit2_m at DEF_WBITS, as op_inf_new passes it;
   - the unwinder: only the hook's malloc traces. windowBits 15 is never refused, and inflateReset2's zfree call needs
     zalloc or zfree to read NULL there, which the hooks refute (A_iinitStmt), so no free trace is a premise;
   - the stack: inflateInit_'s deepest chain is 112 + A_hookStmt.HOOK_STACK_A = 4240 bytes, under inflateInit2_'s
     I2W_STACK_A = 4256; the premises and the post use I2W_STACK_A, so the post is A_i2wStmt.i2w_postA itself and
     an arm that calls either function (arm 14) continues from one post.
   Statement only.
   zlib 1.4 (                 ; NO statement edit, the comment above is zlib 1.3.1's): on the 1.4 ASan image
   inflateInit_ (<11-15 addr>) IS a jump to inflateInit2_ (`mv a3,a2 ; mv a2,a1 ; li a1,15 ; j inflateInit2_`), and
   I2W_STACK_A is 112 + AFREE_STACK (A_i2wStmt). The statement below is unchanged and is proved from
   inflateInit2_'s whole call at windowBits 15 (A_i1wA).
   THE BOTH IMAGE (b5           ): inflateInit_ is its OWN function again (both listing l.112841: an 80-byte frame,
   __asan_memset, a call of inflateReset2, the two hooks; its machine pieces are Both/DUA/Zi/B_i1Stmt.v's), so its
   whole-call proof composes those pieces, not inflateInit2_'s call. The statement below is unchanged: no windowBits
   is refused, so no free trace is a premise; its deepest chain is 80 + A_hookStmt.HOOK_STACK_A, inside
   I2W_STACK_A = 80 + AFREE_STACK (the Lemma at the end). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2wStmt.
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

Definition A_INFLATEINIT_ : Z := AddrAU.f_inflateInit_.            (** <11-15 addr> at zlib 1.4 *)

Section I1wStmt.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).

  (** inflateInit_(strm = pv, "1.3.1", 112). THE MODEL is
      [zliftD (amallocD RESV) afreeD req_fa G0 (fun hk => inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) DEF_WBITS) d]
      (ZArmsGen.op_inf_new, plain); the post is inflateInit2_'s *)
  Definition inflateInit_stmtA : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock)
           (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo pv : Z),
      (* the heap,          's statics, the D-state the hooks read and bump *)
      AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA CI ->
      LibRepA.lbl_relA (d_blocks d) LBL -> aef_cells psegs PAEF_BLOCK PAEF_EXT m d ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + 1 < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
      (* the machine, the stack (inflateInit2_'s window, which covers inflateInit_'s) *)
      mem_inv psegs m -> RtCellsA.rt_cellsA m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> HIGHMEM_LO <= lo ->
      lo + A_i2wStmt.I2W_STACK_A <= bv_unsigned sp ->
      bv_unsigned sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L -> bv_unsigned sp mod 16 = 0 ->
      stk_shz0 psegs m (bv_unsigned sp) A_i2wStmt.I2W_STACK_A ->
      tp = wz RATP_A -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      (* the unwinder's traces: the hook's malloc only *)
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.A_HOOK_MRA]
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
      (* the version string's first byte, read through its shadow check *)
      bytes_at psegs m A_i2wStmt.A_ZLIB_VERSION_A [Z_to_bv 8 49] ->
      (exists vk, u8ro psegs m (shadow_of A_i2wStmt.A_ZLIB_VERSION_A) [Z_to_bv 8 vk]
                  /\ addr_ok A_i2wStmt.A_ZLIB_VERSION_A vk /\ 0 <= vk < 256) ->
      (* the z_stream: fresh from new_stream, inside a client block in a client window apart from the stack, zero shadow *)
      rw_cells psegs m pv A_i2wStmt.fresh_zstreamA -> pv mod 8 = 0 -> 0 < pv -> shz0 psegs m pv A_i2wStmt.ZSTRM_SIZE_A ->
      amem_rng pv A_i2wStmt.ZSTRM_SIZE_A -> AddrAU.img_hi <= pv ->
      (pv + A_i2wStmt.ZSTRM_SIZE_A <= lo \/ bv_unsigned sp <= pv) ->
      (exists b, In b (LB ++ LBL) /\ ab3_addr b <= pv /\ pv + A_i2wStmt.ZSTRM_SIZE_A <= ab3_addr b + ab3_size b) ->
      (* the footprint: the stack to the run's top, the image, the z_stream, their shadow *)
      rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo) ->
      rng RNG (shadow_of lo) (shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L) - shadow_of lo) ->
      rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
      rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo) ->
      rng RNG pv A_i2wStmt.ZSTRM_SIZE_A -> rng RNG (shadow_of pv) (Z.of_nat (nshz pv A_i2wStmt.ZSTRM_SIZE_A)) ->
      implMDA RNG
        (zliftD (amallocD RESV) afreeD req_fa G0
           (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) DEF_WBITS) d) s
        (A_i2wStmt.i2w_postA AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz A_i2wStmt.A_ZLIB_VERSION_A) (wz A_i2wStmt.ZSTRM_SIZE_A) a3
                 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz A_INFLATEINIT_) fc None m (seg_rom psegs)).
End I1wStmt.

(** the bound the comment cites: inflateInit_'s chain fits inside inflateInit2_'s window *)
Lemma i1w_stack_fits : 80 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.HOOK_STACK_A
                       <= A_i2wStmt.I2W_STACK_A.
Proof. vm_compute. discriminate. Qed.
