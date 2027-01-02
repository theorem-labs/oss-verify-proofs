(*                                  (                     ;           's list       ): the r2 ASan edition D17b/DUA/Tr2/Sp/A_csiteS.v of
           D17b/DUA/Sp/A_csiteS.v (md5                                 , replay 0) by           's               +              +
                apply               (0 unmapped, 1 log row), text otherwise unchanged. r2 check: the ASan pin's dsl_cstr equals the
   11-15 one up to addresses (tr-plan              api-driver.asan dsl_cstr@dsl.c equal 32/32), so the 48-byte frame / take / zalloc /
   __asan_memcpy shape below holds on r2. Statement only. *)
(* s5 (      ,                 ),             Orig/ EDITION r0 over the mover's twin                                  (kept beside as .source), IN THE
   CONTRACT ROUND (ArmStmtA r4: the conjunct is `ac_sp F - 32 <= al_top (ac_L F)`;             's rulings on the site
   texts): the statement gains the premise `sp <= ac_sp F - 32` after the frame's equation. A caller closes the premise by `lia` from where its sp stands (at or below
   ac_s1 F = ac_sp F - 704). Nothing else differs. By                             (set A). *)
(* reloc14 cd13589385c9a0b1b610607c964c24e7 *)
(* mmap-port (ASan arm 8,            the dsl_cstr site, its statement filed before its walk for          's fit;
   r4             on success the post also gives the string's shape: its values are bytes, it holds its NUL, and it
   is at most 129 long (take's cap 128, plus the NUL); arm 8 files the name and comment in the header record, whose
   representation (ZtRepA.obuf_cellsA) and table invariant (ZtInvU.hdr_nul) read these;
   r2             the post also says what the model kept and grew, which arm 8's allocation-phase invariant tracks
   (U's ax8): d_h, d_t, d_blocks and V's handle cells (mv_h) as at the entry; d_arena unchanged on NULL, the new
   block's (p, size) in front on success; csA_postA takes the entry's cell record c; r1             the post's keep covers the whole library footprint at the entry, as A_minvA's LR_FRAME reads it (the
   blocks of ac_lb F ++ LA ++ LBL, dsl.c's statics, those blocks' shadow), not only the caller's blocks: arm 8 writes
   its header block between the two calls, so it carries the librep of the arena as it was before its grants (U's
   A8_lem.lib_of_old) across each call and regrows it by LR_ARENA; r0
   STATEMENT           , over ArmStmtA r12): an arm calls dsl_cstr(V), the model's DslPrimD.dsl_cstr Lz 128 over the
   ASan allocator. Arm 8 [def_header] calls it twice, for the header's name and comment (DUA/Sp/A8_segA's a8A_s15 /
   a8A_s17). On ASan dsl_cstr ([a1115]) is U's function with __asan_memcpy in place of memcpy, and without U's
   `len = 0` store: a 48-byte frame (ra, s0, s1, s2 saved; the length cell at sp + 8); dsl_take(V, 128, &len)
   (DUA/Sp/A_take); len >> 16 != 0 -> NULL (never: take's cap is 128); dsl_zalloc(V, len + 1) (A_sitesA.zalloc_siteA);
   NULL -> NULL; len != 0 -> __asan_memcpy(q, p, len) (D6A/CalleeF6a.asan_memcpy_run6aF); returns q. dsl_zalloc zeroes
   the block, so the NUL is never stored.
   The shape is the keep site's (DUA/Sp/A_ksiteS.keep_siteA_stmt):
   - the footprint form (D6A/ImplA.implMDA over RNG, fp_le RNG RNG' in the post);
   - the arm hands over its OPENED invariant (A_minvA.MemInvAo, LA LBL errv named) and its frame cells at sp;
   - the post gives the invariant back OPENED at the same LBL and errv, with the arena list LA' named: LA on NULL,
     the new block in front of LA on success. A caller that wrote into one of its own arena blocks (arm 8's header h
     before the name and comment) keeps those bytes by the post's byte-level keep over the blocks of
     (ac_lb F ++ LA ++ LBL), dsl.c's statics and those blocks' shadow (r1): this call writes only V's pc cell, its own
     frame below sp, the new block and the allocator's state;
   - on success the block's payload holds the returned bytes (the string and its NUL) at A + 16, a0 = A + 16;
   - [mfA 0]: the model frame (take moves d_pc within the frame; the grant adds one arena block).
   Statement only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA A_ksiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Definition A_CSTR : Z := AddrA.f_dsl_cstr.
(** dsl_cstr's own frame (48) and the deepest call below it: dsl_zalloc's window (dsl_take needs 64, __asan_memcpy
    Callee6a's AM_STK = 4096, both less) *)
Definition CSTR_STACK_A : Z := 48 + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.ZALLOC_STACK_A.

Section CsiteS.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  (** THE instance of dsl_cstr on ASan (zlib_targetDA's allocator) *)
  Definition cstrA : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj (option (list Z)) :=
    @DslPrimD.dsl_cstr PStateA aptrA zt zobj (amallocD RESV) DslZlib.Lz 128.

  (** the site's post: back at the arm's return address with its sp, gp, tp and callee-saved registers, a0 = the
      string's address (0 when none); the invariant OPENED at the model's D-state, at the caller's LBL and errv and the
      arena list LA' (LA, or the new block in front of it); the arm's frame cells intact; the arm-level preservation;
      the model frame; the bytes and writability of the caller's blocks and the entry arena kept; and the result *)
  Definition csA_postA (F : actxA) (d : DS) (c : vmc) (m : mem) (LA LBL : list ablk3) (errv : word) (sp : Z) (frame : list cell)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      : option (list Z) * DS -> PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint -> machine_state -> Prop :=
    fun r s' RNG' ms' => let '(res, d') := r in
      exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
             (c' : vmc) (LA' : list ablk3),
        ms' = MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                 FR' (ret_pc x1) fc' None m' (seg_rom psegs)
        /\ frm0 fc' /\ MemInvAo librep hp AI glob_shzA F RNG' d' s' m' c' LA' LBL errv
        /\ rw_cells psegs m' sp frame
        /\ presFA AI F (winVA F) m m' /\ dinv d' /\ mfA 0 d d'
        (* r2: the tables, the handles and the block ids are the entry's, and so are V's handle cells *)
        /\ d_h d' = d_h d /\ d_t d' = d_t d /\ d_blocks d' = d_blocks d /\ mv_h c' = mv_h c
        /\ (forall a, 0 <= a < 2^64 ->
              (in_ablk3 (ac_lb F ++ LA ++ LBL) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
               \/ (exists a', in_ablk3 (ac_lb F ++ LA ++ LBL) a' /\ a = shadow_of a')) ->
              m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None))
        /\ match res with
           | None => a0 = wz 0 /\ LA' = LA /\ d_arena d' = d_arena d
           | Some l => exists (p : aptrA) (A : Z),
               LA' = (p, A, 16 + zlength l) :: LA /\ a0 = wz (A + 16)
               (* r2: the model's arena grew by the block *)
               /\ d_arena d' = (p, 16 + zlength l) :: d_arena d
               /\ rw_cells psegs m' (A + 16) [CB (length l) (to_bytes l)]
               (* r4: the string's shape *)
               /\ Forall (fun v => 0 <= v < 256) l /\ In 0 l /\ zlength l <= 129
           end.

  Definition cstr_siteA_stmt : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA) (m : mem)
           (c : vmc) (LA LBL : list ablk3) (errv : word) (sp : Z) (frame : list cell)
           (x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG -> MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv -> dinv d ->
      0 < zlength (d_prog d) -> d_pc d <= d_fe d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      (* the arm's frame: its cells at sp, up to target_run's sp; room below for dsl_cstr and its deepest callee *)
      rw_cells psegs m sp frame -> sp + Z.of_nat (cells_size frame) = ac_sp F -> sp <= ac_sp F - 32 -> sp mod 16 = 0 ->
      ac_sp F - ARM_STACK_A + CSTR_STACK_A <= sp ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA RNG (cstrA d) s
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
           /\ csA_postA F d c m LA LBL errv sp frame x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
        (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz A_CSTR) fc None m (seg_rom psegs)).
End CsiteS.
