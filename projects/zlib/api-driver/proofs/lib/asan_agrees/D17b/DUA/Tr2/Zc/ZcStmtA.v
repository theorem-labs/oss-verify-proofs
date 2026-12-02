(*                          (            ,        row 33): r2 port of         D17b/DUA/Zc/ZcStmtA.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc.ZcStmtA. *)
(* unit-d            (          item 4; DRAFT r0 for          's fit): the ASan one-shot compress / uncompress
   statements and the record arms 1 / 2 take, the twins of mmap-port's DP/Zc/ZcStmtDP (r5) on the set-16 dsl ASan
   image, in the form of        's DUA/Zd/A_d2wStmt (deflateInit2_stmtA). The binary: compress2 (1040 bytes) and
   compress (1036, a separate copy at Z_DEFAULT_COMPRESSION, as on plain) each take a class-2 fake frame
   (__asan_stack_malloc_2, the real stack below an aligned sp as its fallback) for the z_stream and the locals, then
   deflateInit_, deflate (twice: the loop), deflateEnd; uncompress2 (1264) the same over inflateInit_, inflate,
   inflateEnd; uncompress is a 16-byte wrapper (sourceLen stored at its sp), walked by the arm over uncompress2_stmtA,
   so no statement of its own. What differs from P:
   - the model runs over the ASan allocator: zliftD (amallocD RESV) afreeD req_zc, as A_d2wStmt's;
   - the heap is the ASan heap interface: AHEAP over the caller's blocks LB, the library's LBL (lbl_relA) and the
     fake frames FK; every grant is freed again before the return, so the post has the same block lists;
   - the fake region in RNG (the runtime's fake-frame contracts, classes 2 and 1, stay the walks' Section hypotheses,
     as A_d2wStmt's runtime contracts do), the unwinder's traces of every malloc / free site the calls reach (the zalloc
     hook's malloc; deflateEnd's five and inflateEnd's two ZFREE sites), and the stack's writable shadow;
   - the image's tables as the ASan deflate / inflate contracts read them: trees' and the crc / adler tables' zero
     shadow, the configuration table (DeflPremA.dcfg_okA), the version string's first byte and its shadow; inflate's
     own image premise is the Section variable INF_IMG until its owners name it (TO CONFIRM, pc-inflate);
   - the caller's buffers are client addresses of the heap interface (AMalloc_iface.aclient_addr: a block of LB or
     the stack above sp), above the image (rt_cellsA, as ZdStmt2A r2), with ZdStmtA.slice_okA's shadow facts
     (__asan_memcpy's and the length cells' checks), and the frame rule is AMalloc_iface's (A_d2wStmt's form) outside
     zcXA (the destination, the length cell(s), the zalloc hook's two counters);
   - the stack: ZC_STACK_A below sp with zero shadow, kept in the post (generous; the prover may lower it).
   TO CONFIRM at the fit: the fake-frame classes inflate's chain takes; ZC_STACK_A; whether the arms place the
   buffers in LB blocks only. Statements only. NEW.
   r1 (unit-d       ,          's        FIT and        answer): the malloc traces are the ZALLOC sites' own, since zcalloc and
              tail-call malloc: a MALLOCS list beside FREES replaces the dsl hook's trace (deflateInit2_'s five sites;
   inflateInit2_'s state site). The call's own frame is a fake one: uar_on and a free class-2 slot
   (FrameOccA.sm_free), so s0 at those sites (strm + 48 / + 80) is off the thread stack and each trace has two entries.
   The inflate-side frees: inflateEnd's two, inflateInit2_'s and inflateReset2's (ArmStmtA's ATRACES_A rows).
   updatewindow's window malloc is NOT two entries: s0 there is inflate's frame pointer, on the thread stack, so the
   unwinder walks inflate's and uncompress2's frame records (ri = uncompress2 + 0x334 / + 0x378, then ra) into the
   caller's chain CT: uncompress2_stmtA takes          's uchain premise for it, at the entry registers.
   r2 (unit-d       ): zcalloc tail-calls           , which on a denied grant stores ENOMEM to errno (musl's TLS cell
   RERRNO_A, a client address when the arms' CI covers it, as A_defnewA's ACI_ERRNO says) before returning NULL; the
   dsl hook does not. So errno joins zcXA, zc_preA has the errno cell, and zc_postA gives it back at some value.
   Also, compress2 / compress pass compress.c's own version string (ZC_VER_C) and uncompress2 passes uncompr.c's
   (ZC_VER_U), not dsl.c's: zc_preA takes the string as [vp].
   r4 (unit-d       ,          's        FIT): zc_cbufsA's *destLen lies in a live fake frame of FK
   (ZiBackStmtA.in_fake_listA), not in a heap block of LB: the arms pass a local of dsl_step's fake frame.
   r5 (unit-d, W5;          ,                  item 5, ZcHkStmtIA r2): uncompress2's trace and placement facts as
   ZcHkStmtIA's inflate contracts take them. inflateInit_'s state ZALLOC traces three entries on ASan
   ([AMALLOC_PC; inflateInit_ + 0x13c; ra] ++ CT: s0 there is uncompress2's frame pointer), so UNZ_MALLOCS is empty
   and [uncompress2_stmtA] takes a uchain premise at UDEPTH - 1 for it, beside r1's window one; 4096 <= ra (the
   unwinder's step through uncompress2's record); UNZ_FREE_RAS is inflateEnd's two sites (inflateInit2_'s and
   inflateReset2's are inlined away from uncompress2's call); src - 4 lies in a heap block of LB (inflate_zcA takes
   no fake input) and dst in a heap block of LB or a live fake frame of FK. inflate's image premise stays the
   Section variable INF_IMG: inflate's frame rule keeps client addresses only, so the tables' shadow is carried the
   arms' way, a glob_shzA-like predicate kept when CI's shadow is kept (GS_FRAME's shape); the arms pass theirs. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate InflateHead.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA DeflPremA TreesApiF6a FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookStmt A_i2wStmt ZiBackStmtA A_infwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdStmtA A_d2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(** entry pcs on ASan, from the table *)
Definition A_COMPRESS2 : Z := AddrA.f_compress2.
Definition A_COMPRESS : Z := AddrA.f_compress.
Definition A_UNCOMPRESS2 : Z := AddrA.f_uncompress2.
Definition A_UNCOMPRESS : Z := AddrA.f_uncompress.   (* zlib 1.4: uncompress is its own function over uncompress2_z *)
(** the stack the one-shot calls may use below their entry sp (generous: the frame, its realignment, the deflate /
    inflate chains with the runtime's windows) *)
Definition ZC_STACK_A : Z := 65536.
(** the schedule ticks one call consumes at most (P's ZC_TICKS) *)
Definition ZC_TICKS_A : Z := 5.
(** r1: the return addresses of the ZALLOC calls (zcalloc and            tail-call malloc, so the trace is
    [AMALLOC_PC; the site]): deflateInit2_'s five (state, window, prev, head, pending_buf); inflateInit2_'s state *)
(* zlib 1.4 (      ,           ; board       , s3's ZdInitHookZcA1 l.72): the four later sites as the 1.4 ASan image
   has them (`jalr a3` at deflateInit2_ + 0x358, 0x3a0, 0x3e8, 0x474; 1.3.1: returns + 0x360, 0x3a8, 0x3f0, 0x47c);
   they are s3's A_diStmt.A_DI_RA_W / P / H / B and DslSpec/ArmStmtA.ATRACES_A's rows *)
Definition ZC_DMALLOCS : list Z :=
  [AddrA.f_deflateInit2_ + 0x1c0; AddrA.f_deflateInit2_ + 0x35c; AddrA.f_deflateInit2_ + 0x3a4;
   AddrA.f_deflateInit2_ + 0x3ec; AddrA.f_deflateInit2_ + 0x478].
(* zlib 1.4 (                 , from               's draft r1, facts read off the 1.4 ASan image): inflateInit_
   ([a1115]) tail-jumps to inflateInit2_, whose state ZALLOC (`jalr a3` at [a1115]) returns to + 0x13c with s0 =
   strm + 80 in uncompress2_z's class-2 fake frame, off the stack: the walk stops at once (ATRACES_A's row
   [AMALLOC_PC; f_inflateInit2_ + 0x13c]). At 1.3.1 this list was empty and the state malloc was uncompress2_stmtA's
   uchain premise (inflateInit_ inlined inflateInit2_ and kept uncompress2's frame pointer). *)
Definition UNZ_MALLOCS : list Z := [AddrA.f_inflateInit2_ + 0x13c].
(** r2: the version strings the calls pass to deflateInit_ / inflateInit_: compress.c's (compress2 and compress) and
    uncompr.c's, each its own ".str" (dsl.c's A_i2wStmt.A_ZLIB_VERSION_A is a third copy) *)
Definition ZC_VER_C : Z := AddrA.d_compress____str.
Definition ZC_VER_U : Z := AddrA.d_uncompr____str.
(** the return addresses of the inflate side's ZFREE calls (zcfree tail-calls free): inflateEnd's two (window,
    state); r5: only those two are reachable from uncompress2 *)
Definition UNZ_FREE_RAS : list Z := [AddrA.f_inflateEnd + 0x128; AddrA.f_inflateEnd + 0x15c].

(** what a call may write among the caller's client addresses: the destination, the length cell(s), the zalloc
    hook's two counters, errno (r2:           's denial) *)
Definition zcXA (dst dcap dlc slc a : Z) : Prop :=
  (dst <= a < dst + dcap) \/ (dlc <= a < dlc + 8) \/ (slc <> 0 /\ slc <= a < slc + 8)
  \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA a \/ (RERRNO_A <= a < RERRNO_A + 4).

Section ZcStmtA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  (* inflate's image premise: the arms pass their globals' shadow predicate (glob_shzA); the proof takes that it
     gives inflate's four image facts and is kept when CI's shadow is kept (GS_FRAME's shape) *)
  Variable INF_IMG : mem -> Prop.

  (** a caller's buffer: client addresses of the heap interface at the caller's sp *)
  Definition zc_clientA (LB : list ablk3) (FK : list ablock) (sp a n : Z) : Prop :=
    forall x, a <= x < a + n ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock LB ++ FK) sp x.

  (** the common PRE of the three calls: the heap, the allocator, the hooks, the runtime's fake frames, the machine and
      the stack, the unwinder's traces (the zalloc hook's malloc and the ZFREE sites in [FREES]), the tables *)
  Definition zc_preA (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock)
      (m : mem) (ra sp tp : word) (fc : bv 32) (lo : Z) (MALLOCS FREES : list Z) (vp : Z) : Prop :=
    AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_ciA CI
    /\ LibRepA.lbl_relA (d_blocks d) LBL /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m d
    /\ 0 <= d_sched32 d < 2^32 /\ 0 <= d_alloc_n d /\ d_alloc_n d + ZC_TICKS_A < 2^31
    /\ Forall (fun b => 0 <= b < 256) (d_cfg d) /\ ids_ok (d_blocks d) (d_alloc_n d)
    (* the fake frames' region in the footprint (the call's own frame is class 2, build_tree's class 1; the runtime's
       stack_malloc / release contracts are the walks' Section hypotheses, discharged at the top) *)
    /\ AFake_iface.afake_rng L RNG
    (* r1: the call's own frame is a fake one (the fake stack on, a free class-2 slot) *)
    /\ uar_on psegs m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free L (map to_ablock (LB ++ LBL) ++ FK) 2
    (* the machine, the stack; r2: errno's cell *)
    /\ mem_inv psegs m /\ RtCellsA.rt_cellsA m /\ (exists errv, rw_cells psegs m RERRNO_A [C4 errv])
    /\ stk psegs m lo (bv_unsigned sp) /\ ATOP + 4096 <= lo /\ HIGHMEM_LO <= lo /\ lo + ZC_STACK_A <= bv_unsigned sp
    /\ bv_unsigned sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L /\ bv_unsigned sp mod 16 = 0
    /\ stk_shz0 psegs m (bv_unsigned sp) ZC_STACK_A /\ ShadowWrA.stk_shw psegs m (bv_unsigned sp) ZC_STACK_A
    /\ tp = wz RATP_A /\ bv_unsigned ra mod 2 = 0 /\ frm0 fc
    (* the unwinder's traces (r1: the ZALLOC sites' own) *)
    /\ Forall (fun r => In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; r]
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L)) MALLOCS
    /\ In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L)
    /\ Forall (fun r => In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; r]
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L)) FREES
    (* the version string's first byte, read through its shadow check (r2: the string the caller passes, [vp]) *)
    /\ bytes_at psegs m vp [Z_to_bv 8 49]
    /\ (exists vk, u8ro psegs m (shadow_of vp) [Z_to_bv 8 vk] /\ addr_ok vp vk /\ 0 <= vk < 256)
    (* the footprint: the stack to the run's top, the image, their shadow *)
    /\ rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L - lo)
    /\ rng RNG (shadow_of lo) (shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L) - shadow_of lo)
    /\ rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)
    /\ rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo).

  (** the common POST: back at ra with a0 = [rcv] and every callee-saved register kept; the D-state moved in the
      counter only (every grant freed again); the heap over the same blocks; the stack and its window's zero shadow;
      the frame rule outside zcXA; the destination holds [out] then junk, the length cell(s) rewritten *)
  Definition zc_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (L : alayout) (RNG : footprint)
      (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem) (lo dst dcap dlc slc : Z)
      (rcv : Z) (out : list Z) (dlen' slen' : Z) (d' : DS) (s' : PStateA) (RNG' : footprint)
      (ms' : machine_state) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk L RNG RNG' /\   (* release path: every grant freed again *)
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
           (junk' : list byte),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc'
      (* the D-state *)
      /\ d' = sd_alloc_n d (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZC_TICKS_A
      (* the heap *)
      /\ AHEAPa L RNG' (psa_m s') (map to_ablock (LB ++ LBL) ++ FK) m' /\ psa_so s' = psa_so s
      /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d'
      (* the machine; r2: errno's cell at some value *)
      /\ mem_inv psegs m' /\ RtCellsA.rt_cellsA m' /\ (exists errv', rw_cells psegs m' RERRNO_A [C4 errv'])
      /\ stk psegs m' lo (bv_unsigned sp)
      /\ stk_shz0 psegs m' (bv_unsigned sp) ZC_STACK_A
      /\ (forall a, 0 <= a < 2^64 ->
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK)
              (bv_unsigned sp) a -> ~ zcXA dst dcap dlc slc a ->
            m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None))
      (* the result: C's int return, *destLen = the bytes written, *sourceLen consumed *)
      /\ zlength out <= dcap /\ Forall (fun b => 0 <= b < 256) out
      /\ rw_cells psegs m' dst [CB (length out) (Stdio.to_bytes out); CB (Z.to_nat (dcap - zlength out)) junk']
      /\ rw_cells psegs m' dlc [C8 (wz dlen')]
      /\ (slc <> 0 -> rw_cells psegs m' slc [C8 (wz slen')])
      /\ -2^31 <= rcv < 2^31 /\ dlen' = zlength out /\ 0 <= slen' < 2^64.

  (** zlib 1.4 (model move M3; the A twin of ZcStmtDU.zc_postu, from               's draft r1): the return shape of
      uncompress2 / uncompress. uncompress2_z returns at once when inflateInit fails (no output, the destLen copy
      untouched, the wrapper stores it back: the fall-through at uncompress2_z + 0x1d8), so [dlen' = zlength out]
      holds under rc = 0 only; beside it the range. It is [zc_postA] word for word but for that last line;
      compress2 / compress keep [zc_postA]. *)
  Definition zc_postuA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (L : alayout) (RNG : footprint)
      (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem) (lo dst dcap dlc slc : Z)
      (rcv : Z) (out : list Z) (dlen' slen' : Z) (d' : DS) (s' : PStateA) (RNG' : footprint)
      (ms' : machine_state) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk L RNG RNG' /\
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
           (junk' : list byte),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc'
      /\ d' = sd_alloc_n d (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZC_TICKS_A
      /\ AHEAPa L RNG' (psa_m s') (map to_ablock (LB ++ LBL) ++ FK) m' /\ psa_so s' = psa_so s
      /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d'
      /\ mem_inv psegs m' /\ RtCellsA.rt_cellsA m' /\ (exists errv', rw_cells psegs m' RERRNO_A [C4 errv'])
      /\ stk psegs m' lo (bv_unsigned sp)
      /\ stk_shz0 psegs m' (bv_unsigned sp) ZC_STACK_A
      /\ (forall a, 0 <= a < 2^64 ->
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK)
              (bv_unsigned sp) a -> ~ zcXA dst dcap dlc slc a ->
            m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None))
      /\ zlength out <= dcap /\ Forall (fun b => 0 <= b < 256) out
      /\ rw_cells psegs m' dst [CB (length out) (Stdio.to_bytes out); CB (Z.to_nat (dcap - zlength out)) junk']
      /\ rw_cells psegs m' dlc [C8 (wz dlen')]
      /\ (slc <> 0 -> rw_cells psegs m' slc [C8 (wz slen')])
      /\ -2^31 <= rcv < 2^31 /\ (rcv = 0 -> dlen' = zlength out) /\ 0 <= dlen' <= dcap /\ 0 <= slen' < 2^64.

  (** the compress side's buffers (compress2_stmtP's r2 / r5 lines): the source from src - 1 and the destination from
      dst - 1 client and apart, the length cell apart from both, all above the image, with their shadow facts *)
  Definition zc_cbufsA (RNG : footprint) (m : mem) (LB : list ablk3) (FK : list ablock) (sp : word)
      (dst dlc src dlen : Z) (inb : list Z) (junk : list byte) : Prop :=
    bytes_at psegs m src (Stdio.to_bytes inb) /\ Forall (fun b => 0 <= b < 256) inb /\ zlength inb < 2^31 /\ 0 < src
    /\ rw_cells psegs m dst [CB (Z.to_nat dlen) junk] /\ 0 <= dlen < 2^31 /\ 0 < dst
    /\ rw_cells psegs m dlc [C8 (wz dlen)] /\ dlc mod 8 = 0
    /\ zc_clientA LB FK (bv_unsigned sp) (src - 1) (zlength inb + 1)
    /\ zc_clientA LB FK (bv_unsigned sp) (dst - 1) (dlen + 1) /\ zc_clientA LB FK (bv_unsigned sp) dlc 8
    /\ (src + zlength inb <= dst - 1 \/ dst + dlen <= src - 1) /\ (dlc + 8 <= dst \/ dst + dlen <= dlc)
    /\ (dlc + 8 <= src \/ src + zlength inb <= dlc)
    /\ AddrA.img_hi <= src - 1 /\ AddrA.img_hi <= dst - 1 /\ AddrA.img_hi <= dlc
    /\ src + zlength inb <= 2^47 /\ dst + dlen <= 2^47 /\ dlc + 8 <= 2^47
    /\ ZdStmtA.slice_okA RNG m src (Z.max 1 (zlength inb)) /\ ZdStmtA.slice_okA RNG m dst (Z.max 1 dlen)
    /\ ZdStmtA.slice_okA RNG m dlc 8
    (* r3 (unit-d, W1): the two buffers lie in heap blocks of LB (the arms' arena objects), so the deflate chain's
       inputs are apart from the fake region and every slice's shadow comes from AHEAP (A_ksiteA.blk_factsK);
       r4 (                ): *destLen is a local of the caller's live fake frame (dsl_step's), a block of FK *)
    /\ (exists p A n, In (p, A, n) LB /\ A <= src - 1 /\ src + zlength inb <= A + n)
    /\ (exists p A n, In (p, A, n) LB /\ A <= dst - 1 /\ dst + dlen <= A + n)
    /\ ZiBackStmtA.in_fake_listA FK dlc 8.

  (** compress2(dest = dst, destLen = dlc, source = src, sourceLen = |inb|, level): THE MODEL is
      [zliftD (amallocD RESV) afreeD req_zc G0 (fun hk => compress2_m hk dlen inb level) d] *)
  Definition compress2_stmtA : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo dst dlc src dlen level : Z) (inb : list Z) (junk : list byte),
      zc_preA L RNG d s LB LBL FK m ra sp tp fc lo ZC_DMALLOCS A_d2wStmt.D2W_FREE_RAS ZC_VER_C ->
      TreesApiF6a.trees_tab_shz m -> DeflPremA.dcfg_okA m -> Ck6aStmt.ck_tabs_shz0 m ->
      zc_cbufsA RNG m LB FK sp dst dlc src dlen inb junk -> -1 <= level <= 9 ->
      implMDA RNG
        (zliftD (amallocD RESV) afreeD req_zc G0 (fun hk => Deflate.compress2_m hk dlen inb level) d) s
        (fun r s' RNG' ms' => let '(res, d') := r in let '(rcv, out, dlen') := res in
           zc_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK m lo dst dlen dlc 0
             rcv out dlen' 0 d' s' RNG' ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz dst) (wz dlc) (wz src) (wz (zlength inb)) (wz level) a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz A_COMPRESS2) fc None m (seg_rom psegs)).

  (** compress(dest = dst, destLen = dlc, source = src, sourceLen = |inb|): on ASan a separate copy of compress2's body
      at Z_DEFAULT_COMPRESSION; THE MODEL is [zliftD (amallocD RESV) afreeD req_zc G0 (fun hk => compress_m hk dlen
      inb) d]. compress2_stmtA's premises and post without the level *)
  Definition compress_stmtA : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo dst dlc src dlen : Z) (inb : list Z) (junk : list byte),
      zc_preA L RNG d s LB LBL FK m ra sp tp fc lo ZC_DMALLOCS A_d2wStmt.D2W_FREE_RAS ZC_VER_C ->
      TreesApiF6a.trees_tab_shz m -> DeflPremA.dcfg_okA m -> Ck6aStmt.ck_tabs_shz0 m ->
      zc_cbufsA RNG m LB FK sp dst dlc src dlen inb junk ->
      implMDA RNG
        (zliftD (amallocD RESV) afreeD req_zc G0 (fun hk => Deflate.compress_m hk dlen inb) d) s
        (fun r s' RNG' ms' => let '(res, d') := r in let '(rcv, out, dlen') := res in
           zc_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK m lo dst dlen dlc 0
             rcv out dlen' 0 d' s' RNG' ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz dst) (wz dlc) (wz src) (wz (zlength inb)) a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz A_COMPRESS) fc None m (seg_rom psegs)).

  (** uncompress2(dest = dst, destLen = dlc, source = src, sourceLen = slc): THE MODEL is [zliftD (amallocD RESV)
      afreeD req_zc G0 (fun hk => uncompress2_hm ivar_16 hk dlen inb |inb|) d]; uncompress2_stmtP's r3 / r4 lines: the
      source's client range, apartness and image clause from src - 4, its 4 zero bytes below (PRIME_UNDERFLOW's
      zeros case); [slc] may sit AT the entry sp (the uncompress wrapper's own frame word) *)
  Definition uncompress2_stmtA : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo dst dlc src slc dlen : Z) (inb : list Z) (junk : list byte),
      zc_preA L RNG d s LB LBL FK m ra sp tp fc lo UNZ_MALLOCS UNZ_FREE_RAS ZC_VER_U -> INF_IMG m ->
      bytes_at psegs m src (Stdio.to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      0 < src -> bytes_at psegs m (src - 4) (Stdio.to_bytes [0; 0; 0; 0]) ->
      rw_cells psegs m dst [CB (Z.to_nat dlen) junk] -> 0 <= dlen < 2^31 -> 0 < dst ->
      rw_cells psegs m dlc [C8 (wz dlen)] -> dlc mod 8 = 0 ->
      rw_cells psegs m slc [C8 (wz (zlength inb))] -> slc mod 8 = 0 -> 0 < slc ->
      zc_clientA LB FK (bv_unsigned sp) (src - 4) (zlength inb + 4) -> zc_clientA LB FK (bv_unsigned sp) dst dlen ->
      zc_clientA LB FK (bv_unsigned sp) dlc 8 -> zc_clientA LB FK (bv_unsigned sp) slc 8 ->
      (* r5: the source with its pad in a heap block of LB; dst in one, or in a live fake frame of FK *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_infwStmt.in_blocksA LB (src - 4) (zlength inb + 4) ->
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_infwStmt.in_blocksA LB dst dlen
       \/ ZiBackStmtA.in_fake_listA FK dst dlen) ->
      (src + zlength inb <= dst \/ dst + dlen <= src - 4) -> (dlc + 8 <= dst \/ dst + dlen <= dlc) ->
      (dlc + 8 <= src - 4 \/ src + zlength inb <= dlc) ->
      (slc + 8 <= dst \/ dst + dlen <= slc) -> (slc + 8 <= src - 4 \/ src + zlength inb <= slc) ->
      (slc + 8 <= dlc \/ dlc + 8 <= slc) ->
      AddrA.img_hi <= src - 4 -> AddrA.img_hi <= dst -> AddrA.img_hi <= dlc -> AddrA.img_hi <= slc ->
      src + zlength inb <= 2^47 -> dst + dlen <= 2^47 -> dlc + 8 <= 2^47 -> slc + 8 <= 2^47 ->
      ZdStmtA.slice_okA RNG m (src - 4) (zlength inb + 4) -> ZdStmtA.slice_okA RNG m dst (Z.max 1 dlen) ->
      ZdStmtA.slice_okA RNG m dlc 8 -> ZdStmtA.slice_okA RNG m slc 8 ->
      (* zlib 1.4 (                 , from               's draft r1; facts read off the 1.4 ASan image): the wrapper
         sets s0 = destLen before `jal uncompress2_z` ([a1115]), so uncompress2_z's frame record holds fp = dlc; *destLen
         is in a live fake frame of FK (below), off the stack, so the unwinder stops there: the caller's ra, s0 and
         chain are in no 1.4 trace. The 1.3.1 premises on ra, on sp + 16, on s0 and the two uchains are gone (their
         traces named uncompress2 + 0x334 / 0x378 and inflateInit_ + 0x13c, which no 1.4 run produces); the state
         malloc is UNZ_MALLOCS' row. *)
      ZiBackStmtA.in_fake_listA FK dlc 8 ->
      (* r5b: a free class-0 fake slot for inflate's own frame (inflate_zcA's) *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free L (map to_ablock (LB ++ LBL) ++ FK) 0 ->
      (* the window grant's trace: updatewindow's ZALLOC (return + 0xd8, unchanged), inflate's record (uncompress2_z's
         two calls return to + 0x3a8 and + 0x3ec), uncompress2_z's record (the wrapper's return, uncompress2 + 0x68),
         then the stop at dlc *)
      (forall ri, In ri [AddrA.f_uncompress2_z + 0x3a8; AddrA.f_uncompress2_z + 0x3ec] ->
         In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_updatewindow + 0xd8; ri;
             AddrA.f_uncompress2 + 0x68]
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L)) ->
      implMDA RNG
        (zliftD (amallocD RESV) afreeD req_zc G0
           (fun hk => InflateHead.uncompress2_hm ivar_16 hk dlen inb (zlength inb)) d) s
        (fun r s' RNG' ms' => let '(res, d') := r in let '(res3, slen') := res in let '(rcv, out, dlen') := res3 in
           zc_postuA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK m lo dst dlen dlc slc
             rcv out dlen' slen' d' s' RNG' ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz dst) (wz dlc) (wz src) (wz slc) a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz A_UNCOMPRESS2) fc None m (seg_rom psegs)).

  (** zlib 1.4 (                 , from               's draft r1): uncompress(dest = dst, destLen = dlc, source =
      src, sourceLen = |inb| BY VALUE in a3), its own wrapper over uncompress2_z. THE MODEL is uncompress2_hm at
      sourceLen = |inb|, as ZcStmtDU.uncompress_stmtU. It is uncompress2_stmtA without its slc lines, at the entry
      A_UNCOMPRESS, the post at slc = 0, the window trace through uncompress + 0x48 (the wrapper's return). *)
  Definition uncompress_stmtA : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo dst dlc src dlen : Z) (inb : list Z) (junk : list byte),
      zc_preA L RNG d s LB LBL FK m ra sp tp fc lo UNZ_MALLOCS UNZ_FREE_RAS ZC_VER_U -> INF_IMG m ->
      bytes_at psegs m src (Stdio.to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      0 < src -> bytes_at psegs m (src - 4) (Stdio.to_bytes [0; 0; 0; 0]) ->
      rw_cells psegs m dst [CB (Z.to_nat dlen) junk] -> 0 <= dlen < 2^31 -> 0 < dst ->
      rw_cells psegs m dlc [C8 (wz dlen)] -> dlc mod 8 = 0 ->
      zc_clientA LB FK (bv_unsigned sp) (src - 4) (zlength inb + 4) -> zc_clientA LB FK (bv_unsigned sp) dst dlen ->
      zc_clientA LB FK (bv_unsigned sp) dlc 8 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_infwStmt.in_blocksA LB (src - 4) (zlength inb + 4) ->
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_infwStmt.in_blocksA LB dst dlen
       \/ ZiBackStmtA.in_fake_listA FK dst dlen) ->
      (src + zlength inb <= dst \/ dst + dlen <= src - 4) -> (dlc + 8 <= dst \/ dst + dlen <= dlc) ->
      (dlc + 8 <= src - 4 \/ src + zlength inb <= dlc) ->
      AddrA.img_hi <= src - 4 -> AddrA.img_hi <= dst -> AddrA.img_hi <= dlc ->
      src + zlength inb <= 2^47 -> dst + dlen <= 2^47 -> dlc + 8 <= 2^47 ->
      ZdStmtA.slice_okA RNG m (src - 4) (zlength inb + 4) -> ZdStmtA.slice_okA RNG m dst (Z.max 1 dlen) ->
      ZdStmtA.slice_okA RNG m dlc 8 ->
      (* *destLen in a live fake frame of FK: off the stack, so the unwinder stops at the wrapper's s0 = dlc *)
      ZiBackStmtA.in_fake_listA FK dlc 8 ->
      (* a free class-0 fake slot for inflate's own frame *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free L (map to_ablock (LB ++ LBL) ++ FK) 0 ->
      (* the window grant's trace: updatewindow's ZALLOC, inflate's record, uncompress2_z's record, stop *)
      (forall ri, In ri [AddrA.f_uncompress2_z + 0x3a8; AddrA.f_uncompress2_z + 0x3ec] ->
         In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_updatewindow + 0xd8; ri;
             AddrA.f_uncompress + 0x48]
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L)) ->
      implMDA RNG
        (zliftD (amallocD RESV) afreeD req_zc G0
           (fun hk => InflateHead.uncompress2_hm ivar_16 hk dlen inb (zlength inb)) d) s
        (fun r s' RNG' ms' => let '(res, d') := r in let '(res3, slen') := res in let '(rcv, out, dlen') := res3 in
           zc_postuA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK m lo dst dlen dlc 0
             rcv out dlen' slen' d' s' RNG' ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz dst) (wz dlc) (wz src) (wz (zlength inb)) a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz A_UNCOMPRESS) fc None m (seg_rom psegs)).

  (** the record the arms take as ONE hypothesis (zc_libDP's order; zlib 1.4: + zc_uncompressA, LAST) *)
  Record zc_libDA : Prop := mkZcLibDA {
    zc_compress2A : compress2_stmtA;
    zc_uncompress2A : uncompress2_stmtA;
    zc_compressA : compress_stmtA;
    zc_uncompressA : uncompress_stmtA
  }.
End ZcStmtA.
