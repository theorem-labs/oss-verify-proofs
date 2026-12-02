(*                        (            ,                   ; api r2         , ASAN+UBSAN pin                     , lps
           ): D17b/DUAU/Tr2/Zd/A_d2wStmt.v, the AU KIT port of the 11-15 ASan+UBSan text D17b/Both/DUA/Zd/A_d2wStmt.v (            unreplayed edition, md5
   9add54536cfe804bddc7989288fc8be7) by                                          e1 rules (module paths only: D17b/Both -> D17b/DUAU/Tr2,
   AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USp{Frame,Inv} -> DU/Tr2/PSp{Frame,Inv}) + the            kit path rule (Both/DUA/Sp/<kit> ->
   DUAU/Tr2/Sp/<kit>). Image values: see the RETARGET notes below this header (none = the 11-15 values). *)
(* RETARGET r1     (           ;                   ,                 ): D2W_FREE_RAS is NOT redefined here: the
   one AU copy is D17b/DUAU/Tr2/Sp/AKitDefs.D2W_FREE_RAS (deflateEnd + the same five offsets); a Notation keeps
   the name A_d2wStmt.D2W_FREE_RAS. *)
(* RETARGET r1 G1 (                  ): struct offsets AddrA.o_<x> -> D17b/DUAU/Tr2/AddrAUo.o_<x> (      AddrAU has no o_ rows;
   AddrAUo = the 121 identical rows of r2 DUA AddrA). *)
(* BOTH-image text Both/DUA/Zd/A_d2wStmt.v (b5 (                ), seat of             ,           ), handed in in
                         NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a contract text's twin, NOT built, NOT a delivery
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(* reloc14 746bf065c97f6b58758b0d9a3288c1c4 *)
(*         for              (                        form (i): one whole-call statement per API function; DRAFT r0
   STATEMENT           , for              to adopt or change and           to fit;        's want_def site cites it):
   deflateInit2_ on the set-16 dsl ASan image as ONE call of the model, the ASan twin of
   DU/Zd/ZdStmtDU.deflateInit2_stmtU (r9), in the form of pc-inflate's A_i2wStmt.inflateInit2_stmtA (fitted       ). Its
   proof composes             's machine pieces (A_diStmt: stops at each zalloc hook entry, at deflateEnd's entry on the
   failure path and at deflateReset's entry, the tail jump), the hooks of A_hookStmt (zalloc_hookA / zfree_hookA),
   deflateEnd's and deflateReset's whole calls. What differs from U:
   - the model runs over the ASan allocator: zliftD (amallocD RESV) afreeD, as A_hookStmt's hooks;
   - the heap is the ASan heap interface: AHEAP over the caller's blocks LB, the library's LBL (in table order, lbl_relA)
     and the fake frames FK; the grants' blocks NL join in the post as on U;
   - the footprint form: implMDA over RNG, fp_le RNG RNG' in the post; the stack, the image, the z_stream and their
     shadow in RNG;
   - the stack: D2W_STACK_A below sp with zero shadow (stk_shz0), kept in the post. The chains: the zalloc hook (32 +
     AMALLOC_STACK) and deflateEnd -> the zfree hook -> free (80 + AFREE_STACK) below deflateInit2_'s 176-byte frame;
     deflateReset's chain (32 + deflateResetKeep's 48, __asan_memset's window) from the caller's sp, after the tail jump.
     8192 covers them with room; the prover may lower it. Since AFREE_STACK = 8192 (         ) free's chain is
     deeper than the window: the stack bound is D2W_LO_A = 176 + 80 + AFREE_STACK, while the zero-shadow window stays
     D2W_STACK_A (free does not need its stack's shadow zero);
   - the unwinder: the hook's malloc records [AMALLOC_PC; A_HOOK_MRA] (A_hookStmt); on a failed grant after the state
     (status FINISH, msg = ERR_MSG(Z_MEM_ERROR), deflateEnd) the zfree hook tail-calls free from deflateEnd's five
     ZFREE sites: the traces [AFREE_PC; ra] for ra in D2W_FREE_RAS are premises (al_U). TO CONFIRM by             
     (the unwinder's chain beyond deflateEnd's ra depends on deflateEnd's s0 there);
   - the frame rule: every client address of the heap interface at the caller's sp but the z_stream and the hook's
     two counters (A_hookStmt.hook_XA) is kept, A_hookStmt.hpresA's form (A_i2wStmt.i2wX's set);
   - on Z_OK the stream's representation is ZdRepA.srep_defA over the grown block map, under ANY header map, with
     ds_gzhead ds = 0 (U's r7); otherwise no grant stays and strm->msg is Z_NULL or ERR_MSG (U's r6, ZdRepA.zmsg_defA).
   r1 (                  , for the want_def site's close): on Z_OK the fresh state's DEF facts at n = wb + WB_BIAS
   (ZtInvU.def_hdr_ok, for every table), U's A_deffInitU.def_hdr_ok_init, a fact of deflateInit2_m's leaf; the post
   takes wb for it. The create tail files the stream with that n, and the slot's zt_slot_okA needs it (on U the tail
   kept the leaf by RDriver_facts.implM_leaves; the ASan implMDA has no such lemma, so the whole call gives it).
   r2 CANDIDATE (                  , for arm 3's note_msg;              owns the text,          ): the failure branch
   also says which msg the call left, its own Z_NULL or ERR_MSG(Z_MEM_ERROR) (the twin of A_i2wStmt r2's conjunct).
   Statement only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require AKitDefs.   (*                  the ONE AU copy (         ,            ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AddrAUo.   (*             G1: struct offsets *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.   (* r1: def_hdr_ok, qualified only *)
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

Definition A_DEFLATEINIT2_ : Z := AddrAU.f_deflateInit2_.          (**         *)
(** the stack a deflateInit2_ call uses below its sp (the chains in the header comment) *)
Definition D2W_STACK_A : Z := 8192.
(** the stack a deflateInit2_ call may reach below its sp: deflateEnd's free chain, in the BOTH image
    176 + 64 + AFREE_STACK (deflateInit2_'s frame 176, deflateEnd's frame 64: b5,                     on the both
    listing; the ASan text had 176 + 80; AFREE_STACK = 8192). free needs only the stack (zfree_hookA:
    lo <= sp - AFREE_STACK), not a zero shadow, so the shadow window above stays D2W_STACK_A *)
Definition D2W_LO_A : Z := 176 + 64 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK.
(** the schedule ticks deflateInit2_ consumes at most: state, window, prev, head, pending_buf (U's ZD_TICKS) *)
Definition D2W_TICKS : Z := 5.
(** the return addresses of deflateEnd's five ZFREE calls (pending_buf, head, prev, window, state), from which the zfree
    hook tail-calls free *)
Notation D2W_FREE_RAS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AKitDefs.D2W_FREE_RAS (only parsing).            

(** what deflateInit2_ may write among the caller's client addresses: the z_stream, and the zalloc hook's two counters *)
Definition d2wX (pv a : Z) : Prop := LibRepA.fp_strmA pv a \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a.

Section D2wStmt.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).

  (** the post; [r] = ((the new state or None, the call's result), d'). Back at ra with a0 = rc and every callee-saved
      register kept; the D-state: the grants prepended to the table, the counter advanced, nothing else; the heap: the
      grants' blocks NL joined; the stack and its window's zero shadow; the frame rule; and the result *)
  Definition d2w_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (L : alayout) (RNG : footprint)
      (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (lo pv wb : Z) (m : mem)
      (r : (option deflate_state * ZRet) * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    let '(res, d') := r in let '(os, zr) := res in
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk L RNG RNG' /\   (* release path: the failure path frees *)
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
           (nb : list (N * (aptrA * Z))) (NL : list ablk3),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc'
      (* the D-state *)
      /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
      /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + D2W_TICKS
      /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
      (* the heap *)
      /\ LibRepA.lbl_relA nb NL
      /\ AHEAPa L RNG' (psa_m s') (map to_ablock (LB ++ NL ++ LBL) ++ FK) m' /\ psa_so s' = psa_so s
      /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d'
      (* the machine *)
      /\ mem_inv psegs m' /\ RtCellsA.rt_cellsA m' /\ stk psegs m' lo (bv_unsigned sp)
      /\ stk_shz0 psegs m' (bv_unsigned sp) D2W_STACK_A
      /\ (forall a, 0 <= a < 2^64 ->
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK)
              (bv_unsigned sp) a -> ~ d2wX pv a ->
            m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None))
      (* the result *)
      /\ -2^31 <= zr_rc zr < 2^31
      /\ match os with
         | Some ds => zr_rc zr = Z_OK /\ Permutation (map fst nb) (LibRepA.def_blksA ds)
                      (* a fresh stream has no gz header: ANY header map *)
                      /\ (forall HA, ZdRepA.srep_defA m' (LibRepA.bmapA (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ds)
                      /\ ds_gzhead ds = 0
                      (* r1: the fresh state's DEF facts at the n a create tail files (U's A_deffInitU.def_hdr_ok_init,
                         a fact of the model's leaf), which the slot's zt_slot_okA needs *)
                      /\ (forall t, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtInvU.def_hdr_ok t (wb + DslZlib.WB_BIAS) ds)
         | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = []
                   (* strm->msg as the model records it (U's r6) *)
                   /\ (exists ma, ZdRepA.zmsg_defA (zs_msg (zr_strm zr)) ma
                                  /\ rw_cells psegs m' (pv + AddrAUo.o_z_stream__msg) [C8 (wz ma)])
                   (* r2 (       , for arm 3's note_msg): the call's own NULL, or ERR_MSG(Z_MEM_ERROR) *)
                   /\ (zs_msg (zr_strm zr) = MSG_NULL \/ zs_msg (zr_strm zr) = MSG_ERR Z_MEM_ERROR)
         end.

  (** deflateInit2_(strm = pv, level, Z_DEFLATED, windowBits = wb, memLevel = ml, strategy = st, "1.3.1", 112). THE
      MODEL is [zliftD (amallocD RESV) afreeD req_fa G0 (fun hk => Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0)
      level Z_DEFLATED wb ml st) d] (ZArmsGen.want_def / op_def_new) *)
  Definition deflateInit2_stmtA : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo pv level wb ml st : Z),
      (* the heap,          's statics, the D-state the hooks read and bump *)
      AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA CI ->
      LibRepA.lbl_relA (d_blocks d) LBL -> aef_cells psegs PAEF_BLOCK PAEF_EXT m d ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + D2W_TICKS < 2^31 ->
      Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
      (* the machine, the stack *)
      mem_inv psegs m -> RtCellsA.rt_cellsA m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> HIGHMEM_LO <= lo -> lo + D2W_LO_A <= bv_unsigned sp ->
      bv_unsigned sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L -> bv_unsigned sp mod 16 = 0 ->
      stk_shz0 psegs m (bv_unsigned sp) D2W_STACK_A ->
      tp = wz RATP_A -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      (* the unwinder's traces: the hook's malloc; free's from deflateEnd's ZFREE sites, on the failure tail *)
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.A_HOOK_MRA]
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
      Forall (fun r => In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; r]
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L)) D2W_FREE_RAS ->
      (* the version string's first byte, read through its shadow check *)
      bytes_at psegs m A_i2wStmt.A_ZLIB_VERSION_A [Z_to_bv 8 49] ->
      (exists vk, u8ro psegs m (shadow_of A_i2wStmt.A_ZLIB_VERSION_A) [Z_to_bv 8 vk] /\ addr_ok A_i2wStmt.A_ZLIB_VERSION_A vk
                  /\ 0 <= vk < 256) ->
      (* the z_stream: fresh from new_stream, inside a CLIENT block of LB (U's r8: deflateEnd on the failure tail frees
         only library blocks), in a client window apart from the stack, zero shadow *)
      rw_cells psegs m pv A_i2wStmt.fresh_zstreamA -> pv mod 8 = 0 -> 0 < pv -> shz0 psegs m pv A_i2wStmt.ZSTRM_SIZE_A ->
      amem_rng pv A_i2wStmt.ZSTRM_SIZE_A -> AddrAU.img_hi <= pv ->
      (pv + A_i2wStmt.ZSTRM_SIZE_A <= lo \/ bv_unsigned sp <= pv) ->
      (exists b, In b LB /\ ab3_addr b <= pv /\ pv + A_i2wStmt.ZSTRM_SIZE_A <= ab3_addr b + ab3_size b) ->
      (* the footprint: the stack to the run's top, the image, the z_stream, their shadow *)
      rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo) ->
      rng RNG (shadow_of lo) (shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L) - shadow_of lo) ->
      rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
      rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo) ->
      rng RNG pv A_i2wStmt.ZSTRM_SIZE_A -> rng RNG (shadow_of pv) (Z.of_nat (nshz pv A_i2wStmt.ZSTRM_SIZE_A)) ->
      (* the scalar arguments as want_def / op_def_new pass them (sign-extended ints) *)
      -2^31 <= level < 2^31 -> -2^31 <= wb < 2^31 -> -2^31 <= ml < 2^31 -> -2^31 <= st < 2^31 ->
      implMDA RNG
        (zliftD (amallocD RESV) afreeD req_fa G0
           (fun hk => Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml st) d) s
        (d2w_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK lo pv wb m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz level) (wz 8) (wz wb) (wz ml) (wz st)
                 (wz A_i2wStmt.A_ZLIB_VERSION_A) (wz A_i2wStmt.ZSTRM_SIZE_A)
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz A_DEFLATEINIT2_) fc None m (seg_rom psegs)).
End D2wStmt.
