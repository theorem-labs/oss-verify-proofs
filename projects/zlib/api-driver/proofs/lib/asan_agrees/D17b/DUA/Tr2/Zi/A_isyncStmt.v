(*                          (            ,        row 33): r2 port of         D17b/DUA/Zi/A_isyncStmt.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_isyncStmt. *)
(* pc-inflate (ASan arm 22's inflateSync, r2 STATEMENT           ;            the free-list item; r0 fitted by
                    with one post line added, wmono; r2 adds __asan_memset's window premises on pv + 40 (asan_win,
   win_shad_rng); cited by        's arm 22): inflateSync on the dsl ASan image (AddrA.f_inflateSync) as ONE call,
   form (i): the ASan twin of                                  , over ZiRepA.srep_infA.
   zlib 1.4 (                 , TEAM BOARD        /       ): THE MODEL is the 1.4 row,
   InflateSync.V14.inflateSync_m ivar_16 hk ist (mkZCall inb 0 z), a HOOK CALL in A_irwStmt.inflateReset2_stmtA's
   shape (implMDA over zliftD (amallocD RESV) afreeD; the heap split LB / LBL, the D-state): the found path calls the
   1.4 inflateReset, which frees the window when wbits differs from reqbits, and then frees the window itself when
   wbits = 0. What the 1.3.1 statement asked of the call's own machine is kept:
   - the 4-byte sync buffer lives in a class-0 fake frame the call takes and releases in line: use-after-return on
     (uar_on) with a free class-0 slot (FrameOccA.sm_free);
   - the input: in a live block of the heap list, addressable, apart from the stack and the stream, only read;
   - the found path's __asan_memset window on pv + 40 (inside inflateReset at 1.4: zi_strm_fpA's slices);
   - the frame rule over the remaining client addresses but the stream's footprint.
   Image facts read off the 1.4 ASan image (               A inflateSync; not walked yet):
   - the 224-byte save area, realigned to 32, s0 = the entry sp (a frame pointer) for the whole call;
   - `jal inflateReset` at + 0x4f4: its zfree hook call has s0 = strm + 64, so that free's trace is
     [AFREE_PC; A_irStmt.A_IR_RA_ZF];
   - the wbits = 0 free is `jalr a2` at + 0x5d8 with s0 = the frame pointer: the unwinder walks inflateSync's own
     record (the caller's ra and s0 saved at entry sp - 8 / - 16) and then the caller's chain, as uncompress2's
     grants do (ZcStmtA r1 / r5: a uchain premise at the entry registers, depth UDEPTH - 1).
   Statement only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateSync InflateInvW InflateCarDef InflateCarReq.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA FrameOccA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA A_irStmt A_irwStmt.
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

Definition A_INFLATESYNC : Z := AddrA.f_inflateSync.
(** zlib 1.4: the return address of the wbits = 0 window free (the zfree hook call `jalr a2` at + 0x5d8) *)
Definition A_ISYNC_RA_ZF : Z := AddrA.f_inflateSync + 0x5dc.
(** the stack an inflateSync call uses below its sp: its 224-byte save area realigned to 32, then (zlib 1.4) the
    inflateReset call's (A_irwStmt.IR_STACK_A: its 144-byte frame and free's stack); __asan_memset's and
    __asan_stack_malloc_0's 4096-byte windows and the call's own free (ABase.AFREE_STACK) fit inside *)
Definition ISYNC_STACK_A : Z := 224 + 32 + A_irwStmt.IR_STACK_A.

(** the z_stream's four cursor cells (U's ZiStmt2DU.zi_cursors at AddrA's offsets) *)
Definition zi_cursorsA (m : mem) (pv ni ai no ao : Z) : Prop :=
  rw_cells psegs m (pv + AddrA.o_z_stream__next_in) [C8 (wz ni)]
  /\ rw_cells psegs m (pv + AddrA.o_z_stream__avail_in) [C4 (wz ai)]
  /\ rw_cells psegs m (pv + AddrA.o_z_stream__next_out) [C8 (wz no)]
  /\ rw_cells psegs m (pv + AddrA.o_z_stream__avail_out) [C4 (wz ao)].

(** [P, P + n) inside one live block of the heap list (a heap block or a fake frame; ZiBackStmtA.in_heap_listA) *)
Definition in_heap_listIA (LBk : list ablock) (P n : Z) : Prop :=
  exists b, In b LBk /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b <= P
            /\ P + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b.

(** what inflateSync may write among the caller's client addresses: the stream (its z_stream and its blocks) *)
Definition isyncX (L : N -> option ablk3) (pv : Z) (ist : inflate_state) (a : Z) : Prop :=
  LibRepA.fp_strmA pv a \/ LibRepA.fp_blksA L (LibRepA.inf_blksA ist) a.

(* TEAM BOARD        /               (             ): the statement takes `InflateCarReq.CARq ist` (the requested
   pair's carrier: the found path's reset restores wbits / wrap from it) and its post gives the CAR line (CAR ist ->
   CAR ist') and CARq at ist' (the sync does not write reqwrap / reqbits); the result-term line (syncH_pure) of
              is gone. *)

Section IsyncStmt.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).

  (** the post (A_irwStmt.ir2w_postA's form); [r] = ((ist', zr), d'). Back at ra with a0 = the model's rc and every
      callee-saved register kept; the D-state's table loses the freed ids (the window's, when the new state has
      none: A_irwStmt.ir2_frA), the library's list their blocks; the stack and its window's zero shadow; the frame
      rule over the remaining client addresses but the stream's footprint; the stream at the model's new state over
      the new block map, the cursors advanced by what the call consumed; the model's result *)
  Definition isync_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (L : alayout) (RNG : footprint)
      (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (HA : Z -> option Z)
      (lo pv inp no ao : Z) (inb : list Z) (z : zstrm) (ist : inflate_state) (m : mem)
      (r : (inflate_state * ZRet) * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    let '(res, d') := r in let '(ist', zr) := res in
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk L RNG RNG' /\   (* release path: the window's free *)
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc'
      (* the D-state, the heap *)
      /\ d' = sd_blocks d (LibRepA.bremsA (A_irwStmt.ir2_frA ist ist') (d_blocks d))
      /\ AHEAPa L RNG' (psa_m s')
           (map to_ablock (LB ++ LibRepA.lremsA (A_irwStmt.ir2_frA ist ist') (d_blocks d) LBL) ++ FK) m'
      /\ psa_so s' = psa_so s
      /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d'
      (* the machine *)
      /\ mem_inv psegs m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m' /\ stk psegs m' lo (bv_unsigned sp)
      /\ stk_shz0 psegs m' (bv_unsigned sp) ISYNC_STACK_A
      /\ (forall a, 0 <= a < 2^64 ->
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI
              (map to_ablock (LB ++ LibRepA.lremsA (A_irwStmt.ir2_frA ist ist') (d_blocks d) LBL) ++ FK)
              (bv_unsigned sp) a ->
            ~ isyncX (LibRepA.bmapA (d_blocks d) LBL) pv ist a ->
            m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None))
      (* the result *)
      /\ -2^31 <= zr_rc zr < 2^31 /\ 0 <= zr_consumed zr <= zlength inb
      /\ Permutation (LibRepA.inf_blksA ist) (A_irwStmt.ir2_frA ist ist' ++ LibRepA.inf_blksA ist')
      /\ ZiRepA.srep_infA m'
           (LibRepA.bmapA (d_blocks d') (LibRepA.lremsA (A_irwStmt.ir2_frA ist ist') (d_blocks d) LBL))
           HA pv (zr_strm zr) ist'
      /\ zi_cursorsA m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr) no ao
      (* what the arm's slot needs of ist' (zt_slot_okA), out of the implMDA run (board        /       ) *)
      /\ (InflateCarDef.CAR ist -> InflateCarDef.CAR ist') /\ InflateCarReq.CARq ist'.

  (** inflateSync(strm = pv), OP_INF_SYNC: next_in = inp holding inb, avail_in = |inb|; next_out / avail_out whatever
      the stream holds (inflateSync reads neither). THE MODEL
      [zliftD (amallocD RESV) afreeD req_fa G0
         (fun hk => InflateSync.V14.inflateSync_m ivar_16 hk ist (mkZCall inb 0 z)) d] *)
  Definition inflateSync_stmtA : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock)
           (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo pv inp no ao : Z) (inb : list Z) (z : zstrm) (ist : inflate_state),
      (* the heap, the D-state, the machine, the stack, the footprint of the stack / the image / their shadow *)
      A_irwStmt.zi_hook_preA AI RESV L RNG d s LB LBL FK m ra sp tp fc lo ISYNC_STACK_A ->
      (* the fake frame for the sync buffer *)
      uar_on psegs m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free L (map to_ablock (LB ++ LBL) ++ FK) 0 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.afake_rng L RNG ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ) ->
      (* free's traces. The reset's (inflateReset's zfree hook call, s0 = strm + 64 in the z_stream's heap block: the
         unwinder stops at once) *)
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; A_irStmt.A_IR_RA_ZF]
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L) ->
      (* .. and the wbits = 0 free's (s0 = inflateSync's frame pointer): inflateSync's record, then the caller's chain
         from the entry registers (ZcStmtA.uncompress2_stmtA's r1 / r5b lines) *)
      bv_unsigned ra <> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC -> 4096 <= bv_unsigned ra ->
      bv_unsigned sp + 16 < OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L ->
      (bv_unsigned sp < bv_unsigned s0 -> bv_unsigned sp + 16 <= bv_unsigned s0) ->
      (exists CT, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.uchain m (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L)
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC (bv_unsigned sp) (bv_unsigned s0)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.UDEPTH - 1) CT
         /\ In ([OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; A_ISYNC_RA_ZF; bv_unsigned ra] ++ CT)
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L)) ->
      (* the stream: represented, its z_stream in a block of LB, apart from the free stack, in the footprint; U's
         set-16 sync premises *)
      ZiRepA.srep_infA m (LibRepA.bmapA (d_blocks d) LBL) HA pv z ist ->
      InflateCarReq.CARq ist ->   (* board        /         the requested pair's carrier *)
      InflateCarReq.CARw ist ->   (* zlib 1.4: the found path calls the reset, whose contract takes CARw (the IRW set) *)
      (is_wrap ist = 0 -> is_flags ist = -1) ->   (* the ISYNC-TIE (                   , option 1) *)
      (exists b, In b LB /\ ab3_addr b <= pv /\ pv + 112 <= ab3_addr b + ab3_size b) ->
      A_irwStmt.zi_apartA (LibRepA.bmapA (d_blocks d) LBL) pv ist lo sp ->
      A_irwStmt.zi_strm_fpA RNG m (LibRepA.bmapA (d_blocks d) LBL) pv ist ->
      InflateInvW.WCL ist -> is_bits ist < 40 ->
      (* the cursors and the input: next_in = inp holding inb, its bytes addressable, in a live block, apart from the
         stack and from the stream's footprint, in client memory even when empty *)
      zi_cursorsA m pv inp (zlength inb) no ao ->
      bytes_at psegs m inp (Stdio.to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^32 ->
      amem_rng inp (zlength inb) -> (inp + zlength inb <= lo \/ bv_unsigned sp <= inp) ->
      (0 < zlength inb ->
         shz psegs m inp (zlength inb) /\ in_heap_listIA (map to_ablock (LB ++ LBL) ++ FK) inp (zlength inb)) ->
      (forall a, inp <= a < inp + zlength inb -> ~ isyncX (LibRepA.bmapA (d_blocks d) LBL) pv ist a) ->
      (0 < zlength inb -> rng RNG inp (zlength inb) /\ rng RNG (shadow_of inp) (Z.of_nat (nshz inp (zlength inb)))) ->
      implMDA RNG
        (zliftD (amallocD RESV) afreeD req_fa G0
           (fun hk => InflateSync.V14.inflateSync_m ivar_16 hk ist (mkZCall inb 0 z)) d) s
        (isync_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv inp no ao inb z ist m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz A_INFLATESYNC) fc None m (seg_rom psegs)).
End IsyncStmt.
