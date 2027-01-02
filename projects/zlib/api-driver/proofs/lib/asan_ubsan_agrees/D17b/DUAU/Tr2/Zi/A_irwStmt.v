(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(* BOTH-image text Both/DUA/Zi/A_irwStmt.v (b5 (                ), seat of             ,           ), handed in in
                      NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a contract text's twin, NOT built, NOT a delivery
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(* reloc14 cec1d87f9bd8641763137f37c06093de *)
(*         (          item 2; r0                    , STATEMENTS for          's fit, pc-inflate copied; r1       ,
            's        FIT with one change: the two hook posts state CAR and the head fact of the new state; r2           
           inflateSetDictionary_stmtA takes CAR ist, for the laid updatewindow contracts' wbits <= 15): the whole-call
   statements of the four inflate calls arms 15 (inf_reset) and 16 (inf_setdict) make on the set-16 dsl ASan image,
   the ASan twins of ZiStmtDU.inflateReset_stmtU / inflateResetKeep_stmtU and ZiStmt2DU.inflateReset2_stmtU /
   inflateSetDictionary_stmtU, over pc-inflate's ZiRepA.srep_infA. Two forms, as the two sides already use:
   - the PURE calls (inflateReset, inflateResetKeep: no hook) in             's ZdStmtA form (evtF over the caller's
     RNG): [zi_preA] / [zi_fpA] / [zi_retA] restate ZdStmtA's zd_preA / zd_fpA / zd_retA with the inflate stream's
     blocks (LibRepA.inf_blksA), so this file does not depend on the deflate side;
   - the HOOK calls in A_i2wStmt r1's form (form (i)): implMDA over zliftD (amallocD RESV) afreeD, AHEAP over the
     caller's blocks LB, the library's LBL and the fake frames FK, fp_le RNG RNG', the frame rule over the heap's client
     addresses (A_hookStmt.hpresA's form):
     . inflateReset2 frees the window when its size changes (the zfree hook tail-calls free at inflateReset2's sp - 80
       with s0 = state + 56, a heap address, and ra = A_ir2Stmt.A_IR2_RA_ZF: ArmStmtA r15's ATRACES_A row); the freed
       id leaves the table and its block the library's list (LibRepA.bremsA / lremsA); the z_stream lies in a block of
       LB, not LBL (U's r10: a z_stream in LBL could share the window's block);
     . inflateSetDictionary: updatewindow may grant the window (one zalloc through the hook, A_hookStmt's malloc traces);
       the grant joins as in A_i2wStmt.
   Every call: the stream at (z, ist) under srep_infA, the stream's memory (the z_stream and its blocks) apart from the
   free stack, each with its shadow facts in the footprint (ZdStmtA.slice_okA's form).
   CAR: the pure calls' posts name the model's result, so the arm applies InflateCarrier.car_reset / car_resetkeep;
   the hook calls' posts state CAR and the head fact (r1), since an arm cannot reach the model's leaf through
   implMDA. Stack figures from the ASan listings: inflateReset 64 + __asan_memset's window (A_irStmt.airA_geo),
   inflateResetKeep 48 + the window (A_irkStmt.airkA_geo), inflateReset2 80 + free's (its zfree call at sp - 80;
   inflateReset's after the tail call fits inside), inflateSetDictionary 80 + updatewindow's 112 + the zalloc hook's
   chain (adler32_z's 160-byte frame and __asan_memcpy's window under updatewindow fit inside).
   Statements only.
   zlib 1.4 (                 , TEAM BOARD        /       ): [inflateReset_stmtA] names the 1.4 row, the HOOKED
   InflateSync.inflateResetH_m (the window is freed when wbits differs from reqbits), as a hook call in
   inflateReset2_stmtA's shape. Image facts read off the 1.4 ASan image (               A inflateReset): a 144-byte
   frame (1.3.1: 64); the zfree hook call `jalr a3` at + 0x174 with s0 = strm + 64 (A_irStmt.A_IR_RA_ZF); `jal
   __asan_memset` at + 0x2f0. The 1.4 reset restores wbits / wrap from reqbits / reqwrap, which InflateCarDef.CAR
   does not bound: the statement takes InflateCarReq.CARq ist (TEAM BOARD        /       ) and its post keeps r1's
   CAR line and CARq. *)
(* Modified by Theorem Labs, 2026-12. Share the stream return conditions. *)
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Stream Require Result.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateCarDef InflateSync InflateCarReq.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irkStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_ir2Stmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
Local Notation wz z := (Z_to_bv 64 z).

Definition A_INFLATESETDICTIONARY : Z := AddrAU.f_inflateSetDictionary.     (** <11-15 addr> *)

(** the stack each call uses below its sp *)
(* zlib 1.4: inflateReset's frame is 144 bytes and its zfree hook tail-calls free at sp - 144 (1.3.1: 64 + AM_STK);
   __asan_memset's window after the free fits inside *)
Definition IR_STACK_A : Z := 144 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK.
Definition IR2W_STACK_A : Z := 80 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK.
Definition ISDW_STACK_A : Z := 80 + 112 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.HOOK_STACK_A.

(** the memory an inflate stream occupies: its z_stream and the blocks its ids name (ZdStmtA.strm_ivlsA's form) *)
Definition blk_ivlsIA (L : N -> option ablk3) (ids : list N) : list (Z * Z) :=
  flat_map (fun b => match L b with Some blk => [(ab3_addr blk, ab3_addr blk + ab3_size blk)] | None => [] end) ids.
Definition strm_ivlsIA (L : N -> option ablk3) (pv : Z) (ist : inflate_state) : list (Z * Z) :=
  (pv, pv + 112) :: blk_ivlsIA L (LibRepA.inf_blksA ist).

(** the stream lies apart from the free stack (ZdStmtA.stk_apartA) *)
Definition zi_apartA (L : N -> option ablk3) (pv : Z) (ist : inflate_state) (lo : Z) (sp : word) : Prop :=
  Forall (fun iv => fst iv >= bv_unsigned sp \/ snd iv <= lo) (strm_ivlsIA L pv ist).

(** a slice's shadow facts (ZdStmtA.slice_okA): unpoisoned, accepted by the runtime's checks, in the footprint with
    its shadow windows *)
Definition slice_okIA (RNG : footprint) (m : mem) (A k : Z) : Prop :=
  forall P n, A <= P -> P + n <= A + k -> 0 < n ->
    shz psegs m P n /\ Callee6a.asan_win m P n /\ rng RNG P n /\ CalleeF6a.win_shad_rng RNG P n.

(** the stream's footprint: the z_stream and every block of the stream *)
Definition zi_strm_fpA (RNG : footprint) (m : mem) (L : N -> option ablk3) (pv : Z) (ist : inflate_state) : Prop :=
  slice_okIA RNG m pv 112
  /\ (forall b blk, In b (LibRepA.inf_blksA ist) -> L b = Some blk -> slice_okIA RNG m (ab3_addr blk) (ab3_size blk)).

(** *** the PURE calls (ZdStmtA's form) *)

(** the common PRE (ZdStmtA.zd_preA) *)
Definition zi_preA (m : mem) (lo : Z) (sp ra : word) (fc : bv 32) (STK : Z) : Prop :=
  mem_inv psegs m /\ RtCellsA.rt_cellsA m /\ stk psegs m lo (bv_unsigned sp) /\ lo + STK <= bv_unsigned sp
  /\ AddrAU.img_hi <= lo /\ HIGHMEM_LO <= lo /\ bv_unsigned sp <= 2 ^ 47 /\ bv_unsigned sp mod 16 = 0
  /\ stk_shz0 psegs m (bv_unsigned sp) STK
  /\ bv_unsigned ra mod 2 = 0 /\ frm0 fc.

(** the footprint (ZdStmtA.zd_fpA): the image and its shadow, the stack window, the stream *)
Definition zi_fpA (RNG : footprint) (m : mem) (L : N -> option ablk3) (pv : Z) (ist : inflate_state) (sp : word)
    (STK : Z) : Prop :=
  rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)
  /\ rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo)
  /\ rng RNG (bv_unsigned sp - STK) STK
  /\ zi_strm_fpA RNG m L pv ist.

(** the common POST (ZdStmtA.zd_retA): back at ra with a0 = [rcv], the callee-saved registers / sp / gp / tp / F kept,
    frm0; memory changed only inside [W] and the stack below sp; the runtime's cells and the window's zero shadow kept *)
Definition zi_retA (F : bvmap 5 word) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z)
    (W : list (Z * Z)) (STK : Z) (m : mem) (rcv : Z) (P : mem -> Prop) (ms' : machine_state) : Prop :=
  Result.returning MS mkR ret_pc frm0 F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    (wz rcv) (seg_rom psegs)
    (fun n => -2^31 <= rcv < 2^31 /\ Result.framed munch (wmono psegs) (mem_inv psegs) W lo sp m
       (fun m' => RtCellsA.rt_cellsA m'
          /\ stk psegs m' lo (bv_unsigned sp) /\ stk_shz0 psegs m' (bv_unsigned sp) STK
          /\ P m') n) ms'.

(* TEAM BOARD        /               (             ): the hooked reset takes `InflateCarReq.CARq ist` (the requested
   pair's carrier) as a premise, and its post gives r1's CAR line again (CAR ist -> CAR ist': wbits / wrap come back
   from the pair CARq bounds) and CARq at ist' (the reset does not write reqwrap / reqbits); the result-term line
   (resetH_pure) of            is gone. *)

Section IrwStmt.
  Context {rc : runConstT}.

  (** inflateReset(strm = pv), OP_INF_RESET's first choice: at zlib 1.4 a HOOK call, stated below (the pure 1.3.1
      statement over InflateApi2.inflateReset_m is gone: that row is not the 1.4 driver's) *)

  (* R4 DROP (                      , as the ASan line's           did): inflateResetKeep_stmtA and IRK_STACK_A are not
     ported: the r2 ASan+UBSan pin does not link inflateResetKeep (AddrAU has no f_inflateResetKeep;            's AU
     A_irkStmt drops A_IRK / airkA); dsl.c fa6ddf48's OP_INF_RESET calls inflateReset / inflateReset2 only.
                               has the row. *)

  (** *** the HOOK calls (A_i2wStmt's form) *)
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).

  (** the heap / D-state / machine PRE both hook calls share (A_i2wStmt's premises, with the call's stack STK): the
      heap,          's statics, the D-state the hooks read and bump; the machine and the stack; the footprint of the
      stack to the run's top, of the image, and of their shadow *)
  Definition zi_hook_preA (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3)
      (FK : list ablock) (m : mem) (ra sp tp : word) (fc : bv 32) (lo STK : Z) : Prop :=
    AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA CI
    /\ LibRepA.lbl_relA (d_blocks d) LBL /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m d
    /\ 0 <= d_sched32 d < 2^32 /\ 0 <= d_alloc_n d /\ d_alloc_n d + 1 < 2^31 /\ Forall (fun b => 0 <= b < 256) (d_cfg d)
    /\ ids_ok (d_blocks d) (d_alloc_n d)
    /\ mem_inv psegs m /\ RtCellsA.rt_cellsA m
    /\ stk psegs m lo (bv_unsigned sp) /\ ATOP + 4096 <= lo /\ HIGHMEM_LO <= lo /\ lo + STK <= bv_unsigned sp
    /\ bv_unsigned sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L /\ bv_unsigned sp mod 16 = 0
    /\ stk_shz0 psegs m (bv_unsigned sp) STK
    /\ tp = wz RATP_A /\ bv_unsigned ra mod 2 = 0 /\ frm0 fc
    /\ rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo)
    /\ rng RNG (shadow_of lo) (shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L) - shadow_of lo)
    /\ rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)
    /\ rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo).

  (** the ids inflateReset2 frees: the window's, when the new state has none (U's [fr]) *)
  Definition ir2_frA (ist ist' : inflate_state) : list N :=
    match is_window_blk ist, is_window_blk ist' with Some bw, None => [bw] | _, _ => [] end.

  (** inflateReset2's post; [r] = (((ist', z'), rc), d'). Back at ra with a0 = rc, callee-saved kept; the D-state's
      table loses the freed ids (the counter unchanged), the library's list their blocks; the stack and its window's
      zero shadow; the frame rule over the remaining client addresses but the z_stream and the stream's blocks; the
      stream at (z', ist') over the new block map *)
  Definition ir2w_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (L : alayout) (RNG : footprint)
      (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (HA : Z -> option Z) (lo pv : Z)
      (ist : inflate_state) (m : mem)
      (r : (inflate_state * zstrm * Z) * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    let '(res, d') := r in let '(ist_z, rcv) := res in let '(ist', z') := ist_z in
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk L RNG RNG' /\   (* release path: the window's free *)
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc'
      (* the D-state, the heap *)
      /\ d' = sd_blocks d (LibRepA.bremsA (ir2_frA ist ist') (d_blocks d))
      /\ AHEAPa L RNG' (psa_m s')
           (map to_ablock (LB ++ LibRepA.lremsA (ir2_frA ist ist') (d_blocks d) LBL) ++ FK) m'
      /\ psa_so s' = psa_so s
      /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d'
      (* the machine *)
      /\ mem_inv psegs m' /\ RtCellsA.rt_cellsA m' /\ stk psegs m' lo (bv_unsigned sp)
      /\ stk_shz0 psegs m' (bv_unsigned sp) IR2W_STACK_A
      /\ (forall a, 0 <= a < 2^64 ->
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI
              (map to_ablock (LB ++ LibRepA.lremsA (ir2_frA ist ist') (d_blocks d) LBL) ++ FK) (bv_unsigned sp) a ->
            ~ (LibRepA.fp_strmA pv a \/ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) LBL) (LibRepA.inf_blksA ist) a) ->
            m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None))
      (* the result *)
      /\ -2^31 <= rcv < 2^31
      /\ Permutation (LibRepA.inf_blksA ist) (ir2_frA ist ist' ++ LibRepA.inf_blksA ist')
      /\ ZiRepA.srep_infA m' (LibRepA.bmapA (d_blocks d') (LibRepA.lremsA (ir2_frA ist ist') (d_blocks d) LBL))
           HA pv z' ist'
      (* r1 (                ): what the arm's re-file needs of ist' (zt_slot_okA), out of the implMDA run *)
      /\ (InflateCarDef.CAR ist -> InflateCarDef.CAR ist') /\ (rcv = Z_OK -> is_head ist' = 0) /\ (rcv <> Z_OK -> ist' = ist).

  (** inflateReset2(strm = pv, windowBits = wb), OP_INF_RESET's third choice. THE MODEL
      [zliftD (amallocD RESV) afreeD req_fa G0 (fun hk => InflateApi2.inflateReset2_m hk ist z wb) d] *)
  Definition inflateReset2_stmtA : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock)
           (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo pv wb : Z) (z : zstrm) (ist : inflate_state),
      zi_hook_preA L RNG d s LB LBL FK m ra sp tp fc lo IR2W_STACK_A ->
      (* free's trace at the zfree hook's tail call (ArmStmtA r15's ATRACES_A row) *)
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; A_ir2Stmt.A_IR2_RA_ZF]
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
      (* the stream: represented, its z_stream in a block of LB, apart from the free stack, in the footprint *)
      ZiRepA.srep_infA m (LibRepA.bmapA (d_blocks d) LBL) HA pv z ist ->
      (exists b, In b LB /\ ab3_addr b <= pv /\ pv + 112 <= ab3_addr b + ab3_size b) ->
      zi_apartA (LibRepA.bmapA (d_blocks d) LBL) pv ist lo sp ->
      zi_strm_fpA RNG m (LibRepA.bmapA (d_blocks d) LBL) pv ist ->
      (* windowBits as dsl.c passes it (a sign-extended int) *)
      -2^31 <= wb < 2^31 ->
      implMDA RNG (zliftD (amallocD RESV) afreeD req_fa G0 (fun hk => InflateApi2.inflateReset2_m hk ist z wb) d) s
        (ir2w_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv ist m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz wb) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 t3 t4 t5 t6)
            FR (wz A_ir2Stmt.A_IR2) fc None m (seg_rom psegs)).

  (** zlib 1.4 inflateReset's post; [r] = (((ist', z'), rc), d'): ir2w_postA line for line with inflateReset's stack
      (IR_STACK_A), and the model's result named through [resetH_pure] in place of the CAR line *)
  Definition irw_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (L : alayout) (RNG : footprint)
      (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (HA : Z -> option Z) (lo pv : Z)
      (ist : inflate_state) (z : zstrm) (m : mem)
      (r : (inflate_state * zstrm * Z) * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    let '(res, d') := r in let '(ist_z, rcv) := res in let '(ist', z') := ist_z in
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk L RNG RNG' /\   (* release path: the window's free *)
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc'
      (* the D-state, the heap *)
      /\ d' = sd_blocks d (LibRepA.bremsA (ir2_frA ist ist') (d_blocks d))
      /\ AHEAPa L RNG' (psa_m s')
           (map to_ablock (LB ++ LibRepA.lremsA (ir2_frA ist ist') (d_blocks d) LBL) ++ FK) m'
      /\ psa_so s' = psa_so s
      /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d'
      (* the machine *)
      /\ mem_inv psegs m' /\ RtCellsA.rt_cellsA m' /\ stk psegs m' lo (bv_unsigned sp)
      /\ stk_shz0 psegs m' (bv_unsigned sp) IR_STACK_A
      /\ (forall a, 0 <= a < 2^64 ->
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI
              (map to_ablock (LB ++ LibRepA.lremsA (ir2_frA ist ist') (d_blocks d) LBL) ++ FK) (bv_unsigned sp) a ->
            ~ (LibRepA.fp_strmA pv a \/ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) LBL) (LibRepA.inf_blksA ist) a) ->
            m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None))
      (* the result *)
      /\ -2^31 <= rcv < 2^31
      /\ Permutation (LibRepA.inf_blksA ist) (ir2_frA ist ist' ++ LibRepA.inf_blksA ist')
      /\ ZiRepA.srep_infA m' (LibRepA.bmapA (d_blocks d') (LibRepA.lremsA (ir2_frA ist ist') (d_blocks d) LBL))
           HA pv z' ist'
      (* what the arm's re-file needs of ist' (zt_slot_okA), out of the implMDA run: ir2w_postA's r1 line, and the
         requested pair's carrier kept (board        /       ) *)
      /\ (InflateCarDef.CAR ist -> InflateCarDef.CAR ist') /\ (rcv = Z_OK -> is_head ist' = 0) /\ (rcv <> Z_OK -> ist' = ist)
      /\ InflateCarReq.CARq ist'.

  (** zlib 1.4 inflateReset(strm = pv), OP_INF_RESET's first choice: A HOOK CALL. THE MODEL
      [zliftD (amallocD RESV) afreeD req_fa G0 (fun hk => InflateSync.inflateResetH_m hk ist z) d] *)
  Definition inflateReset_stmtA : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock)
           (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo pv : Z) (z : zstrm) (ist : inflate_state),
      zi_hook_preA L RNG d s LB LBL FK m ra sp tp fc lo IR_STACK_A ->
      (* free's trace at the zfree hook's tail call: s0 = strm + 64, in the z_stream's heap block, so the unwinder
         stops at once *)
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; A_irStmt.A_IR_RA_ZF]
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
      (* the stream: represented, its z_stream in a block of LB, apart from the free stack, in the footprint *)
      ZiRepA.srep_infA m (LibRepA.bmapA (d_blocks d) LBL) HA pv z ist ->
      InflateCarReq.CARq ist ->   (* board        /         the requested pair's carrier *)
      InflateCarReq.CARw ist ->   (*                  , as ZiStmt2DU.inflateReset_stmtU (board       ): 0 <= reqwrap < 8.
                                     The 1.4 code stores wrap := reqwrap: the walk (A_irStmt.airA_vals) needs the word a
                                     non-negative int and the twin's ranges need the result's wrap inside int; CARq
                                     leaves reqwrap unbounded above. The CAR line of the post needs it too
                                     (InflateCarrier14.car_resetH) *)
      (exists b, In b LB /\ ab3_addr b <= pv /\ pv + 112 <= ab3_addr b + ab3_size b) ->
      zi_apartA (LibRepA.bmapA (d_blocks d) LBL) pv ist lo sp ->
      zi_strm_fpA RNG m (LibRepA.bmapA (d_blocks d) LBL) pv ist ->
      implMDA RNG (zliftD (amallocD RESV) afreeD req_fa G0 (fun hk => InflateSync.inflateResetH_m hk ist z) d) s
        (irw_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv ist z m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 t3 t4 t5 t6)
            FR (wz A_irStmt.A_IR) fc None m (seg_rom psegs)).

  (**                   (mmap-port's ask                                  , the     's YES       ): the STRONG form of
      the hooked reset's contract, NEW beside the weak one (nothing above changes), as       's
      DP/Zi/ZiReset2PProof.inflateReset_stmtP_cur / DU/Zi/ZiReset2UProof.inflateReset_stmtU_cur. zlib 1.4's
      inflateSync CALLS inflateReset, then stores through the state pointer it spilled, and its post needs the
      cursors and the check's tie. Against irw_postA / inflateReset_stmtA:
      - the representation comes OPENED: the twin [sT] (in the statement: s'), the struct at [S];
      - the result's is opened at the SAME [S], with the twin's check the entry twin's (irw_postA's srep line says
        `ZiRepA.srep_infA m' L' HA pv z' ist'`, which hides the twin and the address);
      - one conjunct more, the last: the bytes of next_in / avail_in (pv .. pv + 16), next_out / avail_out
        (pv + 24 .. pv + 40) and of the state pointer (pv + 56 .. pv + 64) are the entry's (s1's cur_keep) *)
  Definition irw_post_curA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (L : alayout) (RNG : footprint)
      (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (HA : Z -> option Z) (lo pv : Z)
      (ist : inflate_state) (z : zstrm) (m : mem) (sT : inflate_state) (S : Z)
      (r : (inflate_state * zstrm * Z) * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    let '(res, d') := r in let '(ist_z, rcv) := res in let '(ist', z') := ist_z in
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk L RNG RNG' /\   (* release path: the window's free *)
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc'
      (* the D-state, the heap *)
      /\ d' = sd_blocks d (LibRepA.bremsA (ir2_frA ist ist') (d_blocks d))
      /\ AHEAPa L RNG' (psa_m s')
           (map to_ablock (LB ++ LibRepA.lremsA (ir2_frA ist ist') (d_blocks d) LBL) ++ FK) m'
      /\ psa_so s' = psa_so s
      /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d'
      (* the machine *)
      /\ mem_inv psegs m' /\ RtCellsA.rt_cellsA m' /\ stk psegs m' lo (bv_unsigned sp)
      /\ stk_shz0 psegs m' (bv_unsigned sp) IR_STACK_A
      /\ (forall a, 0 <= a < 2^64 ->
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI
              (map to_ablock (LB ++ LibRepA.lremsA (ir2_frA ist ist') (d_blocks d) LBL) ++ FK) (bv_unsigned sp) a ->
            ~ (LibRepA.fp_strmA pv a \/ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) LBL) (LibRepA.inf_blksA ist) a) ->
            m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None))
      (* the result *)
      /\ -2^31 <= rcv < 2^31
      /\ Permutation (LibRepA.inf_blksA ist) (ir2_frA ist ist' ++ LibRepA.inf_blksA ist')
      (* the strong form's line: the result's twin at the SAME struct address, its check the entry twin's *)
      /\ (exists (st3 : inflate_state) (W3 h3 : Z),
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiSeqR.SEQr ist' st3
            /\ ZiRepA.srep_infA_at_hz (ZRepA.hka_za ZRepA.HKA_FA) (ZRepA.hka_zf ZRepA.HKA_FA) (ZRepA.hka_hdr ZRepA.HKA_FA) m'
                 (LibRepA.bmapA (d_blocks d') (LibRepA.lremsA (ir2_frA ist ist') (d_blocks d) LBL)) HA pv z' st3 S W3 h3
            /\ is_check st3 = is_check sT)
      /\ (InflateCarDef.CAR ist -> InflateCarDef.CAR ist') /\ (rcv = Z_OK -> is_head ist' = 0) /\ (rcv <> Z_OK -> ist' = ist)
      /\ InflateCarReq.CARq ist'
      (* the strong form's last conjunct: the cursors' and the state pointer's bytes are the entry's *)
      /\ (forall x, pv <= x < pv + 16 \/ pv + 24 <= x < pv + 40 \/ pv + 56 <= x < pv + 64 -> m' (wa x) = m (wa x)).

  (** zlib 1.4 inflateReset(strm = pv), the STRONG contract: inflateReset_stmtA with the representation opened
      (the twin [s'] of [ist], the struct at [S], the window at [W], the header at [h]) and the post irw_post_curA *)
  Definition inflateReset_stmtA_cur : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock)
           (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo pv : Z) (z : zstrm) (ist : inflate_state)
           (s' : inflate_state) (S W h : Z),
      zi_hook_preA L RNG d s LB LBL FK m ra sp tp fc lo IR_STACK_A ->
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; A_irStmt.A_IR_RA_ZF]
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
      (* the stream: represented by the twin s' at S, W, h *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiSeqR.SEQr ist s' ->
      ZiRepA.srep_infA_at_hz (ZRepA.hka_za ZRepA.HKA_FA) (ZRepA.hka_zf ZRepA.HKA_FA) (ZRepA.hka_hdr ZRepA.HKA_FA) m
        (LibRepA.bmapA (d_blocks d) LBL) HA pv z s' S W h ->
      InflateCarReq.CARq ist ->
      InflateCarReq.CARw ist ->
      (exists b, In b LB /\ ab3_addr b <= pv /\ pv + 112 <= ab3_addr b + ab3_size b) ->
      zi_apartA (LibRepA.bmapA (d_blocks d) LBL) pv ist lo sp ->
      zi_strm_fpA RNG m (LibRepA.bmapA (d_blocks d) LBL) pv ist ->
      implMDA RNG (zliftD (amallocD RESV) afreeD req_fa G0 (fun hk => InflateSync.inflateResetH_m hk ist z) d) s
        (irw_post_curA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv ist z m s' S)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 t3 t4 t5 t6)
            FR (wz A_irStmt.A_IR) fc None m (seg_rom psegs)).

  (** what inflateSetDictionary may write among the caller's client addresses: the z_stream, the stream's blocks, and
      the zalloc hook's two counters *)
  Definition isdX (L : N -> option ablk3) (pv : Z) (ist : inflate_state) (a : Z) : Prop :=
    LibRepA.fp_strmA pv a \/ LibRepA.fp_blksA L (LibRepA.inf_blksA ist) a
    \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a.

  (** inflateSetDictionary's post; [r] = ((ist', zr), d'). Back at ra with a0 = rc, callee-saved kept; the D-state:
      the grant (the window, if updatewindow made it) prepended to the table, the counter advanced at most once; the
      heap: the grant's blocks NL joined; the stack and its window's zero shadow; the frame rule; the stream at
      (zr_strm zr, ist') over the grown block map *)
  Definition isdw_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (L : alayout) (RNG : footprint)
      (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (HA : Z -> option Z) (lo pv : Z)
      (ist : inflate_state) (m : mem)
      (r : (inflate_state * ZRet) * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    let '(res, d') := r in let '(ist', zr) := res in
    ITreeAU2.fp_le RNG RNG' /\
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
      /\ stk_shz0 psegs m' (bv_unsigned sp) ISDW_STACK_A
      /\ (forall a, 0 <= a < 2^64 ->
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK)
              (bv_unsigned sp) a -> ~ isdX (LibRepA.bmapA (d_blocks d) LBL) pv ist a ->
            m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None))
      (* the result *)
      /\ -2^31 <= zr_rc zr < 2^31
      /\ Permutation (map fst nb ++ LibRepA.inf_blksA ist) (LibRepA.inf_blksA ist')
      /\ ZiRepA.srep_infA m' (LibRepA.bmapA (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist'
      (* r1 (                ): what the arm's slot needs of ist' (zt_slot_okA), out of the implMDA run *)
      /\ (InflateCarDef.CAR ist -> InflateCarDef.CAR ist') /\ is_head ist' = is_head ist.

  (** inflateSetDictionary(strm = pv, dictionary = dp holding [dc], dictLength = |dc|), OP_INF_SETDICT (the staged
      sc_dict). THE MODEL
      [zliftD (amallocD RESV) afreeD req_fa G0 (fun hk => Inflate.inflateSetDictionary_m hk ist (mkZCall [] 0 z) dc) d] *)
  Definition inflateSetDictionary_stmtA : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock)
           (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo pv dp : Z) (dc : list Z) (z : zstrm) (ist : inflate_state),
      zi_hook_preA L RNG d s LB LBL FK m ra sp tp fc lo ISDW_STACK_A ->
      (* the unwinder's traces at the zalloc hook's malloc (A_hookStmt) *)
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.A_HOOK_MRA]
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
      (* the stream: represented, its z_stream in a block of LB ++ LBL, apart from the free stack, in the footprint *)
      ZiRepA.srep_infA m (LibRepA.bmapA (d_blocks d) LBL) HA pv z ist ->
      (exists b, In b (LB ++ LBL) /\ ab3_addr b <= pv /\ pv + 112 <= ab3_addr b + ab3_size b) ->
      zi_apartA (LibRepA.bmapA (d_blocks d) LBL) pv ist lo sp ->
      zi_strm_fpA RNG m (LibRepA.bmapA (d_blocks d) LBL) pv ist ->
      (* the dictionary: its bytes inside one block of LB ++ LBL, apart from the stack and the stream, with its shadow
         facts (at least its first byte's, as ZdStmtA r1); dictLength a uInt below 2^31 (updatewindow's subw) *)
      bytes_at psegs m dp (Stdio.to_bytes dc) -> Forall (fun b => 0 <= b < 256) dc -> zlength dc < 2^31 -> 0 < dp ->
      (exists b, In b (LB ++ LBL) /\ ab3_addr b <= dp /\ dp + zlength dc <= ab3_addr b + ab3_size b) ->
      (dp + zlength dc <= lo \/ bv_unsigned sp <= dp) ->
      (forall a, dp <= a < dp + zlength dc ->
         ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) LBL) (LibRepA.inf_blksA ist) a) ->
      slice_okIA RNG m dp (Z.max 1 (zlength dc)) ->
      (* r2 (              ): the carrier, as the slot holds it (zt_slot_okA): wbits <= 15, which the laid updatewindow
         contracts ask (auwA_from_win, uw_hookA); srep_infA alone gives 23 *)
      InflateCarDef.CAR ist ->
      implMDA RNG
        (zliftD (amallocD RESV) afreeD req_fa G0 (fun hk => Inflate.inflateSetDictionary_m hk ist (mkZCall [] 0 z) dc) d) s
        (isdw_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv ist m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz dp) (wz (zlength dc)) a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz A_INFLATESETDICTIONARY) fc None m (seg_rom psegs)).
End IrwStmt.
