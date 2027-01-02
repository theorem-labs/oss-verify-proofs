(* EDITION 2 (                    ;                          ; SUPERSEDES edition 1             , placed by       , which
   had no users: no placed or published text Requires it): TWO premises more.
   (1) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 0, right after actx_siteA F:
   inflate's hbuf frame takes a class-0 fake slot (A_infwStmt.inflate_stmtA: FrameOccA.sm_free L (map to_ablock (LB ++
   LBL) ++ FK) 0), and the AU actx_siteA has no sm_free clause (ArmStmtA r5 l.445-463: only actx_okA has the class-0 slot,
   l.437); the arm has it from its actx_okA, and NoteKitA.sm_free_LBa carries it to the heap's list. Edition 1's premise
   list (                  , B) assumed actx_siteA gives it: it does not.
   (2) 0 <= outp < 2^64, after the sc_out cell: the DU twin's     premise (                   ), which edition 1 dropped;
   with it scratch_okA's sc_out cell gives outp = the sc_out payload exactly (the pre bounds outp only through the word
   [wz outp]). Nothing else differs. *)
(*                      (row AU_A20,              ;            's rulings         A the post form, B the premise list, C the
   re-file kit;         R3, R7,    ,     ,    ,    ): AU SITE inflate_push_siteA_r2, the ASan+UBSan (AU) twin of my UBSan site
   du/inflate_siteP_r2 (      D17b/DU/Tr2/Sites/inflate_siteP_r2, proved), in the AU site form of          's
   sites/au/inflateSetDictionary_siteA_r2 (implMDA over the footprint RNG, the opened invariant MemInvAo in, the closed
   MemInvAc out, presFA over winVA, fpk; free librep / hp, R7). Tree path D17b/DUAU/Tr2/Sites/inflate_push_siteA_r2.v,
   module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflate_push_siteA_r2.
   Use as a Section Hypothesis named inflate_push_siteA_r2 : inflate_push_siteA_r2_stmt RESV librep hp AI glob_shzA.
   THE SITE: inflate(s, flushes[fl]) called from the inlined arm 20 (OP_INF_PUSH): r2 AU [jal inflate] at target_run+0x1630,
   ra target_run+0x1634 (my published walk                                      , au20_zf), at sp = s1 = ac_s1 F = ac_sp F; a0 = s2 =
   the slot's z_stream word as V holds it, a1 = flushes[fl]; the arm set the four cursors (next_in = sc_in, avail_in = n,
   next_out = sc_out, avail_out = cap) behind their shadow checks. The zlib contract is            's
   D17b/DUAU/Tr2/Zi/A_infwStmt.inflate_stmtA: the site's premises are what that contract demands that an arm can supply;
   the rest (the input's 4-byte pad below sc_in = the scratch block's arena-chain size cell, the slice / shadow facts of the
   scratch payloads, the header record through librep, uar_on / shbase_ok in rt_cellsA) the proof draws from MemInvAo and
   actx_siteA, as the DU site's proof does (edition 2: the free class-0 fake slot is a premise, above).
   THE POST (                  , A): MemInvAc at the fully re-filed D-state. The model re-files the slot under the SAME hn
   (DslSpec/ZArmsGen.v l.700, op_inf_push: hstore slot K_INF (ZO_inf (zr_strm zr) st') hn) and the AU arm 20 calls no
   dsl_hset after inflate, so V's record (kind, p, n) is unchanged: NOT deflate_push_siteA_r2's MemInvAcR split. The
   re-filed state is spelled with the existing homes (   ;                   ): A_refileIS.refile_iA (placed) over
   A_refileIPS.hput_syncA (the pure ZArmsGen.hd_put_sync, l.92-94; my AU relabel of          's A_refileIPS, its one home),
   the terms the re-file kit A_refileIPS.refile_infPA_stmt concludes with.
   Edition 2 Requires only placed texts (A_refileIPS              is placed) and builds over       alone.
   Against the DU twin (each forced by the AU build): MemInvAo / MemInvAc (librep hp AI glob_shzA, at the footprint) for
   MemInvPc, actx_siteA / fpA for pactx_ok, presFA AI over winVA for presP, RTlsA.RATP_A, the allocator zliftD (amallocD
   RESV) afreeD with aresv_ok and the zalloc hook's two unwinder traces (AU_A15's), the stack room as stk_shz0 / stk_shw
   over A_infwStmt.INFW_STACK_A at ac_sp F (= ac_s1 F), the cursors as A_infwStmt.zi_cursorsA, sc_in / sc_out as the AU
   globals AddrAU.d_sc_in / d_sc_out (ArmStmtA.scratch_okA). Nothing else differs; nothing is stronger. Statement only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateHead GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrame StackA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA ZHooksD DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt A_infwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_refileIS A_refileIPS.   (* refile_iA, hput_syncA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(** schedule ticks inflate may consume (the DU / plain twins' ZIF_TICKS_r2; the contract gives at most one grant) *)
Definition ZIF_TICKS_A_r2 : Z := 2.

Section IPushSiteA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> Prop.

  (** the site's post (the DU site's, in the AU vocabulary): back at the arm's return address with sp = ac_sp F, gp, tp and
      the callee-saved registers, a0 = rc; the D-state: the grants prepended, the counter advanced by at most
      ZIF_TICKS_A_r2, fresh distinct ids; the closed invariant at the new footprint at the re-filed D-state (the header
      synced back, slot [slot] the new stream under the same hn); the arm-level preservation over V; the sc_out cell kept;
      the call's results: consumed / output bounds, the output bytes, the four cursors advanced, the output cells *)
  Definition ipushA_postA (F : actxA) (d : DS) (m : mem) (c : vmc) (slot : N) (hnv inp outp out_cap : Z) (inb : list Z)
      (ist : inflate_state) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      : ((inflate_state * ZRet) * gz_header) * DS -> PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> machine_state -> Prop :=
    fun r s' RNG' ms' => let '(res, d') := r in let '(ir, hd') := res in let '(ist', zr) := ir in
      let pv := nthN slot (pws c) 0 in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
             (nb : list (N * (aptrA * Z))) (junk' : list byte),
        ms' = MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 (wz (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (ret_pc x1) fc' None m' (seg_rom psegs)
        /\ frm0 fc' /\ -2^31 <= zr_rc zr < 2^31
        /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
        /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZIF_TICKS_A_r2
        /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
        /\ MemInvAc librep hp AI glob_shzA F RNG'
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIS.refile_iA
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIPS.hput_syncA d' (is_head ist) hd')
                slot (zr_strm zr) ist' hnv) s' m' c
        /\ presFA AI F (winVA F) m m'
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' AddrAU.d_sc_out [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz outp)]
        /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
        /\ Forall (fun b => 0 <= b < 256) (zr_output zr)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwStmt.zi_cursorsA m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
             (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' outp
             [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (length (zr_output zr)) (to_bytes (zr_output zr));
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'].

  (** THE SITE: inflate(strm = slot's z_stream, flush) from the inlined arm 20 at sp = ac_sp F (= ac_s1 F), the opened
      invariant at [m] with V's cell record [c], slot [slot] a K_INF stream, the input staged at sc_in, the cursors set *)
  Definition inflate_push_siteA_r2_stmt : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
           (LA LBL : list ablk3) (errv : word) (slot : N) (hnv : Z) (z : zstrm) (ist : inflate_state)
           (inp outp out_cap flush : Z) (inb : list Z)
           (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F ->
      (* edition 2: inflate's hbuf frame, a free class-0 fake slot (actx_okA's, not actx_siteA's) *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 0 ->
      fpA F RNG -> MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv -> dinv d ->
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |} ->
      (* the input: dsl.c's sc_in cell holds inp, the staged bytes there *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m AddrAU.d_sc_in [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz inp)] ->
      bytes_at psegs m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb <= 8192 ->
      (* the output: dsl.c's sc_out cell holds outp; room for out_cap bytes *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m AddrAU.d_sc_out [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz outp)] ->
      0 <= outp < 2^64 ->   (* edition 2: the DU twin's     premise (outp is the sc_out payload exactly) *)
      0 <= out_cap <= 16384 ->
      (* the four cursors as the arm stored them *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwStmt.zi_cursorsA m (nthN slot (pws c) 0) inp (zlength inb) outp out_cap ->
      Z_NO_FLUSH <= flush <= Z_TREES ->
      d_alloc_n d + ZIF_TICKS_A_r2 < 2^31 ->
      (* the allocator (updatewindow may grant the window through the zalloc hook): the reservation and the unwinder's traces *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.A_HOOK_MRA]
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U (ac_L F)) ->
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U (ac_L F)) ->
      (* r2: the call sp is ac_sp F (= s1); the room below it for inflate's chain, zero and writable shadow *)
      ac_s1 F = ac_sp F ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m (ac_sp F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwStmt.INFW_STACK_A ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw psegs m (ac_sp F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwStmt.INFW_STACK_A ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
        (zliftD (amallocD RESV) afreeD req_fa G0
           (fun hk => InflateHead.inflate_hm ivar_16 hk ist (mkZCall inb out_cap z) flush
                        (hd_lookup (zt_heads (d_t d)) (is_head ist))) d) s
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
           /\ ipushA_postA F d m c slot hnv inp outp out_cap inb ist x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
        (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (nthN slot (pws c) 0)) (wz flush)
                 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwStmt.A_INFLATE) fc None m (seg_rom psegs)).
End IPushSiteA.
