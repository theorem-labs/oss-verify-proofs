(*                      (api r2         , ASan pin         , lps         ): ARM 27 [op_mutate] of the r2 ASan target_run:
   THE HEAD OF THE TOP, at ArmStmtAS.arm_stmtAxTS .. LIB hp AI glob_shzA exit_kitA 27 (generic library
   representation; the row's proof file lifts it by ArmBudAS.arm_stmtAxTSB_of0 at the RA-1 instance). Port of the 11-15
           D17b/DUA/Sp/A27_mutA (      ;           's e12 base), FITTED to my r2 walk:
     - the entry's registers are r2 arm_regsA's (op index in s4, s6 = SHB, s10 = V);
     - a27o_c3 stores choice(3)'s mode in the frame word 248 (11-15: a register): the step's memory change is split
       at the memory in between (A27_zsiteA.mix_split27): V's pc word by the u8 close, then the frame word;
     - a27o_st stores the op index in the frame word 424 (11-15: 496); the shadow base is s6 / the frame word 456;
     - a27o_cap1 stores the kind in the frame word 176; a27o_cap2 the five words 136 .. 168 (l16's two bytes, off,
       newn, the mask);
     - the inlined dsl_zalloc by the r2 A27_zsiteA.zsite27A, the tail by the r2 A27_tlA.tail27A.
   The three inlined-read closes of       's kit (A_inlrdA.flag_close / u8_close / u16_close) are Section hypotheses
   typed by A_inlrdS's statements (                ; R3 /    ); u16_two_u8A10 is A27_exA's     copy; H_flag's names
   (flag_vmc, flag_val) come from         's D17b/DUA/Tr2/Sp/H_flagP at H_flag's place (               ). Rules applied by
                   (port/mutA.rules) before the hand fit. The 11-15 header follows. *)
(*        (                ),             ARM 27 (op_mutate) on the ASan ORIGINAL image (dsl_step inlined in
   target_run), over the contract set r4 (ArmStmtA r4 8a1e23ed): THE TOP, at the contract's own statement
   `ArmStmtAS.arm_stmtAxTS .. LIB hp AI glob_shzA exit_kitA 27` (generic library representation), word for word.
   THE HEAD: the walk's split (      's A_tr_closeA), the phase invariant A8_axA.ax8A at the entry, the inlined
   flag and choice(3) (      's A_inlrdA closes), the frame words 496 and 568, dsl_hget (HGET; the miss and the
   empty payload leave by A27_exA.exit27A with DSL_SKIP), the five inlined byte reads, dsl_dup's 65536 guard (SKIP),
   the live cap (the model's refusal: A27_zsiteA.zrefuse27, SKIP), the six scratch stores, the inlined dsl_zalloc
   from the malloc call (A27_zsiteA.zsite27A). THE TAIL from the copy's call is A27_tlA.tail27A.
   NOTE ON THE MODEL: op 27 is not `zstepD 27`: the target's step dispatches 27 to DslZlibD.op_mutateD at the
   target's own kills.
   Section hypotheses: the six representation laws LR_FRAMEc / LR_VM / LR_ARENA / LR_KINDS / LR_BYTES / LR_ZSTRM
   (the patched top's texts), GS_ACI and the ACI ranges, MSETF, AMC, FHB, and the four sites HGET, NSITE, RSITE,
   HPUT. None is about the arm's own state.
   OWED BULLETS OF THE CONTRACT SET, WRITTEN: HGET's out-slot form; the tail's (hput, the copy).
   (The 11-15 build note is dropped: this r2 edition's build is in its INDEX row.) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import USpVm U_u8 U_u32 H_u16 H_bounded.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import H_flagP.   (* r2: H_flag's home, at its place in the order (               ; flag_vmc / flag_val) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import A8_modelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_axA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA A_zallocA A_hsiteS A_hsiteA ArmKit25A ArmKitM1A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_inlrdS A_inlrdPA.   (*       's kit; A_inlrdA's three closes are Section hypotheses typed by A_inlrdS *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hgetS ASegKitA ATopKitA AFrameWA ASpKitS ASpPres A_tr_tailA A_tr_closeA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A38_kitA.   (*           (r2): layout38A, early (a27o_c3 stores in the frame) *)

From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A27_pcA A27_segA A27_rdA A27_zalA A27_tailA A27_fillA A27_zsiteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A27_axA A27_tlA A_nsiteSo A_rsiteSo.
(*            A10_topPA dropped: u16_two_u8A10 is A27_exA's     local copy *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameShA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A27_exA.   (* the frame helpers, every way out *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA A_zinlA A_copyZA A_sitesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtAS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import AFpkTacA.   (*         release path *)
Local Coercion OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le >-> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le.
Local Notation wz z := (Z_to_bv 64 z).


Section Mutate27A.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := librep.
  #[local] Abbreviation AX8 := (ax8A librep hp AI glob_shzA).
  #[local] Abbreviation exit27A := (A27_exA.exit27A librep hp AI glob_shzA).

  Hypothesis LR_FRAMEc : forall m m' d ps LA LBL, LIB m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> LIB m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, LIB m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> LIB m d' ps LA LBL.
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Hypothesis HGET : A_hgetS.hget_siteA_stmt LIB hp AI glob_shzA.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
    d_blocks d = d_blocks b -> LIB m b ps LA LBL -> LIB m d ps ((p, A, n) :: LA) LBL.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrA.d___stack_chk_guard /\ AddrA.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrA.d_ofl_lock /\ (AddrA.d_stdin__buf + 0x20) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrA.img_lo /\ (AddrA.seg1_lo + 0x1000) <= snd iv.
  (** the copy's runtime call; a live heap block lies apart from the fake region (A_noteKeepA's hypothesis) *)
  Hypothesis AMC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memcpy_run6aF.
  Hypothesis FHB : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameShA.frame_hb_a AI.
  (** the note, the report and dsl_hput, at the caller's lists (the tail's sites) *)
  Hypothesis NSITE : A_nsiteSo.note_siteAo_stmt LIB hp AI glob_shzA.
  Hypothesis RSITE : A_rsiteSo.report_siteAo_stmt LIB hp AI glob_shzA.
  Hypothesis HPUT : A_hsiteS.hput_siteA_stmt LIB hp AI glob_shzA zkill_def zkill_inf.
  (** a stream payload's block (the patched top's text) *)
  Hypothesis LR_ZSTRM : forall m d ps LA LBL i o, LIB m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
    lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arenaA LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t.
  (** the library's laws (the patched top's texts): a live slot's kind names its payload; a byte payload's words *)
  Hypothesis LR_KINDS : forall m d ps LA LBL e, LIB m d ps LA LBL -> In e (d_h d) ->
    (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds))
    /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
    /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
    /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs))
    /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Hypothesis LR_BYTES : forall m d ps LA LBL i o bs, LIB m d ps LA LBL -> (i < 16)%N ->
    h_p (nthN i (d_h d) h_empty) = Some o -> (o = DslZlib.ZO_raw bs \/ o = DslZlib.ZO_zbuf bs) ->
    h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegs m (nthN i ps 0) (to_bytes bs)
    /\ exists p A t, In (p, A, t) (lib_arenaA LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t.


  (**           (r2): the three inlined-read closes of       's kit, typed by A_inlrdS's statements (R3 /    ; A_inlrdA
      (         ) proves them) *)
  Hypothesis H_FLAGC : A_inlrdS.flag_close_stmt LIB hp AI glob_shzA.
  Hypothesis H_U8C : A_inlrdS.u8_close_stmt LIB hp AI glob_shzA.
  Hypothesis H_U16C : A_inlrdS.u16_close_stmt LIB hp AI glob_shzA.

  (**           (     Qed split,           ): mutate27_A's continuation from the malloc call (the inlined
      dsl_zalloc by A27_zsiteA.zsite27A, then the grant and THE TAIL by A27_tlA.tail27A). Statement = the goal and the
      context entries the moved proof uses (by name, plus every arithmetic fact, which lia reads unnamed), from a Show
      dump at the cut; the ATOP bounds AL / AH, the fake frame's floor FBL and V's floor VIM are re-derived inside, not
      premises; proof = the old tail, unchanged. *)
  Lemma mut27_grantA :
    forall (F : actxA),
    forall (RNG : footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (T : atrsA),
    forall (X : ascrA),
    forall (sn st h2 : word),
    forall (fsv : list cell),
    forall (s0 : word),
    forall (m : mem),
    forall (AOK : actx_okA F),
    forall (ESP : ac_sp F = ac_s1 F + A_TRF_SIZE),
    forall (c : vmc),
    forall (FSV : cells_size fsv = 104%nat),
    forall (AK : afkA F m),
    forall (PLP : 0 < zlength (d_prog d)),
    forall (BOK : d_n_ok d < d_budget d),
    forall (BLE : d_n_liberr d < d_budget d),
    forall (BSK : d_n_skip d < d_budget d),
    forall (NB0 : d_nbits d = 0),
    forall (ARS : AMalloc_iface.aresv_ok (ac_L F) RESV),
    forall (S0B : ac_sp F <= bv_unsigned s0),
    forall (LA : list ablk3),
    let P := to_bytes (d_prog d) : list byte in
    forall (IB1 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + ARM_STACK_A <= ac_sp F),
    forall (AAB : ac_sp F <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (TOP : ac_sp F - 32 <= ABase.al_top (ac_L F)),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F),
    forall (ATR : atraces_okA (ac_L F)),
    forall (RM1 : d_pc d <= d_fe d),
    forall (RM2 : d_alloc_n d + ARM_TICKS_MAX < 2 ^ 31),
    forall (RM3 : d_out_bytes d + ARM_OUT_MAX < 2 ^ 62),
    forall (ESPn : ac_sp F = ac_s1 F + 704),
    forall (LO1 : ac_lo F + (131072 - 704) <= ac_s1 F),
    forall (S47 : ac_s1 F + 704 <= 2 ^ 47),
    forall (ATL : ATOP + 4096 <= ac_lo F),
    forall (S10 : 0 <= ac_s1 F),
    forall (VLO : V_A F + VSIZE <= ac_lo F),
    forall (S1R : 0 <= ac_s1 F ∧ ac_s1 F + 704 <= 2 ^ 47 ∧ ac_lo F + (131072 - 704) <= ac_s1 F),
    forall (S32 : 2 ^ 32 <= ac_s1 F),
    forall (VFR : V_A F + VSIZE <= ac_s1 F ∨ ac_s1 F + 704 <= V_A F),
    forall (L4 : (4 ≤ length LA)%nat),
    forall (PGL0 : mv_prog c + mv_prog_len c <= ac_lo F),
    let kf := (ArmKit25A.flagD d).1 : bool in
    let d1 := (ArmKit25A.flagD d).2 : DS in
    let d2 := (A_hsiteS.u8DA d1).2 : DS in
    forall (ECH : A_hsiteA.choiceDA 3 d1 = ((Z.to_N (A_hsiteS.u8DA d1).1 mod 3)%N, d2)),
    forall (NB0c : mv_nbits c = 0),
    let c1 := set_bits (set_pc c (u8_pc c)) (u8_val c P ≫ 1) 7 : vmc in
    forall (EFV : flag_vmc c P = c1),
    forall (EFL : flag_val c P = Z.land (u8_val c P) 1),
    forall (PL1 : 0 < mv_prog_len c),
    forall (KFV : Z.b2z (ArmKit25A.flagD d).1 = Z.land (u8_val c P) 1),
    forall (PLP1 : 0 < zlength (d_prog d1)),
    let P1 := to_bytes (d_prog d1) : list byte in
    forall (PL1' : 0 < mv_prog_len c1),
    forall (PG1 : mv_prog c1 + mv_prog_len c1 <= ac_s1 F ∧ mv_prog c1 ≫ 3 + SHB + Z.of_nat (nshz (mv_prog c1) (mv_prog_len c1)) <= ac_s1 F),
    let c2 := set_pc c1 (u8_pc c1) : vmc in
    let mode := u8_val c1 P1 mod 3 : Z in
    forall (UV2 : (A_hsiteS.u8DA d1).1 = u8_val c1 P1),
    let XM := AFrameWA.ascr_set248 X mode : ascrA in
    let X1 := AFrameWA.ascr_set424 XM (Z.of_N 27) : ascrA in
    forall (FBR : 0 <= u8_val c P < 256),
    forall (PLP2 : 0 < zlength (d_prog d2)),
    forall (EK : (if kf then K_ZBUF else K_RAW) = 1 + Z.b2z kf),
    forall (slot : N),
    forall (e : handle zobj),
    forall (d4 : DS),
    forall (s4' : PStateA),
    forall (RNG4 : footprint),
    forall (FPLE4 : fp_le RNG RNG4),
    forall (u1 u2 u3 u4 u5 u6 : word),
    forall (FR4 : bvmap 5 word),
    forall (fc4 : bv 32),
    forall (m5 : mem),
    forall (c4 : vmc),
    forall (pv : Z),
    forall (FRM4 : frm0 fc4),
    forall (DI4' : dinv d4),
    forall (EH4 : d_h d4 = d_h d2),
    forall (EPW4 : pws c4 = pws c2),
    forall (EAR4 : mv_arena c4 = mv_arena c2),
    forall (EDA4 : d_arena d4 = d_arena d2),
    forall (PVP : 0 < pv < 2 ^ 64),
    forall (SLT : (slot < 16)%N),
    forall (NTH : nthN slot (d_h d4) h_empty = e),
    forall (HK : h_kind e = 1 + Z.b2z kf),
    forall (PWSL : nthN slot (pws c4) 0 = pv),
    forall (HNR : 0 <= h_n e < 2 ^ 64),
    forall (FP4 : fpA F RNG4),
    forall (PR05 : presFA AI F (winVA F) m m5),
    forall (MF14 : mfA 1 d d4),
    forall (E424x : ax_424 X1 = Z.of_N 27),
    forall (LA5 LBL5 : list ablk3),
    forall (errv5 : word),
    forall (CH5 : arena_chain psegs m5 (mv_arena c4) (d_arena d4) LA5),
    forall (INE : In e (d_h d4)),
    forall (bs : list Z),
    forall (EBS : h_p e = Some (ZO_raw bs) ∧ kf = false ∨ h_p e = Some (ZO_zbuf bs) ∧ kf = true),
    forall (o : zobj),
    forall (HPO : h_p e = Some o),
    forall (OK : o = ZO_raw bs ∨ o = ZO_zbuf bs),
    forall (ZOB : zobj_bytes o = bs),
    forall (HNB : h_n e = zlength bs),
    forall (EN0 : h_n e ≠ 0),
    forall (PC4 : d_pc d4 <= d_fe d4),
    forall (PLP4 : 0 < zlength (d_prog d4)),
    let d6 := (ArmKitM1A.u16DA d4).2 : DS in
    let d7 := (ArmKitM1A.u16DA d6).2 : DS in
    let d8 := (A_hsiteS.u8DA d7).2 : DS in
    forall (ECH7 : A_hsiteA.choiceDA 255 d7 = ((Z.to_N (A_hsiteS.u8DA d7).1 mod 255)%N, d8)),
    let P4 := to_bytes (d_prog d4) : list byte in
    forall (PL5 : 0 < mv_prog_len c4),
    let c4a := set_pc c4 (u8_pc c4) : vmc in
    let c6 := set_pc c4 (u16_pc c4 P4) : vmc in
    forall (EU16a : u16_val c4 P4 = u8_val c4 P4 + 256 * u8_val c4a P4),
    forall (EC6 : set_pc c4a (u8_pc c4a) = c6),
    forall (UV4 : (ArmKitM1A.u16DA d4).1 = u16_val c4 P4),
    forall (PLP6 : 0 < zlength (d_prog d6)),
    let P6 := to_bytes (d_prog d6) : list byte in
    forall (PL6 : 0 < mv_prog_len c6),
    let c6a := set_pc c6 (u8_pc c6) : vmc in
    let c7 := set_pc c6 (u16_pc c6 P6) : vmc in
    let c0v := u8_val c6 P6 : Z in
    let c1v := u8_val c6a P6 : Z in
    forall (EU16b : u16_val c6 P6 = c0v + 256 * c1v),
    forall (EC7 : set_pc c6a (u8_pc c6a) = c7),
    forall (UV6 : (ArmKitM1A.u16DA d6).1 = u16_val c6 P6),
    forall (PLP7 : 0 < zlength (d_prog d7)),
    let P7 := to_bytes (d_prog d7) : list byte in
    forall (PL7 : 0 < mv_prog_len c7),
    let c8 := set_pc c7 (u8_pc c7) : vmc in
    forall (UB7 : (A_hsiteS.u8DA d7).1 = u8_val c7 P7),
    forall (BR1 : 0 <= u8_val c1 P1 < 256),
    forall (BR7 : 0 <= u8_val c7 P7 < 256),
    forall (B0R : 0 <= u8_val c4 P4 < 256),
    forall (B1R : 0 <= u8_val c4a P4 < 256),
    forall (C0R : 0 <= c0v < 256),
    forall (C1R : 0 <= c1v < 256),
    forall (MR3 : 0 <= mode < 3),
    forall (HN0 : 0 < h_n e),
    let off := u16_val c4 P4 mod h_n e : Z in
    forall (OFR : 0 <= off < h_n e),
    let newn := if mode =? 1 then if off =? 0 then 1 else off else h_n e : Z in
    forall (NNR : 1 <= newn <= h_n e),
    forall (EOFF : (u8_val c4a P4 * 256 + u8_val c4 P4) mod h_n e = off),
    forall (ENEW : A27_zalA.newn27 mode off (h_n e) = newn),
    forall (LENF : lengthN (zfirstn newn bs) = Z.to_N newn),
    forall (NG : (Z.to_N newn <= 65536)%N),
    forall (N65 : newn <= 65536),
    forall (IB18 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB28 : ac_cfg F + zlength (d_cfg d8) <= ac_pay F),
    forall (IB38 : ac_pay F + zlength (d_prog d8) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (ELIVE8 : mv_live c8 = d_live d8),
    forall (RL8 : 0 <= d_live d8 <= 4194304),
    forall (VB8 : 0 <= V_A F ∧ V_A F + 648 <= 2 ^ 47),
    forall (L4_5 : (4 ≤ length LA5)%nat),
    forall (LEc : d_live d8 + (16 + newn) <= 4194304),
    forall (NLE : A27_zalA.newn27 mode ((u8_val c4a P4 * 256 + u8_val c4 P4) mod h_n e) (h_n e) <= 65536),
    forall (LE9 : mv_live c8 + (newn + 16) <= 4194304),
    forall (y11y : word),
    let X2 := AFrameWA.ascr_set176 X1 (1 + Z.b2z kf) : ascrA in
    forall (m10 : mem),
    let mask := 1 + u8_val c7 P7 mod 255 : Z in
    let X3 := AFrameWA.ascr_set168 (AFrameWA.ascr_set160 (AFrameWA.ascr_set152 (AFrameWA.ascr_set144 (AFrameWA.ascr_set136 X2 (c1v * 256)) c0v) off) newn) mask : ascrA in
    forall (AX10 : AX8 F RNG4 m5 d4 d4 LA5 LBL5 (pws c4) (ac_s1 F) (aframe_cells (ac_fr F) T X3 (wz (h_n e)) sn st h2 fsv) 0 d8 s4' m10 c8 [] errv5),
    forall (IB110 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB210 : ac_cfg F + zlength (d_cfg d8) <= ac_pay F),
    forall (IB310 : ac_pay F + zlength (d_prog d8) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (PRE10 : A_zinlA.zinl_preA AI (ac_L F) RNG4 (ac_s1 F) (V_A F) newn (ac_lo F) c8 d8 s4' (LBa F LA5 LBL5) m10),
    forall (FHIsz : Z.of_nat (cells_size (afhi_cells sn st h2 fsv)) = 128),
    forall (TOP47 : ABase.al_top (ac_L F) <= 2 ^ 47),
    forall (TR10 : trrec_okA (ac_L F) m10 (ac_s1 F) (bv_unsigned s0)),
    forall (C496_10 : rw_cells psegs m10 (ac_s1 F + 496) [C8 (wz (V_A F + 176))]),
    forall (C456_10 : rw_cells psegs m10 (ac_s1 F + 456) [C8 (wz SHB)]),
    forall (C136_10 : rw_cells psegs m10 (ac_s1 F + 136) [C8 (wz (c1v * 256)); C8 (wz c0v)]),
    forall (C160_10 : rw_cells psegs m10 (ac_s1 F + 160) [C8 (wz newn)]),
    ExecF.evtF psegs RNG4 (λ ms' : machine_state, implMDA RNG4 (dsl_zalloc (amallocD RESV) Lz (Z.to_N newn) d8) s4' (λ (r : bool * DS) (s' : PStateA) (RNG' : footprint) (ms'0 : machine_state), implMDA RNG' (ret (if r.1 then Some (map byte_of (zfirstn newn bs) ++ repeatN 0 0) else None) r.2) s' (λ (r0 : option (list Z) * DS) (s'0 : PStateA) (RNG'0 : footprint) (ms'1 : machine_state), implMDA RNG'0 (match r0.1 with | Some copy => ' (copy', lenr) <- (if mode =? 0 then ret (set_nthN (Z.to_N off) copy (Z.lxor (nthN (Z.to_N off) copy 0) (1 + Z.of_N (Z.to_N (u8_val c7 P7) mod 255))), 0) else if mode =? 2 then fb <- dsl_fill (Z.to_N (if newn - off <? 1 + u16_val c6 P6 mod h_n e then newn - off else 1 + u16_val c6 P6 mod h_n e));; ret (firstn (Z.to_nat off) copy ++ fb ++ skipn (Z.to_nat (off + (if newn - off <? 1 + u16_val c6 P6 mod h_n e then newn - off else 1 + u16_val c6 P6 mod h_n e))) copy, if newn - off <? 1 + u16_val c6 P6 mod h_n e then newn - off else 1 + u16_val c6 P6 mod h_n e) else ret (copy, 1 + u16_val c6 P6 mod h_n e));; znote psa_so set_so_psa (DslBytes.s (String.String (Ascii.Ascii true false true true false true true false) (String.String (Ascii.Ascii true false true false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false true false true true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))))))))) ++ (if kf then DslBytes.s (String.String (Ascii.Ascii false true false true true true true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false true false true true true false) (String.String (Ascii.Ascii false true true false false true true false) String.EmptyString)))) else DslBytes.s (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii true true true false true true true false) String.EmptyString)))) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false true true false true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))) ++ udecN (Z.to_N (u8_val c1 P1) mod 3) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ udecZ (h_n e) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ udecZ off ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ udecZ (if mode =? 2 then lenr else 0) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false true true false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii true true false true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))) ++ hex2 (1 + Z.of_N (Z.to_N (u8_val c7 P7) mod 255)) ++ nl);;; zreport psa_so set_so_psa (DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true false true true true false) (String.String (Ascii.Ascii false false true false true true true false) String.EmptyString)))))) 0 copy';;; dsl_hput Lz (z_killD zkill_def zkill_inf) (1 + Z.b2z kf) (Some (obj_of_kind (1 + Z.b2z kf) copy')) newn;;; ret DSL_OK | None => ret DSL_SKIP end r0.2) s'0 (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG 27 d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0) ms'1) ms'0) ms') (MS (mkR (wz A27_pcA.A27_RET_MAL) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) (wz (c1v * 256)) u1 u2 s0 (wz (ac_s1 F)) (wz (newn + 16)) y11y (wz newn) (wz off) (wz 1) (wz mask) (wz mode) (wz c0v) (wz pv) (wz (Z.land (u8_val c P) 1)) (wz (newn + 16)) (wz (h_n e)) (wz SHB) (wz (shadow_of (ac_fr F))) (wz 2) (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) u3 u4 u5 u6) FR4 (wz AddrA.f_tramp_alloc_raw_malloc) fc4 None m10 (seg_rom psegs)).
  Proof.
    intros F RNG d s T X sn st h2 fsv s0 m AOK ESP c FSV AK PLP BOK BLE BSK NB0 ARS S0B LA P IB1 IB2 IB3 A32 ALO ALS AAB AB47 FR32 TOP VAB ATR RM1 RM2 RM3 ESPn LO1 S47 ATL S10 VLO S1R S32 VFR L4 PGL0 kf d1 d2 ECH NB0c c1 EFV EFL PL1 KFV PLP1 P1 PL1' PG1 c2 mode UV2 XM X1 FBR PLP2 EK slot e d4 s4' RNG4 FPLE4 u1 u2 u3 u4 u5 u6 FR4 fc4 m5 c4 pv FRM4 DI4' EH4 EPW4 EAR4 EDA4 PVP SLT NTH HK PWSL HNR FP4 PR05 MF14 E424x LA5 LBL5 errv5 CH5 INE bs EBS o HPO OK ZOB HNB EN0 PC4 PLP4 d6 d7 d8 ECH7 P4 PL5 c4a c6 EU16a EC6 UV4 PLP6 P6 PL6 c6a c7 c0v c1v EU16b EC7 UV6 PLP7 P7 PL7 c8 UB7 BR1 BR7 B0R B1R C0R C1R MR3 HN0 off OFR newn NNR EOFF ENEW LENF NG N65 IB18 IB28 IB38 ELIVE8 RL8 VB8 L4_5 LEc NLE LE9 y11y X2 m10 mask X3 AX10 IB110 IB210 IB310 PRE10 FHIsz TOP47 TR10 C496_10 C456_10 C136_10 C160_10.
    (* the ATOP bounds, the fake frame's floor and V's image floor, re-derived here (their printed types are raw addresses) *)
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct (A38_kitA.layout38A F AOK ESP) as (_ & FBL & _).
    pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & VIM & _).
(* ==== the inlined dsl_zalloc(newn) from the malloc call (A27_zsiteA.zsite27A; r2: the size in s4 as newn + 16) ==== *)
apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
{ eapply (A27_zsiteA.zsite27A AI MSETF RESV (ac_L F) RNG4 (ac_s1 F) (V_A F) (ac_lo F) newn c0v c1v (h_n e) c8 d8 s4'
            (LBa F LA5 LBL5) m10 FR4 fc4);
    [ exact PRE10 | exact S32 | lia | lia | left; unfold VSIZE in VLO; lia
    | rewrite ELIVE8; lia | exact C0R | exact C1R | lia
    | exact C496_10 | exact C456_10 | exact C136_10 | exact C160_10 | exact TR10
    | destruct (bv_unsigned s0 + 16 <? OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F));
      (apply atraces_inA; [exact ATR| unfold ATRACES_A; repeat first [left; reflexivity| right]])
    | exact ARS ]. }
cbv beta. intros [ok d9] s9 RNG9 ms9 PO9.
destruct PO9 as (FPLE9 & p9 & A9 & mP & m11 & t0' & t1' & t2' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & E9 & RAW9
                 & MU11 & WM11 & MI11 & C144n & ->).
injection E9 as -> ->.
(* ==== the grant: dsl_dup's Some branch, then THE TAIL (A27_tlA.tail27A) ==== *)
assert (FBS : Forall (fun b => 0 <= b < 256) bs).
{ pose proof (proj1 (Forall_forall _ _) (di_bytes _ DI4') e INE) as Xb. unfold hbytes_ok in Xb. apply Xb.
  rewrite HPO. destruct OK as [-> | ->]; [left| right]; reflexivity. }
assert (FBC : Forall (fun b => 0 <= b < 256) (zfirstn newn bs)).
{ unfold zfirstn. apply Forall_forall. intros x Hx. apply (proj1 (Forall_forall _ _) FBS).
  exact (A27_tlA.firstn_In_27 _ _ _ Hx). }
cbn [fst snd]. cbv iota.
apply A_hsiteA.implMDA_retD'.
apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbn [fst snd]. cbv beta iota.
rewrite (DslPrimD.map_byte_of_id (zfirstn newn bs) FBC). change (repeatN 0%N 0) with (@nil Z). rewrite app_nil_r.
rewrite <- KFV.
pose proof (u8_val_range c7 P7) as R7x. pose proof (u8_val_range c1 P1) as R1x.
replace (1 + Z.of_N (Z.to_N (u8_val c7 P7) mod 255)) with mask.
2: { unfold mask. change (Z.to_N (u8_val c7 P7) mod 255)%N with (Z.to_N (u8_val c7 P7) mod Z.to_N 255)%N.
     rewrite <- Z2N.inj_mod by lia.
     rewrite Z2N.id by (pose proof (Z.mod_pos_bound (u8_val c7 P7) 255 ltac:(lia)); lia). reflexivity. }
replace (Z.to_N (u8_val c1 P1) mod 3)%N with (Z.to_N mode)
  by (unfold mode; change (Z.to_N (u8_val c1 P1) mod 3)%N with (Z.to_N (u8_val c1 P1) mod Z.to_N 3)%N;
      rewrite Z2N.inj_mod; lia).
assert (HO : h_p (nthN slot (d_h d4) h_empty) = Some o) by (rewrite NTH; exact HPO).
assert (EPVx : pv = nthN slot (pws c4) 0) by (symmetry; exact PWSL).
assert (AR4 : (4 <= length (d_arena d4))%nat).
{ pose proof (arena_chain_blocks_ofA _ _ _ _ CH5) as ABO5. unfold arena_blocks_ofA in ABO5.
  apply (f_equal (@length _)) in ABO5. rewrite !length_map in ABO5. clear - ABO5 L4_5. lia. }
assert (OBX : d_out_bytes d + 239 * 3 < 2 ^ 63) by (clear - RM3; unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3; lia).
assert (MRx : 0 <= mode <= 2) by (clear - MR3; lia).
assert (NRx : 1 <= newn <= 65536) by (clear - NNR N65; lia).
assert (NHx : newn <= h_n e) by (clear - NNR; lia).
assert (HN64x : h_n e < 2 ^ 64) by (clear - HNR; lia).
assert (O0x : 0 <= off) by (clear - OFR; lia).
assert (ONx : off <= newn /\ (mode <> 1 -> off < newn)).
{ clear - OFR. unfold newn. destruct (Z.eqb_spec mode 1) as [E1|E1]; [destruct (Z.eqb_spec off 0)|]; lia. }
assert (MKRx : 1 <= mask <= 255)
  by (clear - R7x; unfold mask; pose proof (Z.mod_pos_bound (u8_val c7 P7) 255 ltac:(lia)); lia).
assert (ELENx : 1 + u16_val c6 P6 mod h_n e = (c1v * 256 + c0v) mod h_n e + 1)
  by (replace (c1v * 256 + c0v) with (c0v + 256 * c1v) by lia; rewrite EU16b; lia).
eapply (A27_tlA.tail27A zkill_def zkill_inf LIB hp AI glob_shzA) with (RNG4 := RNG4) (d4 := d4) (d8 := d8) (s4 := s4')
  (m5 := m5) (m10 := m10) (mP := mP) (c4 := c4) (c8 := c8) (LA5 := LA5) (LBL5 := LBL5) (errv5 := errv5) (X3 := X3)
  (i := slot) (o := o) (bs := bs) (len := 1 + u16_val c6 P6 mod h_n e) (c0v := c0v) (c1v := c1v);
  first [ exact LR_FRAMEc | exact LR_VM | exact LR_ARENA | exact GS_ACI | exact ACI_FILE | exact ACI_BUF | exact ACI_DSLC
        | exact ACI_ERRNO | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV | exact ACI_SSP | exact ACI_BUFH
        | exact ACI_RSEG | exact AMC | exact LR_BYTES | exact LR_ZSTRM | exact NSITE | exact RSITE | exact HPUT | exact FHB
        | exact AOK | exact ESP | exact FSV | exact FPLE4 | exact FP4 | exact FPLE9 | exact AX10 | exact RAW9
        | exact MU11 | exact WM11 | exact MI11 | exact C144n | exact AK | exact PR05 | exact MF14 | exact OBX | exact PLP
        | exact L4_5 | exact AR4 | exact SLT | exact HO | exact OK | exact EPVx | exact HNB | exact HN64x | exact FBS
        | exact MRx | exact NRx | exact NHx | exact O0x | exact (proj1 ONx) | exact (proj2 ONx) | exact MKRx
        | exact C0R | exact C1R | exact ELENx | exact FRM4 | reflexivity ].
  Qed.

  (**           (     Qed split,           ): mutate27_A's continuation from the live cap (the refused dsl_zalloc's
      SKIP, else the caps' walk, the scratch stores and the malloc call, then mut27_grantA). Statement and premises built
      as mut27_grantA's (Show dump at the cut; AL / AH / FBL / VIM re-derived inside); proof = the old text, unchanged. *)
  Lemma mut27_capA :
    forall (F : actxA),
    forall (RNG : footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (T : atrsA),
    forall (X : ascrA),
    forall (hv sn st h2 : word),
    forall (fsv : list cell),
    forall (s0 : word),
    forall (m : mem),
    forall (AOK : actx_okA F),
    forall (ESP : ac_sp F = ac_s1 F + A_TRF_SIZE),
    forall (c : vmc),
    forall (FSV : cells_size fsv = 104%nat),
    forall (AF : aframeA F T X hv sn st h2 fsv m),
    forall (AK : afkA F m),
    forall (PLP : 0 < zlength (d_prog d)),
    forall (BOK : d_n_ok d < d_budget d),
    forall (BLE : d_n_liberr d < d_budget d),
    forall (BSK : d_n_skip d < d_budget d),
    forall (NB0 : d_nbits d = 0),
    forall (ARS : AMalloc_iface.aresv_ok (ac_L F) RESV),
    forall (TR : trrec_okA (ac_L F) m (ac_s1 F) (bv_unsigned s0)),
    forall (S0B : ac_sp F <= bv_unsigned s0),
    forall (LA LBL : list ablk3),
    forall (V : VAT psegs m (V_A F) c),
    forall (HP : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m),
    let P := to_bytes (d_prog d) : list byte in
    forall (IB1 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + ARM_STACK_A <= ac_sp F),
    forall (AAB : ac_sp F <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (TOP : ac_sp F - 32 <= ABase.al_top (ac_L F)),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F),
    forall (ATR : atraces_okA (ac_L F)),
    forall (AOKs : actx_siteA F),
    forall (RM1 : d_pc d <= d_fe d),
    forall (RM2 : d_alloc_n d + ARM_TICKS_MAX < 2 ^ 31),
    forall (RM3 : d_out_bytes d + ARM_OUT_MAX < 2 ^ 62),
    forall (ESPn : ac_sp F = ac_s1 F + 704),
    forall (LO1 : ac_lo F + (131072 - 704) <= ac_s1 F),
    forall (S47 : ac_s1 F + 704 <= 2 ^ 47),
    forall (ATL : ATOP + 4096 <= ac_lo F),
    forall (S10 : 0 <= ac_s1 F),
    forall (VLO : V_A F + VSIZE <= ac_lo F),
    forall (S1R : 0 <= ac_s1 F ∧ ac_s1 F + 704 <= 2 ^ 47 ∧ ac_lo F + (131072 - 704) <= ac_s1 F),
    forall (S32 : 2 ^ 32 <= ac_s1 F),
    forall (VFR : V_A F + VSIZE <= ac_s1 F ∨ ac_s1 F + 704 <= V_A F),
    forall (RFR : ∀ o : Z, 0 <= o → o + 8 <= 672 → ∀ RNGx : footprint, fpA F RNGx → ExecF.rng RNGx (ac_s1 F + o) 8),
    forall (L4 : (4 ≤ length LA)%nat),
    forall (PGL0 : mv_prog c + mv_prog_len c <= ac_lo F),
    let kf := (ArmKit25A.flagD d).1 : bool in
    let d1 := (ArmKit25A.flagD d).2 : DS in
    let d2 := (A_hsiteS.u8DA d1).2 : DS in
    forall (ECH : A_hsiteA.choiceDA 3 d1 = ((Z.to_N (A_hsiteS.u8DA d1).1 mod 3)%N, d2)),
    forall (NB0c : mv_nbits c = 0),
    let c1 := set_bits (set_pc c (u8_pc c)) (u8_val c P ≫ 1) 7 : vmc in
    forall (EFV : flag_vmc c P = c1),
    forall (EFL : flag_val c P = Z.land (u8_val c P) 1),
    forall (PL1 : 0 < mv_prog_len c),
    forall (KFV : Z.b2z (ArmKit25A.flagD d).1 = Z.land (u8_val c P) 1),
    forall (PLP1 : 0 < zlength (d_prog d1)),
    let P1 := to_bytes (d_prog d1) : list byte in
    forall (PL1' : 0 < mv_prog_len c1),
    forall (PG1 : mv_prog c1 + mv_prog_len c1 <= ac_s1 F ∧ mv_prog c1 ≫ 3 + SHB + Z.of_nat (nshz (mv_prog c1) (mv_prog_len c1)) <= ac_s1 F),
    let c2 := set_pc c1 (u8_pc c1) : vmc in
    let mode := u8_val c1 P1 mod 3 : Z in
    forall (UV2 : (A_hsiteS.u8DA d1).1 = u8_val c1 P1),
    let XM := AFrameWA.ascr_set248 X mode : ascrA in
    let X1 := AFrameWA.ascr_set424 XM (Z.of_N 27) : ascrA in
    forall (FBR : 0 <= u8_val c P < 256),
    forall (PLP2 : 0 < zlength (d_prog d2)),
    forall (EK : (if kf then K_ZBUF else K_RAW) = 1 + Z.b2z kf),
    forall (slot : N),
    forall (e : handle zobj),
    forall (d4 : DS),
    forall (s4' : PStateA),
    forall (RNG4 : footprint),
    forall (FPLE4 : fp_le RNG RNG4),
    forall (u1 u2 u3 u4 u5 u6 : word),
    forall (FR4 : bvmap 5 word),
    forall (fc4 : bv 32),
    forall (m5 : mem),
    forall (c4 : vmc),
    forall (pv : Z),
    forall (FRM4 : frm0 fc4),
    forall (DI4' : dinv d4),
    forall (EH4 : d_h d4 = d_h d2),
    forall (EPW4 : pws c4 = pws c2),
    forall (EAR4 : mv_arena c4 = mv_arena c2),
    forall (EDA4 : d_arena d4 = d_arena d2),
    forall (PVP : 0 < pv < 2 ^ 64),
    forall (SLT : (slot < 16)%N),
    forall (NTH : nthN slot (d_h d4) h_empty = e),
    forall (HK : h_kind e = 1 + Z.b2z kf),
    forall (PWSL : nthN slot (pws c4) 0 = pv),
    forall (HNR : 0 <= h_n e < 2 ^ 64),
    forall (FP4 : fpA F RNG4),
    forall (PR05 : presFA AI F (winVA F) m m5),
    forall (MF14 : mfA 1 d d4),
    forall (E424x : ax_424 X1 = Z.of_N 27),
    forall (LA5 LBL5 : list ablk3),
    forall (errv5 : word),
    forall (CH5 : arena_chain psegs m5 (mv_arena c4) (d_arena d4) LA5),
    forall (SCR5 : scratch_okA m5 d4 LA5),
    forall (INE : In e (d_h d4)),
    forall (bs : list Z),
    forall (EBS : h_p e = Some (ZO_raw bs) ∧ kf = false ∨ h_p e = Some (ZO_zbuf bs) ∧ kf = true),
    forall (o : zobj),
    forall (HPO : h_p e = Some o),
    forall (OK : o = ZO_raw bs ∨ o = ZO_zbuf bs),
    forall (ZOB : zobj_bytes o = bs),
    forall (HNB : h_n e = zlength bs),
    forall (EN0 : h_n e ≠ 0),
    forall (PC4 : d_pc d4 <= d_fe d4),
    forall (PLP4 : 0 < zlength (d_prog d4)),
    let d6 := (ArmKitM1A.u16DA d4).2 : DS in
    let d7 := (ArmKitM1A.u16DA d6).2 : DS in
    let d8 := (A_hsiteS.u8DA d7).2 : DS in
    forall (ECH7 : A_hsiteA.choiceDA 255 d7 = ((Z.to_N (A_hsiteS.u8DA d7).1 mod 255)%N, d8)),
    let P4 := to_bytes (d_prog d4) : list byte in
    forall (PL5 : 0 < mv_prog_len c4),
    let c4a := set_pc c4 (u8_pc c4) : vmc in
    let c6 := set_pc c4 (u16_pc c4 P4) : vmc in
    forall (EU16a : u16_val c4 P4 = u8_val c4 P4 + 256 * u8_val c4a P4),
    forall (EC6 : set_pc c4a (u8_pc c4a) = c6),
    forall (UV4 : (ArmKitM1A.u16DA d4).1 = u16_val c4 P4),
    forall (PLP6 : 0 < zlength (d_prog d6)),
    let P6 := to_bytes (d_prog d6) : list byte in
    forall (PL6 : 0 < mv_prog_len c6),
    let c6a := set_pc c6 (u8_pc c6) : vmc in
    let c7 := set_pc c6 (u16_pc c6 P6) : vmc in
    forall (EU16b : u16_val c6 P6 = u8_val c6 P6 + 256 * u8_val c6a P6),
    forall (EC7 : set_pc c6a (u8_pc c6a) = c7),
    forall (UV6 : (ArmKitM1A.u16DA d6).1 = u16_val c6 P6),
    forall (PLP7 : 0 < zlength (d_prog d7)),
    let P7 := to_bytes (d_prog d7) : list byte in
    forall (PL7 : 0 < mv_prog_len c7),
    forall (m8 : mem),
    forall (y10e y12e : word),
    let c8 := set_pc c7 (u8_pc c7) : vmc in
    forall (UB7 : (A_hsiteS.u8DA d7).1 = u8_val c7 P7),
    forall (AX8' : A_inlrdS.axWA LIB hp AI glob_shzA (winVA F) F RNG4 m5 d4 d4 LA5 LBL5 (pws c4) (ac_s1 F) (aframe_cells (ac_fr F) T X1 (wz (h_n e)) sn st h2 fsv) 0 d8 s4' m8 c8 [] errv5),
    forall (BR1 : 0 <= u8_val c1 P1 < 256),
    forall (BR7 : 0 <= u8_val c7 P7 < 256),
    forall (B0R : 0 <= u8_val c4 P4 < 256),
    forall (B1R : 0 <= u8_val c4a P4 < 256),
    forall (C0R : 0 <= u8_val c6 P6 < 256),
    forall (C1R : 0 <= u8_val c6a P6 < 256),
    forall (MR3 : 0 <= mode < 3),
    forall (HN0 : 0 < h_n e),
    let off := u16_val c4 P4 mod h_n e : Z in
    forall (OFR : 0 <= off < h_n e),
    let newn := if mode =? 1 then if off =? 0 then 1 else off else h_n e : Z in
    forall (NNR : 1 <= newn <= h_n e),
    forall (EN1 : mode ≠ 1 → newn = h_n e),
    forall (EOFF : (u8_val c4a P4 * 256 + u8_val c4 P4) mod h_n e = off),
    forall (ENEW : A27_zalA.newn27 mode off (h_n e) = newn),
    forall (MO8 : MemInvAo LIB hp AI glob_shzA F RNG4 d8 s4' m8 c8 LA5 LBL5 errv5),
    forall (FRM8' : aframeA F T X1 (wz (h_n e)) sn st h2 fsv m8),
    forall (LENF : lengthN (zfirstn newn bs) = Z.to_N newn),
    forall (NG : (Z.to_N newn <= 65536)%N),
    forall (N65 : newn <= 65536),
    implMDA RNG4 (dsl_zalloc (amallocD RESV) Lz (Z.to_N newn) d8) s4' (λ (r : bool * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state), implMDA RNG' (ret (if r.1 then Some (map byte_of (zfirstn newn bs) ++ repeatN 0 0) else None) r.2) s' (λ (r0 : option (list Z) * DS) (s'0 : PStateA) (RNG'0 : footprint) (ms'0 : machine_state), implMDA RNG'0 (match r0.1 with | Some copy => ' (copy', lenr) <- (if mode =? 0 then ret (set_nthN (Z.to_N off) copy (Z.lxor (nthN (Z.to_N off) copy 0) (1 + Z.of_N (Z.to_N (u8_val c7 P7) mod 255))), 0) else if mode =? 2 then fb <- dsl_fill (Z.to_N (if newn - off <? 1 + u16_val c6 P6 mod h_n e then newn - off else 1 + u16_val c6 P6 mod h_n e));; ret (firstn (Z.to_nat off) copy ++ fb ++ skipn (Z.to_nat (off + (if newn - off <? 1 + u16_val c6 P6 mod h_n e then newn - off else 1 + u16_val c6 P6 mod h_n e))) copy, if newn - off <? 1 + u16_val c6 P6 mod h_n e then newn - off else 1 + u16_val c6 P6 mod h_n e) else ret (copy, 1 + u16_val c6 P6 mod h_n e));; znote psa_so set_so_psa (DslBytes.s (String.String (Ascii.Ascii true false true true false true true false) (String.String (Ascii.Ascii true false true false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false true false true true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))))))))) ++ (if kf then DslBytes.s (String.String (Ascii.Ascii false true false true true true true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false true false true true true false) (String.String (Ascii.Ascii false true true false false true true false) String.EmptyString)))) else DslBytes.s (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii true true true false true true true false) String.EmptyString)))) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false true true false true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))) ++ udecN (Z.to_N (u8_val c1 P1) mod 3) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ udecZ (h_n e) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ udecZ off ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ udecZ (if mode =? 2 then lenr else 0) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false true true false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii true true false true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))) ++ hex2 (1 + Z.of_N (Z.to_N (u8_val c7 P7) mod 255)) ++ nl);;; zreport psa_so set_so_psa (DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true false true true true false) (String.String (Ascii.Ascii false false true false true true true false) String.EmptyString)))))) 0 copy';;; dsl_hput Lz (z_killD zkill_def zkill_inf) (1 + Z.b2z kf) (Some (obj_of_kind (1 + Z.b2z kf) copy')) newn;;; ret DSL_OK | None => ret DSL_SKIP end r0.2) s'0 (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG 27 d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0) ms'0) ms') (MS (mkR (wz A27_pcA.A27_RET_HGET) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) (wz (u8_val c6a P6 * 256)) u1 u2 s0 (wz (ac_s1 F)) y10e (wz (u8_val c4 P4)) y12e (wz (u8_val c4a P4 * 256)) (wz 1) (wz (1 + u8_val c7 P7 mod 255)) (wz (ax_248 X1)) (wz (u8_val c6 P6)) (wz pv) (wz (Z.land (u8_val c P) 1)) (wz (1 + Z.b2z kf)) (wz (h_n e)) (wz SHB) (wz (shadow_of (ac_fr F))) (wz 2) (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) u3 u4 u5 u6) FR4 (wz A27_pcA.A27_K6) fc4 None m8 (seg_rom psegs)).
  Proof.
    intros F RNG d s T X hv sn st h2 fsv s0 m AOK ESP c FSV AF AK PLP BOK BLE BSK NB0 ARS TR S0B LA LBL V HP P IB1 IB2 IB3 A32 ALO ALS AAB AB47 FR32 TOP VAB ATR AOKs RM1 RM2 RM3 ESPn LO1 S47 ATL S10 VLO S1R S32 VFR RFR L4 PGL0 kf d1 d2 ECH NB0c c1 EFV EFL PL1 KFV PLP1 P1 PL1' PG1 c2 mode UV2 XM X1 FBR PLP2 EK slot e d4 s4' RNG4 FPLE4 u1 u2 u3 u4 u5 u6 FR4 fc4 m5 c4 pv FRM4 DI4' EH4 EPW4 EAR4 EDA4 PVP SLT NTH HK PWSL HNR FP4 PR05 MF14 E424x LA5 LBL5 errv5 CH5 SCR5 INE bs EBS o HPO OK ZOB HNB EN0 PC4 PLP4 d6 d7 d8 ECH7 P4 PL5 c4a c6 EU16a EC6 UV4 PLP6 P6 PL6 c6a c7 EU16b EC7 UV6 PLP7 P7 PL7 m8 y10e y12e c8 UB7 AX8' BR1 BR7 B0R B1R C0R C1R MR3 HN0 off OFR newn NNR EN1 EOFF ENEW MO8 FRM8' LENF NG N65.
    (* the ATOP bounds, the fake frame's floor and V's image floor, re-derived here (their printed types are raw addresses) *)
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct (A38_kitA.layout38A F AOK ESP) as (_ & FBL & _).
    pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & VIM & _).
(* ---- the live cap, decided first: the model's dsl_zalloc is refused, or the machine reaches the malloc ---- *)
pose proof MO8 as (V8o & REL8 & WF8 & CH8 & SCR8 & HP8 & LR8 & AEF8 & SO8 & PAY8 & CFG8 & IB18 & IB28 & IB38 & ERR8
                   & SPC8 & MI8o & STK8 & _).
assert (ELIVE8 : mv_live c8 = d_live d8).
{ pose proof REL8 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                      & EL & _). first [exact EL | symmetry; exact EL]. }
pose proof (vw_live _ WF8) as RL8.
destruct (A_copyZA.vat_arena_liveA m8 (V_A F) c8 V8o) as (CVA8 & CVL8).
(* r2: the cap's first store is the kind into the frame word 176 (11-15: newn into 240) *)
assert (C176_8 : rw_cells psegs m8 (ac_s1 F + 176) [C8 (wz (ax_176 X1))])
  by exact (AFrameWA.aframe_wordA F T X1 (wz (h_n e)) sn st h2 fsv m8 22%nat ltac:(lia) FRM8').
assert (VB8 : 0 <= V_A F /\ V_A F + 648 <= 2 ^ 47) by (clear - FBL AH AL; unfold V_A, A_V_OFF; lia).
pose proof FP4 as (FSTK4 & _ & FIMG4 & _ & _ & FV4 & _).
assert (RVL8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG4 (V_A F + 184) 8)
  by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FV4| unfold A_V_SIZE; lia| unfold A_V_SIZE; lia]).
assert (L4_5 : (4 <= length LA5)%nat).
{ destruct SCR5 as (_ & _ & _ & _ & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & _).
  rewrite ELA, length_app. cbn [length]. lia. }
destruct (Z_le_dec (d_live d8 + (16 + newn)) 4194304) as [LEc|GTc].
2: { (* ======== the live cap: dsl_zalloc refused: SKIP (the frame word 176 is written) ======== *)
  eapply (A27_zsiteA.zrefuse27 RESV RNG4 d8 s4' newn); [lia | lia | lia |].
  eapply (A27_zalA.a27o_s5 FR4 fc4 (ac_s1 F) (V_A F) _ RNG4 m8 (u8_val c4 P4) (u8_val c4a P4) (h_n e) mode);
    [ exact B0R | exact B1R | lia | lia
    | intros M1 NB; exfalso; pose proof (EN1 M1); lia | intros NLE y10x y11x ].
  rewrite EOFF, ENEW.
  eapply (A27_zalA.a27o_cap1 FR4 fc4 (ac_s1 F) (V_A F) _ RNG4 m8 newn (mv_live c8) (wz (ax_176 X1)));
    [ lia | lia | lia | rewrite ELIVE8; lia | lia | lia | right; clear - VLO LO1; unfold VSIZE in VLO; lia
    | exact MI8o | exact CVL8 | exact C176_8 | exact RVL8
    | exact (RFR 176 ltac:(lia) ltac:(lia) RNG4 FP4)
    | intros GT9 m9 MU9 WM9 MI9 C176n y10y y11y | intros LE9; exfalso; lia ].
  pose proof (AFrameWA.aframe_set176A F T X1 (wz (h_n e)) sn st h2 fsv m8 m9 (1 + Z.b2z kf) FRM8' MU9 WM9 C176n) as FRM9.
  assert (AX9 : AX8 F RNG4 m5 d4 d4 LA5 LBL5 (pws c4) (ac_s1 F)
                  (aframe_cells (ac_fr F) T (AFrameWA.ascr_set176 X1 (1 + Z.b2z kf)) (wz (h_n e)) sn st h2 fsv) 0 d8 s4' m9
                  c8 [] errv5).
  { eapply (ax8A_wrW LIB hp AI glob_shzA) with (W := [(ac_s1 F + 176, ac_s1 F + 184)]) (S := []);
      first [ exact LR_FRAMEc | exact LR_VM | exact LR_ARENA | exact GS_ACI | exact ACI_FILE | exact ACI_BUF
            | exact AX8' | exact AOKs | exact L4_5 | exact MU9 | exact WM9 | exact MI9 | exact FRM9
            | (intros iv [])
            | (constructor; [left; cbn [fst snd]; lia| constructor])
            | (rewrite !(aframe_cells_size _ _ _ _ _ _ _ _ FSV); reflexivity) ]. }
  pose proof AX9 as (MO9 & _ & _ & _ & PR59 & _ & _ & _ & _ & MF9 & DI9 & _). cbn [app] in MO9.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbv beta iota zeta.
  apply A_hsiteA.implMDA_retD'.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbv beta iota zeta.
  apply A_hsiteA.implMDA_retD'.
  eapply (exit27A F RNG RNG4 d d8 s4' m m9 c8 T (AFrameWA.ascr_set176 X1 (1 + Z.b2z kf)) (wz (h_n e)) sn st h2 fsv
            DSL_SKIP 1 FR4 fc4);
    [ exact AOK | exact ESP | exact FSV | exact FPLE4 | exact FP4
    | exact (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG4 d8 s4' m9 c8)
               (ex_intro _ LA5 (ex_intro _ LBL5 (ex_intro _ errv5 MO9))))
    | exact FRM9 | reflexivity
    | exact AK | eapply (ASpPres.presFA_trans AI F); [exact PR05| exact PR59] | exact DI9
    | replace 1 with (1 + 0) by reflexivity; eapply mfA_trans; [exact MF14| exact MF9| lia| lia]
    | lia | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia
    | unfold DSL_SKIP; lia | exact FRM4 ]. }
(* ======== the live cap holds: the caps' walk, the scratch stores, the malloc call ======== *)
apply A_zallocA.implMDA_prefix.
eapply (A27_zalA.a27o_s5 FR4 fc4 (ac_s1 F) (V_A F) _ RNG4 m8 (u8_val c4 P4) (u8_val c4a P4) (h_n e) mode);
  [ exact B0R | exact B1R | lia | lia
  | intros M1 NB; exfalso; pose proof (EN1 M1); lia | intros NLE y10x y11x ].
rewrite EOFF, ENEW.
eapply (A27_zalA.a27o_cap1 FR4 fc4 (ac_s1 F) (V_A F) _ RNG4 m8 newn (mv_live c8) (wz (ax_176 X1)));
  [ lia | lia | lia | rewrite ELIVE8; lia | lia | lia | right; clear - VLO LO1; unfold VSIZE in VLO; lia
  | exact MI8o | exact CVL8 | exact C176_8 | exact RVL8
  | exact (RFR 176 ltac:(lia) ltac:(lia) RNG4 FP4)
  | intros GT9; exfalso; lia | intros LE9 m9 MU9 WM9 MI9 C176n y10y y11y ].
pose proof (AFrameWA.aframe_set176A F T X1 (wz (h_n e)) sn st h2 fsv m8 m9 (1 + Z.b2z kf) FRM8' MU9 WM9 C176n) as FRM9.
set (X2 := AFrameWA.ascr_set176 X1 (1 + Z.b2z kf)) in *.
assert (AX9 : AX8 F RNG4 m5 d4 d4 LA5 LBL5 (pws c4) (ac_s1 F)
                (aframe_cells (ac_fr F) T X2 (wz (h_n e)) sn st h2 fsv) 0 d8 s4' m9 c8 [] errv5).
{ eapply (ax8A_wrW LIB hp AI glob_shzA) with (W := [(ac_s1 F + 176, ac_s1 F + 184)]) (S := []);
    first [ exact LR_FRAMEc | exact LR_VM | exact LR_ARENA | exact GS_ACI | exact ACI_FILE | exact ACI_BUF
          | exact AX8' | exact AOKs | exact L4_5 | exact MU9 | exact WM9 | exact MI9 | exact FRM9
          | (intros iv [])
          | (constructor; [left; cbn [fst snd]; lia| constructor])
          | (rewrite !(aframe_cells_size _ _ _ _ _ _ _ _ FSV); reflexivity) ]. }
(* a27o_cap2 (r2): five scratch words 136 .. 168 (l16's high byte << 8, its low byte, off, newn, the mask) *)
pose proof (aframe_lo27 F T X2 (wz (h_n e)) sn st h2 fsv m9 FRM9) as FLO9.
assert (C136_9 : rw_cells psegs m9 (ac_s1 F + 136)
                   [C8 (wz (ax_136 X2)); C8 (wz (ax_144 X2)); C8 (wz (ax_152 X2)); C8 (wz (ax_160 X2));
                    C8 (wz (ax_168 X2))])
  by exact (A_tr_closeA.rw_cells_takeA _ _ _ 5 (A_tr_closeA.rw_cells_skipA _ _ _ 17 FLO9)).
eapply (A27_zalA.a27o_cap2 FR4 fc4 (ac_s1 F) (V_A F) _ RNG4 m9 _ _ _ _ _);
  [ lia | lia | exact MI9 | exact C136_9
  | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK4| unfold ARM_STACK_A in *; lia| lia] | ].
intros m10 MU10 WM10 MI10 C136n.
set (c0v := u8_val c6 P6) in *. set (c1v := u8_val c6a P6) in *. set (mask := 1 + u8_val c7 P7 mod 255) in *.
set (X3 := AFrameWA.ascr_set168 (AFrameWA.ascr_set160 (AFrameWA.ascr_set152 (AFrameWA.ascr_set144
             (AFrameWA.ascr_set136 X2 (c1v * 256)) c0v) off) newn) mask).
assert (FRM10 : aframeA F T X3 (wz (h_n e)) sn st h2 fsv m10).
{ apply (AFrameWA.aframe_setsA F T X2 X3 (wz (h_n e)) sn st h2 fsv
           [(ac_s1 F + 136, ac_s1 F + 176)] m9 m10
           [(17%nat, c1v * 256); (18%nat, c0v); (19%nat, off); (20%nat, newn); (21%nat, mask)] FSV FRM9 MU10 WM10).
  - cbn [map fst]. repeat (apply List.NoDup_cons; [cbn [In]; lia|]). apply List.NoDup_nil.
  - apply List.Forall_cons;
      [cbv beta; split; [cbn [fst]; lia| cbn [fst snd]; eapply rwc_eq27;
         [exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 0 C136n))| cbn; lia]]|].
    apply List.Forall_cons;
      [cbv beta; split; [cbn [fst]; lia| cbn [fst snd]; eapply rwc_eq27;
         [exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 1 C136n))| cbn; lia]]|].
    apply List.Forall_cons;
      [cbv beta; split; [cbn [fst]; lia| cbn [fst snd]; eapply rwc_eq27;
         [exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 2 C136n))| cbn; lia]]|].
    apply List.Forall_cons;
      [cbv beta; split; [cbn [fst]; lia| cbn [fst snd]; eapply rwc_eq27;
         [exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 3 C136n))| cbn; lia]]|].
    apply List.Forall_cons;
      [cbv beta; split; [cbn [fst]; lia| cbn [fst snd]; eapply rwc_eq27;
         [exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 4 C136n))| cbn; lia]]|].
    apply List.Forall_nil.
  - intros i Hi NI. cbn [map fst In] in NI. cbn [disjoint_from]. clear - Hi NI. repeat split; try exact I; lia.
  - cbn [disjoint_from]. repeat split; try exact I; lia.
  - reflexivity. }
assert (AX10 : AX8 F RNG4 m5 d4 d4 LA5 LBL5 (pws c4) (ac_s1 F)
                 (aframe_cells (ac_fr F) T X3 (wz (h_n e)) sn st h2 fsv) 0 d8 s4' m10 c8 [] errv5).
{ eapply (ax8A_wrW LIB hp AI glob_shzA)
    with (W := [(ac_s1 F + 136, ac_s1 F + 176)]) (S := []);
    first [ exact LR_FRAMEc | exact LR_VM | exact LR_ARENA | exact GS_ACI | exact ACI_FILE | exact ACI_BUF
          | exact AX9 | exact AOKs | exact L4_5 | exact MU10 | exact WM10 | exact MI10 | exact FRM10
          | (intros iv [])
          | (repeat (apply List.Forall_cons; [left; cbn [fst snd]; lia|]); apply List.Forall_nil)
          | (rewrite !(aframe_cells_size _ _ _ _ _ _ _ _ FSV); reflexivity) ]. }
(* ---- A_zinlA's raw entry at the malloc call ---- *)
pose proof AX10 as (MO10 & _ & _ & _ & PR5_10 & _ & _ & _ & _ & MF10 & DI10 & _). cbn [app] in MO10.
pose proof MO10 as (V10 & REL10 & WF10 & CH10 & SCR10 & HP10 & LR10 & AEF10 & SO10 & PAY10 & CFG10 & IB110 & IB210
                    & IB310 & ERR10 & SPC10 & MI10' & STK10 & AUX10 & RT10 & SZS10 & SW10 & SZV10 & GLOB10 & VH10
                    & PEN10).
destruct (stk_split psegs m10 (ac_lo F) (ac_s1 F) (ac_sp F) STK10 ltac:(unfold ARM_STACK_A in *; lia)) as [STL10 _].
assert (SZL10 : stk_shz0 psegs m10 (ac_s1 F) OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.ZINL_STACK_A).
{ unfold stk_shz0 in *. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.ZINL_STACK_A,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK.
  eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m10 (ac_sp F - ARM_STACK_A) ARM_STACK_A);
    [| | | | | exact SZS10]; unfold ARM_STACK_A in *; lia. }
assert (PRE10 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_preA AI (ac_L F) RNG4 (ac_s1 F) (V_A F) newn
                  (ac_lo F) c8 d8 s4' (LBa F LA5 LBL5) m10).
{ eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_pre_of_minvA;
    [ exact AOKs | exact FP4 | exact MO10 | exact STL10
    | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.ZINL_STACK_A,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK, ARM_STACK_A in *; lia
    | lia | clear - A32 ESPn; Z.div_mod_to_equations; lia | exact SZL10 | lia ]. }
(* target_run's record at the malloc call: the frame's top cells read the same, above it the memory is kept *)
pose proof (aframe_hi27 F T X hv sn st h2 fsv m AF) as FHI0.
pose proof (aframe_hi27 F T X3 (wz (h_n e)) sn st h2 fsv m10 FRM10) as FHI10.
assert (FHIsz : Z.of_nat (cells_size (afhi_cells sn st h2 fsv)) = 128)
  by (cbn [afhi_cells cells_size csize]; rewrite FSV; reflexivity).
assert (PR0_10 : presFA AI F (winVA F) m m10) by (eapply (ASpPres.presFA_trans AI F); [exact PR05| exact PR5_10]).
pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
  as (_ & _ & TOP47 & _).
assert (TR10 : trrec_okA (ac_L F) m10 (ac_s1 F) (bv_unsigned s0)).
{ apply (ASpKitS.trrec_keep_mrdA (ac_L F) m m10 (ac_s1 F) (bv_unsigned s0) TR). intros a Ha.
  destruct (Z_lt_le_dec a (ac_sp F)) as [LT|GE].
  - eapply (ATopKitA.rw_cells_same_mrdA m m10 (ac_s1 F + 576) _ FHI0 FHI10). rewrite FHIsz. lia.
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mrd.
    assert (AR : 0 <= a < 2^64 /\ (ac_sp F <= a < 2^47 /\ ~ winVA F a)).
    { clear - Ha GE TOP47 LO1 VLO S1R ESPn. unfold winVA, V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    rewrite (proj1 (PR0_10 a (proj1 AR) (or_introl (proj2 AR)))).
    reflexivity. }
(* the four frame words the link loads *)
pose proof (aframe_lo27 F T X3 (wz (h_n e)) sn st h2 fsv m10 FRM10) as FLO10.
(* r2: the address of V.arena at 496 (aflo word 62), the shadow base at 456 (57), l16's bytes at 136, newn at 160 *)
assert (C496_10 : rw_cells psegs m10 (ac_s1 F + 496) [C8 (wz (V_A F + 176))])
  by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 62 FLO10)).
assert (C456_10 : rw_cells psegs m10 (ac_s1 F + 456) [C8 (wz SHB)])
  by exact (AFrameWA.aframe_wordA F T X3 (wz (h_n e)) sn st h2 fsv m10 57%nat ltac:(lia) FRM10).
assert (C136_10 : rw_cells psegs m10 (ac_s1 F + 136) [C8 (wz (c1v * 256)); C8 (wz c0v)])
  by exact (A_tr_closeA.rw_cells_takeA _ _ _ 2 (A_tr_closeA.rw_cells_skipA _ _ _ 17 FLO10)).
assert (C160_10 : rw_cells psegs m10 (ac_s1 F + 160) [C8 (wz newn)])
  by exact (AFrameWA.aframe_wordA F T X3 (wz (h_n e)) sn st h2 fsv m10 20%nat ltac:(lia) FRM10).
exact (mut27_grantA F RNG d s T X sn st h2 fsv s0 m AOK ESP c FSV AK PLP BOK BLE BSK NB0 ARS S0B LA IB1 IB2 IB3 A32 ALO ALS AAB AB47 FR32 TOP VAB ATR RM1 RM2 RM3 ESPn LO1 S47 ATL S10 VLO S1R S32 VFR L4 PGL0 ECH NB0c EFV EFL PL1 KFV PLP1 PL1' PG1 UV2 FBR PLP2 EK slot e d4 s4' RNG4 FPLE4 u1 u2 u3 u4 u5 u6 FR4 fc4 m5 c4 pv FRM4 DI4' EH4 EPW4 EAR4 EDA4 PVP SLT NTH HK PWSL HNR FP4 PR05 MF14 E424x LA5 LBL5 errv5 CH5 INE bs EBS o HPO OK ZOB HNB EN0 PC4 PLP4 ECH7 PL5 EU16a EC6 UV4 PLP6 PL6 EU16b EC7 UV6 PLP7 PL7 UB7 BR1 BR7 B0R B1R C0R C1R MR3 HN0 OFR NNR EOFF ENEW LENF NG N65 IB18 IB28 IB38 ELIVE8 RL8 VB8 L4_5 LEc NLE LE9 y11y m10 AX10 IB110 IB210 IB310 PRE10 FHIsz TOP47 TR10 C496_10 C456_10 C136_10 C160_10).
  Qed.

  Theorem mutate27_A :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtAS.arm_stmtAxTS RESV zstepD zkill_def zkill_inf zser_def zser_inf
      LIB hp AI glob_shzA exit_kitA 27%N.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtAS.arm_stmtAxTS.
    intros F RNG d s T X hv sn st h2 fsv ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 FR fc m
           AOK ESP FP [c MC] FSV AF AK DI [ROOM PLP] BOK BLE BSK NB0 ARS -> -> -> FRM XK SMF2 TR S0B.
    (* ==== the split: the walk to the clamp entry, then       's close ==== *)
    unfold arm_actA.
    eapply (A_tr_closeA.implMDA_bindDA RNG _ _ d s
              (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG 27%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0)).
    2: { intros a d' s' RNG' ms' HQ.
         eapply (A_tr_closeA.arm_clampQ_closeA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF);
           [ exact AOK | exact ESP | reflexivity | exact BOK | exact BLE | exact BSK | exact HQ ]. }
    (* ---- open the invariant ---- *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM & VAB
                       & SMF0 & SMF32 & ATR).
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RM1 & RM2 & RM3).
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    (*           (r2): where V, target_run's frame and the fake frame lie, EARLY (a27o_c3 stores the mode in the frame
       word 248, so its walk asks V and the program apart from the frame): A38_kitA.layout38A *)
    destruct (A38_kitA.layout38A F AOK ESP) as ((LO1 & S47 & ATL & S10) & FBL & VLO). unfold ARM_STACK_A in LO1.
    assert (S1R : 0 <= ac_s1 F /\ ac_s1 F + 704 <= 2 ^ 47 /\ ac_lo F + (131072 - 704) <= ac_s1 F) by (clear - LO1 S47 S10; lia).
    assert (S32 : 2 ^ 32 <= ac_s1 F) by (clear - LO1 ATL AL; lia).
    assert (VFR : V_A F + VSIZE <= ac_s1 F \/ ac_s1 F + 704 <= V_A F) by (left; clear - VLO LO1; lia).
    assert (DV16 : forall A0 n0, A0 + n0 <= V_A F + 16 \/ V_A F + 24 <= A0 -> disjoint_from [(V_A F + 16, V_A F + 24)] A0 n0)
      by (intros A0 n0 H; cbn [disjoint_from]; split; [exact H| exact I]).
    assert (RFR : forall o, 0 <= o -> o + 8 <= 672 -> forall RNGx, fpA F RNGx ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNGx (ac_s1 F + o) 8).
    { intros o O1 O2 RNGx (FSTKx & _).
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTKx| unfold ARM_STACK_A in *; lia| lia]. }
    assert (L4 : (4 <= length LA)%nat).
    { destruct SCR as (_ & _ & _ & _ & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & _).
      rewrite ELA, length_app. cbn [length]. lia. }
    (* the program (in the input buffer, a heap block below ATOP) and its shadow lie below the stack floor *)
    assert (PGL0 : mv_prog c + mv_prog_len c <= ac_lo F).
    { pose proof REL as (EPAY & EPLN & _).
      destruct (blkA_range AI _ _ _ F LA LBL m (ac_buf F) HP ltac:(apply in_or_app; left; exact INB)) as (_ & _ & BTb).
      rewrite EPAY, EPLN. clear - IB3 BTb ATL. lia. }
    (* the step at op 27 is DslZlibD's concrete op_mutateD (at the target's own kills), not zstepD 27 *)
    unfold zlib_targetDA, zlib_targetD. cbn [dtD_step]. unfold z_stepD. rewrite N.eqb_refl. unfold op_mutateD.
    (* ---- the phase invariant at the entry memory, no new block ---- *)
    assert (FSZw : forall X' w w2, Z.of_nat (cells_size (aframe_cells (ac_fr F) T X' w sn st w2 fsv)) = 704)
      by (intros X' w w2; rewrite (aframe_cells_size _ _ _ _ _ _ _ _ FSV); reflexivity).
    assert (AX0 : AX8 F RNG m d d LA LBL (pws c) (ac_s1 F) (aframe_cells (ac_fr F) T X hv sn st h2 fsv) 0 d s m c [] errv).
    { split; [exact MO0|]. split; [exact AF|]. split; [rewrite FSZw; lia|].
      split; [unfold ARM_STACK_A in *; lia|].
      split; [intros a Ha HC; split; [reflexivity| auto]|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [constructor; try reflexivity; try lia; exists []; reflexivity|].
      split; [exact DI|]. split; [reflexivity|]. split; [exact LR|].
      exact (arena_chain_blocks_ofA _ _ _ _ CH). }
    assert (RDP : A_inlrdS.rd_piecesA F [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584)])
      by (unfold A_inlrdS.rd_piecesA; constructor; [left; cbn [fst snd]; lia|];
          constructor; [right; cbn [fst snd]; lia| constructor]).
    assert (RDP1 : A_inlrdS.rd_piecesA F [(V_A F + 16, V_A F + 24)])
      by (unfold A_inlrdS.rd_piecesA; constructor; [left; cbn [fst snd]; lia| constructor]).
    (* ==== the model: kf <- dsl_flag ; mode <- dsl_choice 3 ==== *)
    apply (A_hsiteA.implMDA_run_bind RNG DslPrimD.dsl_flag ArmKit25A.flagD); [intros st0; apply ArmKit25A.dsl_flag_run|].
    set (P := to_bytes (d_prog d)) in *.
    set (kf := fst (ArmKit25A.flagD d)) in *.
    set (d1 := snd (ArmKit25A.flagD d)) in *.
    apply (A_hsiteA.implMDA_run_bind RNG (DslPrimD.dsl_choice 3) (A_hsiteA.choiceDA 3));
      [intros st0; apply A_hsiteA.dsl_choice_runA|].
    assert (ECH : A_hsiteA.choiceDA 3 d1 = ((Z.to_N (fst (A_hsiteS.u8DA d1)) mod 3)%N, snd (A_hsiteS.u8DA d1)))
      by (unfold A_hsiteA.choiceDA; destruct (A_hsiteS.u8DA d1); reflexivity).
    rewrite ECH. cbn [fst snd].
    set (d2 := snd (A_hsiteS.u8DA d1)) in *.
    (* the reservoir is empty at the entry (the contract's d_nbits d = 0) *)
    assert (NB0c : mv_nbits c = 0).
    { pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                         & _ & _ & _ & _ & _ & _ & EB & ENB). rewrite ENB. exact NB0. }
    pose proof (ASegKitA.flag_vmc_nb0S c P NB0c) as EFV.
    pose proof (ASegKitA.flag_val_nb0S c P NB0c) as EFL.
    (* ==== the machine: a27o_f (the inlined flag) ==== *)
    pose proof (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG d s m c LA LBL errv AOKs FP MO0 PLP)
      as (V1 & PB1 & MI1 & PRE1 & PL1 & SZP1 & RV1 & RP1 & FV1 & FPg1 & FPS1 & _).
    fold P in PB1, PRE1.
    apply A_zallocA.implMDA_prefix.
    unfold arm_regsA. change (A_ARM_ENTRY 27%N) with A27_pcA.A27_ENTRY.
    eapply (A27_segA.a27o_f FR fc (ac_s1 F) (V_A F) _ RNG m c P);
      [ exact V1| exact PB1| exact MI1| exact PRE1| exact PL1| exact SZP1| exact RV1| exact RP1| exact FV1| exact FPg1
      | exact FPS1|].
    intros ma y13 y14 Va PBa MIa SZPa MUa WMa.
    set (c1 := set_bits (set_pc c (u8_pc c)) (Z.shiftr (u8_val c P) 1) 7) in *.
    assert (Va' : VAT psegs ma (V_A F) (flag_vmc c P)) by (rewrite EFV; exact Va).
    destruct (H_FLAGC
                (winVA F) F RNG m d d LA LBL (pws c) (ac_s1 F) _ 0 d s m ma c [] errv
                [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584)] (fun a H => H) AX0 AOKs ltac:(lia) Va' MIa MUa WMa RDP)
      as (KFV & AX1 & KS1).
    fold P in KFV, AX1. fold d1 in AX1. rewrite EFV in AX1. fold c1 in AX1. rewrite EFL in KFV.
    (* ==== a27o_c3 (the inlined choice(3)); r2: the mode into the frame word 248 ==== *)
    pose proof AX1 as (MO1 & FRM1 & _ & _ & _ & _ & _ & _ & _ & MF1 & DI1 & _). cbn [app] in MO1.
    assert (PLP1 : 0 < zlength (d_prog d1)) by (rewrite (mfa_prog _ _ _ MF1); exact PLP).
    pose proof (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG d1 s ma c1 LA LBL errv AOKs FP MO1 PLP1)
      as (V1' & PB1' & MI1' & PRE1' & PL1' & SZP1' & RV1' & RP1' & FV1' & FPg1' & FPS1' & _).
    set (P1 := to_bytes (d_prog d1)) in *.
    assert (PG1 : mv_prog c1 + mv_prog_len c1 <= ac_s1 F
                  /\ Z.shiftr (mv_prog c1) 3 + SHB + Z.of_nat (nshz (mv_prog c1) (mv_prog_len c1)) <= ac_s1 F).
    { change (mv_prog c1) with (mv_prog c) in *. change (mv_prog_len c1) with (mv_prog_len c) in *.
      clear - PGL0 RP1' PL1' LO1 ATL AL. unfold amem_rng, SHB, HIGHMEM_LO in *.
      split; [lia|]. rewrite nshz_val by lia. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (C248a : rw_cells psegs ma (ac_s1 F + 248) [C8 (wz (ax_248 X))])
      by exact (AFrameWA.aframe_wordA F T X hv sn st h2 fsv ma 31%nat ltac:(lia) FRM1).
    eapply (A27_segA.a27o_c3 FR fc (ac_s1 F) (V_A F) _ RNG ma c1 P1 (wz (ax_248 X)));
      [ exact V1'| exact PB1'| exact MI1'| exact PRE1'| exact PL1'| exact SZP1'| exact RV1'| exact RP1'| exact FV1'
      | exact FPg1'| exact FPS1'| exact S10 | exact S47 | right; clear - VLO LO1; unfold VSIZE in VLO; lia
      | left; exact (proj1 PG1) | left; exact (proj2 PG1)
      | exact C248a | exact (RFR 248 ltac:(lia) ltac:(lia) RNG FP) |].
    intros mb y10 y12 y13' Vb PBb MIb SZPb MUb WMb C248b.
    (* the step's memory change, split at the memory in between: V's pc word (the u8 close), then the frame word 248 *)
    destruct (A27_zsiteA.mix_split27 [(V_A F + 16, V_A F + 24)] ma mb (ac_s1 F + 248) (ac_s1 F + 256) MUb WMb MI1' MIb)
      as (MUb1 & WMb1 & MIb1 & MUb2 & WMb2 & EQb).
    set (mbI := A27_zsiteA.mix27 (ac_s1 F + 248) (ac_s1 F + 256) ma mb) in *.
    assert (VbI : VAT psegs mbI (V_A F) (set_pc c1 (u8_pc c1))).
    { unfold VAT in *. eapply A_armexitA.rw_cells_agreeA; [exact Vb|]. intros a Ha. rewrite vcells_size in Ha.
      apply EQb; clear - Ha VLO LO1 S47 FBL; unfold VSIZE, V_A, A_V_OFF in *; lia. }
    destruct (H_U8C
                (winVA F) F RNG m d d LA LBL (pws c) (ac_s1 F) _ 0 d1 s ma mbI c1 [] errv
                [(V_A F + 16, V_A F + 24)] (fun a H => H) AX1 AOKs ltac:(lia) VbI MIb1 MUb1 WMb1 RDP1) as (UV2 & AX2 & KS2).
    fold P1 in UV2. fold d2 in AX2.
    set (c2 := set_pc c1 (u8_pc c1)) in *.
    pose proof AX2 as (MO2 & FRM2 & _ & _ & _ & _ & _ & _ & _ & MF2 & DI2 & _). cbn [app] in MO2.
    pose proof (AFrameWA.aframe_set248A F T X hv sn st h2 fsv mbI mb (u8_val c1 P1 mod 3) FRM2 MUb2 WMb2 C248b) as FRMb.
    set (XM := AFrameWA.ascr_set248 X (u8_val c1 P1 mod 3)) in *.
    assert (AX2b : AX8 F RNG m d d LA LBL (pws c) (ac_s1 F) (aframe_cells (ac_fr F) T XM hv sn st h2 fsv) 0 d2 s mb c2 []
                     errv).
    { eapply (ax8A_wrW LIB hp AI glob_shzA) with (W := [(ac_s1 F + 248, ac_s1 F + 256)]) (S := []);
        first [ exact LR_FRAMEc | exact LR_VM | exact LR_ARENA | exact GS_ACI | exact ACI_FILE | exact ACI_BUF
              | exact AX2 | exact AOKs | exact L4 | exact MUb2 | exact WMb2 | exact MIb | exact FRMb
              | (intros iv [])
              | (constructor; [left; cbn [fst snd]; lia| constructor])
              | (rewrite !(aframe_cells_size _ _ _ _ _ _ _ _ FSV); reflexivity) ]. }
    (* ==== a27o_st: the op index into the frame word 424 (r2; 11-15 496) ==== *)
    assert (C424 : rw_cells psegs mb (ac_s1 F + 424) [C8 (wz (ax_424 XM))])
      by exact (AFrameWA.aframe_wordA F T XM hv sn st h2 fsv mb 53%nat ltac:(lia) FRMb).
    eapply (A27_segA.a27o_st FR fc (ac_s1 F) _ RNG mb (wz (ax_424 XM)));   (* r2: a27o_st does not mention V *)
      [ lia | lia | exact MIb | exact C424 | exact (RFR 424 ltac:(lia) ltac:(lia) RNG FP) | ].
    intros mc MUc WMc MIc C424c.
    pose proof (AFrameWA.aframe_set424A F T XM hv sn st h2 fsv mb mc (Z.of_N 27) FRMb MUc WMc C424c) as FRMc.
    set (X1 := AFrameWA.ascr_set424 XM (Z.of_N 27)) in *.
    assert (AX3 : AX8 F RNG m d d LA LBL (pws c) (ac_s1 F) (aframe_cells (ac_fr F) T X1 hv sn st h2 fsv) 0 d2 s mc c2 []
                    errv).
    { eapply (ax8A_wrW LIB hp AI glob_shzA) with (W := [(ac_s1 F + 424, ac_s1 F + 432)]) (S := []);
        first [ exact LR_FRAMEc | exact LR_VM | exact LR_ARENA | exact GS_ACI | exact ACI_FILE | exact ACI_BUF
              | exact AX2b | exact AOKs | exact L4 | exact MUc | exact WMc | exact MIc | exact FRMc
              | (intros iv [])
              | (constructor; [left; cbn [fst snd]; lia| constructor])
              | (rewrite !(aframe_cells_size _ _ _ _ _ _ _ _ FSV); reflexivity) ]. }
    (* ==== a27o_s2: the kind, the out slot := 0, dsl_hget's call ==== *)
    pose proof (u8_val_range c P) as FBR.
    eapply (A27_segA.a27o_s2 FR fc (ac_s1 F) (V_A F) _ RNG mc (u8_val c P) hv);
      [ lia | lia | exact FBR | exact MIc | exact (aframe_out27 F T X1 hv sn st h2 fsv mc FRMc)
      | exact (RFR 568 ltac:(lia) ltac:(lia) RNG FP) | ].
    intros md MUd WMd MId C568d.
    pose proof (aframe_out_set27 F T X1 hv (wz 0) sn st h2 fsv mc md FRMc MUd WMd C568d) as FRMd.
    assert (AX4 : AX8 F RNG m d d LA LBL (pws c) (ac_s1 F) (aframe_cells (ac_fr F) T X1 (wz 0) sn st h2 fsv) 0 d2 s md c2
                    [] errv).
    { eapply (ax8A_wrW LIB hp AI glob_shzA) with (W := [(ac_s1 F + 568, ac_s1 F + 576)]) (S := []);
        first [ exact LR_FRAMEc | exact LR_VM | exact LR_ARENA | exact GS_ACI | exact ACI_FILE | exact ACI_BUF
              | exact AX3 | exact AOKs | exact L4 | exact MUd | exact WMd | exact MId | exact FRMd
              | (intros iv [])
              | (constructor; [left; cbn [fst snd]; lia| constructor])
              | (rewrite !(aframe_cells_size _ _ _ _ _ _ _ _ FSV); reflexivity) ]. }
    (* ==== g <- dsl_hget kind (HGET) ==== *)
    pose proof AX4 as (MO4 & _ & _ & _ & PR4 & _ & _ & _ & _ & MF4 & DI4 & _). cbn [app] in MO4.
    assert (PLP2 : 0 < zlength (d_prog d2)) by (rewrite (mfa_prog _ _ _ MF4); exact PLP).
    assert (EK : (if kf then K_ZBUF else K_RAW) = 1 + Z.b2z kf) by (destruct kf; reflexivity).
    rewrite EK.
    replace (Z.land (u8_val c P) 1 + 1) with (1 + Z.b2z kf) by (rewrite KFV; lia).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (HGET F RNG d2 s md c2 LA LBL errv (1 + Z.b2z kf) (ac_s1 F) (aflo_cells (ac_fr F) T X1)
                (afhi_cells sn st h2 fsv) (wz 0));
        [ exact AOKs | exact FP | exact MO4 | exact DI4 | exact PLP2 | destruct kf; cbn; lia | exact FRMd
        | pose proof (FSZw X1 (wz 0) h2) as E; unfold aframe_cells in E; rewrite E; lia
        | (* OWED BY THE CONTRACT SET: the out slot lies below the frame's last 32 bytes *)
          rewrite aflo_cells_size; change (Z.of_nat 568) with 568; clear - ESPn; lia
        | clear - A32 ESPn; Z.div_mod_to_equations; lia
        | unfold ARM_STACK_A, A_hgetS.HG_STACK_A in *; lia
        | rewrite aflo_cells_size; reflexivity
        | unfold A27_pcA.A27_RET_HGET; rewrite unsigned_lit by (cbn; lia); reflexivity
        | exact FRM ]. }
    cbv beta. intros [g d4] s4' RNG4 ms4 (FPLE4 & PO4).
    cbv beta iota delta [A_hgetS.hgA_postA] in PO4.
    destruct PO4 as (u0 & u1 & u2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR4 & fc4 & m5 & c4 & pv & hv'
                     & -> & FRM4 & MC5 & FRC5 & PR45 & DI4' & MF34 & EH4 & EPW4 & EAR4 & EDA4 & GR).
    cbn [fst snd].
    assert (FP4 : fpA F RNG4) by (fpAk FPLE4; exact FP).
    assert (PR05 : presFA AI F (winVA F) m m5) by (eapply (ASpPres.presFA_trans AI F); [exact PR4| exact PR45]).
    assert (MF14 : mfA 1 d d4).
    { replace 1 with (0 + 1) by reflexivity. eapply mfA_trans; [exact MF4| exact MF34| lia| lia]. }
    assert (E424x : ax_424 X1 = Z.of_N 27) by reflexivity.
    assert (FRC5' : aframeA F T X1 hv' sn st h2 fsv m5) by exact FRC5.
    destruct g as [[slot e]|].
    2: { (* ======== a miss: SKIP (p = 0) ======== *)
      destruct GR as (PV0 & HV0). subst pv hv'.
      apply A_zallocA.implMDA_prefix.
      eapply (A27_segA.a27o_s3 FR4 fc4 (ac_s1 F) _ RNG4 m5 0 0);
        [ lia | lia | lia | lia | exact (aframe_out27 F T X1 (wz 0) sn st h2 fsv m5 FRC5')
        | exact (RFR 568 ltac:(lia) ltac:(lia) RNG4 FP4)
        | intros _ y24 | intros X0 _; exfalso; apply X0; reflexivity ].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbv beta iota zeta.
      apply A_hsiteA.implMDA_retD'.
      eapply (exit27A F RNG RNG4 d d4 s4' m m5 c4 T X1 (wz 0) sn st h2 fsv DSL_SKIP 1 FR4 fc4);
        [ exact AOK | exact ESP | exact FSV | exact FPLE4 | exact FP4 | exact MC5 | exact FRC5' | exact E424x
        | exact AK | exact PR05 | exact DI4' | exact MF14 | lia | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia
        | unfold DSL_SKIP; lia | exact FRM4 ]. }
    (* ======== a hit: the slot's payload is the kind's byte object ======== *)
    destruct GR as (PVP & SLT & NTH & HK & PWSL & HNR & HV). subst hv'.
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG4 d4 s4' m5 c4) MC5) as (LA5 & LBL5 & errv5 & MO5).
    pose proof MO5 as (V5 & REL5 & WF5 & CH5 & SCR5 & HP5 & LR5 & _).
    assert (EKND : forall e0 : handle zobj, h_kind e0 = 1 + Z.b2z kf ->
              (kf = false /\ h_kind e0 = K_RAW) \/ (kf = true /\ h_kind e0 = K_ZBUF))
      by (intros e0 He; destruct kf; [right| left]; split; try reflexivity; exact He).
    assert (INE : In e (d_h d4)).
    { rewrite <- NTH. rewrite nthN_nth. apply nth_In. pose proof (vw_h_len _ WF5) as HL16. unfold NHANDLES in HL16. lia. }
    destruct (LR_KINDS _ _ _ _ _ e LR5 INE) as (_ & _ & _ & _ & KRAW & KZB).
    assert (EBS : exists bs, h_p e = Some (ZO_raw bs) /\ kf = false \/ h_p e = Some (ZO_zbuf bs) /\ kf = true).
    { destruct (EKND e HK) as [(-> & H1)|(-> & H1)].
      - destruct (proj1 KRAW H1) as (bs & Hb). exists bs. left. split; [exact Hb| reflexivity].
      - destruct (proj1 KZB H1) as (bs & Hb). exists bs. right. split; [exact Hb| reflexivity]. }
    destruct EBS as (bs & EBS).
    assert (EO : exists o, h_p e = Some o /\ (o = ZO_raw bs \/ o = ZO_zbuf bs) /\ zobj_bytes o = bs).
    { destruct EBS as [(Hb & _)|(Hb & _)]; eexists; (split; [exact Hb|]); split; try reflexivity; [left| right]; reflexivity. }
    destruct EO as (o & HPO & OK & ZOB).
    destruct (LR_BYTES _ _ _ _ _ slot o bs LR5 SLT ltac:(rewrite NTH; exact HPO) OK) as (HNB & BYT & ARB).
    rewrite NTH in HNB. rewrite PWSL in BYT, ARB.
    rewrite HPO. cbv beta iota. rewrite ZOB.
    destruct (h_n e =? 0) eqn:EN0.
    { (* ======== an empty payload: SKIP (n = 0) ======== *)
      apply Z.eqb_eq in EN0.
      apply A_zallocA.implMDA_prefix.
      eapply (A27_segA.a27o_s3 FR4 fc4 (ac_s1 F) _ RNG4 m5 pv (h_n e));
        [ lia | lia | lia | exact HNR | exact (aframe_out27 F T X1 (wz (h_n e)) sn st h2 fsv m5 FRC5')
        | exact (RFR 568 ltac:(lia) ltac:(lia) RNG4 FP4)
        | intros _ y24 | intros _ X0; exfalso; exact (X0 EN0) ].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbv beta iota zeta.
      apply A_hsiteA.implMDA_retD'.
      eapply (exit27A F RNG RNG4 d d4 s4' m m5 c4 T X1 (wz (h_n e)) sn st h2 fsv DSL_SKIP 1 FR4 fc4);
        [ exact AOK | exact ESP | exact FSV | exact FPLE4 | exact FP4 | exact MC5 | exact FRC5' | exact E424x
        | exact AK | exact PR05 | exact DI4' | exact MF14 | lia | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia
        | unfold DSL_SKIP; lia | exact FRM4 ]. }
    apply Z.eqb_neq in EN0.
    (* (         , r2: the layout facts FBL / VLO / S32 / VFR / DV16 are established at the entry, by layout38A) *)
    (* ---- the phase invariant again, based at dsl_hget's exit memory ---- *)
    pose proof (vw_cur _ WF5) as (_ & PC4 & _).
    assert (AX5 : AX8 F RNG4 m5 d4 d4 LA5 LBL5 (pws c4) (ac_s1 F)
                    (aframe_cells (ac_fr F) T X1 (wz (h_n e)) sn st h2 fsv) 0 d4 s4' m5 c4 [] errv5).
    { split; [exact MO5|]. split; [exact FRC5'|]. split; [rewrite FSZw; lia|].
      split; [unfold ARM_STACK_A in *; lia|].
      split; [intros a Ha HC; split; [reflexivity| auto]|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [constructor; try reflexivity; try lia; exists []; reflexivity|].
      split; [exact DI4'|]. split; [reflexivity|]. split; [exact LR5|].
      exact (arena_chain_blocks_ofA _ _ _ _ CH5). }
    assert (PLP4 : 0 < zlength (d_prog d4)) by (rewrite (mfa_prog _ _ _ MF14); exact PLP).
    (* ==== o16 <- dsl_u16 ; l16 <- dsl_u16 ; mk <- dsl_choice 255 (the model) ==== *)
    apply (A_hsiteA.implMDA_run_bind RNG4 DslPrimD.dsl_u16 ArmKitM1A.u16DA); [intros st0; apply ArmKitM1A.dsl_u16_runA|].
    set (d6 := snd (ArmKitM1A.u16DA d4)) in *.
    apply (A_hsiteA.implMDA_run_bind RNG4 DslPrimD.dsl_u16 ArmKitM1A.u16DA); [intros st0; apply ArmKitM1A.dsl_u16_runA|].
    set (d7 := snd (ArmKitM1A.u16DA d6)) in *.
    apply (A_hsiteA.implMDA_run_bind RNG4 (DslPrimD.dsl_choice 255) (A_hsiteA.choiceDA 255));
      [intros st0; apply A_hsiteA.dsl_choice_runA|].
    assert (ECH7 : A_hsiteA.choiceDA 255 d7 = ((Z.to_N (fst (A_hsiteS.u8DA d7)) mod 255)%N, snd (A_hsiteS.u8DA d7)))
      by (unfold A_hsiteA.choiceDA; destruct (A_hsiteS.u8DA d7); reflexivity).
    rewrite ECH7. cbn [fst snd].
    set (d8 := snd (A_hsiteS.u8DA d7)) in *.
    (* ==== the machine: back from dsl_hget (a27o_s3) ; the five inlined reads ==== *)
    apply A_zallocA.implMDA_prefix.
    eapply (A27_segA.a27o_s3 FR4 fc4 (ac_s1 F) _ RNG4 m5 pv (h_n e));
      [ lia | lia | lia | exact HNR | exact (aframe_out27 F T X1 (wz (h_n e)) sn st h2 fsv m5 FRC5')
      | exact (RFR 568 ltac:(lia) ltac:(lia) RNG4 FP4)
      | intros [X0|X0]; exfalso; lia | intros _ _ ].
    (* read 1, read 2: o16 *)
    pose proof (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG4 d4 s4' m5 c4 LA5 LBL5 errv5 AOKs FP4 MO5 PLP4)
      as (V5r & PB5 & MI5 & PRE5 & PL5 & SZP5 & RV5 & RP5 & FV5 & FPg5 & FPS5 & _).
    set (P4 := to_bytes (d_prog d4)) in *.
    (* r2: the shadow base is s6 (arm_regsA); the first read also loads the mode from the frame word 248 *)
    assert (C248_5 : rw_cells psegs m5 (ac_s1 F + 248) [C8 (wz (ax_248 X1))])
      by exact (AFrameWA.aframe_wordA F T X1 (wz (h_n e)) sn st h2 fsv m5 31%nat ltac:(lia) FRC5').
    eapply (A27_rdA.a27o_r1 FR4 fc4 (ac_s1 F) (V_A F) _ RNG4 m5 c4 P4 (wz (ax_248 X1)));
      [ exact V5r| exact PB5| exact MI5| exact PRE5| exact PL5| exact SZP5| exact RV5| exact RP5| exact FV5| exact FPg5
      | exact FPS5| exact S10| exact S47| right; clear - VLO LO1; unfold VSIZE in VLO; lia| exact C248_5
      | exact (RFR 248 ltac:(lia) ltac:(lia) RNG4 FP4)|].
    intros m6a y10a y13a V6a PB6a MI6a SZP6a MU6a WM6a.
    set (c4a := set_pc c4 (u8_pc c4)) in *.
    eapply (A27_rdA.a27o_r2 FR4 fc4 (ac_s1 F) (V_A F) _ RNG4 m6a c4a P4);
      [ exact V6a| exact PB6a| exact MI6a| exact (u8_pre_next _ _ _ PRE5)| exact PL5| exact SZP6a| exact RV5| exact RP5
      | exact FV5| exact FPg5| exact FPS5|].
    intros m6 y10b y14b V6 PB6 MI6 SZP6 MU6b WM6b.
    destruct (A27_exA.u16_two_u8A10 c4 P4) as (EU16a & EC6). fold c4a in EU16a, EC6.
    assert (MU56 : munch [(V_A F + 16, V_A F + 24)] m5 m6) by (eapply munch_trans; [exact MU6a| exact MU6b]).
    assert (WM56 : wmono psegs m5 m6) by (eapply wmono_trans; [exact WM6a| exact WM6b]).
    rewrite EC6 in V6.
    destruct (H_U16C
                (winVA F) F RNG4 m5 d4 d4 LA5 LBL5 (pws c4) (ac_s1 F) _ 0 d4 s4' m5 m6 c4 [] errv5
                [(V_A F + 16, V_A F + 24)] (fun a H => H) AX5 AOKs ltac:(lia) V6 MI6 MU56 WM56 RDP1) as (UV4 & AX6 & KS6).
    fold P4 in UV4, AX6. fold d6 in AX6.
    set (c6 := set_pc c4 (u16_pc c4 P4)) in *.
    (* read 3, read 4: l16 *)
    pose proof AX6 as (MO6 & FRM6 & _ & _ & _ & _ & _ & _ & _ & MF6 & DI6 & _). cbn [app] in MO6.
    assert (PLP6 : 0 < zlength (d_prog d6)) by (rewrite (mfa_prog _ _ _ MF6); exact PLP4).
    pose proof (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG4 d6 s4' m6 c6 LA5 LBL5 errv5 AOKs FP4 MO6 PLP6)
      as (V6r & PB6r & MI6r & PRE6 & PL6 & SZP6r & RV6 & RP6 & FV6 & FPg6 & FPS6 & _).
    set (P6 := to_bytes (d_prog d6)) in *.
    eapply (A27_rdA.a27o_r3 FR4 fc4 (ac_s1 F) (V_A F) _ RNG4 m6 c6 P6);
      [ exact V6r| exact PB6r| exact MI6r| exact PRE6| exact PL6| exact SZP6r| exact RV6| exact RP6| exact FV6| exact FPg6
      | exact FPS6|].
    intros m7a y10c y14c y15c V7a PB7a MI7a SZP7a MU7a WM7a.
    set (c6a := set_pc c6 (u8_pc c6)) in *.
    eapply (A27_rdA.a27o_r4 FR4 fc4 (ac_s1 F) (V_A F) _ RNG4 m7a c6a P6);
      [ exact V7a| exact PB7a| exact MI7a| exact (u8_pre_next _ _ _ PRE6)| exact PL6| exact SZP7a| exact RV6| exact RP6
      | exact FV6| exact FPg6| exact FPS6|].
    intros m7 y10d y14d y15d V7 PB7 MI7 SZP7 MU7b WM7b.
    destruct (A27_exA.u16_two_u8A10 c6 P6) as (EU16b & EC7). fold c6a in EU16b, EC7.
    assert (MU67 : munch [(V_A F + 16, V_A F + 24)] m6 m7) by (eapply munch_trans; [exact MU7a| exact MU7b]).
    assert (WM67 : wmono psegs m6 m7) by (eapply wmono_trans; [exact WM7a| exact WM7b]).
    rewrite EC7 in V7.
    destruct (H_U16C
                (winVA F) F RNG4 m5 d4 d4 LA5 LBL5 (pws c4) (ac_s1 F) _ 0 d6 s4' m6 m7 c6 [] errv5
                [(V_A F + 16, V_A F + 24)] (fun a H => H) AX6 AOKs ltac:(lia) V7 MI7 MU67 WM67 RDP1) as (UV6 & AX7 & KS7).
    fold P6 in UV6, AX7. fold d7 in AX7.
    set (c7 := set_pc c6 (u16_pc c6 P6)) in *.
    (* read 5: the mask *)
    pose proof AX7 as (MO7 & FRM7 & _ & _ & _ & _ & _ & _ & _ & MF7 & DI7 & _). cbn [app] in MO7.
    assert (PLP7 : 0 < zlength (d_prog d7)) by (rewrite (mfa_prog _ _ _ MF7); exact PLP4).
    pose proof (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG4 d7 s4' m7 c7 LA5 LBL5 errv5 AOKs FP4 MO7 PLP7)
      as (V7r & PB7r & MI7r & PRE7 & PL7 & SZP7r & RV7 & RP7 & FV7 & FPg7 & FPS7 & _).
    set (P7 := to_bytes (d_prog d7)) in *.
    eapply (A27_rdA.a27o_r5 FR4 fc4 (ac_s1 F) (V_A F) _ RNG4 m7 c7 P7);
      [ exact V7r| exact PB7r| exact MI7r| exact PRE7| exact PL7| exact SZP7r| exact RV7| exact RP7| exact FV7| exact FPg7
      | exact FPS7|].
    intros m8 y10e y12e V8 PB8 MI8 SZP8 MU8 WM8.
    destruct (H_U8C
                (winVA F) F RNG4 m5 d4 d4 LA5 LBL5 (pws c4) (ac_s1 F) _ 0 d7 s4' m7 m8 c7 [] errv5
                [(V_A F + 16, V_A F + 24)] (fun a H => H) AX7 AOKs ltac:(lia) V8 MI8 MU8 WM8 RDP1) as (UB7 & AX8' & KS8).
    fold P7 in UB7. fold d8 in AX8'.
    set (c8 := set_pc c7 (u8_pc c7)) in *.
    rewrite UV2, UV4, UV6, UB7.
    (* ==== the model: the mode tests in Z ; newn ; dsl_dup's guards ==== *)
    pose proof (u8_val_range c1 P1) as BR1. pose proof (u8_val_range c7 P7) as BR7.
    pose proof (u8_val_range c4 P4) as B0R. pose proof (u8_val_range c4a P4) as B1R.
    pose proof (u8_val_range c6 P6) as C0R. pose proof (u8_val_range c6a P6) as C1R.
    replace (Z.to_N (u8_val c1 P1) mod 3 =? 1)%N with (u8_val c1 P1 mod 3 =? 1)
      by (symmetry; apply (mode_eqb27 _ 1); lia).
    replace (Z.to_N (u8_val c1 P1) mod 3 =? 2)%N with (u8_val c1 P1 mod 3 =? 2)
      by (symmetry; apply (mode_eqb27 _ 2); lia).
    replace (Z.to_N (u8_val c1 P1) mod 3 =? 0)%N with (u8_val c1 P1 mod 3 =? 0)
      by (symmetry; apply (mode_eqb27 _ 0); lia).
    pose proof (Z.mod_pos_bound (u8_val c1 P1) 3 ltac:(lia)) as MR3.
    assert (HN0 : 0 < h_n e) by lia.
    pose proof (Z.mod_pos_bound (u16_val c4 P4) (h_n e) ltac:(lia)) as OFR.
    set (mode := u8_val c1 P1 mod 3) in *.
    set (off := u16_val c4 P4 mod h_n e) in *.
    set (newn := if mode =? 1 then (if off =? 0 then 1 else off) else h_n e) in *.
    assert (NNR : 1 <= newn <= h_n e).
    { unfold newn. destruct (mode =? 1); [destruct (Z.eqb_spec off 0)|]; lia. }
    assert (EN1 : mode <> 1 -> newn = h_n e)
      by (intros M1; unfold newn; destruct (Z.eqb_spec mode 1); [contradiction| reflexivity]).
    assert (EOFF : (u8_val c4a P4 * 256 + u8_val c4 P4) mod h_n e = off) by (unfold off; rewrite EU16a; f_equal; lia).
    assert (ENEW : A27_zalA.newn27 mode off (h_n e) = newn) by reflexivity.
    (* the state at A27_K6, for the ways out *)
    pose proof AX8' as (MO8 & FRM8 & _ & _ & PR58 & _ & _ & _ & _ & MF8 & DI8 & _). cbn [app] in MO8.
    assert (MC8 : MemInvAc LIB hp AI glob_shzA F RNG4 d8 s4' m8 c8)
      by exact (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG4 d8 s4' m8 c8)
                  (ex_intro _ LA5 (ex_intro _ LBL5 (ex_intro _ errv5 MO8)))).
    assert (PR08 : presFA AI F (winVA F) m m8) by (eapply (ASpPres.presFA_trans AI F); [exact PR05| exact PR58]).
    assert (MF18 : mfA 1 d d8).
    { replace 1 with (1 + 0) by reflexivity. eapply mfA_trans; [exact MF14| exact MF8| lia| lia]. }
    assert (FRM8' : aframeA F T X1 (wz (h_n e)) sn st h2 fsv m8) by exact FRM8.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    apply A_hsiteA.implMDA_bindD_cps. unfold DslPrimD.dsl_dup. change (DslState.DSL_BUF_MAX DslZlib.Lz) with 65536%N. cbv zeta.
    assert (LENF : lengthN (zfirstn newn bs) = Z.to_N newn).
    { rewrite DslLemmas.lengthN_length. unfold zfirstn. rewrite length_firstn. rewrite HNB in NNR.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength in NNR. clear - NNR. lia. }
    rewrite LENF, N.add_0_r. change (65536 <? 0)%N with false. rewrite orb_false_r, orb_diag.
    destruct (65536 <? Z.to_N newn)%N eqn:NG.
    { (* ======== dsl_dup's guard: newn > 65536 (mode <> 1): SKIP ======== *)
      apply N.ltb_lt in NG.
      apply A_hsiteA.implMDA_retD'.
      eapply (A27_zalA.a27o_s5 FR4 fc4 (ac_s1 F) (V_A F) _ RNG4 m8 (u8_val c4 P4) (u8_val c4a P4) (h_n e) mode);
        [ exact B0R | exact B1R | lia | lia
        | intros M1 NB y10x y11x y12x y13x | intros NLE y10x y11x; exfalso; rewrite EOFF, ENEW in NLE; lia ].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbv beta iota zeta.
      apply A_hsiteA.implMDA_retD'.
      eapply (exit27A F RNG RNG4 d d8 s4' m m8 c8 T X1 (wz (h_n e)) sn st h2 fsv DSL_SKIP 1 FR4 fc4);
        [ exact AOK | exact ESP | exact FSV | exact FPLE4 | exact FP4 | exact MC8 | exact FRM8' | exact E424x
        | exact AK | exact PR08 | exact DI8 | exact MF18 | lia | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia
        | unfold DSL_SKIP; lia | exact FRM4 ]. }
    apply N.ltb_ge in NG.
    assert (N65 : newn <= 65536) by lia.
    apply A_hsiteA.implMDA_bindD_cps.
    exact (mut27_capA F RNG d s T X hv sn st h2 fsv s0 m AOK ESP c FSV AF AK PLP BOK BLE BSK NB0 ARS TR S0B LA LBL V HP IB1 IB2 IB3 A32 ALO ALS AAB AB47 FR32 TOP VAB ATR AOKs RM1 RM2 RM3 ESPn LO1 S47 ATL S10 VLO S1R S32 VFR RFR L4 PGL0 ECH NB0c EFV EFL PL1 KFV PLP1 PL1' PG1 UV2 FBR PLP2 EK slot e d4 s4' RNG4 FPLE4 u1 u2 u3 u4 u5 u6 FR4 fc4 m5 c4 pv FRM4 DI4' EH4 EPW4 EAR4 EDA4 PVP SLT NTH HK PWSL HNR FP4 PR05 MF14 E424x LA5 LBL5 errv5 CH5 SCR5 INE bs EBS o HPO OK ZOB HNB EN0 PC4 PLP4 ECH7 PL5 EU16a EC6 UV4 PLP6 PL6 EU16b EC7 UV6 PLP7 PL7 m8 y10e y12e UB7 AX8' BR1 BR7 B0R B1R C0R C1R MR3 HN0 OFR NNR EN1 EOFF ENEW MO8 FRM8' LENF NG N65).
  Qed.
End Mutate27A.
