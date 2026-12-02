(*        (G2 piece 4): ARM 10 [def_push] OF THE ORIGINAL ASan IMAGE (dsl_step inlined in target_run), THE TOP's HEAD:
   from the arm's entry (the contract's register file, s5 = 10) to target_run + 0x39f4 (after the three inlined
   reads), with THE REST OF THE ARM AS ONE CONTINUATION PREMISE [KZ] (the model's p10A_callM at A10_K3, to       's
   post A_tr_closeA.arm_clampQA): the head is a lemma with a premise, NOT the contract's statement; the top comes
   when the call part and the tail stand (they wait for other owners' helpers: my line to the     ,       ).
   SPECULATIVE AND UNREAD.
   THE PATH (the patched DUA/Sp/A10A.def_push_A and a10A_atZA,       , restated for the inlined arm; the lines
   up to want_def's return are my pilot top's, A12_topA pf-r3         , spliced by line range):
     a10o_s0 (the out slot := 0), the invariant closed again over that stack window; want_def (WSITE) at sp = s1;
     the model's tget (the scratch test: scratch_okA says both buffers are there: scr_cells10);
     no stream: a10o_s1's NULL exit, the clamp entry with s6 = 2 (SKIP);
     a stream: THE Z POINT:       's phase invariant A8_axA.ax8A with no new block, based at the Z memory, its
       frame = target_run's whole frame; then A10_topPA.p10o_preA; then [KZ].
   Generic in the library representation (as the pilot); Section hypotheses: the laws the closes take, WSITE, STAGE.
   No admitted proof, no axiom, no parameter. *)
(*                           (row A_A10 OWNER,                     ;                   /        rulings): the r2 PORT of
          's              (                      , replay-free), after          's placed r2 twin A20_topZA. Symbol plus
   offset only. CHANGED, and only where r2 forces it:
   - the walk is Required as A10_segA1 directly (W1 names only),        's `A10_segA.X` re-pointed to `A10_segA1.X`;
   - the r2 register file at the entry (ArmStmtA.arm_regsA: the op index in s4, s5 free, s6 = SHB, s7 = the frame's
     shadow, s8 = FB + 160, s9 = V + 576, s10 = V, s11 = V + 192) and at A10_K3 (s3 = the stream, s8 = 2, the rest as the
     entry; t0 / a6 free, a7 = n_in, a5 = the flush index), and r2's clamp post A_tr_closeA.arm_clampQA (no s10 binder);
   - the frame's scratch-pointer slots 488 / 472 (cells 61 / 59 of aflo_cells; 11-15: 464 / 448, cells 58 / 56), the
     NULL exit and p10o_preA taking sc_in / sc_out through rw_cells (r2 a10o_s1 / A10_topPA);
   - arm_clampQ_introA at r2's arity.
   Every other statement and proof step is        's. *)
(* EDITION 2 (                         ,                   /       ; SUPERSEDES         ): r2's OP. r2's z_stepD_all
   dispatches op 10 to ZArmsGen.op_def_push_r2 (patch 14x's guard gone), so Z10 names op_def_push_r2, the split is my
   A10_modelA2.op_def_push_r2A_split (reflexivity), the head goes through my A10_topPA2.p10o_preA (A10_topPA's at the r2
   pieces) and KZ's model is A10_modelA2.p10A_callM_r2. Nothing else changed. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2 DeflateHpk.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem SysStep Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2 Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA CalleeF6a ImplA ImplAKit FrameOccA Callee6a Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZHooksD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen DslRunD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA ArmKit25A LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hsiteS A_hsiteA A_zallocA A_sitesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA PenvKeepA A_nsiteS A_hputLS A_pendCloseA A_copyCS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_wdsiteS A_ksiteS A_ksiteA LibRepAP ArmKitM1A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpPres AFpZoneA A_tr_tailA A_tr_closeA ASpKitS ATopKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_copyTA A_stageSo A10_segA1 A10_topPA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require A10_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A10_modelA2.                                               
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_ksiteS A8_lemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import A8_modelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_axA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_d2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Printf_model Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require A_copyL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtAS.   (*       's: arm_stmtAxTS *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.

(** sc_in's payload is a scratch interval (A_ipushA.scr_in20) *)
Lemma scr_in10 : forall (LA LA0 : list ablk3) p1 p2 p3 p4 A1 A2 A3 A4,
  LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
  scr_ivsA LA [(A1 + 16, A1 + 16 + 8192)].
Proof.
  intros LA LA0 p1 p2 p3 p4 A1 A2 A3 A4 ->. intros iv [<-|[]].
  exists (p1, A1, 8208). unfold ab3_addr, ab3_size. cbn [fst snd]. split; [| lia].
  unfold scr_tailA. rewrite length_app. cbn [length].
  replace (length LA0 + 4 - 3)%nat with (S (length LA0)) by lia.
  rewrite skipn_app, skipn_all2 by lia. replace (S (length LA0) - length LA0)%nat with 1%nat by lia.
  cbn. right; right; left; reflexivity.
Qed.

Section Arm10HeadA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (librepA srep_defA srep_infA trepA tfpA).
  #[local] Abbreviation ZKD := (zkillD_def (amallocD RESV) afreeD).
  #[local] Abbreviation ZKI := (zkillD_inf (amallocD RESV) afreeD).

  (** the arm-family equation, at the ASan allocator and stdout *)
  Hypothesis Z10 : zstepD 10%N = ZArmsGen.op_def_push_r2 (amallocD RESV) afreeD psa_so set_so_psa.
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
  (** the sites: want_def, stage_bytes *)
  Hypothesis WSITE : A_wdsiteS.want_def_siteA_stmt RESV LIB hp AI glob_shzA.
  Hypothesis STAGE : A_stageSo.stage_siteAo_stmt LIB hp AI glob_shzA.

  (** what a10o_s1 reads of the scratch (scratch_okA): sc_in and sc_out, their payload blocks in the heap (the
      patched A10A.scr_cells10, for any library representation) *)
  Lemma scr_cells10 : forall F RNG (d : DS) s m c LA LBL errv,
    MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv ->
    zt_in_ok (d_t d) = true /\ zt_out_ok (d_t d) = true
    /\ exists (LA0 : list ablk3) (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z),
         LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]
         /\ rw_cells psegs m AddrA.d_sc_in [C8 (wz (A1 + 16))] /\ rw_cells psegs m AddrA.d_sc_out [C8 (wz (A2 + 16))]
         /\ 0 < A1 /\ A1 + 8208 <= ATOP /\ 0 < A2 /\ A2 + 16400 <= ATOP.
  Proof.
    intros F RNG d s m c LA LBL errv MO.
    pose proof MO as (_ & _ & _ & _ & SCR & HP & _). fold (LBa F LA LBL) in HP.
    destruct SCR as (ZIN & ZOUT & _ & _ & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & _ & _ & _ & ELA & CIN & COUT & _).
    assert (IN1 : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left. rewrite ELA. apply in_or_app; right. cbn; tauto. }
    assert (IN2 : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left. rewrite ELA. apply in_or_app; right. cbn; tauto. }
    pose proof (blkA_range AI _ _ _ F LA LBL m _ HP IN1) as (B1 & _ & T1).
    pose proof (blkA_range AI _ _ _ F LA LBL m _ HP IN2) as (B2 & _ & T2).
    unfold ab3_addr, ab3_size in B1, T1, B2, T2. cbn [fst snd] in B1, T1, B2, T2.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk_lin in B1, B2.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B1, B2.
    split; [exact ZIN|]. split; [exact ZOUT|].
    exists LA0, p1, p2, p3, p4, A1, A2, A3, A4. split; [exact ELA|]. split; [exact CIN|]. split; [exact COUT|]. lia.
  Qed.

  (** THE HEAD: the arm's entry to A10_K3; [KZ] = the rest of the arm *)
  Lemma arm10_headA : forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell)
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32) (m : mem),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG -> MemInvA LIB hp AI glob_shzA F RNG d s m ->
    cells_size fsv = 104%nat -> aframeA F T X hv sn st h2 fsv m -> afkA F m ->
    dinv d -> arm_roomA d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV -> frm0 fc ->
    (forall (RNG1 RNG3 : footprint) (d1 d3 : DS) (s1 : PStateA) (mZ m3 : mem) (c1 c3 : vmc) (LA LBL : list ablk3)
            (errv : word) (slot : N) (hn : Z) (z : zstrm) (ds : deflate_state) (pv : Z) (inb : list Z) (b0 b1 bb : Z)
            (LA0 : list ablk3) (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z) (FR3 : bvmap 5 word) (fc3 : bv 32)
            (y1 y5 y6 y7 y10 y13 y14 y16 y28 y29 y30 y31 : word),
       fpk (ac_L F) RNG RNG1 -> fpk (ac_L F) RNG1 RNG3 ->
       presFA AI F (winVA F) m mZ -> afkA F mZ -> mf 6 d d1 -> dinv d1 ->
       ax8A LIB hp AI glob_shzA F RNG3 mZ d1 d1 LA LBL (pws c1) (ac_s1 F)
         (aframe_cells (ac_fr F) T X (wz hn) sn st h2 fsv) 0 d3 s1 m3 c3 [] errv ->
       (slot < 16)%N -> nthN slot (d_h d1) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
       nthN slot (pws c1) 0 = pv -> 0 < pv < 2^64 -> 0 <= hn < 2^64 ->
       LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
       zlength inb <= 8192 -> Forall (fun b => 0 <= b < 256) inb -> bytes_at psegs m3 (A1 + 16) (to_bytes inb) ->
       0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= bb < 256 -> frm0 fc3 -> mv_h c3 = mv_h c1 ->
       implMDA RNG3
         (A10_modelA2.p10A_callM_r2 RESV slot hn z ds inb (Z.to_N ((b0 + 256 * b1) mod 16385)) (Z.to_N bb mod 7)%N d3) s1
         (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG 10%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0)
         (MS (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 s0 (wz (ac_s1 F))
                  y10 (wz b0) (wz (b1 * 256)) y13 y14 (wz (bb mod 7)) y16 (wz (zlength inb))
                  s2 (wz pv) (wz (Z.of_N 10%N)) s5 (wz SHB) (wz (shadow_of (ac_fr F))) (wz 2) (wz (V_A F + 576))
                  (wz (V_A F)) (wz (V_A F + 192)) y28 y29 y30 y31)
             FR3 (wz A10_segA1.A10_K3) fc3 None m3 (seg_rom psegs))) ->
    implMDA RNG (zstepD 10%N d) s
      (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG 10%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0)
      (MS (arm_regsA F ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz (Z.of_N 10%N)) s5
                     t3 t4 t5 t6)
          FR (wz (A_ARM_ENTRY 10%N)) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG d s T X hv sn st h2 fsv ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 FR fc m
           AOK ESP FP [c MC] FSV AF AK DI [ROOM PLP] ARS FRM KZ.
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
    destruct VFK as (cf & INF & VSZ).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    assert (WVA : forall a, winVA F a -> winArmA F a)
      by (intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia).
    rewrite Z10, (@A10_modelA2.op_def_push_r2A_split rc RESV).
    (* ---- target_run's frame, split at the out slot ---- *)
    unfold aframeA, aframe_cells in AF.
    set (flo := aflo_cells (ac_fr F) T X) in *.
    set (fhi := afhi_cells sn st h2 fsv) in *.
    assert (FLO : Z.of_nat (cells_size flo) = 568) by (subst flo; rewrite aflo_cells_size; reflexivity).
    assert (FSZw : forall w, Z.of_nat (cells_size (flo ++ C8 w :: fhi)) = 704).
    { intros w. change (flo ++ C8 w :: fhi) with (aframe_cells (ac_fr F) T X w sn st h2 fsv).
      rewrite (aframe_cells_size _ _ _ _ _ _ _ _ FSV). reflexivity. }
    assert (FHI : Z.of_nat (cells_size fhi) = 128).
    { pose proof (FSZw hv) as E. rewrite cells_size_app in E. cbn [cells_size csize] in E. lia. }
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m (ac_s1 F) flo (C8 hv :: fhi)) AF)
      as [FLO1 FR568].
    rewrite FLO in FR568.
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m (ac_s1 F + 568) [C8 hv] fhi)
                  FR568) as [S568 FHI1].
    change (Z.of_nat (cells_size [C8 hv])) with 8 in FHI1.
    replace (ac_s1 F + 568 + 8) with (ac_s1 F + 576) in FHI1 by lia.
    (* ==== a10o_s0: the out slot := 0 ; want_def(V, &out) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    unfold arm_regsA. change (A_ARM_ENTRY 10%N) with A10_segA1.A10_ENTRY.
    eapply (A10_segA1.a10o_s0 FR fc (ac_s1 F) (V_A F) _ RNG m hv);
      [ exact S568 | exact MI | unfold ARM_STACK_A in *; lia | unfold ARM_STACK_A in *; lia
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| unfold ARM_STACK_A in *; lia| lia] | ].
    intros m2 C568' MI2 MU2 WM2.
    (* ---- the invariant after the store (A_minvA.minvc_close_armA, a stack-window footprint) ---- *)
    set (W0 := [(ac_s1 F + 568, ac_s1 F + 576)]) in MU2.
    assert (WA0 : warmA F W0 []).
    { subst W0. apply warmA_cons_stk; [unfold ARM_STACK_A in *; lia| lia|]. apply warmA_nil. }
    assert (DW0 : forall A0 n0, A0 + n0 <= ac_s1 F + 568 \/ ac_s1 F + 576 <= A0 -> disjoint_from W0 A0 n0).
    { intros A0 n0 H. subst W0. cbn [disjoint_from]. split; [lia| exact I]. }
    assert (FRC2 : rw_cells psegs m2 (ac_s1 F) (flo ++ C8 (wz 0) :: fhi)).
    { apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m2 (ac_s1 F) flo
                      (C8 (wz 0) :: fhi))). split.
      - eapply rw_cells_transport; [exact FLO1| exact MU2| exact WM2|]. apply DW0. rewrite FLO. left; lia.
      - rewrite FLO. apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m2
                                     (ac_s1 F + 568) [C8 (wz 0)] fhi)). split; [exact C568'|].
        change (Z.of_nat (cells_size [C8 (wz 0)])) with 8. replace (ac_s1 F + 568 + 8) with (ac_s1 F + 576) by lia.
        eapply rw_cells_transport; [exact FHI1| exact MU2| exact WM2|]. apply DW0. right; lia. }
    destruct (stk_split psegs m (ac_lo F) (ac_s1 F) (ac_sp F) STK ltac:(unfold ARM_STACK_A in *; lia)) as [STLm _].
    assert (ST2lo : stk psegs m2 (ac_lo F) (ac_s1 F)).
    { eapply stk_transport_disjoint; [exact STLm| exact MU2| exact WM2|]. apply DW0. left. lia. }
    assert (ST2F : stk psegs m2 (ac_lo F) (ac_sp F)).
    { pose proof (stk_release psegs m2 (ac_lo F) (ac_s1 F) _ ST2lo FRC2 ltac:(unfold ARM_STACK_A in *; lia)) as X0.
      rewrite (FSZw (wz 0)) in X0. replace (ac_s1 F + 704) with (ac_sp F) in X0 by lia. exact X0. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (In_LBa_fk _ _ _ _ INF))
      as (VB0 & _ & VBB).
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in VB0, VBB.
    assert (V2 : VAT psegs m2 (V_A F) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU2| exact WM2|]. rewrite vcells_size. apply DW0. left.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A in *. lia. }
    assert (SO2 : stdout_file m2 (psa_so s)).
    { eapply (A_hsiteA.stdout_file_munchA W0 m m2); [exact SO| exact MU2| exact WM2| |]; apply DW0; left;
        unfold ARM_STACK_A in *; lia. }
    assert (SZ2 : stk_shz0 psegs m2 (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0, shz0, u8ro in *.
      eapply bytes_at_transport; [exact SZ0| exact MU2|]. rewrite repeat_length, nshz_val by (unfold ARM_STACK_A in *; lia).
      apply DW0. left. rewrite shadow_of_div. unfold ARM_STACK_A, SHB in *. clear - AL AH ALO ALS AAB AB47 ESPn.
      Z.div_mod_to_equations; lia. }
    assert (SCR2 : scratch_okA m2 d LA).
    { eapply (A_hsiteA.scratch_okA_munchA W0 m m2 d d LA); [exact SCR| reflexivity| exact MU2| exact WM2| | | | |].
      1-4: apply DW0; left; unfold ARM_STACK_A in *; lia.
      intros b Hb. pose proof (blkA_range AI _ _ _ F LA LBL m b HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb))
        as (_ & _ & BT). apply DW0. left. unfold ARM_STACK_A in *. lia. }
    assert (MC2 : MemInvAc LIB hp AI glob_shzA F RNG d s m2 c).
    { apply (A_minvA.minvc_close_armA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
               F RNG d d s s m m2 W0 [] c c LA LBL errv MO0 AOKs MU2 WM2 WA0);
        [ intros iv [] | exact MI2 | exact ST2F | exact SO2 | reflexivity | exact SZ2 | exact SCR2 | exact V2 | exact REL
        | exact WF | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
        | reflexivity | reflexivity | reflexivity ]. }
    assert (P02 : presFA AI F (winVA F) m m2)
      by exact (A_minvA.presF_armA AI F RNG s LA LBL m m2 W0 [] HP AOKs MU2 WM2 WA0 (fun iv H => match H with end)).
    assert (AK2 : afkA F m2) by exact (ASpKitS.afk_keepVA AI F m m2 AOK P02 AK).
    (* ==== want_def(V, &out) (WSITE) ==== *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m2 c) MC2) as (LA2 & LBL2 & errv2 & MO2).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (WSITE F RNG d s m2 c LA2 LBL2 errv2 (ac_s1 F + 568) (ac_s1 F) flo fhi (wz 0));
        [ exact AOKs | exact FP | exact MO2 | exact DI | exact SMF0 | exact SMF3
        | apply atraces_inA; [exact ATR| unfold ATRACES_A; left; reflexivity]
        | unfold A_d2wStmt.D2W_FREE_RAS;
          repeat (apply Forall_cons; [apply atraces_inA; [exact ATR| unfold ATRACES_A; cbn [In]; tauto]|]); apply Forall_nil
        | exact PLP | exact ROOM | exact ARS | exact FRC2
        | rewrite (FSZw (wz 0)); lia
        | clear - FLO ESPn; lia   (* r4: the contract set r4 (board                  ): the out slot below ac_sp F - 32 *)
        | clear - A32 ESPn; Z.div_mod_to_equations; lia
        | unfold ARM_STACK_A, A_wdsiteS.WD_STACK_A, KILL_STACK_A; lia
        | right; rewrite FLO; reflexivity
        | unfold A10_segA1.A10_RET_WD; rewrite unsigned_lit by (cbn; lia); reflexivity
        | exact FRM ]. }
    cbv beta. intros [w d1] s1' RNG1 ms1 (FPLE1 & PO1).
    cbv beta iota delta [A_wdsiteS.wdA_postA] in PO1.
    destruct PO1 as (u0 & u1 & u2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR1 & fc1 & m3 & c1 & pv & hv'
                     & -> & FRM1 & MC3 & FRC3 & PR23 & DI1 & MF1 & WV23 & WR).
    cbn [fst snd]. cbv beta iota.
    pose proof (ATopKitA.mf_of_mfA _ _ _ MF1) as MF1'.
    assert (PR03 : presFA AI F (winVA F) m m3) by (eapply (ASpPres.presFA_trans AI F); [exact P02| exact PR23]).
    assert (AK3 : afkA F m3) by exact (ASpKitS.afk_keepVA AI F m2 m3 AOK PR23 AK2).
    assert (FP1 : fpA F RNG1)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG1 RNG _ _ m AOKs HP FPLE1 FP).
    (* ---- the scratch after want_def (the model's tget reads its test) ---- *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d1 s1' m3 c1) MC3) as (LA3 & LBL3 & errv3 & MO3).
    destruct (scr_cells10 _ _ _ _ _ _ _ _ _ MO3)
      as (ZIN3 & ZOUT3 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & ELA3 & CIN3 & COUT3 & A10 & A1T & A20 & A2T).
    pose proof FP1 as (FSTK1 & _ & FIMG1 & _).
    (* the frame at m3: the two auipc bases the arm reads the scratch globals through (r2 slots 488, 472) *)
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m3 (ac_s1 F) flo
                         (C8 hv' :: fhi)) FRC3) as [FLO3 _].
    assert (C488 : rw_cells psegs m3 (ac_s1 F + 488) [C8 (wz A10_segA1.A10_P508)])
      by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 61 FLO3)).
    assert (C472 : rw_cells psegs m3 (ac_s1 F + 472) [C8 (wz A10_segA1.A10_P510)])
      by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 59 FLO3)).
    assert (R488 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG1 (ac_s1 F + 488) 8)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK1| unfold ARM_STACK_A in *; lia| lia]).
    assert (R472 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG1 (ac_s1 F + 472) 8)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK1| unfold ARM_STACK_A in *; lia| lia]).
    apply (A_hsiteA.implMDA_run_bind RNG1 _ (fun d0 : DS => (d_t d0, d0))); [intros sx; reflexivity|].
    cbn [fst snd]. cbv beta.
    destruct w as [[[[slot hnv] z] ds0]|].
    2: { (* ======== no stream: SKIP (a10o_s1's NULL exit, s6 = 2) ======== *)
      destruct WR as (-> & _).
      apply A_hsiteA.implMDA_retD'.
      eapply (A10_segA1.a10o_s1 FR1 fc1 (ac_s1 F) (V_A F) _ RNG1 m3 0 (A1 + 16) (A2 + 16));
        [ lia| lia| lia| unfold ARM_STACK_A in *; lia| unfold ARM_STACK_A in *; lia
        | exact C488| exact C472| exact CIN3| exact COUT3| exact R488| exact R472
        | exact FIMG1| intros _| intros X0; exfalso; apply X0; reflexivity ].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      change (wz A10_segA1.A10_EXIT) with (wz A_tr_tailA.A_T_CLAMP).
      refine (A_tr_closeA.arm_clampQ_introA LIB hp AI glob_shzA F RNG RNG1 10%N DSL_SKIP d d1 s1' T X hv' sn st h2 fsv m m3
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltac:(unfold DSL_SKIP; lia) _).
      eapply (A_copyTA.endR_of_mfA srep_defA srep_infA trepA tfpA hp AI glob_shzA F RNG RNG1 d d1 s1' m m3 c1 T X hv' sn
                st h2 fsv 6);
        [ exact FPLE1 | exact FP1 | exact ESP | exact AOK | exact MC3 | exact FRC3 | exact AK3
        | eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR03| exact WVA]
        | exact DI1 | exact MF1' | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRM1 ]. }
    (* ======== a stream: the scratch test holds (scratch_okA), then the Z point ======== *)
    destruct WR as (PVR & SLT & HNR & NTH1 & PWS1 & HV).
    rewrite ZIN3, ZOUT3. cbn [andb negb].
    assert (HV' : hv' = wz hnv) by (rewrite HV; destruct (Z.eqb_spec (ac_s1 F + 568) 0); [lia| reflexivity]).
    clear HV. subst hv'.
    assert (PC1 : d_pc d1 <= d_fe d1) by (pose proof (mfa_pc _ _ _ MF1); pose proof (mfa_fe _ _ _ MF1); lia).
    (* ---- the phase invariant at Z, no new block, based at the Z memory ---- *)
    assert (AX0 : ax8A LIB hp AI glob_shzA F RNG1 m3 d1 d1 LA3 LBL3 (pws c1) (ac_s1 F) (flo ++ C8 (wz hnv) :: fhi) 0 d1
                    s1' m3 c1 [] errv3).
    { pose proof MO3 as (_ & _ & _ & CH3 & _ & _ & LR3 & _).
      split; [exact MO3|]. split; [exact FRC3|]. split; [rewrite (FSZw (wz hnv)); lia|].
      split; [unfold ARM_STACK_A in *; lia|].
      split; [intros a Ha HC; split; [reflexivity| auto]|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [constructor; try reflexivity; try lia; exists []; reflexivity|].
      split; [exact DI1|]. split; [reflexivity|]. split; [exact LR3|].
      exact (arena_chain_blocks_ofA _ _ _ _ CH3). }
    (* ==== stage_bytes, the bounded cap, the flush choice (A10_topPA.p10o_preA) ==== *)
    eapply (A10_topPA2.p10o_preA LIB hp AI glob_shzA RESV LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF STAGE
              F RNG1 m3 d1 d1 LA3 LBL3 (pws c1) _ 0 d1 s1' m3 c1 errv3 slot hnv z ds0 pv (A1 + 16) (A2 + 16) _ FR1 fc1);
      [ exact AX0| clear - ESPn; lia   (* r4: p10o_preA r1's premise ac_s1 F <= ac_sp F - 32 (for A26_axA r2) *)
      | exact AOKs| exact FP1| rewrite (mfa_prog _ _ _ MF1); exact PLP| lia
      | unfold ARM_STACK_A, A_stageSo.STAGE_STACK_A in *; lia
      | clear - A32 ESPn; Z.div_mod_to_equations; lia
      | unfold ARM_STACK_A in *; lia| unfold ARM_STACK_A in *; lia
      | exact PVR| exact C488| exact C472| exact R488| exact R472
      | exact CIN3| exact (proj1 CIN3)| lia| lia| exact (scr_in10 LA3 LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA3)
      | exact COUT3| lia| exact FRM1|].
    intros inb d3 RNG3 m4 c3 b0 b1 bb FR3 fc3 y1' y5 y6 y7 y10 y13 y14 y16 y28 y29 y30 y31
           FPLE3 AX3 INLz INBz BY3 B0R B1R BBR FC3 MVH.
    eapply (KZ RNG1 RNG3 d1 d3 s1' m3 m4 c1 c3 LA3 LBL3 errv3 slot hnv z ds0 pv inb b0 b1 bb LA0 p1 p2 p3 p4 A1 A2 A3 A4
              FR3 fc3);
      [ exact FPLE1 | exact FPLE3 | exact PR03 | exact AK3 | exact MF1' | exact DI1 | exact AX3 | exact SLT | exact NTH1
      | exact PWS1 | exact PVR | exact HNR | exact ELA3 | exact INLz | exact INBz | exact BY3 | exact B0R | exact B1R
      | exact BBR | exact FC3 | exact MVH ].
  Qed.
End Arm10HeadA.
