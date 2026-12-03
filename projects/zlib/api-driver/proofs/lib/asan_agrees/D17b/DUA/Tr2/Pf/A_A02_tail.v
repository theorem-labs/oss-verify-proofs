(*                      (          , row A_A02,             ; api r2         , ASan pin         , lps         ):
   D17b/DUA/Tr2/Pf/A_A02_tail.v = THE r2 PORT of         D17b/DUA/Sp/A2_tailA.v (           relabel/e11 base, replay
   count 0): ASan arm 2's tail, from the join target_run+0x3fe4 to the arm exit, closed by      's A_tr_closeA
   (arm_clampQA). Symbol plus offset only.
   MECHANICAL (                                ): route modules -> A_A02_walk / A_A02_head / A_A02_call; frame slots
   as A_A02_head. BY HAND: a2A_finA / a2A_tailA statements in r2 registers (V s10, SHB s6, rc s8, op index s4);
   r2's arm_clampQA takes no s10 argument.
   The 11-15 header below describes the 11-15 code: its offsets, registers and slots are 11-15's. *)
(* seat G (           ,                 ),           ; subagent of           , on loan to              (G2, the ASan
   ORIGINAL image; arm 2 [uncompress]): Orig/DUA/Sp/A_A02_tail.v, r0,
   over Orig/DUA/Sp/A_A02_tail.v eb0d01705bbc98bbc38b92269a52b821
   (the mover's twin of the patched text, which is about dsl_step's own frame and cannot build over the no-patch
   rows). NOT THE ROW OWNER's EDITION; arm 2 at the original image is seat G's by             's word of           
           Nothing here is called proved: a build in my trial tree F/trial/tg7/tree.
   ARM 2's TAIL FOR THE ORIGINAL, where dsl_step is inlined in target_run: from the join + 0x42d4 (where
   A_A02_call.a2A_callwalkA's continuation stands: a0 = rc, s2 = the staged count, s4 = the flag, s5 = the address of
   sourceLen) to the clamp entry + 0x58e8 with       's walk post A_tr_closeA.arm_clampQA (k = 2, r = rc_okZ rc), at
   the concrete library:
   - A_A02_walk.a2A_join, the note (NOTE, the opened note site A_nsiteSo);
   - A_A02_walk.a2A_n: rc not 0 (or dlen above 16384, which the call's post excludes) to + 0x4340; rc = 0: dsl_report
     (REPORT, the opened site A_rsiteSo), A_A02_walk.a2A_r, keep at K_RAW (KEEP), back at + 0x4340;
   - [a2A_finA]: A_A02_walk.a2A_x (s6 = (rc not 0), s5 = the parked op index, the two locals' shadow bytes poisoned
     again), the invariant closed over those two stores (the kit's A_inllwA.minvc_lwA), the locals joined back into
     the contract's afkA (A_inllwA.afk_join2A), the memory half of the walk's post by A38_kitA.endR38 (the frame at
     the scratch record with word 496 set), then A_tr_closeA.arm_clampQ_introA.
   THE FORM IS       's A1_tailA r0a (a1A_finA, a1A_tailA), with arm 2's two locals in place of arm 1's one and one
   note in place of two. LOCAL: the note-line lemma [a2_line_okA] (the patched DUA/Sp/A2_tailA's two lemmas are not
   in the original-program tree; by DUA/Sp/A26_linesA's tactics, as       's A1_tailA does). The heap slice is the
   kit's A_inllwA.slice_anyA (r4). The keeps across the three sites are the kit's (A_inllwA.loc_keepVA,
   loc_rest2_keepVA, A_hsiteA.rw_cells_agreeA).
   MADE OF MY TRIAL TEXT A2_segT18                                 , which passed a local build in tg7 (its lemmas
   word for word; the changes: this head, the Section's name, and the frame words read by A_A02_head.a2_slotsA in
   place of the same lemma of trial text 7).
   BUILT OVER THE CONTRACT's FIFTH EDITION (ArmStmtA r5         ), the kit's r4 A_inllwA         , A38_kitA r2c
           , AFrameWA r4         , and my rows A2_segA         , A2_headA           *)

(* ---- the note line of arm 2's model is 1 .. 239 bytes long and bytes (BEFORE the image imports, so that the
        tactics see the names they were written over) ---- *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface ZApiMisc.
Import -(notations) ZIface ZApiMisc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ByteFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import A26_linesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require A2_modelA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma a2_line_okA : forall two n used rc, 1 <= zlength (A2_modelA.s2A_line two n used rc) <= 239
  /\ Forall (fun ch => 0 <= ch < 256) (A2_modelA.s2A_line two n used rc).
Proof. intros. unfold A2_modelA.s2A_line. split; [line_len26| line_bytes26]. Qed.

(* ---- the tail ---- *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA LibRepFullA FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit FrameA FrameOccA Callee6a CalleeF6a Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Printf_model Printf_zfmts Printf_zlines12.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA ArmKit25A ArmFrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA A_hsiteA A_zallocA A_sitesA A_nsiteS A_nsiteSo A_rsiteS A_rsiteSo A_rsiteA A_ksiteS A_ksiteA ArmKitM1A A_copyTA ASpPres AFpZoneA A_tr_closeA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_inllwA A_libfullA AFrameWA A38_kitA.   (* the kit *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_A02_walk A_A02_head.   (* r2: the arm-2 route *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require A2_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFpZone.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation HBa p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A n).
(* the two zlength definitions in scope (Prelim's, the model's ZIface's), both unfolded for lia *)
Ltac zl2t := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength,
               OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength in *.

Section A2TailA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  (** the image ranges the local write's close reads (A_inllwA.minvc_lwA) *)
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  (** the sites: the note and the report (the opened forms: the invariant at the caller's LA / LBL), keep *)
  Hypothesis NOTE : A_nsiteSo.note_siteAo_stmt LIB LibRepA.hpA AI glob_shzA.
  Hypothesis REPORT : A_rsiteSo.report_siteAo_stmt LIB LibRepA.hpA AI glob_shzA.
  Hypothesis KEEP : A_ksiteS.keep_siteA_stmt RESV LIB LibRepA.hpA AI glob_shzA.
  (** the allocator law of       's A1_tailA (      's A7_getdictA, the patched tops' words): a live heap block lies
      apart from the fake region *)
  Hypothesis HEAPFK : forall L RNG st LB m p A n, AHEAPa L RNG st LB m ->
    In (HBa p A n) LB ->
    A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L
    \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ <= A.

  (** the footprint facts the tail's segments ask, at any footprint with fpA: the two locals, their shadow bytes, the
      frame's words 104 (the address of destLen), 448 (the auipc base of sc_out), 496 (the parked op index), the image *)
  Lemma a2_rngsA : forall F RNG, actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG ->
    rng RNG (ac_fr F + 64) 8 /\ rng RNG (ac_fr F + 96) 8
    /\ rng RNG (shadow_of (ac_fr F) + 8) 1 /\ rng RNG (shadow_of (ac_fr F) + 12) 1
    /\ rng RNG (ac_s1 F + 104) 8 /\ rng RNG (ac_s1 F + 472) 8 /\ rng RNG (ac_s1 F + 424) 8
    /\ rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo).
  Proof.
    intros F RNG AOK ESP FP. unfold A_TRF_SIZE in ESP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & _).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    unfold ARM_STACK_A in *.
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFR| lia| lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFR| lia| lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFRS| lia| lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFRS| lia| lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]|].
    exact FIMG.
  Qed.

  (** [a2A_finA]: THE END (+ 0x4340, from the note's failure branch or keep's return): A_A02_walk.a2A_x (s6 = (rc not 0),
      s5 = the parked op index, the two locals' shadow bytes poisoned again), the invariant closed over those two
      stores (the kit's A_inllwA.minvc_lwA), the locals joined back into afkA, and the walk's post at the clamp entry
      (A38_kitA.endR38,       's A_tr_closeA.arm_clampQ_introA) *)
  Lemma a2A_finA : forall (F : actxA) (RNG0 RNG : footprint) (m00 m : mem) (d00 d : DS) (s : PStateA) (c : vmc)
      (LA LBL : list ablk3) (errv : word) (r K : Z) (b8 b12 : byte) (dlw slw : word)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (FR : bvmap 5 word) (fc : bv 32)
      (y1 s0 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x24 x28 x29 x30 x31 : word),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG -> fpk (ac_L F) RNG0 RNG ->
    MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG d s m c LA LBL errv ->
    cells_size fsv = 104%nat ->
    rw_cells psegs m (ac_s1 F) (aframe_cells (ac_fr F) T (AFrameWA.ascr_set424 X 2) hv sn st h2 fsv) ->
    A_inllwA.loc_rest2A (ac_fr F) 32 8 4 64 8 8 m ->
    rw_cells psegs m (ac_fr F + 64) [C8 dlw] -> rw_cells psegs m (ac_fr F + 96) [C8 slw] ->
    rw_cells psegs m (shadow_of (ac_fr F) + 8) [C1 b8] -> rw_cells psegs m (shadow_of (ac_fr F) + 12) [C1 b12] ->
    presFA AI F (winArmA F) m00 m ->
    -2^31 <= r < 2^31 -> frm0 fc -> dinv d -> mf K d00 d -> 239 * K <= ARM_OUT_MAX ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF psegs RNG
      (A_tr_closeA.arm_clampQA LIB LibRepA.hpA AI glob_shzA F RNG0 2%N d00 m00 T sn st fsv (wz (ac_gp F)) (wz RATP_A)
         s0 (rc_okZ r, d) s RNG)
      (* r2 (R2-HAND): s3 = rc, s6 = SHB, s7 = the fake frame's shadow, s9 = V + 576, s10 = V, s11 = V + 192 fixed
         (ArmStmtA.arm_regsA); s4 / s8 free (a2A_x loads s4 from slot 424 and sets s8 := (rc <> 0)) *)
      (MS (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 s0 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17
               x18 (wz r) x20 x21 (wz SHB) (wz (Z.shiftr (ac_fr F) 3 + SHB)) x24 (wz (V_A F + 576)) (wz (V_A F))
               (wz (V_A F + 192)) x28 x29 x30 x31)
          FR (wz A_A02_walk.A2_X) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG0 RNG m00 m d00 d s c LA LBL errv r K b8 b12 dlw slw T X hv sn st h2 fsv FR fc
           y1 s0 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x24 x28 x29 x30 x31
           AOK ESP FP FPK MO FSV FRC REST DL SL SH8 SH12 PR0 RR FRM DI MF KB.
    pose proof A_libfullA.lr_frame_full as LR_FRAMEc.
    pose proof A_libfullA.lr_vm_full as LR_VM.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (A_inllwA.fk_geomA F AOK ESP) as (AMB & FSH & SHR & FBL & S1R).
    destruct (a2_rngsA F RNG AOK ESP FP) as (R64 & R96 & RS8 & RS12 & R104 & R448 & R496 & RIMG).
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _).
    assert (FSZ : Z.of_nat (cells_size (aframe_cells (ac_fr F) T (AFrameWA.ascr_set424 X 2) hv sn st h2 fsv)) = 704)
      by (rewrite (aframe_cells_size _ _ _ _ _ _ _ _ FSV); reflexivity).
    destruct (A_A02_head.a2_slotsA m (ac_s1 F) (ac_fr F) T (AFrameWA.ascr_set424 X 2) hv (afhi_cells sn st h2 fsv) FRC)
      as (_ & _ & _ & _ & C496).
    (* ==== a2A_x: snez s6,s3 ; ld s5,496(s1) ; the poison of the two shadow bytes ; j the clamp entry ==== *)
    eapply (A_A02_walk.a2A_x FR fc (ac_s1 F) (ac_fr F) _ RNG m r (wz 2) b8 b12);
      [ exact RR | exact AMB | clear - S1R; lia | clear - S1R; lia | exact MI | exact C496 | exact R496
      | exact SH8 | exact SH12 | exact RS8 | exact RS12 | ].
    intros m' MU WM MI' SH8' SH12'.
    change (Z.shiftr (ac_fr F) 3 + SHB) with (shadow_of (ac_fr F)) in SH8', SH12'.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    (* the two stores as local-write pieces (A_inllwA.lw_piecesA), and as pieces the rest of the locals rides *)
    assert (FW1 : A_inllwA.lw_piecesA F [(Z.shiftr (ac_fr F) 3 + SHB + 8, Z.shiftr (ac_fr F) 3 + SHB + 9);
                                         (Z.shiftr (ac_fr F) 3 + SHB + 12, Z.shiftr (ac_fr F) 3 + SHB + 13)]).
    { unfold A_inllwA.lw_piecesA, A_FK_LOC, A_FK_LSH_LO, A_FK_LSH_HI, V_A, A_V_OFF.
      repeat (apply Forall_cons; [cbn [fst snd]; unfold shadow_of; right; lia|]). apply Forall_nil. }
    assert (LW1 : Forall (fun iv : Z * Z =>
                (ac_fr F + A_FK_LOC + Z.of_nat 32 <= fst iv /\ snd iv <= ac_fr F + A_FK_LOC + Z.of_nat (32 + 8))
                \/ (ac_fr F + A_FK_LOC + Z.of_nat 64 <= fst iv /\ snd iv <= ac_fr F + A_FK_LOC + Z.of_nat (64 + 8))
                \/ (shadow_of (ac_fr F) + 4 + Z.of_nat 4 <= fst iv
                    /\ snd iv <= shadow_of (ac_fr F) + 4 + Z.of_nat (S 4))
                \/ (shadow_of (ac_fr F) + 4 + Z.of_nat 8 <= fst iv
                    /\ snd iv <= shadow_of (ac_fr F) + 4 + Z.of_nat (S 8))
                \/ (V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE))
              [(Z.shiftr (ac_fr F) 3 + SHB + 8, Z.shiftr (ac_fr F) 3 + SHB + 9);
               (Z.shiftr (ac_fr F) 3 + SHB + 12, Z.shiftr (ac_fr F) 3 + SHB + 13)]).
    { change (Z.shiftr (ac_fr F) 3 + SHB) with (shadow_of (ac_fr F)). unfold A_FK_LOC.
      repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil. }
    destruct (A_inllwA.minvc_lwA LIB LibRepA.hpA AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
                F RNG d s m m' c LA LBL errv _ AOKs MO MU WM MI' FW1) as [MC' PR'].
    assert (FRC' : rw_cells psegs m' (ac_s1 F) (aframe_cells (ac_fr F) T (AFrameWA.ascr_set424 X 2) hv sn st h2 fsv)).
    { eapply rw_cells_transport; [exact FRC| exact MU| exact WM|]. rewrite FSZ.
      apply (A_inllwA.lw_pieces_disjoint F _ _ _ FW1); right; unfold V_A, A_V_OFF, A_FK_LSH_HI; clear - FBL SHR S1R; lia. }
    assert (REST' : A_inllwA.loc_rest2A (ac_fr F) 32 8 4 64 8 8 m')
      by exact (A_inllwA.loc_rest2_lwA F 32 8 4 64 8 8 m m' _ AOKs ltac:(lia) ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia)
                  ltac:(lia) MU LW1 REST).
    assert (DL' : rw_cells psegs m' (ac_fr F + 64) [C8 dlw]).
    { eapply rw_cells_transport; [exact DL| exact MU| exact WM|]. cbn [disjoint_from cells_size csize].
      fold (shadow_of (ac_fr F)). clear - FSH. repeat split; lia. }
    assert (SL' : rw_cells psegs m' (ac_fr F + 96) [C8 slw]).
    { eapply rw_cells_transport; [exact SL| exact MU| exact WM|]. cbn [disjoint_from cells_size csize].
      fold (shadow_of (ac_fr F)). clear - FSH. repeat split; lia. }
    assert (AFK' : afkA F m').
    { apply (A_inllwA.afk_join2A F m' 32 8 4 64 8 8 (-8) (-8) [C8 dlw] [C8 slw]);
        [ lia | unfold A_FK_LOCSZ; lia | lia | reflexivity | reflexivity | reflexivity | reflexivity | exact REST'
        | replace (ac_fr F + A_FK_LOC + Z.of_nat 32) with (ac_fr F + 64) by (unfold A_FK_LOC; lia); exact DL'
        | replace (ac_fr F + A_FK_LOC + Z.of_nat 64) with (ac_fr F + 96) by (unfold A_FK_LOC; lia); exact SL'
        | replace (shadow_of (ac_fr F) + 4 + Z.of_nat 4) with (shadow_of (ac_fr F) + 8) by lia; exact SH8'
        | replace (shadow_of (ac_fr F) + 4 + Z.of_nat 8) with (shadow_of (ac_fr F) + 12) by lia; exact SH12' ]. }
    assert (RCK : (if r =? 0 then 0 else 1) = rc_okZ r) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; reflexivity).
    rewrite RCK.
    eapply (A_tr_closeA.arm_clampQ_introA LIB LibRepA.hpA AI glob_shzA F RNG0 RNG 2%N (rc_okZ r) d00 d s
              T (AFrameWA.ascr_set424 X 2) hv sn st h2 fsv m00 m');
      [ unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (r =? 0); lia |].
    eapply (A38_kitA.endR38 AI glob_shzA F RNG0 RNG d00 d s m00 m' c T (AFrameWA.ascr_set424 X 2) hv sn st h2 fsv K);
      [ exact FPK | exact FP | exact ESP | exact AOK | exact MC' | exact FRC' | exact AFK'
      | eapply (ASpPres.presFA_trans AI F); [exact PR0| exact PR']
      | exact DI | exact MF | exact KB | exact FRM ].
  Qed.

  (** [a2A_tailA]: THE TAIL: from the join + 0x42d4 (trial text 17's continuation) at the opened invariant, the
      output's bytes in sc_out's block, the destLen local = dlen' and the sourceLen local = used with their shadow
      bytes cleared and the rest of the locals as the split left them, to the walk's post at the clamp entry *)
  Lemma a2A_tailA : forall (F : actxA) (RNG0 RNG : footprint) (m00 m : mem) (d00 d : DS) (s : PStateA) (c : vmc)
      (LA LBL : list ablk3) (errv : word) (two : bool) (n rcv dlen' slen' K : Z) (out : list Z) (p2 : aptrA) (A2 : Z)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (FR : bvmap 5 word) (fc : bv 32)
      (y1 s0 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x24 x28 x29 x30 x31 : word),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG -> fpk (ac_L F) RNG0 RNG ->
    MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG d s m c LA LBL errv ->
    (* target_run's frame (the contract's cells, word 496 = the op index), the locals but the two, the two locals,
       their shadow bytes cleared *)
    cells_size fsv = 104%nat ->
    rw_cells psegs m (ac_s1 F) (aframe_cells (ac_fr F) T (AFrameWA.ascr_set424 X 2) hv sn st h2 fsv) ->
    A_inllwA.loc_rest2A (ac_fr F) 32 8 4 64 8 8 m ->
    rw_cells psegs m (ac_fr F + 64) [C8 (wz dlen')] ->
    rw_cells psegs m (ac_fr F + 96) [C8 (wz (if two then slen' else n))] ->
    rw_cells psegs m (shadow_of (ac_fr F) + 8) [C1 (Z_to_bv 8 0)] ->
    rw_cells psegs m (shadow_of (ac_fr F) + 12) [C1 (Z_to_bv 8 0)] ->
    presFA AI F (winArmA F) m00 m ->
    (* the output: in sc_out's block, the pointer cell *)
    In (p2, A2, 16400) LA -> rw_cells psegs m AddrA.d_sc_out [C8 (wz (A2 + 16))] ->
    bytes_at psegs m (A2 + 16) (to_bytes out) -> Forall (fun b => 0 <= b < 256) out -> zlength out <= 16384 ->
    -2^31 <= rcv < 2^31 -> (rcv = 0 -> dlen' = zlength out) -> 0 <= dlen' <= 16384 ->
    0 <= n < 2^31 -> 0 <= (if two then slen' else n) < 2^64 ->
    (* the model *)
    dinv d -> mf K d00 d -> 0 <= K -> 239 * (K + 2) <= ARM_OUT_MAX -> d_out_bytes d + 478 < 2^63 ->
    0 < zlength (d_prog d) -> d_pc d <= d_fe d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV -> frm0 fc ->
    implMDA RNG (A2_modelA.s2A_tailM RESV two n (rcv, out, dlen', slen') d) s
      (A_tr_closeA.arm_clampQA LIB LibRepA.hpA AI glob_shzA F RNG0 2%N d00 m00 T sn st fsv (wz (ac_gp F)) (wz RATP_A)
         s0)
      (* r2 (R2-HAND): the join's registers (my walk's a2A_d1 / a2A_r0 continuation): a0 = rc, s2 = n, s4 = the flag,
         s5 = &sourceLen = FB + 96; s6 = SHB, s7 = the fake frame's shadow, s9 = V + 576, s10 = V, s11 = V + 192 fixed;
         s8 free *)
      (MS (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 s0 (wz (ac_s1 F)) (wz rcv) x11 x12 x13 x14 x15 x16 x17
               (wz n) x19 (wz (Z.b2z two)) (wz (ac_fr F + 96)) (wz SHB) (wz (Z.shiftr (ac_fr F) 3 + SHB)) x24
               (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) x28 x29 x30 x31)
          FR (wz A_A02_walk.A2_JOIN) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG0 RNG m00 m d00 d s c LA LBL errv two n rcv dlen' slen' K out p2 A2 T X hv sn st h2 fsv FR fc
           y1 s0 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x24 x28 x29 x30 x31
           AOK ESP FP FPLE MO FSV FRC REST DL SL SH8 SH12 PR0 IN2 SCO OUTB OUTR OUTL RCR EDL DLR NR UR
           DI MF K0 KB OB PLP PCFE ARS FRM.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM & VAB
                       & SMF0 & SMF32 & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    destruct VFK as (cf & INF & VSZ).
    destruct (A_inllwA.fk_geomA F AOK ESP) as (AMB & FSH & SHR & FBL & S1R).
    assert (FS : 1128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    assert (WVA : forall a, winVA F a -> winArmA F a)
      by (intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia).
    assert (S0 : 0 <= ac_s1 F) by (clear - S1R; lia).
    assert (S1H : ac_s1 F + 704 <= 2 ^ 47) by (clear - S1R; lia).
    set (used := if two then slen' else n) in *.
    set (XX := AFrameWA.ascr_set424 X 2) in *.
    set (frame := aframe_cells (ac_fr F) T XX hv sn st h2 fsv) in *.
    assert (FSZ : Z.of_nat (cells_size frame) = 704)
      by (subst frame; rewrite (aframe_cells_size _ _ _ _ _ _ _ _ FSV); reflexivity).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RTC & SZS & SW & SZV & GLOB & VH & PEN).
    fold (LBa F LA LBL) in HP.
    destruct (a2_rngsA F RNG AOK ESP FP) as (R64 & R96 & RS8 & RS12 & R104 & R448 & R496 & RIMG).
    (* ---- sc_out's block: a live heap block, apart from the fake region (HEAPFK) and from target_run's fake frame ---- *)
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact IN2).
    pose proof (blkA_range AI _ _ _ F LA LBL m (p2, A2, 16400) HP IN2L) as (B2K & _ & B2T).
    unfold ab3_addr, ab3_size in B2K, B2T. cbn [fst snd] in B2K, B2T.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B2K.
    assert (B2L : AddrA.img_hi <= A2 /\ A2 + 16400 <= ATOP) by (clear - B2K AL; lia).
    pose proof (In_LBa_l F LA LBL (p2, A2, 16400) IN2L) as IN2B. unfold to_ablock in IN2B. cbn [fst snd] in IN2B.
    pose proof (HEAPFK _ _ _ _ _ _ _ _ HP IN2B) as FK2.
    pose proof (In_LBa_fk F LA LBL _ INF) as INVF.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INVF IN2B
                  ltac:(discriminate)) as DV2.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size fst snd] in DV2.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & _ & _ & _ & _ & FKL1 & FKL2).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INVF) as (VB0 & _ & VBB).
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size fst snd] in VB0, VBB.
    assert (DL0' : 0 <= zlength out) by (zl2t; lia).
    assert (OLe : Z.of_nat (length out) <= 16384) by (zl2t; lia).
    (* what the notes' write set leaves alone: image cells apart from stdout's FILE and buffer; the output's bytes *)
    assert (NWD : forall A0 n0, AddrA.img_lo <= A0 -> A0 + n0 <= AddrA.img_hi -> 0 <= n0 ->
                    A0 + n0 <= RSTDOUT \/ RSTDOUT + 232 <= A0 -> A0 + n0 <= RSTDOUT_BUF \/ RSTDOUT_BUF + 1024 <= A0 ->
                    disjoint_from (A_nsiteS.noteWA F (ac_s1 F)) A0 n0).
    { intros A0 n0 H1 H2 H3 H4 H5.
      unfold A_nsiteS.noteWA, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ.
      cbn [disjoint_from]. rewrite !shadow_of_div.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI, SHB, V_A, A_V_OFF in *.
      clear - H1 H2 H3 H4 H5 FKL1 FKL2 VB0 AL AH ALO ALS S1R. repeat split; try exact I; Z.div_mod_to_equations; lia. }
    assert (NWB : disjoint_from (A_nsiteS.noteWA F (ac_s1 F)) (A2 + 16) (Z.of_nat (length out))).
    { unfold A_nsiteS.noteWA, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *.
      cbn [disjoint_from]. rewrite !shadow_of_div.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI, SHB, V_A, A_V_OFF, A_V_SIZE in *.
      clear - FK2 B2K B2L OLe DV2 VB0 FKL1 FKL2 AL AH ALO ALS AAB AB47 FS S1R.
      repeat split; try exact I; Z.div_mod_to_equations; lia. }
    (* ==== a2A_join: s3 = rc ; a4 = the word at sourceLen ; a0 = V ; a1 = the format ; a2 = the flag ; a3 = n ;
            a5 = rc ; jal dsl_note ==== *)
    unfold A2_modelA.s2A_tailM. cbv beta iota zeta. fold used.
    apply A_zallocA.implMDA_prefix.
    eapply (A_A02_walk.a2A_join FR fc (ac_s1 F) (V_A F) (ac_fr F) _ RNG m (wz rcv) (wz used));
      [ exact AMB | exact SL | exact R96 | ].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    (* ==== the note (NOTE) ==== *)
    set (l1 := A2_modelA.s2A_line two n used rcv) in *.
    destruct (a2_line_okA two n used rcv) as [LL1 LB1]. fold l1 in LL1, LB1.
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (NOTE F RNG d s m c LA LBL errv
                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zfmts.ZF_uncompress_two l1
                [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i (if two then 1 else 0);
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_lu n;
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_lu used;
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i rcv]
                A_A02_walk.A2_FMT_nA (ac_s1 F) []);
        [ exact AOKs | exact FP | exact MO | exact SMF0 | exact SMF3
        | unfold A_nsiteS.NOTE_STACK_A, ARM_STACK_A in *; lia
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength; cbn [length Z.of_nat]; lia
        | clear - A32 ESPn; Z.div_mod_to_equations; lia
        | cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil; lia
        | vm_compute; reflexivity
        | cbn [A_nsiteS.args_staticA app]; refine (conj _ (conj _ (conj _ (conj _ I)))); cbn [A_nsiteS.arg_staticA];
          [ destruct two; cbn [Z.b2z]; (split; [lia| vm_compute; reflexivity])
          | split; [lia| rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.MState.unsigned_lit by lia; reflexivity]
          | split; [exact UR| rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.MState.unsigned_lit by (clear - UR; lia); reflexivity]
          | split; [exact RCR| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply A_copyTA.mod64_mod32CT] ]
        | unfold l1, A2_modelA.s2A_line, nl;
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zlines12.zline_uncompress;
          [destruct two; lia| lia| exact UR| exact RCR]
        | vm_compute; reflexivity
        | exact LL1 | exact LB1
        | lia | exact FRM ]. }
    cbv beta. intros [[] d6] sN6 RNG6 ms6 [FPLE6 NP6].
    destruct NP6 as (q0 & q1 & q2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & FR6 & fc6 & m6 & -> & FRM6
                     & ED6 & MO6 & PR56 & MU56 & WM56 & KP56).
    cbn [snd] in ED6, MO6 |- *. subst d6.
    change (A_nsiteS.vnote_dA true l1 d) with (vnote_d true l1 d) in *.
    set (d6 := vnote_d true l1 d) in *.
    assert (MF6 : mf (K + 1) d00 d6).
    { eapply mf_trans; [exact MF| exact (vnote_d_mf true l1 d ltac:(zl2t; lia) PCFE)| lia| lia]. }
    assert (DI6 : dinv d6) by exact (vnote_d_dinv true l1 d ltac:(zl2t; lia) ltac:(lia) DI).
    pose proof (ArmKitM1A.vnote_d_pcfe true l1 d) as (P6e & F6e & O6e).
    change (vnote_d true l1 d) with d6 in P6e, F6e, O6e.
    assert (PC6 : d_pc d6 <= d_fe d6) by (rewrite P6e, F6e; exact PCFE).
    assert (OB6 : d_out_bytes d6 + 239 < 2^63) by (rewrite O6e; zl2t; lia).
    assert (FPLE06 : fpk (ac_L F) RNG0 RNG6)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE| exact FPLE6]).
    assert (FP6 : fpA F RNG6) by exact (AFpZoneA.fpA_fpk AI F RNG RNG6 RNG _ _ m AOKs HP FPLE6 FP).
    destruct (a2_rngsA F RNG6 AOK ESP FP6) as (R64_6 & R96_6 & RS8_6 & RS12_6 & R104_6 & R448_6 & R496_6 & RIMG6).
    (* ---- at m6: the locals (the note keeps the callers' frames), target_run's frame (at or above sp), sc_out's
            pointer and the output (outside the note's write set) ---- *)
    assert (KX56 : forall a, ac_fr F + 32 <= a < ac_fr F + 480 \/ shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60 ->
                     m6 (Mem.wa a) = m (Mem.wa a))
      by (intros a Ha; exact (A_inllwA.loc_keepVA AI F m m6 a AOKs PR56 Ha)).
    assert (REST6 : A_inllwA.loc_rest2A (ac_fr F) 32 8 4 64 8 8 m6)
      by exact (A_inllwA.loc_rest2_keepVA AI F 32 8 4 64 8 8 m m6 AOKs ltac:(lia) ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia)
                  ltac:(lia) PR56 REST).
    assert (DL6 : rw_cells psegs m6 (ac_fr F + 64) [C8 (wz dlen')]).
    { eapply A_hsiteA.rw_cells_agreeA; [exact DL|]. intros a Ha. apply KX56. left. cbn in Ha. lia. }
    assert (SL6 : rw_cells psegs m6 (ac_fr F + 96) [C8 (wz used)]).
    { eapply A_hsiteA.rw_cells_agreeA; [exact SL|]. intros a Ha. apply KX56. left. cbn in Ha. lia. }
    assert (SH8_6 : rw_cells psegs m6 (shadow_of (ac_fr F) + 8) [C1 (Z_to_bv 8 0)]).
    { eapply A_hsiteA.rw_cells_agreeA; [exact SH8|]. intros a Ha. apply KX56. right. cbn in Ha. lia. }
    assert (SH12_6 : rw_cells psegs m6 (shadow_of (ac_fr F) + 12) [C1 (Z_to_bv 8 0)]).
    { eapply A_hsiteA.rw_cells_agreeA; [exact SH12|]. intros a Ha. apply KX56. right. cbn in Ha. lia. }
    assert (FRC6 : rw_cells psegs m6 (ac_s1 F) frame).
    { eapply A_hsiteA.rw_cells_agreeA; [exact FRC|]. intros a Ha. rewrite FSZ in Ha. apply KP56. clear - Ha S1R. lia. }
    assert (SCO6 : rw_cells psegs m6 AddrA.d_sc_out [C8 (wz (A2 + 16))]).
    { eapply rw_cells_transport; [exact SCO| exact MU56| exact WM56|]. apply NWD; cbn; lia. }
    assert (OUT6 : bytes_at psegs m6 (A2 + 16) (to_bytes out)).
    { eapply bytes_at_transport; [exact OUTB| exact MU56|]. unfold to_bytes; rewrite length_map. exact NWB. }
    assert (PR06 : presFA AI F (winArmA F) m00 m6).
    { eapply (ASpPres.presFA_trans AI F); [exact PR0|].
      eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR56| exact WVA]. }
    pose proof MO6 as (_ & _ & _ & _ & _ & HP6 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI6 & _).
    fold (LBa F LA LBL) in HP6.
    destruct (A_A02_head.a2_slotsA m6 (ac_s1 F) (ac_fr F) T XX hv (afhi_cells sn st h2 fsv) FRC6)
      as (_ & C104_6 & C448_6 & _ & _).
    assert (RO6 : rng RNG6 AddrA.d_sc_out 8)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RIMG6| lia| lia]).
    (* ==== a2A_n: rc not 0 (or dlen above 16384) -> + 0x4340 | dsl_report(V, the label, 0, sc_out, dlen) ==== *)
    apply A_zallocA.implMDA_prefix.
    eapply (A_A02_walk.a2A_n FR6 fc6 (ac_s1 F) (V_A F) (ac_fr F) _ RNG6 m6 rcv dlen' (A2 + 16));
      [ exact RCR | clear - DLR; lia | exact AMB | exact S0 | exact S1H
      | exact C104_6 | exact DL6 | exact C448_6 | exact SCO6
      | exact R104_6 | exact R64_6 | exact R448_6 | exact RO6 | | ].
    - (* ======== rc not Z_OK: the model skips the report and keep; the end ======== *)
      intros RF' z10 z14.
      assert (RN : rcv <> 0) by (destruct RF' as [X0|X0]; [exact X0| exfalso; clear - X0 DLR; lia]).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      replace ((rcv =? Z_OK) && (dlen' <=? Z.of_N SC_OUT))%bool with false
        by (symmetry; apply andb_false_intro1; apply Z.eqb_neq; exact RN).
      apply A_hsiteA.implMDA_bindD_cps. apply A_hsiteA.implMDA_retD'.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbn [fst snd].
      apply A_hsiteA.implMDA_retD'.
      eapply (a2A_finA F RNG0 RNG6 m00 m6 d00 d6 sN6 _ LA LBL errv rcv (K + 1) (Z_to_bv 8 0) (Z_to_bv 8 0)
                (wz dlen') (wz used) T X hv sn st h2 fsv);
        [ exact AOK | exact ESP | exact FP6 | exact FPLE06 | exact MO6 | exact FSV | exact FRC6 | exact REST6
        | exact DL6 | exact SL6 | exact SH8_6 | exact SH12_6 | exact PR06 | exact RCR | exact FRM6 | exact DI6
        | exact MF6 | clear - KB; lia ].
    - (* ======== rc = Z_OK, dlen at most SC_OUT: dsl_report, keep at K_RAW, the end ======== *)
      intros R0 DLE. subst rcv. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      pose proof (EDL eq_refl) as EDL0. subst dlen'.
      replace ((0 =? Z_OK) && (zlength out <=? Z.of_N SC_OUT))%bool with true
        by (symmetry; apply andb_true_intro; split; [reflexivity| apply Z.leb_le; change (Z.of_N SC_OUT) with 16384; exact DLE]).
      (* the output's slice as dsl_report takes it (the kit's A_inllwA.slice_anyA) *)
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p2 A2 16400 HP6 IN2B)
        as (_ & (_ & _ & _ & A216) & _).
      assert (SA1 : A2 <= A2 + 16) by lia.
      assert (SA2 : (A2 + 16) mod 8 = 0) by (clear - A216; Z.div_mod_to_equations; lia).
      assert (SA4 : A2 + 16 + zlength out <= A2 + 16400) by (clear - OUTL; lia).
      assert (SA5 : A2 + 16 + 8 <= A2 + 16400) by lia.
      destruct (A_inllwA.slice_anyA AI _ _ _ _ m6 _ _ _ (A2 + 16) (zlength out) HP6 IN2B SA1 SA2 DL0' SA4 SA5)
        as (SZo & Ro & Ros).
      (* ==== dsl_report(V, the label, 0, sc_out, dlen) (REPORT) ==== *)
      apply A_hsiteA.implMDA_bindD_cps. apply A_hsiteA.implMDA_bindD_cps.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (REPORT F RNG6 d6 sN6 m6 _ LA LBL errv (DslBytes.s "  out"%string) out A_A02_walk.A2_STR_oA (A2 + 16) 0
                  (ac_s1 F) (wz 0));
          [ exact AOKs | exact FP6 | exact MO6 | exact SMF0 | exact SMF3
          | unfold A_nsiteS.NOTE_STACK_A, ARM_STACK_A in *; lia
          | clear - ESPn; lia
          | clear - A32 ESPn; Z.div_mod_to_equations; lia
          | vm_compute; reflexivity
          | vm_compute; discriminate
          | lia
          | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.MState.unsigned_lit by lia; reflexivity
          | exact OUTR
          | exact OUT6
          | intros _; exact SZo
          | clear - B2L; lia
          | clear - B2L AH OUTL; lia
          | left; clear - B2L S1R OUTL; lia
          | exact Ro
          | exact Ros
          | exact OB6
          | exact FRM6 ]. }
      cbv beta. intros [[] d7] s7' RNG7 ms7 [FPLE7 NP7].
      destruct NP7 as (r0 & r1 & r2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & r3 & r4 & r5 & r6 & FR7 & fc7 & m7 & -> & FRM7
                       & ED7 & MO7 & PR67 & MU67 & WM67 & KP67).
      cbn [snd] in ED7, MO7 |- *. subst d7.
      set (l2 := report_line (DslBytes.s "  out"%string) 0 out) in *.
      change (A_nsiteS.vnote_dA true l2 d6) with (vnote_d true l2 d6) in *.
      set (d7 := vnote_d true l2 d6) in *.
      pose proof (A_rsiteA.rpt_line_length (DslBytes.s "  out"%string) 0 out ltac:(vm_compute; discriminate)) as LL2.
      fold l2 in LL2.
      assert (MF7 : mf (K + 2) d00 d7).
      { replace (K + 2) with (K + 1 + 1) by lia.
        eapply mf_trans; [exact MF6| exact (vnote_d_mf true l2 d6 ltac:(zl2t; exact (proj2 LL2)) PC6)| lia| lia]. }
      assert (DI7 : dinv d7) by exact (vnote_d_dinv true l2 d6 ltac:(zl2t; exact (proj2 LL2)) OB6 DI6).
      pose proof (ArmKitM1A.vnote_d_pcfe true l2 d6) as (P7e & F7e & _).
      change (vnote_d true l2 d6) with d7 in P7e, F7e.
      assert (PC7 : d_pc d7 <= d_fe d7) by (rewrite P7e, F7e; exact PC6).
      assert (PG7 : d_prog d7 = d_prog d) by (rewrite (mf_prog _ _ _ MF7), (mf_prog _ _ _ MF); reflexivity).
      assert (FPLE07 : fpk (ac_L F) RNG0 RNG7)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE06| exact FPLE7]).
      assert (FP7 : fpA F RNG7) by exact (AFpZoneA.fpA_fpk AI F RNG6 RNG7 RNG _ _ m AOKs HP FPLE7 FP6).
      destruct (a2_rngsA F RNG7 AOK ESP FP7) as (R64_7 & R96_7 & RS8_7 & RS12_7 & R104_7 & R448_7 & R496_7 & RIMG7).
      (* ---- at m7: the locals, the frame, sc_out's pointer, the output ---- *)
      assert (KX67 : forall a, ac_fr F + 32 <= a < ac_fr F + 480 \/ shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60 ->
                       m7 (Mem.wa a) = m6 (Mem.wa a))
        by (intros a Ha; exact (A_inllwA.loc_keepVA AI F m6 m7 a AOKs PR67 Ha)).
      assert (REST7 : A_inllwA.loc_rest2A (ac_fr F) 32 8 4 64 8 8 m7)
        by exact (A_inllwA.loc_rest2_keepVA AI F 32 8 4 64 8 8 m6 m7 AOKs ltac:(lia) ltac:(unfold A_FK_LOCSZ; lia)
                    ltac:(lia) ltac:(lia) PR67 REST6).
      assert (DL7 : rw_cells psegs m7 (ac_fr F + 64) [C8 (wz (zlength out))]).
      { eapply A_hsiteA.rw_cells_agreeA; [exact DL6|]. intros a Ha. apply KX67. left. cbn in Ha. lia. }
      assert (SL7 : rw_cells psegs m7 (ac_fr F + 96) [C8 (wz used)]).
      { eapply A_hsiteA.rw_cells_agreeA; [exact SL6|]. intros a Ha. apply KX67. left. cbn in Ha. lia. }
      assert (SH8_7 : rw_cells psegs m7 (shadow_of (ac_fr F) + 8) [C1 (Z_to_bv 8 0)]).
      { eapply A_hsiteA.rw_cells_agreeA; [exact SH8_6|]. intros a Ha. apply KX67. right. cbn in Ha. lia. }
      assert (SH12_7 : rw_cells psegs m7 (shadow_of (ac_fr F) + 12) [C1 (Z_to_bv 8 0)]).
      { eapply A_hsiteA.rw_cells_agreeA; [exact SH12_6|]. intros a Ha. apply KX67. right. cbn in Ha. lia. }
      assert (FRC7 : rw_cells psegs m7 (ac_s1 F) frame).
      { eapply A_hsiteA.rw_cells_agreeA; [exact FRC6|]. intros a Ha. rewrite FSZ in Ha. apply KP67. clear - Ha S1R. lia. }
      assert (SCO7 : rw_cells psegs m7 AddrA.d_sc_out [C8 (wz (A2 + 16))]).
      { eapply rw_cells_transport; [exact SCO6| exact MU67| exact WM67|]. apply NWD; cbn; lia. }
      assert (OUT7 : bytes_at psegs m7 (A2 + 16) (to_bytes out)).
      { eapply bytes_at_transport; [exact OUT6| exact MU67|]. unfold to_bytes; rewrite length_map. exact NWB. }
      destruct (A_A02_head.a2_slotsA m7 (ac_s1 F) (ac_fr F) T XX hv (afhi_cells sn st h2 fsv) FRC7)
        as (_ & C104_7 & _ & _ & _).
      assert (RO7 : rng RNG7 AddrA.d_sc_out 8)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RIMG7| lia| lia]).
      (* ==== a2A_r: keep's arguments ==== *)
      apply A_zallocA.implMDA_prefix.
      eapply (A_A02_walk.a2A_r FR7 fc7 (ac_s1 F) (V_A F) (ac_fr F) _ RNG7 m7 (zlength out) (A2 + 16));
        [ exact AMB | exact S0 | exact S1H | exact C104_7 | exact DL7 | exact SCO7
        | exact R104_7 | exact R64_7 | exact RO7 |].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      (* ==== keep(V, K_RAW, sc_out, dlen) (KEEP) ==== *)
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (KEEP F RNG7 d7 s7' m7 _ LA LBL errv K_RAW out (A2 + 16) (p2, A2, 16400) (ac_s1 F) frame);
          [ exact AOKs | exact FP7 | exact MO7 | exact DI7 | rewrite PG7; exact PLP | exact PC7 | exact ARS | exact FRC7
          | rewrite FSZ; clear - ESPn; lia
          | clear - ESPn; lia
          | clear - A32 ESPn; Z.div_mod_to_equations; lia
          | unfold KILL_STACK_A, ARM_STACK_A in *; lia
          | left; reflexivity
          | exact OUTR
          | clear - DL0' OUTL; lia
          | exact OUT7
          | exact IN2L
          | unfold ab3_addr; cbn [fst snd]; lia
          | unfold ab3_addr, ab3_size; cbn [fst snd]; clear - OUTL; lia
          | unfold A_A02_walk.A2_X; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.MState.unsigned_lit by (cbn; lia); reflexivity
          | exact FRM7 ]. }
      cbv beta. intros [[] d8] sN8 RNG8 ms8 [FPLE8 KP8]. cbv beta iota delta [A_ksiteS.keepA_postA] in KP8.
      destruct KP8 as (ra8 & t08 & t18 & t28 & a08 & a18 & a28 & a38 & a48 & a58 & a68 & a78 & t38 & t48 & t58 & t68 & FR8 & fc8
                       & m8 & c8 & -> & FRM8 & MC8 & FRC8 & PR78 & DI8 & MF78 & WR8).
      cbn [snd] in MC8, DI8, MF78 |- *.
      (* ==== ret (rc_okZ 0): back at + 0x4340, the end ==== *)
      apply A_hsiteA.implMDA_retD'.
      replace (ret_pc (wz A_A02_walk.A2_X)) with (wz A_A02_walk.A2_X) by (apply bv_eq; vm_compute; reflexivity).
      destruct (proj1 (MemInvAc_iff LIB LibRepA.hpA AI glob_shzA F RNG8 d8 sN8 m8 c8) MC8) as (LA8 & LBL8 & errv8 & MO8).
      assert (FPLE08 : fpk (ac_L F) RNG0 RNG8)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE07| exact FPLE8]).
      assert (FP8 : fpA F RNG8) by exact (AFpZoneA.fpA_fpk AI F RNG7 RNG8 RNG _ _ m AOKs HP FPLE8 FP7).
      assert (KX78 : forall a, ac_fr F + 32 <= a < ac_fr F + 480 \/ shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60 ->
                       m8 (Mem.wa a) = m7 (Mem.wa a))
        by (intros a Ha; exact (A_inllwA.loc_keepVA AI F m7 m8 a AOKs PR78 Ha)).
      eapply (a2A_finA F RNG0 RNG8 m00 m8 d00 d8 sN8 c8 LA8 LBL8 errv8 0 (K + 2) (Z_to_bv 8 0) (Z_to_bv 8 0)
                (wz (zlength out)) (wz used) T X hv sn st h2 fsv);
        [ exact AOK | exact ESP | exact FP8 | exact FPLE08 | exact MO8 | exact FSV | exact FRC8
        | exact (A_inllwA.loc_rest2_keepVA AI F 32 8 4 64 8 8 m7 m8 AOKs ltac:(lia) ltac:(unfold A_FK_LOCSZ; lia)
                   ltac:(lia) ltac:(lia) PR78 REST7)
        | eapply A_hsiteA.rw_cells_agreeA; [exact DL7|]; intros a Ha; apply KX78; left; cbn in Ha; lia
        | eapply A_hsiteA.rw_cells_agreeA; [exact SL7|]; intros a Ha; apply KX78; left; cbn in Ha; lia
        | eapply A_hsiteA.rw_cells_agreeA; [exact SH8_7|]; intros a Ha; apply KX78; right; cbn in Ha; lia
        | eapply A_hsiteA.rw_cells_agreeA; [exact SH12_7|]; intros a Ha; apply KX78; right; cbn in Ha; lia
        | eapply (ASpPres.presFA_trans AI F); [exact PR06|];
          eapply (ASpPres.presFA_trans AI F); [eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR67| exact WVA]|];
          eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR78| exact WVA]
        | lia | exact FRM8 | exact DI8
        | replace (K + 2) with (K + 2 + 0) by lia;
          eapply mf_trans; [exact MF7| exact (A_libfullA.mf_of_mfA8 _ _ _ MF78)| lia| lia]
        | exact KB ].
  Qed.
End A2TailA.
