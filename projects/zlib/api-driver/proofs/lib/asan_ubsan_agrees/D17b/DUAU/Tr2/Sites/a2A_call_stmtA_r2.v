(*                      (                               ,                   ;         R3,    ,     ,    ,    ): AU SITE
   a2A_call_stmtA_r2, the r2 ASan+UBSan form of the 11-15 statement D17b/Both/DUA/Sp/A2_callS.v a2A_call_stmtA (           
   unreplayed edition, 0 replay lines): THE CALL POINT of arm 2 (uncompress), from dsl_flag's return to the arm's post, over
   [s2A_callM] (uncompress2's model under the zc hooks, then the note, the report and keep on success, the rc) and, as every r2
   inlined arm, the accounting. Carried to the AU vocabulary D17b/DUAU/Tr2 (ArmStmtA RE-DESIGN r4 be727230) and the AU kits
   D17b/DUAU/Tr2/Sp/{A_minvA, A_ksiteS}. Tree path D17b/DUAU/Tr2/Sites/a2A_call_stmtA_r2.v, module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.a2A_call_stmtA_r2.
   USE (AU_A02's top): Hypothesis a2A_call_stmtA_r2 : a2A_call_stmtA_r2_stmt RESV librep hp AI glob_shzA.
   r2 AU code (symbol + offset; my listing of target_run on the r2 AU pin 82286177):
   - +0x11cc .. +0x11dc: sd a0,0(s9) (dlen := dl at F + 64, s9 = slot 176(s1)) ; ld s5,56(s1) (s5 = F + 96) ; sd s2,0(s5)
     (slen := |inb|) ; mv a0,s10 ; jal dsl_flag. THIS statement starts at dsl_flag's return target_run+0x11e0 (a0 = two).
   - +0x11e0: a1 = sc_out (slot 424(s1) + 1216), a2 = sc_in (slot 440(s1) + 1192), s4 = two ; two = 0: j +0x2ab8 ;
     uncompress(sc_out, &dlen, sc_in, n) (jal at +0x2ac4) ; two = 1: uncompress2(sc_out, &dlen, sc_in, &slen) (jal at
     +0x1208, then j +0x2ac8). Both return to +0x2ac8: the note (dsl_note), then on rc = 0 and dlen' <= 16384 the report
     (dsl_report, "  out") and keep, +0x2b34 snez s4,s3 ; ld s5,368(s1) (s5 = F + 160 again), +0x2b3c re-poison the two
     locals' shadow (0xf8 at SB + 8, SB + 12), j +0x35e4 (the accounting tail), the join ArmStmtA.A_ARM_EXIT.
   CHANGES against the 11-15 text, all forced by r2's inlined arm (ArmStmtA RE-DESIGN r1 .. r4):
   - no dsl_step frame: the two locals destLen / sourceLen are target_run's fake-frame locals dlen37.i @ ac_fr F + 64 and
     slen38.i @ ac_fr F + 96 (ASpFrame layout; their pointers are the slots ta_dlen37 / ta_slen38 at s1 + 176 / s1 + 56),
     their shadow bytes SB + 8 / SB + 12 with SB = shadow_of (ac_fr F) (s7 of arm_regsA). So the 11-15 premises over F'
     (ablk F' (F' + 512), F' mod 64 = 0, its header, flag word and mapped shadow) and over dsl_step's frame cells at
     ac_sp F - 224 (entry_savesA) have no r2 object and are dropped; the sites' context is F itself (r2 arms call their
     sites at F, actx_okA_site), not push_fkA F (FKBa 3 F');
   - the locals band: [a2_scratchA] = ArmStmtA.pscratchA with the band [F + 32, F + 480) holding dl at F + 64 and |inb| at
     F + 96, and the band's shadow (ASpFrame.fkband_cells) with the two locals' bytes 0 (unpoisoned at the arm's entry
     +0x1144); the arm re-poisons them, so arm_postA's pscratchA holds at the join;
   - pslotsA F m and the arm statement's two RE-DESIGN premises (ac_s1 F = ac_sp F; ac_s1 F + 536 <= al_top), which the
     tail's slot loads (176 / 424 / 368(s1), the acct tail's 464(s1)) need; presFA over winArmA (11-15: winVA);
   - the model ends in DslRunD.accountD 2 and the post is r4's arm_postA F 2 d00 m00 gp tp s0 (the join, arm_regsA), so the
     arm statement's counter premises over d00 (d_n_ok / d_n_liberr / d_n_skip < d_budget, d_nbits = 0) are carried;
   - the machine state is the r2 register file at +0x11e0 (arm_regsA's fixed registers: sp, gp, tp, s1, s6 = 2, s7 = SB,
     s8 = 1, s10 = V, s11 = V + 576; s0 passed through; s2 = |inb|, s5 = F + 96, s9 = F + 64, a0 = two);
   - renames: AddrA -> AddrAU, DAImg -> DAUImg, Both/{DUA, D6A, AsanW, DslSpec} -> DUAU/Tr2, LIB (11-15's librepA instance)
     -> the free Section variable librep, LibRepA.hpA -> hp (      over the free librep).
   Statement only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateHead.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowA ShadowWrA ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZHooksD DslRunD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_ksiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require A2_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(** dsl_flag's return in arm 2 (the ra of [jal dsl_flag] at +0x11dc) *)
Definition A2_CALL_PC : Z := (addr! (AddrAU.f_target_run + 0x11e0)).

(** the model after dsl_flag: uncompress2's model under the zc hooks, then the tail (A2_modelA.s2A_bodyM's last two
    binds, with dl = Z.of_N of dsl_bounded's value); the 11-15 text *)
Definition s2A_callM {rcA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} (RESV : list (Z * Z)) (two : bool)
    (dl : Z) (inb : list Z) : MD PStateA aptrA zt zobj Z :=
  bindD (ZHooksD.zliftD (T:=zt) (H:=zobj) (amallocD RESV) afreeD ZHooksD.req_zc ZHooksD.G0
           (fun hk => InflateHead.uncompress2_hm ivar_16 hk dl inb (Prelim.zlength inb)))
        (fun r => A2_modelA.s2A_tailM RESV two (Prelim.zlength inb) r).

(** the locals band's shadow at the call point: ASpFrame.fkband_cells (56 bytes from shadow_of (ac_fr F) + 4) with the
    bytes of dlen37.i (index 4, SB + 8) and slen38.i (index 8, SB + 12) zero, as the arm's entry left them *)
Definition a2_band_sh : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cell :=
  firstn 4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells
  ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 0)
  :: firstn 3 (skipn 5 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells)
  ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 0)
  :: skipn 9 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells.
Lemma a2_band_sh_length : length a2_band_sh = 56%nat.
Proof. reflexivity. Qed.

(** the arms' scratch at the call point: ArmStmtA.pscratchA (r4) with the locals band holding dlen = dl at F + 64 and
    slen = n at F + 96, and its shadow [a2_band_sh] *)
Definition a2_scratchA (F : actxA) (m : mem) (dl n : Z) : Prop :=
  (exists j, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 64 j])
  /\ (exists j, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j])
  /\ (exists j, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j])
  /\ (exists j, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 32 j])
  /\ (exists j0 j1 j2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS)
                         [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 32 j0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz dl);
                          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 24 j1; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz n);
                          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 376 j2])
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 4) a2_band_sh
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1) 64
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1) 64
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2) 8
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2) 8
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3) 8
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3) 8
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) 32
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) 32.

Section A2CallS_r2.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  #[local] Abbreviation MINVO := (MemInvAo librep hp AI glob_shzA).

  (** THE STATEMENT: at dsl_flag's return (a0 = two) inside arm 2 at the context F, the invariant opened at LA / LBL / errv
      with the scratch blocks named, the slots, the call-point scratch (dl at F + 64, |inb| at F + 96, their shadow zero),
      the arm's writes so far inside winArmA, the staged input at sc_in's payload, the model's count so far from the arm's
      entry state d00, the class-2 slot and target_run's frame record: to the arm's post at the join *)
  Definition a2A_call_stmtA_r2_stmt : Prop :=
    forall (F : actxA) (RNG0 RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m00 m : mem)
           (d00 d : DS) (s : PStateA) (c : vmc) (LA LBL : list ablk3) (errv : word)
           (two : bool) (dl K : Z) (inb : list Z)
           (LA0 : list ablk3) (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z)
           (s0 : word) (FR : bvmap 5 word) (fc : bv 32)
           (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x28 x29 x30 x31 : word),
      actx_okA F -> ac_s1 F = ac_sp F ->
      ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) ->
      fpA F RNG0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG ->
      MINVO F RNG d s m c LA LBL errv ->
      LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
      (* the slots; the call-point scratch: the two locals and their shadow *)
      pslotsA F m -> a2_scratchA F m dl (Prelim.zlength inb) ->
      presFA AI F (winArmA F) m00 m ->
      (* the staged input at sc_in's payload; dl *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m (A1 + 16) (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb ->
      Prelim.zlength inb <= 8192 ->
      0 <= dl <= 16384 ->
      (* the model: the count so far from the arm's entry state; the arm statement's counters at the entry *)
      dinv d -> arm_room d00 -> A_ksiteS.mfA K d00 d -> 0 <= K <= 11 ->
      0 < Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d00) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_ok d00 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d00 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_liberr d00 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d00 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_skip d00 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d00 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_nbits d00 = 0 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      (* ArmStmtA's class-2 slot (uncompress2's own frame) and target_run's frame record, both from the arm's entry *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 2 ->
      trrec_okA (ac_L F) m00 (ac_sp F) (bv_unsigned s0) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
        (bindD (s2A_callM RESV two dl inb) (fun r => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.accountD 2 r) d) s
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG'
           /\ arm_postA librep hp AI glob_shzA F 2%N d00 m00 (wz (ac_gp F)) (wz RATP_A) s0 r s' RNG' ms')
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 s0 (wz (ac_s1 F))
              (wz (Z.b2z two)) x11 x12 x13 x14 x15 x16 x17
              (wz (Prelim.zlength inb)) x19 x20 (wz (ac_fr F + 96)) (wz 2)
              (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F))) (wz 1) (wz (ac_fr F + 64))
              (wz (V_A F)) (wz (V_A F + 576)) x28 x29 x30 x31)
           FR (wz A2_CALL_PC) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
End A2CallS_r2.
