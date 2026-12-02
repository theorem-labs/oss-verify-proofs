(*                      (                                   ;                    / route          ): the AU edition of
   the 11-15 Both D17b/Both/DUA/Sp/A_stgHA.v (      unreplayed copy, 0 replay lines), names kept (   ), by the Both route:
   port_r4 +            , retarget_r5 +             (                         ). The route holds because the AU r2
   stage_bytes is EQUAL up to addresses to the 11-15 Both asan-ubsan build's (288 bytes, 72 instructions; its walked callees
   dsl_u8 / dsl_hget / dsl_fill / dsl_take differ only in auipc low halves that resolve to the same symbol + offset;
   __asan_memcpy is the runtime contract asan_memcpy_run6aF). The stale absolute addresses the 11-15 comments kept (an
   older listing) are written as symbol + offset (comments only).
   CHANGE (                  , way (B) as          's placed ASan A_stgHA and the placed AU A_wantinfWA): the Require of
   A_tr_IA is OUT (on r2 its labels are dsl_step offsets, inlined into target_run on AU); its image-free checkNA /
   checkNA_sound / i1_vA / set_pc_idIA stand below verbatim. A_u8FW's dsl_u8_specA is the placed
   Sites.dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof (port rule). *)
(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                              3 border Require(s) re-pointed at the twin's D17b/ texts, 3 line(s) changed; nothing else differs *)
(* b6 (                ), seat of               the both twin of                  (template md5         ), RE-WALKED on the both listing (stage_bytes + 0x0 .. + 0x58, stage_bytes + 0x0 .. stage_bytes + 0x58, B l.90727-     ): the head of stage_bytes(V, D, cap, kind) *)
(*         (ASan stage site,           ): stage_bytes' head. THE BOTH CODE: the prologue (frame 48: ra / s0 .. s3
   saved as on ASan; s0 = D, s1 = cap, s2 = V, s3 = kind: ASan had s0 = cap, s1 = D, s3 = the shadow base and kind
   left in a3), then dsl_choice(3) as ONE CALL of dsl_u8 (ASan read the byte inline behind V's shadow checks; the
   both head reads no shadow itself and loads no shadow base), clang's `byte % 3`, then the three-way dispatch:
   pick 1 -> + 0xcc (dsl_take), pick 2 -> + 0x88 (two dsl_u8 calls, the filler), pick 0 -> + 0x58 (dsl_hget).
   dsl_u8's contract (Both/DUA/Sp/dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof, seat s5's walk) is applied at sp - 48, so the lemma asks 64
   bytes of stack (ASan 48) and its window is V's pc and [sp - 64, sp). The tails are A_stgPA. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes.
Import -(notations) DslBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_u16.   (* image-free models: u8 / u16 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import A_u16.

   (* dsl_u8_specA: the callee's statement (seat s5's walk) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_u8_specA_r2_proof.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(**           (                            ;                   , way (B) as          's placed ASan A_stgHA and the placed AU
    A_wantinfWA): the Require of A_tr_IA is OUT (on r2 its labels are offsets of dsl_step, which the AU build inlines into
    target_run). Its four IMAGE-FREE names stand here VERBATIM from the 11-15 Both D17b/Both/DUA/Sp/A_tr_IA.v l.55-68:
    brute-force check of a byte identity (U_tr_I's); the cursor after one byte; set_pc at the pc is the identity *)
Fixpoint checkNA (k : nat) (f : Z -> bool) : bool := match k with O => true | S k' => f (Z.of_nat k') && checkNA k' f end.
Lemma checkNA_sound : forall k f, checkNA k f = true -> forall b, 0 <= b < Z.of_nat k -> f b = true.
Proof.
  induction k as [|k IH]; intros f H b Hb; [lia|]. cbn [checkNA] in H. apply andb_prop in H. destruct H as [H1 H2].
  destruct (Z.eq_dec b (Z.of_nat k)) as [->|NE]; [exact H1|]. apply (IH f H2). lia.
Qed.

Definition i1_vA (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc v).

Lemma set_pc_idIA : forall v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_pc v) = v.
Proof. intros []. reflexivity. Qed.

Definition A_STG : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_stage_bytes.                          (** stage_bytes + 0x0 *)
Definition A_STG_HGET : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_stage_bytes + 0x58)).   (** stage_bytes + 0x58: pick 0: dsl_hget *)
Definition A_STG_FILL : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_stage_bytes + 0x88)).   (** stage_bytes + 0x88: pick 2 (or dsl_hget's miss): the filler *)
Definition A_STG_TAKE : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_stage_bytes + 0xcc)).   (** stage_bytes + 0xcc: pick 1: dsl_take *)

Section HeadA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  Lemma stg_headA : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (sp vA lo D cap kind : Z) (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc)
      (P : list byte) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) P -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pre vA v P ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo sp -> lo + 64 <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= lo ->
    (sp <= vA \/ vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE <= sp - 64) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v <= lo -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= vA ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (sp - lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of vA) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v)) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v))) ->
    0 <= D < 2^64 -> 0 <= cap < 2^64 -> 0 <= kind < 2^64 ->
    (forall (pick : Z) (pc' : Z) (m' : mem) (junk : list byte) (y1 y10 y11 y12 y13 y14 y15 : word),
       pick = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_val v P mod 3 ->
       pc' = (if pick =? 1 then A_STG_TAKE else if pick =? 2 then A_STG_FILL else A_STG_HGET) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' vA (i1_vA v) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) P -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (sp - 48) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (sp - 48) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 junk; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x19; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x18; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x9; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x8; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x1] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(vA + 16, vA + 24); (sp - 64, sp)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (sp - 48)) x3 x4 x5 x6 x7 (wz D) (wz cap) y10 y11 y12 y13 y14 y15 x16 x17
                                 (wz vA) (wz kind) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz pc') fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz D) (wz cap) (wz kind) x14 x15 x16 x17 x18 x19
                              x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A_STG) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros until x31.
    intros V PB MI PRE ST LO LOA SEPV SEPP PLP SHB0 SZV SZP RV RP VIM FIMG FST FV FVS FP FPS DR CR KR K.
    unfold A_STG, A_STG_TAKE, A_STG_FILL, A_STG_HGET in *.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (@ATOP_lo rc) as ALO.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (u8_val_range v P) as BR.
    pose proof SHB0 as [GOT SHV].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHGOT,
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR in GOT, SHV.
    assert (N81 : nshz vA 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((vA + 648 - 1) / 8 - vA / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    assert (SV1 : Z.shiftr vA 3 + SHB + 81 <= sp - 64).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr vA 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    pose proof (munch_refl [(sp - 48, sp)] m) as MU0. pose proof (wmono_refl psegs m) as WM0.
    (* what the frame's stores would drop: hidden, and carried to the callee's entry by MU0 *)
    assert (Vh : id (VAT psegs m vA v)) by exact V. assert (PBh : id (u8ro psegs m (mv_prog v) P)) by exact PB.
    let T1 := type of GOT in let T2 := type of SHV in
    assert (GOTh : id T1) by exact GOT; assert (SHVh : id T2) by exact SHV.
    assert (SZVh : id (shz0 psegs m vA 648)) by exact SZV.
    assert (SZPh : id (shz psegs m (mv_prog v) (mv_prog_len v))) by exact SZP.
    clear V PB GOT SHV SHB0 SZV SZP.
    (* the prologue: add sp,-48 ; sd ra,40 ; sd s0,32 ; sd s1,24 ; sd s2,16 ; sd s3,8 *)
    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep.
    (* mv s3,a3 ; mv s1,a2 ; mv s0,a1 ; mv s2,a0 ; jal dsl_u8 *)
    zstep. zstep. zstep. zstep. zstep.
    unfold id in Vh, PBh, GOTh, SHVh, SZVh, SZPh.
    lazymatch goal with M : munch _ m ?mf, W : wmono _ m ?mf |- _ =>
      rename M into MU1; rename W into WM1;
      assert (V1 : VAT psegs mf vA v)
        by (unfold VAT in *; eapply rw_cells_transport; [exact Vh| exact MU1| exact WM1|]; rewrite vcells_size; cbn;
            unfold VSIZE; lia);
      assert (PB1 : u8ro psegs mf (mv_prog v) P)
        by (unfold u8ro in PBh |- *; eapply bytes_at_transport; [exact PBh| exact MU1| cbn; lia]);
      assert (SHB1 : shbase_ok psegs mf)
        by (split; [eapply rw_cells_transport; [exact GOTh| exact MU1| exact WM1| cbn]
                   | eapply rw_cells_transport; [exact SHVh| exact MU1| exact WM1| cbn]];
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHGOT,
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR; clear - LO LOA ALO; lia);
      assert (SZV1 : shz0 psegs mf vA 648)
        by (unfold shz0 in SZVh |- *; rewrite N81 in SZVh |- *; unfold shadow_of in *; unfold u8ro in *;
            eapply bytes_at_transport; [exact SZVh| exact MU1| rewrite repeat_length; cbn; lia]);
      assert (SZP1 : shz psegs mf (mv_prog v) (mv_prog_len v))
    end.
    { destruct SZPh as (r & LAST & SZU). exists r. split; [exact LAST|]. unfold u8ro in *.
      assert (NBv : Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r))
                    = (mv_prog v + mv_prog_len v - 1) / 8 - mv_prog v / 8 + 1).
      { unfold shz_bytes, nshz. rewrite length_app, repeat_length. cbn [length].
        rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
      eapply bytes_at_transport; [exact SZU| exact MU1|]. cbn [disjoint_from]. rewrite NBv.
      unfold shadow_of, amem_rng, SHB, HIGHMEM_LO in *. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      split; [| exact I]. Z.div_mod_to_equations. lia. }
    clear Vh PBh GOTh SHVh SZVh SZPh.
    assert (LO' : lo + 16 <= sp + -48) by lia.
    assert (SEPV' : sp + -48 <= vA \/ vA + 648 <= sp + -48 - 16) by lia.
    assert (FST' : rng RNG lo (sp + -48 - lo)) by (eapply rng_sub'; [exact FST| lia]).
    lazymatch goal with FRf : rw_cells psegs _ (sp + -48) _ |- _ => rename FRf into FR1 end.
    eapply evtF_cut;
      [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof RNG (sp + -48) vA v P lo);
       try eassumption; unfold VSIZE; lia|].
    cbv beta. intros ms2 (u1 & u11 & u12 & u13 & u14 & u15 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2
                          & SHB2 & SZV2 & SZP2).
    rewrite (ret_pc_even (addr! (AddrAU.f_stage_bytes + 0x2c))) by (cbn; lia).
    (* the frame's cells and the window at m2 *)
    lazymatch type of FR1 with rw_cells _ _ ?A ?cs =>
      assert (FR2 : rw_cells psegs m2 A cs) by (eapply rw_cells_transport; [exact FR1| exact MU2| exact WM2| cbn; lia]) end.
    assert (MU : munch [(vA + 16, vA + 24); (sp - 64, sp)] m m2)
      by (eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]];
          unfold sub_fp; cbn [outside]; intros; lia).
    assert (WM : wmono psegs m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
    replace (sp + -48) with (sp - 48) in * by lia.
    (* the three exits hand back the same facts *)
    assert (KK : forall (pk0 pcx : Z) (w10 w11 w12 : word), pk0 = u8_val v P mod 3 ->
      pcx = (if pk0 =? 1 then addr! (AddrAU.f_stage_bytes + 0xcc)
             else if pk0 =? 2 then addr! (AddrAU.f_stage_bytes + 0x88) else addr! (AddrAU.f_stage_bytes + 0x58)) ->
      evtF psegs RNG Q (MS (mkR u1 (wz (sp - 48)) x3 x4 x5 x6 x7 (wz D) (wz cap) w10 w11 w12 u13 u14 u15 x16 x17
                                (wz vA) (wz kind) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           F (wz pcx) fc None m2 (seg_rom psegs))).
    { intros pk0 pcx w10 w11 w12 E1 E2.
      eapply (K pk0 pcx m2); [exact E1| exact E2| exact V2| exact PB2| exact MI2| exact ST2| exact FR2| exact SHB2
                             | exact SZV2| exact SZP2| exact MU| exact WM]. }
    clear K.
    (* zext.b a1,a0 ; li a2,171 ; mul ; srl 9 ; sll a2,a1,1 ; subw ; subw ; zext.b a0: clang's byte % 3 *)
    remember (u8_val v P) as X eqn:EX.
    do 8 zstep.
    lazymatch goal with |- context [wz (Z.land ?ee 255)] =>
      let ee' := eval pattern X in ee in
      lazymatch ee' with ?f _ =>
        let EQ := fresh "EQ" in
        assert (EQ : forall x, 0 <= x < 256 -> Z.land (f x) 255 = x mod 3)
          by (let xx := fresh "xx" in let Hxx := fresh "Hxx" in
              intros xx Hxx; apply Z.eqb_eq; apply (checkNA_sound 256 (fun x => Z.land (f x) 255 =? x mod 3));
              [vm_compute; reflexivity| exact Hxx]);
        replace (Z.land ee 255) with (X mod 3) by (symmetry; apply (EQ X); exact BR);
        clear EQ
      end
    end.
    pose proof (Z.mod_pos_bound X 3 ltac:(lia)) as M3.
    remember (X mod 3) as pk eqn:Epk.
    (* li a1,1 ; beq a0,a1 -> take *)
    zstep. zstep.
    destruct (Z.eq_dec pk 1) as [E1|N1].
    - first [brF_t Bx; try clear Bx | if_true].
      eapply (KK pk); [reflexivity| rewrite E1; vm_compute; reflexivity].
    - first [brF_f Bx; try clear Bx | if_false].
      (* bnez a0 -> the filler ; else dsl_hget *)
      zstep.
      destruct (Z.eq_dec pk 0) as [E0|N0].
      + first [brF_f By; try clear By | if_false].
        eapply (KK pk); [reflexivity| rewrite E0; vm_compute; reflexivity].
      + assert (E2 : pk = 2) by lia.
        first [brF_t By; try clear By | if_true].
        eapply (KK pk); [reflexivity| rewrite E2; vm_compute; reflexivity].
  Qed.
End HeadA.
