(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                      (                      ,                   ;               ): RETARGET: retarget_r3 changed nothing;
   decscan (   ) found ONE decimal image address, the 11-15            head in dsl_hget_specA's `try (change ..)` (the pc
   zstep leaves): it is now the AU value by name, (addr! (AddrAU.f_dsl_hget + 0x48)) = A_hgetA.A_HGET_LOOP, with the AddrEval
   import it needs. port_r3's NAME row put A_u8FW.dsl_u8_specA on the placed site Sites.dsl_u8_specA_r2_proof; the two WARN
   imports D17b/DU/Sp/{H_hget, U_u8} stay (image-free uses only: H_hget.hget_scan, U_u8.u8_val / u8_pc / u8_pre, as the AU
   dsl_u8 site does). *)
(*                             (      ): over                                                               2 border Require(s) re-pointed at the twin's D17b/ texts, 5 line(s) changed; nothing else differs *)
(* s5 DRAFT r3 (          ; lent to Both/, subagent of             ; r2: the entry memory named in my Ltac hpf, the
   cure of the rehearsal's one red; r3: the two RE-STATED inner heads name b6's posts by their whole paths, no
   Section `Let` in a head: the layer's rule for re-stated heads; the Section's two `Let` lines are the holder's and
   stay): the WALK of dsl_hget on the both image.
   The statement [dsl_hget_specA] is seat b6's (the holder L5/b6/stage/Both/DUA/Sp/A_hgetAW.v b4f8a215, word for
   word: it has the both numbers 64), written with WHOLE paths. The two inner lemmas [hget_loopA] (the       loop's
   invariant) and [dsl_hget_specA_] are re-stated for the both code (b6's hand-over, addendum A7: "yours to
   restate"), with whole paths. b6's non-walk part Both/DUA/Sp/A_hgetA.v (        ) holds A_DSL_HGET, A_HGET_LOOP
   (+0x48), the posts dsl_hget_postR / dsl_hget_postA (window (sp - 64, sp)), the shadow-arithmetic lemmas, band_out
   and hget_post_facts. The Section's Variables and Hypotheses are the holder's lines, word for word and in order.
   THE BOTH CODE, by the listing (                                          l.92623-     ; the same bytes in the guard's
   image         , my                ): dsl_hget at        , 72 instructions, frame 48, saves ra, s0 .. s3; it CALLS
   dsl_u8 once (the ASan function read the byte inline); three trap checks:
     +0x00 add sp,-48 ; sd ra,40 ; sd s0,32 ; sd s1,24 ; sd s2,16 ; sd s3,8
     +0x18 mv s0,a2 ; mv s1,a1 ; auipc ; ld a1 (the shadow base's GOT cell) ; ld s3,(a1) ; mv s2,a0 ; jal dsl_u8
     +0x34 and a1,s2,7 ; bnez -> unimp                                          V 8-aligned
     +0x3c add a2,s2,192 ; not a3,a2 ; li a4,16
     +0x48 (LOOP) and a1,a0,15 ; sll a5,a1,3 ; sll a1,a1,5 ; sub a1,a1,a5 ; bltu a3,a1 -> unimp     no wrap
     +0x5c add a1,a2,a1 ; srl a5,a1,3 ; add a5,a5,s3 ; lb a5,(a5) ; bnez -> +0x88                   shadow(h.kind)
     +0x70 lw a5,(a1) ; beq a5,s1 -> +0x9c ; addw a4,a4,-1 ; add a0,a0,1 ; bnez a4 -> +0x48 ; j +0xec
     +0x9c (HIT) and a0,s0,7 ; bnez -> unimp                                    OA 8-aligned
     +0xa4 add a0,a1,16 ; srl ; add ; lbu ; bnez -> report                      shadow(h.n)
     +0xb8 srl a2,s0,3 ; add ; lbu ; bnez -> report                             shadow(OA)
     +0xc8 ld a2,(a0) ; add a0,a1,8 ; sd a2,(s0)                                *OA := n
     +0xd4 srl a1,a0,3 ; add ; lbu ; bnez -> report ; ld a0,(a0) ; j +0xf0      shadow(h.p) ; p
     +0xec li a0,0 ; +0xf0 ld ra ; ld s0 ; ld s1 ; ld s2 ; ld s3 ; add sp,48 ; ret
   TWO TEMPLATES (the layer's rule 11): the ASan walk (the holder: the footprint form, the shadow reads of the
          slot and of OA, the store to OA with V's chunks carried by their own munch) and the UBSan twin
   DU/Sp/H_hget (the SAME loop shape: `not`, the no-wrap guard `bltu`, the alignment guards by `land7_mod8`, the
   call of dsl_u8 before the loop). The loop's register file is the both code's: a0 = the running index, a2 = V + 192,
   a3 = not (V + 192), a4 = the        left, s0 = OA, s1 = the kind, s2 = V, s3 = the shadow base.
   b6's Section lemma hget_post_facts reaches this text GENERALIZED over its Section's variables (addendum A0):
   it is applied by `eapply .. ; eassumption` (my Ltac hpf), so the argument order is not spelled here.
   NOT BUILT: the tactic steps are counted on the listing and follow the two templates; the first build decides.
   Guessed forms the first build must confirm: the frame's cells after the five saves (stated with a free low
   chunk j0), the loop head's pc literal        =        . *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (*            for the addr! below (   ) *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import A_u16. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_hget.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_hgetA.
         (* dsl_u8_specA: the callee's statement *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_u8_specA_r2_proof.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* the five facts of b6's hget_post_facts at a memory mf reached from the entry memory m0 by the action's munch: the
   lemma's Section premises and its munch / wmono premises by eassumption; the payload at the entry memory is kept
   under `id` (PB0), away from the walk kit. The entry memory is NAMED (`with (m := m0)`): the lemma's conclusion
   does not mention it, and after dsl_u8's call a premise such as `shbase_ok psegs ?m` would otherwise be closed
   by the callee's post at the wrong memory (rehearsal rh2, the red at this Ltac's second use) *)
Ltac hpf PB0 m0 vA OA v payload mf H :=
  assert (H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mf (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) payload /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mf /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mf vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE
              /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mf (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mf OA 8)
    by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetA.hget_post_facts with (m := m0);
        first [eassumption | unfold id in PB0; exact PB0]).

(**     (         ): a fact kept out of zstep's internal lia calls while a run does not need it ([unfold id in H] gives it
    back) *)
Ltac hideI H := let T := type of H in change (id T) in H.

Section HgetA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variables (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (x1 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
            (F : bvmap 5 word) (fc : bv 32) (sp vA OA : Z) (old : word) (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (payload : list byte) (kind lo : Z)
            (m : word -> option byte).
  Hypothesis PRE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pre vA v payload.
  Hypothesis HK : 0 <= kind < 2^31.
  Hypothesis OAL : OA mod 8 = 0.
  Hypothesis OSV : OA + 8 <= vA \/ vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE <= OA.
  Hypothesis OSS : OA + 8 <= sp - 64 \/ sp <= OA.
  Hypothesis OSP : OA + 8 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v <= OA.
  Hypothesis LO : lo + 64 <= sp.
  Hypothesis LOA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= lo.
  Hypothesis SEPV : sp <= vA \/ vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE <= sp - 64.
  Hypothesis SEPP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v <= lo.
  Hypothesis PLP : 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v.
  Hypothesis SHB0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m.
  Hypothesis SZV0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE.
  Hypothesis SZP0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v).
  Hypothesis SZO0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OA 8.
  Hypothesis RV : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE.
  Hypothesis RP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v).
  Hypothesis RO : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng OA 8.
  Hypothesis VIM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= vA.
  Hypothesis OIM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= OA.

  Let POST := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetA.dsl_hget_postA x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA OA old v payload kind lo m.

  Let POSTR := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetA.dsl_hget_postR x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA OA old v
                 payload lo m.

  (** the       loop's head         (dsl_hget + 0x48): index t, c        left; memory m1 = after dsl_u8 (the pc
      store); the frame's five saved registers above a free 8-byte chunk j0. RE-STATED for the both code. *)
  Lemma hget_loopA : forall (c : nat) (t SV SO : Z) (y1 y11 y15 y16 y17 : word) (m1 : word -> option byte) (j0 : list byte),
    (0 < c <= 16)%nat -> (0 <= t /\ t + Z.of_nat c <= 300) ->
    id (SV = Z.shiftr vA 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) ->
    id (SO = Z.shiftr OA 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) ->
    0 <= SV -> SV + 81 <= lo -> (SV + 81 <= vA \/ vA + 648 <= SV) -> (SV + 81 <= OA \/ OA + 8 <= SV) ->
    0 <= SO -> SO + 1 <= lo -> (SO + 1 <= OA \/ OA + 8 <= SO) ->
    let v1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc v
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc v) in
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 vA
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vcells_lo v1) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 (vA + 192)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.hcells (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_h v)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 (vA + 576)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vcells_hi v1) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 lo (sp + -48) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 (sp + -48)
      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x19;
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x18; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x9;
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x8; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x1] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 OA
      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 old] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 SV
      (repeat (Z_to_bv 8 0) 81) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 SO
      (repeat (Z_to_bv 8 0) 1) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(vA + 16, vA + 24); (OA, OA + 8); (sp - 64, sp)] m m1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) payload ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (sp - lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG vA 648 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG SV 81 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OA 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG SO 1 ->
    (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_hget.hget_scan
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_h v) t c kind = r ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetA.dsl_hget_postR x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23
           x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA OA old v payload lo m r)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 OA)
              (Z_to_bv 64 kind) (Z_to_bv 64 t) y11 (Z_to_bv 64 (vA + 192))
              (Z_to_bv 64 (18446744073709551615 - (vA + 192))) (Z_to_bv 64 (Z.of_nat c)) y15 y16 y17 (Z_to_bv 64 vA)
              (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x20
              x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetA.A_HGET_LOOP) fc None m1
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))).
  Proof.
    induction c as [|c IH];
      intros t SV SO y1 y11 y15 y16 y17 m1 j0 Hc Ht ESV ESO SV0 SVS SVV SVO SO0 SOS SOO v1 VLO VH VHI MI ST FR OC SZV SZO MU WM PB0
             FSTK FV FVS FO FOS r Hr; [lia|].
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_h_len v WF) as HL. unfold NHANDLES in HL.
    pose proof (@ATOP_lo rc) as ALO.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64 + 48) by (destruct ST as (? & ? & _); lia).
    pose proof (Z.mod_pos_bound t 16 ltac:(lia)) as TM.
    pose proof (rw_cells_bound _ _ _ _ OC) as OB. cbn [cells_size csize Nat.add] in OB.
    unfold amem_rng, SHB, HIGHMEM_LO in RV, RO.
    (* the store tactic's disjointness check needs the shadow fact's length as a literal *)
    assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity).
    (* the payload at the entry memory, away from the walk kit (hget_post_facts reads it at m) *)
    lazymatch type of PB0 with ?T => change (id T) in PB0 end.
    (* slot = t mod 16 out of the array *)
    destruct (nth_error (mv_h v) (Z.to_nat (t mod 16))) as [e|] eqn:NE; [| apply nth_error_None in NE; lia].
    destruct (nth_error_split (mv_h v) (Z.to_nat (t mod 16)) _ NE) as (pre & post & SPLIT & LPRE).
    pose proof (wf_h v WF) as WH. rewrite SPLIT in WH. apply Forall_app in WH. destruct WH as [_ WH].
    inversion WH as [|e' l We Wpost]; subst e' l.
    destruct e as [[kj pj] nj]. cbn in We. destruct We as (Wk & Wp & Wn). unfold zi31, zu64 in Wk, Wp, Wn.
    pose proof VH as VH0. rewrite SPLIT in VH0. apply (hcells_split3 psegs) in VH0. destruct VH0 as (VPRE & VE & VPOST).
    rewrite LPRE, Z2Nat.id in VE by lia.
    unfold hcell in VE. remember (vA + 192 + 24 * (t mod 16)) as hA eqn:EhA. clear VPRE VPOST.
    (*     (         ): the ten separation facts are hidden from zstep's lia (each lia case-split on them: 12 s loads); the
       one store (to OA) gets SVO / OSS / OSV back, the ends and the next       get all back *)
    hideI SVV. hideI SVO. hideI SOO. hideI SEP. hideI OSV. hideI OSS. hideI OSP. hideI SEPV. hideI RV. hideI RO.
    cbn [hget_scan] in Hr. rewrite NE in Hr.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetA.A_HGET_LOOP.
    (* +0x48 and a1,a0,15 ; sll a5,a1,3 ; sll a1,a1,5 ; sub a1,a1,a5 *)
    zstep. change 15 with (Z.ones 4). rewrite Z.land_ones by lia. change (2 ^ 4) with 16.
    zstep. zstep. zstep. rewrite (shl_mod64_small (t mod 16) 5), (shl_mod64_small (t mod 16) 3) by lia.
    replace (t mod 16 * 2^5 - t mod 16 * 2^3) with (24 * (t mod 16)) by lia.
    (* +0x58 bltu a3,a1 -> unimp: V + 192 + 24 * slot does not wrap (the UBSan twin's guard) *)
    zstep. brF_f K0. clear K0.
    (* +0x5c add a1,a2,a1 *)
    zstep. replace (vA + 192 + 24 * (t mod 16)) with hA by exact EhA.
    (* srl a5,a1,3 ; add a5,a5,s3 ; lb shadow(h.kind) ; bnez *)
    zstep. zstep.
    assert (ESH : Z.shiftr hA 3 + SHB = SV + (24 + 3 * (t mod 16))).
    { rewrite EhA. unfold id in ESV. rewrite ESV.
      replace (vA + 192 + 24 * (t mod 16)) with (vA + 8 * (24 + 3 * (t mod 16))) by lia. rewrite shr3_add by lia. ring. }
    rewrite ESH. shz_rd SZV (24 + 3 * (t mod 16)).
    zstep. zstep. if_false.
    (* +0x70 lw kind_j ; beq kind_j,kind *)
    zstep. rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.USpTac.sx32_small kj) by lia. zstep.
    destruct (Z.eq_dec kj kind) as [EK|NK].
    - (* hit *)
      brF_t K1. clear K1. replace (kj =? kind) with true in Hr by (symmetry; apply Z.eqb_eq; exact EK). subst r.
      (* +0x9c and a0,s0,7 ; bnez -> unimp: OA is 8-aligned (the premise OAL) *)
      zstep. rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.USpTac.land7_mod8 OA) by lia. zstep. brF_f K2. clear K2.
      (* +0xa4 add a0,a1,16 ; srl ; add ; lbu shadow(h.n) ; bnez *)
      zstep. zstep. zstep.
      assert (ESH16 : Z.shiftr (hA + 16) 3 + SHB = SV + (26 + 3 * (t mod 16))).
      { rewrite EhA. unfold id in ESV. rewrite ESV.
        replace (vA + 192 + 24 * (t mod 16) + 16) with (vA + 8 * (26 + 3 * (t mod 16))) by lia. rewrite shr3_add by lia. ring. }
      rewrite ESH16. shz_rd SZV (26 + 3 * (t mod 16)). zstep. zstep. if_false.
      (* +0xb8 srl a2,s0,3 ; add ; lbu shadow(OA) ; bnez *)
      zstep. zstep. replace (Z.shiftr OA 3 + SHB) with SO by (unfold id in ESO; lia).
      shz_rd SZO 0. fix0. zstep. zstep. if_false.
      (* +0xc8 ld a2,0(a0) : n ; add a0,a1,8 ; sd a2,0(s0) : *OA := n. V's chunks keep symbolic sizes: hidden from the
         store tactic and carried across by their own munch *)
      zstep. zstep.
      pose proof (conj VLO (conj VH VHI)) as KEEP. clear VLO VH VHI SZO.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?ms _) =>
        pose proof (munch_refl [(OA, OA + 8)] ms) as MU1; pose proof (wmono_refl psegs ms) as WM1 end.
      unfold id in SVO, OSS, OSV.
      zstep.
      destruct KEEP as (VLO & VH & VHI).
      lazymatch goal with M : munch [(OA, OA + 8)] ?m1' ?mf |- _ =>
        apply (rw_cells_munch psegs [(OA, OA + 8)] m1' mf) in VLO;
          [| exact M| intros x Hx; rewrite vcells_lo_size in Hx; cbn [outside]; split; [lia| exact I]];
        apply (rw_cells_munch psegs [(OA, OA + 8)] m1' mf) in VH;
          [| exact M| intros x Hx; rewrite hcells_size, HL in Hx; cbn [outside]; split; [lia| exact I]];
        apply (rw_cells_munch psegs [(OA, OA + 8)] m1' mf) in VHI;
          [| exact M| intros x Hx; cbn in Hx; cbn [outside]; split; [lia| exact I]] end.
      (* +0xd4 srl a1,a0,3 ; add ; lbu shadow(h.p) ; bnez ; ld a0,0(a0) : p ; j +0xf0 *)
      zstep. zstep.
      assert (ESH8 : Z.shiftr (hA + 8) 3 + SHB = SV + (25 + 3 * (t mod 16))).
      { rewrite EhA. unfold id in ESV. rewrite ESV.
        replace (vA + 192 + 24 * (t mod 16) + 8) with (vA + 8 * (25 + 3 * (t mod 16))) by lia. rewrite shr3_add by lia. ring. }
      rewrite ESH8. shz_rd SZV (25 + 3 * (t mod 16)). zstep. zstep. if_false.
      zstep. zstep.
      (* +0xf0 ld ra ; ld s0 ; ld s1 ; ld s2 ; ld s3 ; add sp,48 ; ret *)
      zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep. zstep.
      unfold id in SVV, SVO, SOO, SEP, OSV, OSS, OSP, SEPV, RV, RO.
      apply evtF_done. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetA.dsl_hget_postR. cbn [hget_p hget_n]. do 8 eexists.
      lazymatch goal with M : munch _ m ?mf, W : wmono _ m ?mf |- _ => hpf PB0 m vA OA v payload mf HPF end.
      destruct HPF as (PB' & SB' & SVf & SPf & SOf).
      split; [reflexivity|].
      split; [match goal with H : munch _ m _ |- _ => exact H end|].
      split; [match goal with H : wmono _ m _ |- _ => exact H end|].
      split; [assumption|].
      split; [lazymatch goal with |- VAT _ ?mx _ _ => apply (proj2 (VAT_hsplit psegs mx vA v1 HL)) end;
              split; [exact VLO| split; [exact VH| exact VHI]]|].
      split; [exact PB'|]. split; [assumption|]. split; [exact OC|].
      split; [exact SB'|]. split; [exact SVf|]. split; [exact SPf| exact SOf].
    - (* miss: the next      , or none left *)
      brF_f K1. clear K1. replace (kj =? kind) with false in Hr by (symmetry; apply Z.eqb_neq; exact NK).
      (* +0x78 addw a4,a4,-1 ; add a0,a0,1 ; bnez a4 *)
      zstep. replace (Z.of_nat (S c) + -1) with (Z.of_nat c) by lia. rewrite swrap32_id by lia.
      zstep. zstep.
      destruct (Nat.eq_dec c 0) as [C0|CP].
      + (* no live handle of that kind: a0 = 0 *)
        brF_f K3. clear K3. subst c. cbn [hget_scan] in Hr. subst r.
        (* +0x84 j +0xec ; li a0,0 ; ld ra ; ld s0 ; ld s1 ; ld s2 ; ld s3 ; add sp,48 ; ret *)
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep. zstep.
        unfold id in SVV, SVO, SOO, SEP, OSV, OSS, OSP, SEPV, RV, RO.
        apply evtF_done. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetA.dsl_hget_postR. cbn [hget_p hget_n]. do 8 eexists.
        hpf PB0 m vA OA v payload m1 HPF. destruct HPF as (PB' & SB' & SVf & SPf & SOf).
        split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
        split; [lazymatch goal with |- VAT _ ?mx _ _ => apply (proj2 (VAT_hsplit psegs mx vA v1 HL)) end;
                split; [exact VLO| split; [exact VH| exact VHI]]|].
        split; [exact PB'|]. split; [assumption|]. split; [exact OC|].
        split; [exact SB'|]. split; [exact SVf|]. split; [exact SPf| exact SOf].
      + brF_t K3. clear K3. unfold id in PB0, SVV, SVO, SOO, SEP, OSV, OSS, OSP, SEPV, RV, RO.
        eapply (IH (t + 1)); try eassumption; try lia.
  Qed.

  (* RE-STATED for the both code: the holder's dsl_hget_specA_ (the entry's register file is the same) *)
  Lemma dsl_hget_specA_ : forall (x13 x14 x15 x16 x17 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA v ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) payload ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo sp ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OA
      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 old] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (sp - lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of vA)
      (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v))
      (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v)
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OA 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OA) 1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetA.dsl_hget_postA x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23
         x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA OA old v payload kind lo m)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA)
            (Z_to_bv 64 kind) (Z_to_bv 64 OA) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetA.A_DSL_HGET) fc None m
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros x13 x14 x15 x16 x17 V PB MI ST OC FSTK FIMG FV FVS0 FP FPS FO FOS.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl.
    pose proof (wf_prog v WF) as Rpg. pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB. pose proof (rw_cells_bound _ _ _ _ OC) as OB. cbn [cells_size csize Nat.add] in OB.
    pose proof (@ATOP_lo rc) as ALO.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    assert (HLA : HIGHMEM_LO <= lo) by (unfold HIGHMEM_LO; lia).
    assert (SHBp : 0 < SHB) by (unfold SHB; lia).
    pose proof (amem_rng_bnd _ _ RP) as [_ PB47]. pose proof (amem_rng_bnd _ _ RO) as [OA0 _].
    pose proof (u8_val_range v payload) as BR.
    (* the shadow base's two cells, with literal addresses: the walk kit carries them over the frame's stores *)
    pose proof SHB0 as [GOT SHV].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR in GOT, SHV.
    (* V's 81 shadow bytes and OA's one, at their aligned bases; every shadow lies in [SHB, HIGHMEM_LO) *)
    pose proof (nshz_alA vA 81 ltac:(lia) AL ltac:(lia)) as N81. change (8 * 81) with 648 in N81.
    change (Z.to_nat 81) with 81%nat in N81.
    pose proof (nshz_alA OA 1 OA0 OAL ltac:(lia)) as N1. change (8 * 1) with 8 in N1. change (Z.to_nat 1) with 1%nat in N1.
    pose proof (shadow_topA vA 648 RV ltac:(lia)) as [SV0 SVT].
    pose proof (shadow_topA OA 8 RO ltac:(lia)) as [SO0 SOT].
    rewrite N81 in SVT. rewrite N1 in SOT. change (Z.of_nat 81) with 81 in SVT. change (Z.of_nat 1) with 1 in SOT.
    (* the footprint of V's shadow with its literal length, beside the statement's form FVS0 (dsl_u8's premise) *)
    pose proof FVS0 as FVS. rewrite N81 in FVS. change (Z.of_nat 81) with 81 in FVS.
    unfold shadow_of in FVS, FOS, SV0, SVT, SO0, SOT.
    (* one disjunction per object: the two shadows lie below V (V in HighMem) or above it (LowMem); the same for OA *)
    pose proof (shadow_side2A vA 648 _ _ _ _ RV SV0 SVT SO0 SOT) as SVR.
    pose proof (shadow_side2A OA 8 _ _ _ _ RO SV0 SVT SO0 SOT) as SOR.
    (* the payload as it is at entry, hidden from the walk kit (hget_post_facts and the loop's post read it at m) *)
    assert (PB0 : id (u8ro psegs m (mv_prog v) payload)) by exact PB.
    set (SV := Z.shiftr vA 3 + SHB) in *; assert (ESV : id (SV = Z.shiftr vA 3 + SHB)) by reflexivity; clearbody SV.
    set (SO := Z.shiftr OA 3 + SHB) in *; assert (ESO : id (SO = Z.shiftr OA 3 + SHB)) by reflexivity; clearbody SO.
    pose proof (munch_refl [(vA + 16, vA + 24); (OA, OA + 8); (sp - 64, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetA.A_DSL_HGET.
    (* +0x00 add sp,-48 ; sd ra ; sd s0 ; sd s1 ; sd s2 ; sd s3 *)
    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep.
    (* +0x18 mv s0,a2 ; mv s1,a1 ; auipc ; ld GOT ; ld s3 = shadow base ; mv s2,a0 ; jal dsl_u8 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    clear GOT SHV.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegs mx vA v) by (vat_close; exact V) end. clear V.
    lazymatch goal with M : munch _ m ?mx, W : wmono _ m ?mx |- _ => hpf PB0 m vA OA v payload mx HPF end.
    destruct HPF as (PB1 & SB1 & SVf1 & SPf1 & _).
    (* dsl_u8 on this frame's sp (sp - 48); its 16 premises, its six footprint premises by the call *)
    call (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof RNG (sp + -48) vA v payload lo);
      [exact V1| exact PB1| exact MI| exact PRE| exact ST| lia| exact LOA| unfold VSIZE; lia| exact SEPP| exact PLP| exact SB1
      | exact SVf1| exact SPf1| exact RV| exact RP| exact VIM|].
    clear V1. rename PC into V2. rename PC1 into ST2. rename MI0 into MI.
    (* +0x34 and a1,s2,7 ; bnez -> unimp: V is 8-aligned (u8_pre) *)
    zstep. zstep. rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.USpTac.land7_mod8 vA) by lia. brF_f K0. clear K0.
    (* +0x3c add a2,s2,192 ; not a3,a2 ; li a4,16: the       loop's head *)
    zstep. zstep. rewrite (lxor_ones64 (vA + 192)) by lia. zstep.
    pose proof (proj1 (VAT_hsplit psegs _ vA (set_pc v (u8_pc v)) HL) V2) as (VLO & VH & VHI). cbn [mv_h set_pc] in VH.
    (* the two zero shadows at the memory dsl_u8 left, with their bases as atoms *)
    lazymatch goal with M : munch _ m ?mx, W : wmono _ m ?mx |- _ => hpf PB0 m vA OA v payload mx HPL end.
    destruct HPL as (_ & _ & SZV & _ & SZO).
    unfold shz0, VSIZE in SZV. rewrite N81 in SZV. unfold shadow_of in SZV.
    unfold shz0 in SZO. rewrite N1 in SZO. unfold shadow_of in SZO.
    pose proof ESV as ESV'. unfold id in ESV'. rewrite <- ESV' in SZV. clear ESV'.
    pose proof ESO as ESO'. unfold id in ESO'. rewrite <- ESO' in SZO. clear ESO'.
    unfold id in PB0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetA.dsl_hget_postA.
    change (Z_to_bv 64 16) with (Z_to_bv 64 (Z.of_nat 16)).
    try (change (Z_to_bv 64 (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_hget + 0x48))) with (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetA.A_HGET_LOOP)).
    eapply (hget_loopA 16 (u8_val v payload) SV SO); try eassumption; try lia; try reflexivity.
  Qed.

End HgetA.

Section HgetTop.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  (** dsl_hget on the both image, from its entry: the twin of H_hget.dsl_hget_spec, with the shadow and footprint
      premises. THE STATEMENT (seat b6's: the holder's dsl_hget_specA, word for word): every name of another text
      by its whole path *)
  Lemma dsl_hget_specA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (sp vA OA : Z) (old : word)
      (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (payload : list byte) (kind lo : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA v ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) payload ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pre vA v payload ->
    0 <= kind < 2^31 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OA
      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 old] ->
    OA mod 8 = 0 ->
    (OA + 8 <= vA \/ vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE <= OA) ->
    (OA + 8 <= sp - 64 \/ sp <= OA) ->
    (OA + 8 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v
     \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v
        + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v <= OA) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo sp ->
    lo + 64 <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= lo ->
    (sp <= vA \/ vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE <= sp - 64) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v
      + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v <= lo ->
    0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OA 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng OA 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= vA ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= OA ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (sp - lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of vA)
      (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v))
      (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v)
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OA 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OA) 1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetA.dsl_hget_postA
         x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA OA old v
         payload kind lo m)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA)
            (Z_to_bv 64 kind) (Z_to_bv 64 OA) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetA.A_DSL_HGET) fc None m
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof. intros. eapply dsl_hget_specA_; eassumption. Qed.
End HgetTop.
