(*                     , r2 EDITION (SUPERSEDES         ;            's                    the HSITE kit owns the names): the AU
   SITE STATEMENT dsl_hclear_segA_r2, module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_hclear_segA_r2.
   What changed against 3259043b: the site's own copies of A_DSL_HCLEAR, A_DEFLATE_END, A_INFLATE_END, hclear_list, vhull_lo,
   vhull_hi, vhull_ok, hclear_ws and hclr_mem are gone; the statement takes those names from            's kit
   D17b/DUAU/Tr2/Sp/A_hclearA (672b718f, from the same 11-15 Both A_hclearA; its nine bodies are the same as 3259043b's, checked
   by                         ). Definition dsl_hclear_segA_r2_stmt is unchanged otherwise: the same binders, premises and
   exits, word for word (the 11-15       Both DUA/Sp/A_hclearAW.v Lemma dsl_hclear_segA; its Section hypothesis MSETF :
   CalleeF6a.asan_memset_run6aF stays with the proof; the image footprint `rng RNG AddrAU.img_lo (addr! (AddrAU.img_hi -
   AddrAU.img_lo))` as in 3259043b). AU_A25 calls dsl_hclear at target_run+0xfcc's found branch, ra target_run+0x2560.
   BYTECMP: dsl_hclear EQUAL 69/69. Statement only. Symbol + offset only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_hclearA.   (* the HSITE kit: the statement's names *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).   (* as 3259043b and the kit A_hclearA (local there, so restated) *)

Section HclearAr2.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  (** the 11-15 Both DUA/Sp/A_hclearAW.v Lemma dsl_hclear_segA, as a statement (its Section hypothesis MSETF :
      CalleeF6a.asan_memset_run6aF stays with the proof) *)
  Definition dsl_hclear_segA_r2_stmt : Prop :=
    forall (Q : machine_state -> Prop) (RNG : footprint) (vA slot sp lo : Z) (v : vmc) (k p n : Z)
      (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> vmc_wf v -> vA mod 8 = 0 -> amem_rng vA VSIZE -> AddrAU.img_hi <= vA -> mem_inv psegs m ->
    0 <= slot < 16 -> nth_error (mv_h v) (Z.to_nat slot) = Some (k, p, n) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m -> shz0 psegs m vA VSIZE -> vhull_ok RNG m vA ->
    stk psegs m lo sp -> ATOP <= lo -> lo <= sp - 4128 -> vA + VSIZE <= lo -> sp mod 16 = 0 -> sp <= 2 ^ 47 ->
    stk_shz0 psegs m sp 4128 ->
    rng RNG lo (sp - lo) -> rng RNG AddrAU.img_lo (addr! (AddrAU.img_hi - AddrAU.img_lo)) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    (* exit 1: an empty slot: V unchanged, only the frame written (the window names the slot too) *)
    (k = 0 -> forall (m' : mem) (y10 y11 y12 y13 y14 : word),
       VAT psegs m' vA v ->
       munch [(vA + VH_OFF + 24 * slot, vA + VH_OFF + 24 * slot + 24); (sp - 32, sp)] m m' -> wmono psegs m m' ->
       mem_inv psegs m' -> stk psegs m' lo sp ->
       evtF psegs RNG Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 y13 y14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    (* exit 2: a kind without destructor (K_RAW, K_ZBUF, junk): the slot cleared, return *)
    (k <> 0 -> k <> 3 -> k <> 4 -> forall (m' : mem) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       hclr_mem vA slot sp lo v m m' ->
       evtF psegs RNG Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 y5 y6 y7 x8 x9 y10 y11 y12 y13 y14
                                 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                            F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    (* exit 3: K_DEF: at deflateEnd's entry with a0 = p, the slot already cleared *)
    (k = 3 -> forall (m' : mem) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       hclr_mem vA slot sp lo v m m' ->
       evtF psegs RNG Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 y5 y6 y7 x8 x9 (Z_to_bv 64 p) y11 y12 y13 y14
                                 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                            F (Z_to_bv 64 A_DEFLATE_END) fc None m' (seg_rom psegs))) ->
    (* exit 4: K_INF: at inflateEnd's entry *)
    (k = 4 -> forall (m' : mem) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       hclr_mem vA slot sp lo v m m' ->
       evtF psegs RNG Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 y5 y6 y7 x8 x9 (Z_to_bv 64 p) y11 y12 y13 y14
                                 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                            F (Z_to_bv 64 A_INFLATE_END) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 slot) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (Z_to_bv 64 A_DSL_HCLEAR) fc None m (seg_rom psegs)).
End HclearAr2.
