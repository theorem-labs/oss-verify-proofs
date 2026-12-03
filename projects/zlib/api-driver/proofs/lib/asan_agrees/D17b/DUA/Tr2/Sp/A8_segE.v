(*                      (          , row A_A08): A8_segE, part 5 of the r2 walk of arm 8 (A8_segA .. A8_segD are
   placed). ONE lemma, [a8A_t5s] = A8_segD.a8A_t5 (+ 0x5234: [S1 + 424] := s4 ; flag 5's take ; s4 = node + 72) in TWO
   memory steps: [mf] after the frame's word 424, [m'] after V's reservoir stores. A8_b3A's comment needs the frame
   store and V's reservoir in separate steps (A_inlrdA.flag_take_close takes V's pieces alone; 11-15's flag-5 take
   stored no frame word). The instructions and the continuation's machine states are a8A_t5's. Symbol plus offset
   only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA ASegKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_segA.   (* the address table *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit (a shared text) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Section Seg.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA : Z).                    (* target_run's frame base, V *)

  (** [a8A_t5s] + 0x5234 = A8_segD.a8A_t5, in two memory steps: [mf] after the frame's word 424 (the op index, for
      the join), [m'] after V's reservoir stores *)
  Lemma a8A_t5s : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p : Z) (w : vmc) (w424 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA w -> mem_inv psegs m -> amem_rng vA VSIZE -> rng RNG vA VSIZE ->
    0 <= mv_bits w < 256 -> 1 <= mv_nbits w <= 8 ->
    2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) ->
    rw_cells psegs m (S1 + 424) [C8 w424] -> rng RNG (S1 + 424) 8 ->
    (Z.land (mv_bits w) 1 = 0 -> forall (mf m' : mem) (y10 y11 : word),
       mem_inv psegs mf -> munch [(S1 + 424, S1 + 432)] m mf -> wmono psegs m mf ->
       rw_cells psegs mf (S1 + 424) [C8 x20] ->
       VAT psegs m' vA (set_bits w (Z.shiftr (mv_bits w) 1) (mv_nbits w - 1)) -> mem_inv psegs m' ->
       munch [(vA + 576, vA + 584)] mf m' -> wmono psegs mf m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 (wz (Z.land (mv_bits w) 1))
                                 x13 x14 x15 x16 x17
                                 x18 x19 (wz (p + 72)) (wz p) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_SH) fc None m' (seg_rom psegs))) ->
    (Z.land (mv_bits w) 1 = 1 -> forall (mf m' : mem) (y10 y11 : word),
       mem_inv psegs mf -> munch [(S1 + 424, S1 + 432)] m mf -> wmono psegs m mf ->
       rw_cells psegs mf (S1 + 424) [C8 x20] ->
       VAT psegs m' vA (set_bits w (Z.shiftr (mv_bits w) 1) (mv_nbits w - 1)) -> mem_inv psegs m' ->
       munch [(vA + 576, vA + 584)] mf m' -> wmono psegs mf m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 (wz (Z.land (mv_bits w) 1))
                                 x13 x14 x15 x16 x17
                                 x18 x19 (wz (p + 72)) (wz p) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A8_CM) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz p) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A8_T5) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V MI RV FV BR NR S0 S1H VFR C424 R424 K0 K1.
    unfold A8_T5, A8_SH, A8_CM, VSIZE in *.
    assert (VB47 : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in RV; lia).
    assert (EB : bv_swrap 32 (Z.shiftr (bv_wrap 32 (mv_bits w)) 1) = Z.shiftr (mv_bits w) 1).
    { unfold bv_wrap. change (bv_modulus 32) with 4294967296. rewrite (Z.mod_small (mv_bits w)) by lia.
      apply bv_swrap_small. change (bv_half_modulus 32) with 2147483648.
      rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. Z.div_mod_to_equations. lia. }
    assert (FLR : Z.land (mv_bits w) 1 = 0 \/ Z.land (mv_bits w) 1 = 1)
      by (replace (Z.land (mv_bits w) 1) with (mv_bits w mod 2) by (symmetry; apply (Z.land_ones (mv_bits w) 1); lia);
          Z.div_mod_to_equations; lia).
    pose proof (munch_refl [(S1 + 424, S1 + 432)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* sd s4,424(s1) *)
    zstep.
    (* THE MIDPOINT: the frame's word 424 stored ; the write set starts again from there *)
    lazymatch type of MU with
    | munch _ _ ?mi =>
        lazymatch goal with C : rw_cells psegs mi (S1 + 424) _ |- _ =>
          pose proof (conj MI (conj MU (conj WM C))) as MID; clear MU WM C end;
        pose proof (munch_refl [(vA + 576, vA + 584)] mi) as MU; pose proof (wmono_refl psegs mi) as WM
    end.
    (* lw a0,580(s10) ; lw a1,576(s10) *)
    zstep. rewrite ?(sx32_small (mv_nbits w)) by lia. zstep. rewrite ?(sx32_small (mv_bits w)) by lia.
    (* add a0,a0,-1 ; and a2,a1,1 ; srlw a1,a1,1 ; sw a1,576(s10) ; sw a0,580(s10) ; add s4,s5,72 ; beqz a2 *)
    do 7 zstep.
    rewrite ?EB in V.
    destruct MID as (MIf & MUf & WMf & Cf).
    set (fl := Z.land (mv_bits w) 1) in *. clearbody fl.
    destruct FLR as [F0|F1].
    - subst fl. brF_t B0. try clear B0.
      eapply K0; [reflexivity| exact MIf| exact MUf| exact WMf| exact Cf| vat_close; exact V| exact MI| exact MU| exact WM].
    - subst fl. brF_f B0. try clear B0.
      eapply K1; [reflexivity| exact MIf| exact MUf| exact WMf| exact Cf| vat_close; exact V| exact MI| exact MU| exact WM].
  Qed.
End Seg.
