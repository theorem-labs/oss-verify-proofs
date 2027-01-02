(* ZIB_P, P-CB (g-residue): the P twin of           (       ): in() answers nothing at one of inflateBack's PULL
   points, so the walk goes to in()'s refusal stub and on to inf_leave with Z_BUF_ERROR.  On P every PULL is
   `add a1,sp,128; mv a0,s9; jalr s6; mv s4,a0; bnez a0,..; j <stub>`, so the return path may write s4 (have) before
   the stub (the stub sets have = 0 anyway).  Two stubs: +0xf08 (s1 = strm kept) and +0xf98 (s1 reloaded from the
   arm's spill at FR + 0).  r2: s8 is neither asked nor promised (IBFIXL), so LEN / DIST / CODELENS's pulls with
   s8 = here.bits use these too. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbCb6p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section InNull.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  (* the common part: in() over the ctx, and the memory it leaves when it answers nothing *)
  Local Lemma in_null_call : forall (ra : Z) (bx : ibst) (w : iw) (I : Z) (R : bvmap 5 word) (M : word -> option byte),
    ret_ok (zw ra) -> IBMEM v (bset_w bx w) I M ->
    getr R 10 = zw (bc_CP v) -> getr R 11 = zw (bc_sp v - IB_FRAME + 128) -> getr R 1 = zw ra ->
    snd (ZArmsGen.ib_in (b_i bx)) = [] -> zlength (snd (b_i bx)) < 2 ^ 31 ->
    exists R2, msteps DPImg.psegs (mkst R (zw AddrP.f_ib_in) M s6p_rom) (mkst R2 (zw ra) M s6p_rom)
      /\ getr R2 10 = zw 0 /\ (forall k, reg_in k [10; 12; 13; 14]%bv = false -> getr R2 k = getr R k).
  Proof.
    intros ra bx w I R M RET HM G10 G11 G1 Hn Hz.
    pose proof C as C'.
    destruct C' as [_ Csp _ _ CC _ _ _ _ _ _ _ _ _ _ _ CI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CC as (CC1 & CC2 & CC3). destruct CI as (CI1 & CI2 & CI3).
    pose proof HM as HM'.
    destruct HM' as [_ _ _ _ _ _ _ _ _ _ Mctx _ _ _ _ MmF _ _ _ MmC _].
    destruct Mctx as (Cinp & Cinn & Csrv & _). cbn [bset_w b_i b_o] in Cinn, Csrv.
    unfold IB_FRAME in *.
    assert (Hnpa : (bc_sp v - 240 + 128) mod 8 = 0).
    { apply (proj2 (Z.mod_divide _ 8 ltac:(lia))).
      destruct (proj1 (Z.mod_divide _ 16 ltac:(lia)) Csp3) as [k Hk]. exists (2 * k - 14). lia. }
    destruct (ib_in_run M R (bc_CP v) (bc_sp v - 240 + 128) (bc_INP v) (fst (b_i bx)) (snd (b_i bx)) _
                G10 G11 G1 RET ltac:(lia) CC3 ltac:(lia) ltac:(lia) Hnpa ltac:(lia) ltac:(lia) Hz
                Cinp Cinn Csrv ltac:(intros x Hx; apply MmC; lia) ltac:(intros x Hx; apply MmF; lia))
      as (R2 & MS2 & R2_10 & FR2).
    assert (EM : ibin_mem M (bc_CP v) (bc_sp v - 240 + 128) (bc_INP v) (fst (b_i bx)) (snd (b_i bx)) = M).
    { revert Hn. destruct (b_i bx) as [[|] [|x bs]]; cbn; intros Hn; try reflexivity. discriminate Hn. }
    rewrite EM in MS2. rewrite <- surjective_pairing, Hn in R2_10.
    exists R2. split; [exact MS2|]. split; [exact R2_10 | exact FR2].
  Qed.

  Lemma ib_in_null_at : forall (ra : Z) (bx : ibst) (w : iw) (I : Z) (R : bvmap 5 word) (M : word -> option byte),
    ret_ok (zw ra) ->
    (forall (M0 : word -> option byte) (R0 : bvmap 5 word), getr R0 10 = zw 0 ->
       exists R0', msteps DPImg.psegs (mkst R0 (zw ra) M0 s6p_rom)
                     (mkst R0' (zw (addr! (AddrP.f_inflateBack + 0xe94))) M0 s6p_rom)
                   /\ (forall q, reg_in q [21]%bv = false -> getr R0' q = getr R0 q)) ->
    (* zlib 1.4 (                 , STATEMENT EDIT): put is in s10 (x26) and left in s4 (x20) at 1.4 (IBVARS) *)
    IBMEM v (bset_w bx w) I M -> IBFIXL v R -> ir_have (w_r w) = 0 ->
    getr R 26 = zw (bc_W v + ir_put (w_r w)) -> getr R 20 = zw (ir_left (w_r w)) ->
    getr R 10 = zw (bc_CP v) -> getr R 11 = zw (bc_sp v - IB_FRAME + 128) -> getr R 1 = zw ra ->
    snd (ZArmsGen.ib_in (b_i bx)) = [] -> zlength (snd (b_i bx)) < 2 ^ 31 ->
    exists R' M', msteps DPImg.psegs (mkst R (zw AddrP.f_ib_in) M s6p_rom) (mkst R' (zw pcb_leave) M' s6p_rom)
      /\ ib_mframe v M M'
      /\ IBMEM v (mkB (set_ret (null_in w) Z_BUF_ERROR) (b_i bx) (b_o bx)) 0 M' /\ IBFIXL v R'
      /\ IBVARSL v (set_ret (null_in w) Z_BUF_ERROR) R'
      /\ getr R' 25 = zw (ir_ret (w_r (set_ret (null_in w) Z_BUF_ERROR)))
      /\ getr R' 8 = zw (if ir_ret (w_r (set_ret (null_in w) Z_BUF_ERROR)) =? Z_STREAM_END then 1 else 0).
  Proof.
    intros ra bx w I R M RET RF HM HF Hh0 G27 G19 G10 G11 G1 Hn Hz.
    pose proof C as C'.
    destruct C' as [_ Csp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4).
    pose proof HM as HM'.
    destruct HM' as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MmF _ _ _ _ _].
    pose proof HF as (F2 & F26 & F22 & F9 & F23 & F3 & F4).
    destruct (in_null_call ra bx w I R M RET HM G10 G11 G1 Hn Hz) as (R2 & MS2 & R2_10 & FR2).
    destruct (RF M R2 R2_10) as (R3 & MS3 & FR3).
    unfold IB_FRAME in *.
    destruct (in_fail_run M R3 (bc_sp v - 240) ltac:(rewrite FR3, FR2 by reflexivity; exact F2) ltac:(lia)
                ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(intros x Hx; apply MmF; lia))
      as (R4 & MS4 & R4_20 & R4_8 & R4_25 & FR4).
    exists R4, (wbytes M (zw (bc_sp v - 240 + 128)) (Z_to_le_bytes 8 0)).
    split; [exact (msteps_trans DPImg.psegs _ _ _ MS2 (msteps_trans DPImg.psegs _ _ _ MS3 MS4))|].
    split; [apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia|].
    split; [pose proof (ibmem_null v C (bset_w bx w) I M Z_BUF_ERROR HM) as P; unfold IB_FRAME in P; exact P|].
    split; [unfold IBFIXL; rewrite !FR4 by reflexivity; rewrite !FR3 by reflexivity; rewrite !FR2 by reflexivity; exact HF|].
    split.
    { unfold IBVARSL. cbv zeta.
      cbn [set_ret null_in w_r wset_r wset_c irset_ret irset_have irset_next ir_have ir_put ir_left].
      split; [exact R4_20|]. rewrite FR4, FR3, FR2 by reflexivity; exact G19. }
    split; [rewrite R4_25; reflexivity| rewrite R4_8; reflexivity].
  Qed.

  Lemma ib_in_null_at_s1 : forall (ra : Z) (bx : ibst) (w : iw) (I : Z) (R : bvmap 5 word) (M : word -> option byte),
    ret_ok (zw ra) ->
    (forall (M0 : word -> option byte) (R0 : bvmap 5 word), getr R0 10 = zw 0 ->
       exists R0', msteps DPImg.psegs (mkst R0 (zw ra) M0 s6p_rom)
                     (mkst R0' (zw (addr! (AddrP.f_inflateBack + 0xf20))) M0 s6p_rom)
                   /\ (forall q, reg_in q [21]%bv = false -> getr R0' q = getr R0 q)) ->
    (* zlib 1.4 (                 , STATEMENT EDIT): the arm's spills are strm at 8(sp) and out at 16(sp) (1.3.1:
       strm at 0(sp)); state in s3 (x19), in in s7 (x23), lens in s8 (x24), left in s4 (x20) *)
    IBMEM v (bset_w bx w) I M -> cell DPImg.psegs M (bc_sp v - IB_FRAME + 8) 8 (bc_ZP v) ->
    cell DPImg.psegs M (bc_sp v - IB_FRAME + 16) 8 AddrP.f_ib_out ->
    getr R 2 = zw (bc_sp v - IB_FRAME) -> getr R 19 = zw (bc_S v) -> getr R 23 = zw AddrP.f_ib_in ->
    getr R 24 = zw (bc_S v + 168) -> getr R 3 = getr (bc_R0 v) 3 -> getr R 4 = getr (bc_R0 v) 4 ->
    ir_have (w_r w) = 0 -> getr R 20 = zw (ir_left (w_r w)) ->
    getr R 10 = zw (bc_CP v) -> getr R 11 = zw (bc_sp v - IB_FRAME + 128) -> getr R 1 = zw ra ->
    snd (ZArmsGen.ib_in (b_i bx)) = [] -> zlength (snd (b_i bx)) < 2 ^ 31 ->
    exists R' M', msteps DPImg.psegs (mkst R (zw AddrP.f_ib_in) M s6p_rom) (mkst R' (zw pcb_leave) M' s6p_rom)
      /\ ib_mframe v M M'
      /\ IBMEM v (mkB (set_ret (null_in w) Z_BUF_ERROR) (b_i bx) (b_o bx)) 0 M' /\ IBFIXL v R'
      /\ IBVARSL v (set_ret (null_in w) Z_BUF_ERROR) R'
      /\ getr R' 25 = zw (ir_ret (w_r (set_ret (null_in w) Z_BUF_ERROR)))
      /\ getr R' 8 = zw (if ir_ret (w_r (set_ret (null_in w) Z_BUF_ERROR)) =? Z_STREAM_END then 1 else 0).
  Proof.
    intros ra bx w I R M RET RF HM C0 C16 F2 F26 F22 F23 F3 F4 Hh0 G19 G10 G11 G1 Hn Hz.
    pose proof C as C'.
    destruct C' as [_ Csp CZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CZ as (CZ1 & CZ2 & CZ3).
    pose proof HM as HM'.
    destruct HM' as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MmF _ _ _ _ _].
    destruct (in_null_call ra bx w I R M RET HM G10 G11 G1 Hn Hz) as (R2 & MS2 & R2_10 & FR2).
    destruct (RF M R2 R2_10) as (R3 & MS3 & FR3).
    unfold IB_FRAME in *.
    destruct (in_fail_s1_run M R3 (bc_sp v - 240) (bc_ZP v) AddrP.f_ib_out
                ltac:(rewrite FR3, FR2 by reflexivity; exact F2) ltac:(lia)
                ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia)
                ltac:(vm_compute; split; [discriminate | reflexivity]) C0 C16 ltac:(intros x Hx; apply MmF; lia))
      as (R4 & MS4 & R4_20 & R4_8 & R4_25 & R4_27 & R4_9 & FR4).
    exists R4, (wbytes M (zw (bc_sp v - 240 + 128)) (Z_to_le_bytes 8 0)).
    split; [exact (msteps_trans DPImg.psegs _ _ _ MS2 (msteps_trans DPImg.psegs _ _ _ MS3 MS4))|].
    split; [apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia|].
    split; [pose proof (ibmem_null v C (bset_w bx w) I M Z_BUF_ERROR HM) as P; unfold IB_FRAME in P; exact P|].
    split.
    { unfold IBFIXL, IB_FRAME.
      split; [rewrite FR4, FR3, FR2 by reflexivity; exact F2|].
      split; [rewrite FR4, FR3, FR2 by reflexivity; exact F26|].
      split; [rewrite FR4, FR3, FR2 by reflexivity; exact F22|].
      split; [exact R4_27|].
      split; [split; [rewrite FR4, FR3, FR2 by reflexivity; exact F23 | exact R4_9]|].
      split; [rewrite FR4, FR3, FR2 by reflexivity; exact F3 | rewrite FR4, FR3, FR2 by reflexivity; exact F4]. }
    split.
    { unfold IBVARSL. cbv zeta.
      cbn [set_ret null_in w_r wset_r wset_c irset_ret irset_have irset_next ir_have ir_put ir_left].
      split; [exact R4_20|]. rewrite FR4, FR3, FR2 by reflexivity; exact G19. }
    split; [rewrite R4_25; reflexivity| rewrite R4_8; reflexivity].
  Qed.
End InNull.
