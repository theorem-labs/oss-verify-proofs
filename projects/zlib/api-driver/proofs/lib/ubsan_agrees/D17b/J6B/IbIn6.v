(* E24b, IbIn6 (       ): in() answers nothing at any of inflateBack's PULL points: in_fail, inf_leave with
   Z_BUF_ERROR. IbA_Stored5.sto_in_null for any return address ra, given that ra's beqz a0 goes to in_fail. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbLib6 IbCb6.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section InNull.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Lemma ib_in_null_at : forall (ra : Z) (bx : ibst) (w : iw) (I : Z) (R : bvmap 5 word) (M : word -> option byte),
    ret_ok (zw ra) ->
    (forall (M0 : word -> option byte) (R0 : bvmap 5 word), getr R0 10 = zw 0 ->
       exists R0', msteps s6u_segs (mkst R0 (zw ra) M0 s6u_rom)
                     (mkst R0' (zw (addr! (AddrU.f_inflateBack + 0x115c))) M0 s6u_rom) /\ (forall q, getr R0' q = getr R0 q)) ->
    IBMEM v (bset_w bx w) I M -> IBFIX v R -> ir_have (w_r w) = 0 ->
    getr R 24 = zw (bc_W v + ir_put (w_r w)) -> getr R 20 = zw (ir_left (w_r w)) ->
    getr R 10 = zw (bc_CP v) -> getr R 11 = zw (bc_sp v - IB_FRAME + 144) -> getr R 1 = zw ra ->
    snd (ZArmsGen.ib_in (b_i bx)) = [] -> zlength (snd (b_i bx)) < 2 ^ 31 ->
    exists R' M', msteps s6u_segs (mkst R (zw AddrU.f_ib_in) M s6u_rom) (mkst R' (zw pcb_leave) M' s6u_rom)
      /\ ib_mframe v M M'
      /\ IBMEM v (mkB (set_ret (null_in w) Z_BUF_ERROR) (b_i bx) (b_o bx)) 0 M' /\ IBFIX v R'
      /\ IBVARSL v (set_ret (null_in w) Z_BUF_ERROR) R'
      /\ getr R' 26 = zw (ir_ret (w_r (set_ret (null_in w) Z_BUF_ERROR)))
      /\ getr R' 18 = zw (if ir_ret (w_r (set_ret (null_in w) Z_BUF_ERROR)) =? Z_STREAM_END then 1 else 0).
  Proof.
    intros ra bx w I R M RET RF HM HF Hh0 G27 G19 G10 G11 G1 Hn Hz.
    pose proof C as C'.
    destruct C' as [_ Csp _ _ CC _ _ _ _ _ _ _ _ _ _ _ CI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CC as (CC1 & CC2 & CC3). destruct CI as (CI1 & CI2 & CI3).
    pose proof HM as HM'.
    destruct HM' as [_ _ _ _ _ _ _ _ _ _ Mctx _ _ _ _ MmF _ _ _ MmC _].
    destruct Mctx as (Cinp & Cinn & Csrv & _). cbn [bset_w b_i b_o] in Cinn, Csrv.
    pose proof HF as (F2 & F26 & F21 & F9 & F3 & F4).
    unfold IB_FRAME in *.
    assert (Hnpa : (bc_sp v - 256 + 144) mod 8 = 0).
    { apply (proj2 (Z.mod_divide _ 8 ltac:(lia))).
      destruct (proj1 (Z.mod_divide _ 16 ltac:(lia)) Csp3) as [k Hk]. exists (2 * k - 14). lia. }
    destruct (ib_in_run M R (bc_CP v) (bc_sp v - 256 + 144) (bc_INP v) (fst (b_i bx)) (snd (b_i bx)) _
                G10 G11 G1 RET ltac:(lia) CC3 ltac:(lia) ltac:(lia) Hnpa ltac:(lia) ltac:(lia) Hz
                Cinp Cinn Csrv ltac:(intros x Hx; apply MmC; lia) ltac:(intros x Hx; apply MmF; lia))
      as (R2 & MS2 & R2_10 & FR2).
    assert (EM : ibin_mem M (bc_CP v) (bc_sp v - 256 + 144) (bc_INP v) (fst (b_i bx)) (snd (b_i bx)) = M).
    { revert Hn. destruct (b_i bx) as [[|] [|x bs]]; cbn; intros Hn; try reflexivity. discriminate Hn. }
    rewrite EM in MS2. rewrite <- surjective_pairing, Hn in R2_10.
    destruct (RF M R2 R2_10) as (R3 & MS3 & FR3).
    destruct (in_fail_run M R3 (bc_sp v - 256) ltac:(rewrite FR3, FR2 by reflexivity; exact F2) ltac:(lia)
                ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(intros x Hx; apply MmF; lia))
      as (R4 & MS4 & R4_18 & R4_23 & FR4).
    exists R4, (wbytes M (zw (bc_sp v - 256 + 144)) (Z_to_le_bytes 8 0)).
    split; [exact (msteps_trans s6u_segs _ _ _ MS2 (msteps_trans s6u_segs _ _ _ MS3 MS4))|].
    split; [apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia|].
    split; [pose proof (ibmem_null v C (bset_w bx w) I M Z_BUF_ERROR HM) as P; unfold IB_FRAME in P; exact P|].
    split; [unfold IBFIX; rewrite !FR4 by reflexivity; rewrite !FR3; rewrite !FR2 by reflexivity; exact HF|].
    split.
    { unfold IBVARSL. cbv zeta.
      cbn [set_ret null_in w_r wset_r wset_c irset_ret irset_have irset_next ir_have ir_put ir_left].
      rewrite !FR4 by reflexivity. rewrite !FR3.
      split; [exact R2_10|]. rewrite FR2 by reflexivity; exact G19. }
    split; [rewrite R4_23; reflexivity| rewrite R4_18; reflexivity].
  Qed.
End InNull.
